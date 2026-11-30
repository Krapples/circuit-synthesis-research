"""Use the official PEqualNP CLI and its per-unit records as the desk interface."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from threading import Event, Thread

from classify import KINDS
from common import atomic_text, file_hash, read_json, run_logged, write_json


UNIT = re.compile(r"L-[a-z]+-[0-9]+")
PROOF = re.compile(r"lean/PEqualNP/Outside/([A-Za-z][A-Za-z0-9_]*)\.lean")


class DeskError(ValueError):
    pass


@dataclass(frozen=True)
class Unit:
    gap: dict
    kind: str
    lease: str | None = None

    @property
    def id(self):
        return self.gap["id"]

    @property
    def imports(self):
        return tuple(self.gap.get("imports") or ())

    @property
    def mode(self):
        return "refute" if self.gap.get("kind") == "refute" else "check"

    @property
    def statement(self):
        if self.kind == "value":
            return self.gap["template"].replace("@@VALUE@@", str(self.gap["value"]))
        return self.gap["statement"]

    @classmethod
    def decode(cls, record, requested=None, live=False):
        gap = record["gap"]
        lease = record.get("lease")
        terms = (lease or {}).get("terms") or {}
        official = gap.get("kind", "check")
        if official not in ("check", *KINDS):
            raise DeskError("unknown official gap kind")
        kind = terms.get("kind") or (official if official != "check" else requested or "prove")
        if not UNIT.fullmatch(gap["id"]) or kind not in KINDS:
            raise DeskError("unexpected unit id or kind")
        if (kind == "refute") != (official == "refute") or (kind == "value") != (official == "value"):
            raise DeskError("lease kind and official proof mode disagree")
        imports = gap.get("imports")
        if imports is not None and (not isinstance(imports, list) or any(not isinstance(i, str) for i in imports)):
            raise DeskError("malformed imports in desk record")
        if live and not re.fullmatch(r"[A-Za-z0-9-]{1,128}", (lease or {}).get("id", "")):
            raise DeskError("the official record has no usable lease")
        return cls(gap, kind, lease["id"] if live else None)


def succeeded(result):
    return result["returncode"] == 0 and not result["timeout"] and not result["interrupted"]


class Desk:
    def __init__(self, root, bash=None, node="node"):
        self.root = root.resolve()
        git_bash = Path(os.environ.get("ProgramFiles", "C:/Program Files")) / "Git/bin/bash.exe"
        self.bash = bash or (str(git_bash) if os.name == "nt" and git_bash.is_file() else "bash")
        self.node = node
        self.state = self.root / ".pnp"
        self.outside = self.root / "lean/PEqualNP/Outside"
        for relative in ("tools/pnp.sh", "tools/check-lean.mjs"):
            if not (self.root / relative).is_file():
                raise DeskError(f"desk checkout is missing {relative}: {self.root}")
        for command in (self.bash, self.node, "git"):
            if shutil.which(command) is None:
                raise DeskError(f"missing executable: {command}")
        shim = self.root / "tools/bin/lake"
        checker = self.root / "tools/check-lean.mjs"
        if (os.name == "nt" and Path(self.node).name.lower() in {"node", "node.exe"}
                and shim.is_file() and shim.read_bytes().startswith(b"#!")
                and "spawnSync(SHIM," in checker.read_text(encoding="utf-8")):
            raise DeskError("the official checker needs a POSIX runtime for this checkout; use --record to work offline")

    def _pnp(self, log, timeout, *args, cancel=None):
        return run_logged([self.bash, "tools/pnp.sh", *args], self.root, log, timeout, cancel=cancel)

    def _git(self, *args):
        try:
            return subprocess.check_output(["git", *args], cwd=self.root, text=True, timeout=15).strip()
        except subprocess.SubprocessError as exc:
            raise DeskError(f"could not read desk Git state: {exc}") from exc

    def sync(self, log, timeout):
        if self._git("rev-parse", "--show-prefix") != "":
            raise DeskError("--desk must be the root of a PEqualNP checkout")
        branch = self._git("branch", "--show-current")
        if branch not in {"main", "submit-base"} or self._git(
            "rev-parse", "--abbrev-ref", "@{upstream}"
        ) != "upstream/main":
            raise DeskError("desk acquisition requires main or submit-base tracking upstream/main")
        result = run_logged(["git", "pull", "--ff-only"], self.root, log, timeout)
        if not succeeded(result):
            raise DeskError("desk fast-forward failed; see sync logs")
        return self._git("rev-parse", "HEAD")

    def acquire(self, log, timeout, kind, unit_id=None):
        old = self.state / ".last.json"
        before = old.stat().st_mtime_ns if old.is_file() else None
        prior = {}
        for path in self.state.glob("L-*.json"):
            if UNIT.fullmatch(path.stem):
                try:
                    prior[path.stem] = read_json(path)["lease"]["id"]
                except (OSError, ValueError, KeyError, TypeError):
                    continue
        args = ["next", "--another", "--kind", kind]
        if unit_id:
            args.extend(("--unit", unit_id))
        result = self._pnp(log, timeout, *args)
        output = Path(result["stdout"]).read_text(encoding="utf-8", errors="replace")
        # The official stdout prints bearer lease IDs. Keep them only in .pnp.
        atomic_text(Path(result["stdout"]), re.sub(
            r"(?m)^(LEASE[ \t]+)\S+", r"\1[redacted]", output
        ))
        if not succeeded(result):
            raise DeskError(f"official next exited {result['returncode']}; see acquisition logs")
        match = re.search(r"(?m)^UNIT[ \t]+(L-[a-z]+-[0-9]+)[ \t]+-", output)
        if match is None:
            return None
        lease = re.search(r"(?m)^LEASE[ \t]+([A-Za-z0-9-]+)[ \t]+until", output)
        if lease is None or not old.is_file() or old.stat().st_mtime_ns == before:
            raise DeskError("could not establish fresh lease ownership from official next")
        acquired_id = match[1]
        unit = Unit.decode(read_json(self.state / f"{acquired_id}.json"), kind, live=True)
        if (unit.id != acquired_id or unit.lease != lease[1] or prior.get(unit.id) == unit.lease
                or (unit_id and acquired_id != unit_id)):
            raise DeskError("official acquisition and per-unit state disagree")
        return unit

    def owns(self, unit):
        if unit.lease is None:
            return False
        try:
            return read_json(self.state / f"{unit.id}.json")["lease"]["id"] == unit.lease
        except (OSError, ValueError, KeyError, TypeError):
            return False

    def proof_path(self, unit):
        file = unit.gap.get("file", "")
        match = PROOF.fullmatch(file)
        if match is None or unit.gap.get("module") != f"PEqualNP.Outside.{match[1]}":
            raise DeskError("desk file and module do not match")
        path = self.root / file
        if path.resolve() != path:
            raise DeskError("official proof path traverses a link")
        return path

    def select_value(self, unit, value, log, timeout):
        if not self.owns(unit):
            raise DeskError("the per-unit lease record changed")
        result = self._pnp(log, timeout, "value", unit.id, str(value))
        if not succeeded(result):
            raise DeskError("official value selection failed")
        selected = Unit.decode(read_json(self.state / f"{unit.id}.json"), "value", live=True)
        if (selected.id, selected.lease, selected.gap.get("template"), selected.gap.get("value")) != (
            unit.id, unit.lease, unit.gap.get("template"), value
        ):
            raise DeskError("value instantiation does not match the acquired unit")
        return selected

    def replace_skeleton(self, unit, proof, previous_files):
        path = self.proof_path(unit)
        if not self.owns(unit) or path.name in previous_files or not self.is_skeleton(unit):
            raise DeskError("cannot replace an existing proof or a skeleton from another session")
        atomic_text(path, proof)
        return path

    def is_skeleton(self, unit):
        path = self.proof_path(unit)
        imports = "".join(f"import {name}\n" for name in unit.imports)
        expected = f"import Mathlib\n{imports}\ntheorem {unit.gap['module']} : ({unit.statement}) := by\n  sorry\n"
        return path.is_file() and path.read_bytes() == expected.encode("utf-8")

    def check(self, unit, statement_file, log, build_seconds, checker_seconds, cancel=None):
        if not self.owns(unit):
            raise DeskError("the per-unit lease record changed")
        path = self.proof_path(unit)
        result = self._pnp(log / "build", build_seconds, "check", unit.id, cancel=cancel)
        if not succeeded(result):
            return {"status": "build-open", "build": result}
        sha = file_hash(path)
        marker = self.state / f"{unit.id}.checked"
        if not marker.is_file() or marker.read_text(encoding="utf-8").strip() != f"{sha} {unit.gap['file']}":
            return {"status": "checked-bytes-missing", "build": result}
        result = run_logged([self.node, "tools/check-lean.mjs", unit.gap["file"],
                             str(statement_file.resolve()), unit.mode],
                            self.root, log / "checker", checker_seconds, cancel=cancel)
        lines = Path(result["stdout"]).read_text(encoding="utf-8", errors="replace").splitlines()
        manifest = next((line.removeprefix("MANIFEST ") for line in lines if line.startswith("MANIFEST ")), None)
        if (succeeded(result) and lines and lines[-1].startswith(f"ACCEPTED ({unit.mode}): {unit.gap['module']};")
                and not any(line.startswith("REJECTED") for line in lines)
                and manifest is not None and file_hash(path) == sha
                and statement_file.read_bytes() == unit.statement.encode("utf-8")):
            audit = json.loads(manifest)
            if any(item["module"] == unit.gap["module"] and item["sha256"] == sha
                   for item in audit.get("rests_on", [])):
                return {"status": "verified", "sha256": sha, "manifest": audit, "checker": result}
        status = "checker-rejected" if any(line.startswith("REJECTED") for line in lines) else "checker-open"
        return {"status": status, "checker": result}

    def release(self, unit, reason, log):
        if not self.owns(unit):
            return "ownership-changed"
        result = self._pnp(log, 30, "release", unit.id, reason)
        if not succeeded(result):
            return "release-unconfirmed"
        try:
            reply = read_json(result["stdout"])
        except (OSError, ValueError):
            return "release-unconfirmed"
        if not isinstance(reply, dict) or reply.get("error") or reply.get("ok") is False:
            return "release-unconfirmed"
        if reply.get("ok") is True or reply.get("released") is True or reply.get("status") == "released":
            return "released"
        # pnp.sh uses curl without --fail here. Exit zero alone does not tell
        # us whether the desk returned an HTTP error.
        return "release-unconfirmed"

    def heartbeat(self, unit, log):
        return Heartbeat(self, unit, log)


class Heartbeat:
    def __init__(self, desk, unit, log):
        self.done = Event()
        self.stop_work = Event()
        self.state = "held"

        def renew():
            tick = 0
            while not self.done.wait(300):
                if not desk.owns(unit):
                    self.state = "ownership-changed"
                    self.stop_work.set()
                    return
                tick += 1
                result = desk._pnp(log / str(tick), 40, "beat", unit.id, cancel=self.done)
                if result["returncode"] == 120:
                    self.state = "upstream-stop"
                    self.stop_work.set()
                    return
                if result["returncode"] == 3:
                    self.state = "lease-lost-or-withdrawn"
                    return
                self.state = "renewed" if succeeded(result) else "renewal-unconfirmed"

        self.thread = Thread(target=renew, daemon=True)

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *_):
        self.done.set()
        self.thread.join()
