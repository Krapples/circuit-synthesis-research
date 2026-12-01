"""Store reusable witnesses with the checker evidence that established them."""

from dataclasses import asdict
from pathlib import Path
import time

from cascade import Witness, check_witness
from common import digest, file_hash, read_json, write_json


def key(spec):
    query = asdict(spec)
    del query["budget"]
    return digest({"model": "PEqualNP root circuit", "query": query})


def recall(state, spec):
    folder = state / "knowledge" / "pnp" / key(spec)
    best = None
    for path in folder.glob("*.json"):
        try:
            entry = read_json(path)
            proof = Path(entry["proof"])
            if entry["audit"]["status"] != "verified" or file_hash(proof) != entry["audit"]["sha256"]:
                continue
            witness = Witness.decode(entry["witness"])
            if check_witness(spec, witness) and (best is None or len(witness.gates) < len(best.gates)):
                best = witness
        except (KeyError, OSError, TypeError, ValueError):
            continue
    return best


def remember(state, spec, witness, proof, audit, revision, unit):
    if audit["status"] != "verified" or file_hash(proof) != audit["sha256"] or not check_witness(spec, witness):
        raise ValueError("knowledge entry requires independently checked witness and official proof bytes")
    folder = state / "knowledge" / "pnp" / key(spec)
    write_json(folder / f"{time.time_ns()}.json",
               {"unit": unit, "revision": revision, "witness": asdict(witness),
                "proof": str(proof), "audit": audit})
