import json
from pathlib import Path

root = Path(__file__).parent
target = json.loads((root / "target.json").read_text(encoding="utf-8"))
candidate_paths = [
    root / "candidate-21.json",
    root / "candidate-19-zero-not.json",
    root / "candidate-19-one-not.json",
    root / "candidate-18-one-not.json",
]
word = sum(int(target["matrix"][i][j]) * 2**(6 * i + j)
           for i in range(6) for j in range(6))
assert word == target["function_id"] == 5760582255
care = {int(row): int(value) for row, value in
        (line.split() for line in (root / "care-table.txt").read_text(encoding="ascii").splitlines())}
expected_care = {
    2**i + 2**(6 + j): int(target["matrix"][i][j])
    for i in range(6) for j in range(6)
}
assert care == expected_care, "care table does not match the target matrix"
relaxed_care = {int(row): int(value) for row, value in
                (line.split() for line in (root / "care-table-13input-relaxed.txt").read_text(encoding="ascii").splitlines())}
assert relaxed_care == {row + 2**12: value for row, value in expected_care.items()}, \
    "relaxed 13-input table does not fix the virtual constant to true"
for path in candidate_paths:
    candidate = json.loads(path.read_text(encoding="utf-8"))
    assert len(candidate["gates"]) == candidate["gate_count"]
    assert candidate["not_count"] == sum(gate[0] == "not" for gate in candidate["gates"])
    assert candidate["not_count"] <= 1
    assert candidate["output_wire"] == 12 + candidate["gate_count"] - 1

    for i in range(6):
        for j in range(6):
            wires = [False] * 12
            wires[i] = True
            wires[6 + j] = True
            for gate_index, gate in enumerate(candidate["gates"]):
                op, *inputs = gate
                assert op in ("and", "or", "not")
                assert 1 <= len(inputs) <= 2
                assert all(wire < 12 + gate_index for wire in inputs)
                if op == "or":
                    value = any(wires[wire] for wire in inputs)
                elif op == "and":
                    value = all(wires[wire] for wire in inputs)
                else:
                    assert len(inputs) == 1
                    value = not wires[inputs[0]]
                wires.append(value)
            actual = int(wires[candidate["output_wire"]])
            expected = int(target["matrix"][i][j])
            assert actual == expected, (path.name, i, j, actual, expected)

    print(f"PASS: {path.name} has {candidate['gate_count']} gates and matches all 36 pairs")
