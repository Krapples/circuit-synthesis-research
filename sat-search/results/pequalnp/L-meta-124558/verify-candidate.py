import json
from pathlib import Path

root = Path(__file__).parent
target = json.loads((root / "target.json").read_text(encoding="utf-8"))
candidate = json.loads((root / "candidate-18.json").read_text(encoding="utf-8"))
word = sum(int(target["matrix"][i][j]) * 2**(6 * i + j)
           for i in range(6) for j in range(6))
assert word == target["function_id"] == 18201213926
care = {int(row): int(value) for row, value in
        (line.split() for line in (root / "care-table.txt").read_text(encoding="ascii").splitlines())}
expected_care = {
    2**i + 2**(6 + j): int(target["matrix"][i][j])
    for i in range(6) for j in range(6)
}
assert care == expected_care, "care table does not match the 6x6 target"
assert len(candidate["gates"]) == candidate["gate_count"] == 18
assert candidate["output_wire"] == 12 + candidate["gate_count"] - 1

for i in range(6):
    for j in range(6):
        wires = [False] * 12
        wires[i] = True
        wires[6 + j] = True
        for gate_index, gate in enumerate(candidate["gates"]):
            op, left, right = gate
            assert left < 12 + gate_index and right < 12 + gate_index
            value = (wires[left] or wires[right]) if op == "or" else (wires[left] and wires[right])
            wires.append(value)
        actual = int(wires[candidate["output_wire"]])
        expected = int(target["matrix"][i][j])
        assert actual == expected, (i, j, actual, expected)

print("PASS: candidate uses 18 legal gates and matches all 36 one-hot pairs")
