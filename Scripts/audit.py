import pathlib, re, sys
audit, output = map(pathlib.Path, sys.argv[1:])
expected = re.findall(r"(?m)^#print axioms (\S+)", audit.read_text())
results = re.findall(r"(?ms)^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output.read_text())
assert len(expected) == len(set(expected)), "Duplicate expected declaration"
assert len(results) == len(expected) and set(expected) == {n for n, _ in results}, "Incomplete axiom audit"
allowed = {"propext", "Classical.choice", "Quot.sound"}
for n, names in results:
    actual = {a.strip() for a in names.split(",") if a.strip()}
    assert actual <= allowed, f"{n}: unexpected axioms {actual - allowed}"
print(f"PASS: {len(results)} named declarations; standard axioms only, no sorryAx.")
