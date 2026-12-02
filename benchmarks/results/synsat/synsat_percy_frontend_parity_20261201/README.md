# SynSat and Percy frontend parity benchmark

This directory preserves the matched NPN4 and N5/N6/N8 synthesis comparisons and their raw
artifacts. JSONL run records, CNFs, failed or negative results, smaller DRUP files, and other
benchmark outputs were moved unchanged from `sat-search/results/`.

## Compressed DRUP certificates

The 47 DRUP certificates at least 1 MiB were stored as `.drup.gz` after verifying that each
decompressed byte stream has the original SHA-256 and that the bundled SynSat DRUP checker refutes
the paired CNF. The full mapping records original and compressed sizes and hashes, CNF paths and
hashes, checker results, and any historical run-hash discrepancy in
[`certificate_compression_manifest.json`](certificate_compression_manifest.json).

The `synsat-matched.k7.drup.gz` proof is paired with the final matched-row CNF,
`synsat-matched.k7.round0011.row24.cnf`; its CNF hash agrees with
`identical-cnf-replay.json`. Other compressed proofs have same-stem CNFs. For 43 skipped-budget
certificates, the current DRUP bytes differ from the original hash recorded in
`skipped_budget_certificates/drup/drup-results.jsonl`. Those run records remain unchanged; the
current proof bytes and their recorded CNFs were independently checked, and both historical and
current hashes are preserved in the compression manifest.

The DRUP check establishes that the exact CNF is refuted. It does not by itself establish the
synthesis encoding's semantic completeness or transfer the CNF result to a circuit lower bound.

## Recheck a compressed certificate

From the repository root in PowerShell, decompress one proof to a temporary sibling file, compare
its hash with the manifest, and run the bundled checker against its exact CNF:

```powershell
$proofPath = 'benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/percy.k7.drup.gz'
$plainPath = $proofPath.Substring(0, $proofPath.Length - 3)
python -c "import gzip,pathlib,sys; pathlib.Path(sys.argv[2]).write_bytes(gzip.decompress(pathlib.Path(sys.argv[1]).read_bytes()))" $proofPath $plainPath
Get-FileHash -Algorithm SHA256 $plainPath
Get-FileHash -Algorithm SHA256 $proofPath
& .\synsat\build\Release\synsat_drup_check.exe `
  benchmarks/results/synsat/synsat_percy_frontend_parity_20261201/percy.k7.cnf $plainPath
Remove-Item -LiteralPath $plainPath
```

Use the exact `cnf_file` listed for each compressed certificate in the manifest. Remove the
temporary decompressed `.drup` after checking so the stored representation remains `.drup.gz`.
