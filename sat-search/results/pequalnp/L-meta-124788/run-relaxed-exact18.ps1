$ErrorActionPreference = "Stop"
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..\..\..")).Path
$cli = Join-Path $repoRoot "sat-search\native\experimental_cdcl\build\Release\synsat_synth_cli.exe"
$table = Join-Path $PSScriptRoot "care-table-13input-relaxed.txt"
$proofPrefix = Join-Path $PSScriptRoot "exact18-proof"
$stdout = Join-Path $PSScriptRoot "exact18.stdout.log"
$stderr = Join-Path $PSScriptRoot "exact18.stderr.log"
$cliArgs = @(
    "--n", "13",
    "--table-file", $table,
    "--start", "18",
    "--max", "18",
    "--truth-table-ops",
    "--no-cegar",
    "--operator-order", "none",
    "--no-colex-fanins",
    "--no-basic-noreapply",
    "--no-basic-and-absorption",
    "--no-basic-or-absorption",
    "--no-symvar",
    "--no-symgroup",
    "--proof-prefix", $proofPrefix,
    "--check-proofs"
)
$process = Start-Process -FilePath $cli -ArgumentList $cliArgs -WorkingDirectory $repoRoot `
    -RedirectStandardOutput $stdout -RedirectStandardError $stderr -PassThru -WindowStyle Hidden
if ($process.WaitForExit(300000)) {
    Get-Content $stdout
    if (Test-Path $stderr) { Get-Content $stderr }
    exit $process.ExitCode
}
$process.Kill()
$process.WaitForExit()
"EXTERNAL_TIMEOUT_300S"
if (Test-Path $stdout) { Get-Content $stdout }
if (Test-Path $stderr) { Get-Content $stderr }
exit 124
