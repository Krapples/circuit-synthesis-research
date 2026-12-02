$ErrorActionPreference = "Stop"
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..\..\..")).Path
$cli = Join-Path $repoRoot "sat-search\native\experimental_cdcl\build\Release\synsat_synth_cli.exe"
$table = Join-Path $PSScriptRoot "care-table-13input-relaxed.txt"
$proofPrefix = Join-Path $PSScriptRoot "relaxed-cegar-proof"
$stdout = Join-Path $PSScriptRoot "relaxed-cegar.stdout.log"
$stderr = Join-Path $PSScriptRoot "relaxed-cegar.stderr.log"
$cliArgs = @(
    "--n", "13",
    "--table-file", $table,
    "--start", "9",
    "--max", "18",
    "--truth-table-ops",
    "--initial-rows", "4",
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
