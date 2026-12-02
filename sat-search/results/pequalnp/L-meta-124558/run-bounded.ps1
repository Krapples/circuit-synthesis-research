param([ValidateSet("cegar", "full-table", "witness17")][string]$Mode = "cegar")
$ErrorActionPreference = "Stop"
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..\..\..")).Path
$cli = Join-Path $repoRoot "sat-search\native\experimental_cdcl\build\Release\synsat_synth_cli.exe"
$table = Join-Path $PSScriptRoot "care-table.txt"
$proofPrefix = Join-Path $PSScriptRoot "proof"
$stdout = Join-Path $PSScriptRoot "$Mode.stdout.log"
$stderr = Join-Path $PSScriptRoot "$Mode.stderr.log"
$startBudget = if ($Mode -eq "witness17") { "17" } else { "13" }
$cliArgs = @(
    "--n", "12",
    "--table-file", $table,
    "--start", $startBudget,
    "--max", "17",
    "--monotone"
)
if ($Mode -eq "witness17") {
    $cliArgs += "--no-cegar"
} else {
    $cliArgs += @("--proof-prefix", $proofPrefix, "--check-proofs")
    if ($Mode -eq "full-table") { $cliArgs += "--no-cegar" }
}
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
