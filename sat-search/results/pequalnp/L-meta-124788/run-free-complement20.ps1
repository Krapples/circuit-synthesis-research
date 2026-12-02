$ErrorActionPreference = "Stop"
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..\..\..")).Path
$cli = Join-Path $repoRoot "sat-search\native\experimental_cdcl\build\Release\synsat_synth_cli.exe"
$table = Join-Path $PSScriptRoot "care-table.txt"
$stdout = Join-Path $PSScriptRoot "free-complement20.stdout.log"
$stderr = Join-Path $PSScriptRoot "free-complement20.stderr.log"
$cliArgs = @(
    "--n", "12",
    "--table-file", $table,
    "--start", "20",
    "--max", "20",
    "--no-cegar"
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
