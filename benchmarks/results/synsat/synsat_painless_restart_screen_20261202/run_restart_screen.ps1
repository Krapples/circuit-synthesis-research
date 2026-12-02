$ErrorActionPreference = 'Stop'
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot '..\..\..')).Path
$cli = Join-Path $repoRoot 'sat-search\native\experimental_cdcl\build\Release\synsat_synth_cli.exe'
$outDir = Join-Path $PSScriptRoot 'runs'
$summaryPath = Join-Path $PSScriptRoot 'summary.jsonl'
if (Test-Path -LiteralPath $summaryPath) { throw "Refusing to overwrite existing summary: $summaryPath" }
if (Test-Path -LiteralPath $outDir) {
    if (@(Get-ChildItem -LiteralPath $outDir -Force).Count -gt 0) {
        throw "Refusing to overwrite existing run logs in: $outDir"
    }
} else {
    New-Item -ItemType Directory -Path $outDir -Force | Out-Null
}

$cases = @(
    @{ name = 'read-once-07-k4'; tt = 'ffffeaaa'; k = 4 },
    @{ name = 'hypergraph-07-below-k6'; tt = 'ecc0e000'; k = 6 },
    @{ name = 'hypergraph-07-at-minimum-k7'; tt = 'ecc0e000'; k = 7 },
    @{ name = 'graph-01-below-k7'; tt = 'ffecfea0'; k = 7 },
    @{ name = 'graph-01-at-minimum-k8'; tt = 'ffecfea0'; k = 8 },
    @{ name = 'comparator-07-below-k7'; tt = 'fffefef8'; k = 7 },
    @{ name = 'comparator-07-at-minimum-k8'; tt = 'fffefef8'; k = 8 }
)
$modes = @(
    @{ name = 'single'; portfolio = @('--portfolio', '1') },
    @{ name = 'restart-diverse-3'; portfolio = @('--portfolio', '3', '--portfolio-diversify-restarts') }
)

foreach ($case in $cases) {
    foreach ($mode in $modes) {
        $stem = "$($case.name)__$($mode.name)"
        $stdout = Join-Path $outDir "$stem.stdout.log"
        $stderr = Join-Path $outDir "$stem.stderr.log"
        $arguments = @(
            '--n', '5', '--tt', $case.tt,
            '--start', "$($case.k)", '--max', "$($case.k)",
            '--no-cegar', '--truth-table-ops', '--operator-order', 'percy',
            '--colex-fanins', '--all-steps-used', '--no-basic-noreapply',
            '--cardinality', 'sequential', '--dynamic-simulation-vars',
            '--cubes', '0', '--time-limit', '60', '--check-proofs'
        ) + $mode.portfolio
        $watch = [System.Diagnostics.Stopwatch]::StartNew()
        $process = Start-Process -FilePath $cli -ArgumentList $arguments -Wait -PassThru `
            -WindowStyle Hidden -RedirectStandardOutput $stdout -RedirectStandardError $stderr
        $watch.Stop()
        $process.Refresh()
        $resultLine = Get-Content -LiteralPath $stdout | Where-Object { $_.TrimStart().StartsWith('{') } | Select-Object -First 1
        $result = $null
        if ($resultLine) { $result = $resultLine | ConvertFrom-Json }
        $record = [ordered]@{
            name = $case.name
            mode = $mode.name
            status = if ($result) { $result.status } else { 'NO_RESULT' }
            synsat_seconds = if ($result) { $result.seconds } else { $null }
            wall_seconds = [Math]::Round($watch.Elapsed.TotalSeconds, 6)
            cpu_seconds = [Math]::Round($process.TotalProcessorTime.TotalSeconds, 6)
            exit_code = $process.ExitCode
            proof_check_requested = $true
            workers = if ($mode.name -eq 'single') { 1 } else { 3 }
            restart_policies = if ($mode.name -eq 'single') { @('geometric') } else { @('geometric', 'luby', 'dynamic-lbd') }
        }
        ($record | ConvertTo-Json -Compress) | Add-Content -LiteralPath $summaryPath -Encoding utf8
        Write-Output ("{0} {1} {2} wall={3}s cpu={4}s exit={5}" -f $case.name, $mode.name, $record.status, $record.wall_seconds, $record.cpu_seconds, $record.exit_code)
    }
}
