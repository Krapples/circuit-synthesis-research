$ErrorActionPreference = "Stop"

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..\..")).Path
$cli = Join-Path $repoRoot "sat-search\native\experimental_cdcl\build\Release\synsat_synth_cli.exe"
$outDir = Join-Path $PSScriptRoot "inputs"
New-Item -ItemType Directory -Force -Path $outDir | Out-Null

$cases = @(
    @{ name = "read-once-07"; tt = "ffffeaaa"; k = 4; expected = "SAT" },
    @{ name = "hypergraph-07-below"; tt = "ecc0e000"; k = 6; expected = "UNSAT" },
    @{ name = "hypergraph-07-at-minimum"; tt = "ecc0e000"; k = 7; expected = "SAT" },
    @{ name = "graph-01-below"; tt = "ffecfea0"; k = 7; expected = "UNSAT" },
    @{ name = "graph-01-at-minimum"; tt = "ffecfea0"; k = 8; expected = "SAT" },
    @{ name = "comparator-07-below"; tt = "fffefef8"; k = 7; expected = "UNSAT" },
    @{ name = "comparator-07-at-minimum"; tt = "fffefef8"; k = 8; expected = "SAT" }
)

foreach ($case in $cases) {
    $stem = Join-Path $outDir $case.name
    $tracePrefix = "$stem.trace"
    $args = @(
        "--n", "5", "--tt", $case.tt,
        "--start", "$($case.k)", "--max", "$($case.k)",
        "--no-cegar", "--truth-table-ops", "--operator-order", "percy",
        "--colex-fanins", "--all-steps-used", "--no-basic-noreapply",
        "--cardinality", "sequential", "--dynamic-simulation-vars",
        "--cubes", "0", "--proof-prefix", $stem, "--trace-cnf", $tracePrefix,
        "--check-proofs"
    )
    $stdout = "$stem.synsat.stdout.log"
    $stderr = "$stem.synsat.stderr.log"
    $process = Start-Process -FilePath $cli -ArgumentList $args -WorkingDirectory $repoRoot `
        -RedirectStandardOutput $stdout -RedirectStandardError $stderr -PassThru -WindowStyle Hidden
    if (-not $process.WaitForExit(65000)) {
        $process.Kill()
        $process.WaitForExit()
        throw "SynSat timed out while preparing $($case.name)"
    }
    if ($process.ExitCode -ne 0) {
        throw "SynSat returned $($process.ExitCode) while preparing $($case.name); see $stderr"
    }
    $budgetLine = Get-Content -LiteralPath $stdout | Where-Object { $_ -match '"status"' } | Select-Object -Last 1
    if (-not $budgetLine) { throw "SynSat emitted no budget result for $($case.name)" }
    $budgetResult = $budgetLine | ConvertFrom-Json
    if ($budgetResult.status -ne $case.expected) {
        throw "$($case.name) expected $($case.expected), got $($budgetResult.status)"
    }
    if ($case.expected -eq "UNSAT" -and -not $budgetResult.proof_checked) {
        throw "SynSat did not internally check the UNSAT proof for $($case.name)"
    }
    $traceFiles = Get-ChildItem -LiteralPath $outDir -File -Filter "$($case.name).trace.k$($case.k).round*.cnf" |
        Sort-Object Name
    if (-not $traceFiles) { throw "SynSat emitted no traced CNF for $($case.name); see $stdout" }
    $cnf = $traceFiles[-1].FullName
    if ($case.expected -eq "UNSAT") {
        $proofCnf = "$stem.k$($case.k).cnf"
        if (-not (Test-Path -LiteralPath $proofCnf)) { throw "SynSat emitted no proof CNF for $($case.name)" }
        $traceHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $cnf).Hash
        $proofHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $proofCnf).Hash
        if ($traceHash -ne $proofHash) { throw "Final CEGAR trace differs from the checked proof CNF for $($case.name)" }
    }
    if (-not (Test-Path -LiteralPath $cnf)) {
        throw "SynSat did not emit the frozen CNF for $($case.name); see $stdout"
    }
    $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath $cnf).Hash.ToLowerInvariant()
    "{0} k={1} cnf={2} sha256={3}" -f $case.name, $case.k, $cnf, $hash
    "verified status={0}; trace rounds={1}; SynSat seconds={2}" -f $budgetResult.status, $traceFiles.Count, $budgetResult.seconds
}
