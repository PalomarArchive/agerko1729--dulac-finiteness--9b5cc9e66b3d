#Requires -Version 7.4
param(
    [string]$LeanBin,
    [switch]$Replay,
    [switch]$Nanoda
)

$ErrorActionPreference = 'Stop'
$root = Split-Path $PSScriptRoot -Parent
$savedPath = $env:PATH
$savedLeanPath = $env:LEAN_PATH
Push-Location $root
try {
    if ($LeanBin) {
        $bin = (Resolve-Path -LiteralPath $LeanBin).Path
        $env:PATH = $bin + [IO.Path]::PathSeparator + $env:PATH
    }
    $env:LEAN_PATH = ''
    lake -q build
    if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }

    lake env lean scripts/Audit.lean
    if ($LASTEXITCODE -ne 0) { throw 'Theorem and axiom audit failed' }

    lake env lean examples/Circle.lean
    if ($LASTEXITCODE -ne 0) { throw 'Unit circle example failed' }

    lake env lean examples/Hausdorff.lean
    if ($LASTEXITCODE -ne 0) { throw 'Isolation equivalence failed' }

    if ($Replay -or $Nanoda) {
        $export = Join-Path $root '.lake/build/dulac_finiteness.ndjson'
        Write-Output 'Exporting the theorem and its dependencies'
        lake env leanexport Dulac -- Dulac.dulac_finiteness > $export
        if ($LASTEXITCODE -ne 0) { throw 'Theorem export failed' }

        Write-Output 'Replaying the export in an empty Lean kernel environment'
        lake env leanchecker --from-export $export
        if ($LASTEXITCODE -ne 0) { throw 'Lean kernel replay failed' }
    }

    if ($Nanoda) {
        $config = Join-Path $root '.lake/build/nanoda.json'
        @{
            use_stdin = $false
            export_file_path = $export
            permitted_axioms = @('propext', 'Classical.choice', 'Quot.sound')
            unpermitted_axiom_hard_error = $true
            num_threads = 4
            nat_extension = $true
            string_extension = $true
        } | ConvertTo-Json | Set-Content -LiteralPath $config -Encoding utf8

        Write-Output 'Rechecking the same theorem in Nanoda'
        lake env nanoda_bin $config
        if ($LASTEXITCODE -ne 0) { throw 'Nanoda rejected the export' }
        Write-Output 'Nanoda accepted the export'
    }
} finally {
    $env:PATH = $savedPath
    $env:LEAN_PATH = $savedLeanPath
    Pop-Location
}
