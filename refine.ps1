$ErrorActionPreference = 'Stop'
$project = Join-Path $PSScriptRoot 'tools\source\Refine.SourceTranslator\Refine.SourceTranslator.csproj'
$dll = Join-Path $PSScriptRoot 'tools\source\Refine.SourceTranslator\bin\Debug\net8.0\Refine.SourceTranslator.dll'
$buildOutput = & dotnet build $project --no-restore --no-dependencies --nologo --verbosity quiet 2>&1
if ($LASTEXITCODE -ne 0) {
    foreach ($line in $buildOutput) { [Console]::Error.WriteLine($line) }
    exit $LASTEXITCODE
}
Push-Location -LiteralPath $PSScriptRoot
try {
    & dotnet $dll @args
    exit $LASTEXITCODE
}
finally {
    Pop-Location
}
