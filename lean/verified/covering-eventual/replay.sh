#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
sources=(
  upstream/lean/Definitions.lean upstream/lean/FiniteCovering.lean
  upstream/lean/TopLevel.lean upstream/lean/Greedy.lean
  OpenLevels.lean EligibilityTransport.lean DilationWeightIntegral.lean
  FiniteCoverUnion.lean GlobalTransfer.lean RejectedPrefix.lean
  GreedyRejection.lean PrefixWeights.lean GreedyPointwise.lean GreedyCover.lean
  LoadGeometry.lean LoadScaling.lean LoadIntegral.lean UncapturedAggregate.lean
  EligibleHistory.lean GreedyChronology.lean CapturedLoad.lean CubeNormalization.lean
  LoadAffine.lean NormalizedWeight.lean CubeBoundary.lean WitnessLoad.lean
  RadialBound.lean scalar-endgame/ScalarEndgame.lean UncapturedActual.lean
  GreedyLoad.lean CrudeFinite.lean EventualStrict.lean
)
if [[ -n "${MATHLIB_LEAN_PATH:-}" ]]; then
  export LEAN_PATH="$PWD/build:$MATHLIB_LEAN_PATH"
  for f in "${sources[@]}"; do
    "${LEAN_BIN:-lean}" -j1 -o "build/$(basename "$f" .lean).olean" "$f"
  done
else
  bash check.sh "${sources[@]}"
fi
