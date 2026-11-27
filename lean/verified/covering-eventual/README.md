# Centered cube covering: verified strict eventual n log n bound

Main theorem: `CenteredCubeCovering.eventual_strict_centered_cube_bound`.
Equivalent quantifiers: `CenteredCubeCovering.exists_threshold_strict_centered_cube_bound`.

    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      weakConstant n < ENNReal.ofReal ((n:ℝ) * Real.log (n:ℝ))

`weakConstant` is the full continuous weak (1,1) constant of the axis-parallel centered cube maximal operator on `Fin n → ℝ` with product Lebesgue measure. The definition takes the supremum of weak ratios over all integrable real-valued functions of positive L1 mass, all positive thresholds, and all positive centered cube side lengths. It is not a discretization, certificate, or statement conditional on a geometric claim. The open cubes used in the covering selection and closed cubes used in the maximal operator have equal Lebesgue restrictions, checked in CubeBoundary.lean.

The proof follows the greedy covering manuscript, with a deliberately weakened radial estimate to isolate the requested strict eventual leading coefficient. It proves no explicit threshold and makes no claim about the sharper lower-order corrections or separate finite-dimensional certificates. The actual greedy history, radial estimate, witness integration, local to global transfer, dilation limit, and scalar n/2 estimate are checked. Public manuscript pin: 45c89d90420220762979f3db581c0ee622ad51ad. Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No changes or publication made to the source repository.

Run in the provisioned shared workspace with `mkdir -p build; bash replay.sh`. For local replay, supply the pinned Lean executable as `LEAN_BIN` and the colon-separated precompiled Mathlib/package paths as `MATHLIB_LEAN_PATH`, then run `bash replay.sh`. The replay uses one process at a time. See the included kernel audit text.
