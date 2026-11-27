# Exact all-dimensional centered-cube covering upper bound

The public paper pin is `45c89d90420220762979f3db581c0ee622ad51ad`, source `paper/source/main.tex` lines 94–107, theorem `thm:main`. The Lean entrypoint is `CenteredCubeCovering.main_covering_exact` in `ExactMain.lean`. It states, without conditional premises, that for every integer dimension `n ≥ 1` and every real `t > 1`:
 
    0 < Bfun n t ∧ weakConstant n ≤ ENNReal.ofReal (Ffun (Afun n t) (Bfun n t))

Here `Bfun` is the paper's original integral with both negative correction terms, not the coarser (1+nlog t). `weakConstant` takes the full continuous supremum over integrable real-valued functions of positive L¹ mass, positive thresholds, and all positive cube side lengths, with product Lebesgue measure. The full finite greedy history is checked.

To bound the kernel, the proof uses a measure-preserving coordinate reflection and integrates actual disjoint captured sets: an inner box and one positive dominant-coordinate sector per coordinate. This proves the needed upper bound by the same finite manuscript constant (J_a), without needing to prove a full monotonicity identity for every face or make any assumption on ties. The original scalar limit then yields the original (B_n(t)), and scalar balancing gives the stated square-root formula.

This source bundle addresses the covering main theorem. It does not add explicit threshold theorems, separate finite-dimensional certificates, or the unrelated general upper-bound research result. Only standard Lean axioms are used by the cited theorem.

Requires Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Set `LEAN_BIN` and the colon-separated `MATHLIB_LEAN_PATH` pointing to your precompiled package libraries; then `bash replay-exact.sh`. The included audit records the fresh source replay.
