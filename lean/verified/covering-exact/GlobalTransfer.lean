import OpenLevels
import TopLevel

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

/-- The previously conditional compact-to-global transfer no longer needs a
measurability hypothesis on strict maximal level sets. The finite-cover
inequality itself remains a separate hypothesis, as in the source proof. -/
theorem weakConstant_le_of_finiteCoverBound_unconditional_levels
    {n : ℕ} {a : ℝ} {K : ℝ≥0∞} (ha : 1 < a)
    (hbound : FiniteCoverBound n a K) :
    weakConstant n ≤ K := by
  apply weakConstant_le_of_finiteCoverBound ha _ hbound
  intro f lam
  exact measurableSet_lt_maximal f (ENNReal.ofReal lam)

#print axioms weakConstant_le_of_finiteCoverBound_unconditional_levels

end CenteredCubeCovering
