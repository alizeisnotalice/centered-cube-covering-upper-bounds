import Definitions

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- Exact integral of the inflated-cube weights. This is the factor
`((b+1)/a)^n` in the measure bound for the union of unselected cubes. -/
theorem integrated_dilation_weights {n : ℕ} {ι : Type*}
    (s : Finset ι) (y : ι → Space n) (r : ι → ℝ) (v : ι → ℝ≥0∞)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b + 1) (hr : ∀ i ∈ s, 0 < r i) :
    (∫⁻ z, ∑ i ∈ s,
      (openCube (y i) (2 * (b + 1) * r i)).indicator
        (fun _ => v i / ENNReal.ofReal (2 * a * r i) ^ n) z ∂volume)
      = ENNReal.ofReal ((b + 1) / a) ^ n * (∑ i ∈ s, v i) := by
  classical
  rw [lintegral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_indicator_const (isOpen_openCube _ _).measurableSet, volume_openCube]
    have hri := hr i hi
    have hside : 0 < (2 * a * r i) := by positivity
    have hfactor : 0 ≤ (b + 1) / a := div_nonneg hb ha.le
    have heq : 2 * (b + 1) * r i = 2 * a * r i * ((b + 1) / a) := by
      field_simp [ha.ne']
    rw [heq, ENNReal.ofReal_mul hside.le, mul_pow, ← mul_assoc,
      ENNReal.div_mul_cancel (by positivity) (by finiteness), mul_comm]
  · intro i hi
    exact measurable_const.indicator (isOpen_openCube _ _).measurableSet

#print axioms integrated_dilation_weights

end CenteredCubeCovering
