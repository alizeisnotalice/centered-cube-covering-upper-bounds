import LoadAffine

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

/-- The increment weight is invariant under terminal affine normalization;
    numerator and denominator lose the identical factor R^n. -/
theorem normalized_inc_weight_eq {n : ℕ} (x : Space n) {R : ℝ} (hR : 0 < R)
    (a r : ℝ) {S : Set (Space n)} (hS : MeasurableSet S) :
    volume ((fun y => R⁻¹ • (y - x)) '' S) / ENNReal.ofReal (2*a*(r/R)) ^ n =
      volume S / ENNReal.ofReal (2*a*r) ^ n := by
  rw [volume_normalize_image x hR hS,
      show 2*a*(r/R) = R⁻¹ * (2*a*r) by rw [div_eq_mul_inv]; ring,
      ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ENNReal.ofReal_inv_of_pos hR, mul_pow,
      ← ENNReal.inv_pow]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr (by finiteness))
    (ENNReal.inv_ne_top.mpr (by positivity))

#print axioms normalized_inc_weight_eq

end CenteredCubeCovering
