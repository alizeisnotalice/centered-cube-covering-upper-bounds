import Definitions

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

theorem mem_openCube_radius_iff {n : ℕ} {x z : Space n} {r : ℝ}
    (hr : 0 < r) : z ∈ openCube x (2*r) ↔ ‖z - x‖ < r := by
  rw [← dist_eq_norm, dist_pi_lt_iff hr]
  constructor
  · intro h i
    rw [Real.dist_eq, abs_lt]
    have hi := h i
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro h i
    have hi := h i
    rw [Real.dist_eq, abs_lt] at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Terminal normalization of geometric distances, including with shifted
    observation point. This fixes the denominator convention for the load. -/
theorem norm_normalize_sub {n : ℕ} (x y z : Space n) {R : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • (y - x) - R⁻¹ • (z - x)‖ = ‖y - z‖ / R := by
  rw [← smul_sub, show y - x - (z - x) = y - z by abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_eq_mul_inv, mul_comm]

#print axioms mem_openCube_radius_iff
#print axioms norm_normalize_sub

end CenteredCubeCovering
