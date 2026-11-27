import Definitions

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

/-- Exact n-dimensional Lebesgue scaling for a positive homothety,
    in the manuscript's product-Lebesgue sup-norm space. -/
theorem volume_dilation_image {n : ℕ} {d : ℝ} (hd : 0 < d)
    {S : Set (Space n)} (hS : MeasurableSet S) :
    volume ((fun x : Space n => d • x) '' S) =
      ENNReal.ofReal d ^ n * volume S := by
  let f : Space n →ₗ[ℝ] Space n := d⁻¹ • LinearMap.id
  have hfdet : LinearMap.det f = (d⁻¹) ^ n := by
    simp [f, Space, Module.finrank_fintype_fun_eq_card]
  have hf0 : LinearMap.det f ≠ 0 := by rw [hfdet]; positivity
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hf0
  have hfm : Measurable f := f.continuous_on_pi.measurable
  have heval := congrArg (fun m : Measure (Space n) => m S) hmap
  rw [Measure.map_apply hfm hS] at heval
  have heq : ((fun x : Space n => d • x) '' S) = f ⁻¹' S := by
    ext x
    change (∃ y ∈ S, d • y = x) ↔ d⁻¹ • x ∈ S
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_smul, inv_mul_cancel₀ hd.ne'] using hy
    · intro hx
      exact ⟨d⁻¹ • x, hx, by simp [smul_smul, mul_inv_cancel₀ hd.ne']⟩
  rw [heq, heval]
  simp [hfdet, inv_pow, abs_of_pos (pow_pos hd n), ENNReal.ofReal_pow hd.le, smul_eq_mul]

#print axioms volume_dilation_image

end CenteredCubeCovering
