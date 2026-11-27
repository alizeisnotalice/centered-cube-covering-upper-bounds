import LoadScaling

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

theorem image_sub_eq_preimage_add {n : ℕ} (x : Space n) (S : Set (Space n)) :
    (fun y => y - x) '' S = (fun y => y + x) ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_preimage, sub_add_cancel] using hz
  · intro hy
    exact ⟨y + x, hy, by abel⟩

/-- Lebesgue scaling under the affine transformation taking the observation
    point to the origin and the terminal radius to 1. -/
theorem volume_normalize_image {n : ℕ} (x : Space n) {R : ℝ} (hR : 0 < R)
    {S : Set (Space n)} (hS : MeasurableSet S) :
    volume ((fun y => R⁻¹ • (y - x)) '' S)
      = (ENNReal.ofReal R ^ n)⁻¹ * volume S := by
  have hB : MeasurableSet ((fun y => y - x) '' S) := by
    rw [image_sub_eq_preimage_add]
    exact (continuous_id.add continuous_const).measurable hS
  have hh := volume_dilation_image (inv_pos.mpr hR) hB
  rw [image_image] at hh
  change volume ((fun y : Space n => R⁻¹ • (y - x)) '' S) = _ at hh
  rw [hh,
      image_sub_eq_preimage_add, measure_preimage_add_right,
      ENNReal.ofReal_inv_of_pos hR, ← ENNReal.inv_pow]

#print axioms image_sub_eq_preimage_add
#print axioms volume_normalize_image

end CenteredCubeCovering
