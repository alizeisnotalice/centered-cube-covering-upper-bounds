import Definitions

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- Integrate the radial envelope over pairwise disjoint rescaled increments.
    The geometric localization provides containment and the radius comparison. -/
theorem disjoint_increment_radial_weight {n : ℕ} {ι : Type*}
    (s : Finset ι) (I : ι → Set (Space n)) (r : ι → ℝ) (D : Set (Space n))
    (hI : ∀ i ∈ s, MeasurableSet (I i))
    (hd : Set.PairwiseDisjoint (↑s : Set ι) I)
    (hD : ∀ i ∈ s, I i ⊆ D)
    (hr : ∀ i ∈ s, ∀ z ∈ I i, max 1 ‖z‖ ≤ r i) :
    (∑ i ∈ s, volume (I i) / ENNReal.ofReal (r i) ^ n)
      ≤ ∫⁻ z in D, (ENNReal.ofReal (max 1 ‖z‖) ^ n)⁻¹ ∂volume := by
  let w : Space n → ℝ≥0∞ := fun z => (ENNReal.ofReal (max 1 ‖z‖) ^ n)⁻¹
  have hw : Measurable w := by
    unfold w
    fun_prop
  calc
    _ ≤ ∑ i ∈ s, ∫⁻ z in I i, w z ∂volume := by
      apply Finset.sum_le_sum
      intro i hi
      rw [div_eq_mul_inv, mul_comm, ← setLIntegral_const]
      apply setLIntegral_mono hw
      intro z hz
      apply ENNReal.inv_le_inv.mpr
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hr i hi z hz)) _
    _ = ∫⁻ z in ⋃ i ∈ s, I i, w z ∂volume := (lintegral_biUnion_finset hd hI w).symm
    _ ≤ _ := lintegral_mono_set (by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      exact hD i hi hzi)

#print axioms disjoint_increment_radial_weight

end CenteredCubeCovering
