import GreedyChronology

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

variable {n : ℕ}

/-- Captured preceding contributors use only one eligibility test: the test
    at the actual historical prefix of the terminal cube. -/
theorem captured_weight_le_threshold (a b tau : ℝ) (picked : List (Space n × ℝ))
    (hvalid : ValidEligibilityHistory a b tau picked)
    {k : ℕ} (hk : k < picked.length) (s : Finset ℕ) (hs : s ⊆ Finset.range k)
    (hcap : ∀ i ∈ s, (picked.getD k (default : Space n × ℝ)).1 ∈
      dilQ b (picked.getD i (default : Space n × ℝ))) :
    (∑ i ∈ s, incWeight a picked i) ≤ ENNReal.ofReal tau := by
  let pre := picked.take k
  have hpre : pre <+: picked := List.take_prefix _ _
  have hpLen : pre.length = k := by simp [pre, Nat.min_eq_left hk.le]
  let W := fun i => (dilQ b (pre.getD i (default : Space n × ℝ))).indicator
    (fun _ => incWeight a pre i) (picked.getD k (default : Space n × ℝ)).1
  have hs' : s ⊆ Finset.range pre.length := by rw [hpLen]; exact hs
  calc
    _ = ∑ i ∈ s, W i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp (hs' hi)
      unfold W
      rw [prefix_getD_eq hpre hlt, incWeight_eq_of_prefix a hpre hlt,
        Set.indicator_of_mem (hcap i hi)]
    _ ≤ ∑ i ∈ Finset.range pre.length, W i :=
      Finset.sum_le_sum_of_subset_of_nonneg hs' (by intros; positivity)
    _ ≤ ENNReal.ofReal tau := hvalid k hk

/-- The terminal cube contributes at most a^(-n). -/
theorem incWeight_le_inverse_dilation (a : ℝ) (ha : 0 < a)
    (picked : List (Space n × ℝ)) {j : ℕ} (hj : j < picked.length)
    (hr : 0 < (picked.getD j (default : Space n × ℝ)).2) :
    incWeight a picked j ≤ (ENNReal.ofReal a ^ n)⁻¹ := by
  let r := (picked.getD j (default : Space n × ℝ)).2
  have h0 : 0 < r := hr
  have hv : volume (increment picked j) ≤ ENNReal.ofReal (2 * r) ^ n := by
    have hsub : volume (increment picked j) ≤ volume (selQ (picked.getD j default)) :=
      measure_mono (increment_subset picked hj)
    simpa [selQ, volume_openCube, r] using hsub
  unfold incWeight
  rw [dif_pos hj]
  change volume (increment picked j) / ENNReal.ofReal (2 * a * r) ^ n ≤ _
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
  rw [show 2 * a * r = a * (2 * r) by ring, ENNReal.ofReal_mul ha.le, mul_pow, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]
  exact hv

#print axioms captured_weight_le_threshold
#print axioms incWeight_le_inverse_dilation

end CenteredCubeCovering
