import ShellReflection

open Set MeasureTheory
open scoped ENNReal BigOperators Interval
namespace CenteredCubeCovering

noncomputable def sectorMoment (k : ℕ) (t c α : ℝ) : ℝ :=
  ∫ ρ in 1..t, ((1+c-α/ρ)/2)^k / ρ

noncomputable def shellCost (k : ℕ) (t c α : ℝ) : ℝ :=
  1 - ((1+c-α)/2)^(k+1) + (k+1:ℕ)*Real.log t -
    ((k+1:ℕ):ℝ)/2 * sectorMoment k t c α

theorem core_lintegral {n : ℕ} {t c α : ℝ} (ht : 1 < t) (hc : 1 < c) (ha : α < 1)
    (hcorner : (c-1)*t < α) :
    (∫⁻ z in (capturedCore c α : Set (Space n)), ENNReal.ofReal (radialReal z) ∂volume)
      = ENNReal.ofReal ((1+c-α)^n) := by
  calc
    _ = ∫⁻ z in (capturedCore c α : Set (Space n)), 1 ∂volume := by
      apply setLIntegral_congr_fun (measurable_capturedCore ..)
      intro z hz
      simp [radialReal, max_eq_left (core_norm_lt hc ht hcorner hz).le]
    _ = _ := by
      rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      have hh : 0 ≤ 1+c-α := by linarith
      rw [ENNReal.ofReal_pow hh]
      unfold capturedCore
      rw [volume_pi_pi]
      simp [Real.volume_Ioo, show 1-(α-c) = 1+c-α by ring]

theorem sectorMoment_nonneg {k : ℕ} {t c α : ℝ}
    (ht : 1 < t) (hc : 1 < c) (ha : 0 < α) (ha' : α < 1) :
    0 ≤ sectorMoment k t c α := by
  unfold sectorMoment
  apply intervalIntegral.integral_nonneg ht.le
  intro r hr
  have hr' : 0 < r := zero_lt_one.trans_le hr.1
  have hdiv : α/r ≤ α := by
    rw [div_le_iff₀ hr']
    nlinarith [hr.1]
  have h : 0 ≤ (1+c-α/r)/2 := by linarith
  positivity

theorem exact_shell_bound_of_sectors {k : ℕ} {t c α : ℝ}
    (ht : 1 < t) (hc : 1 < c) (ha : 0 < α) (ha' : α < 1)
    (hcorner : (c-1)*t < α) (u : Space (k+1)) (hu : ‖u‖ ≤ α)
    (hsector : ∀ i : Fin (k+1),
      (∫⁻ z in positiveSector c α t i, ENNReal.ofReal (radialReal z) ∂volume) =
        ENNReal.ofReal (2^k * sectorMoment k t c α)) :
    0 ≤ shellCost k t c α ∧
    (∫⁻ z in uncapturedRegion t c u, ENNReal.ofReal (radialReal z) ∂volume) ≤
      ENNReal.ofReal (2^(k+1) * shellCost k t c α) := by
  classical
  rw [reflect_uncaptured_lintegral]
  let v := signReflect u u
  have hv (i : Fin (k+1)) : 0 ≤ v i ∧ v i ≤ α := by
    change 0 ≤ signReflect u u i ∧ signReflect u u i ≤ α
    rw [signReflect_center]
    exact ⟨abs_nonneg _, (norm_coord_le u i).trans hu⟩
  let C : Set (Space (k+1)) := capturedCore c α
  let U : Set (Space (k+1)) := uncapturedRegion t c v
  let F := fun i : Fin (k+1) => positiveSector c α t i
  let Q := ⋃ i, F i
  let g : Space (k+1) → ℝ≥0∞ := fun z => ENNReal.ofReal (radialReal z)
  let X := ∫⁻ z in U, g z ∂volume
  have hCore := core_is_captured hc ht hcorner v hv
  have hSector := positiveSector_is_captured hc ha' hcorner v hv
  have hQ : Q ⊆ radialBall t \ U := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hSector i hi
  have hCQ : Disjoint C Q := by
    rw [Set.disjoint_left]
    intro z hz hzQ
    obtain ⟨i,hi⟩ := mem_iUnion.mp hzQ
    exact Set.disjoint_left.mp (core_disjoint_sector hc ht hcorner i) hz hi
  have hUCQ : Disjoint U (C ∪ Q) := by
    rw [Set.disjoint_left]
    intro z hu hz
    rcases hz with hC | hQ'
    · exact (hCore hC).2 hu
    · exact (hQ hQ').2 hu
  have hM : MeasurableSet Q := MeasurableSet.iUnion (measurable_positiveSector c α t)
  have hIntQ : (∫⁻ z in Q, g z ∂volume) =
      ∑ i : Fin (k+1), ENNReal.ofReal (2^k * sectorMoment k t c α) := by
    change (∫⁻ z in ⋃ i, F i, g z ∂volume) = _
    rw [lintegral_iUnion (measurable_positiveSector c α t) (positiveSector_disjoint c α t)]
    simp only [tsum_fintype, g, F, hsector]
  have hIntC : (∫⁻ z in C, g z ∂volume) = ENNReal.ofReal ((1+c-α)^(k+1)) :=
    core_lintegral ht hc ha' hcorner
  have hU : U ⊆ radialBall t := fun _ h => h.1
  have hraw : X + (ENNReal.ofReal ((1+c-α)^(k+1)) +
         ∑ i : Fin (k+1), ENNReal.ofReal (2^k * sectorMoment k t c α)) ≤
      ENNReal.ofReal (2^(k+1) * (1+((k+1:ℕ):ℝ)*Real.log t)) := by
    rw [← hIntQ, ← hIntC, ← lintegral_union hM hCQ,
      ← lintegral_union ((measurable_capturedCore ..).union hM) hUCQ]
    have hs : U ∪ (C ∪ Q) ⊆ radialBall t := by
      intro z hz
      rcases hz with h | h | h
      · exact hU h
      · exact (hCore h).1
      · exact (hQ h).1
    refine (lintegral_mono_set hs).trans ?_
    unfold radialBall g
    simp_rw [radial_ofReal]
    exact radial_lintegral_bound (by omega) ht
  have hsnon : 0 ≤ 2^k * sectorMoment k t c α :=
    mul_nonneg (by positivity) (sectorMoment_nonneg ht hc ha ha')
  have hcnon : 0 ≤ (1+c-α)^(k+1) := by
    have hh : 0 ≤ 1+c-α := by linarith
    positivity
  have hfam : X ≠ ⊤ := by
    intro h
    have htop : X + (ENNReal.ofReal ((1+c-α)^(k+1)) +
          ∑ i : Fin (k+1), ENNReal.ofReal (2^k * sectorMoment k t c α)) = ⊤ := by simp [h]
    rw [htop] at hraw
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hraw)
  have htgt : 0 ≤ 2^(k+1) * (1+((k+1:ℕ):ℝ)*Real.log t) := by
    have := Real.log_pos ht
    positivity
  have hSum :
      (∑ i : Fin (k+1), ENNReal.ofReal (2^k * sectorMoment k t c α)) =
      ENNReal.ofReal ((((k+1:ℕ):ℝ))*(2^k * sectorMoment k t c α)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hsnon)]
    simp
  rw [hSum] at hraw
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [ENNReal.toReal_add hfam (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hcnon,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hsnon),
    ENNReal.toReal_ofReal htgt] at H
  have hconseq : X.toReal ≤ 2^(k+1) * shellCost k t c α := by
    have heq : (2:ℝ)^(k+1) * (((1+c-α)/2)^(k+1)) = (1+c-α)^(k+1) := by
      rw [← mul_pow]
      congr 1
      ring
    have heq' : (2:ℝ)^(k+1) * ((((k+1:ℕ):ℝ)/2) * sectorMoment k t c α) =
        (k+1:ℕ) * ((2:ℝ)^k * sectorMoment k t c α) := by
      rw [pow_succ]
      push_cast
      ring
    unfold shellCost
    simp only [mul_sub, mul_add, mul_one, heq, heq']
    push_cast at H ⊢
    linarith
  have hC : 0 ≤ shellCost k t c α := by
    have q : 0 ≤ (2:ℝ)^(k+1) * shellCost k t c α :=
      ENNReal.toReal_nonneg.trans hconseq
    exact nonneg_of_mul_nonneg_right q (by positivity)
  refine ⟨hC, ?_⟩
  change X ≤ _
  rw [← ENNReal.ofReal_toReal hfam]
  exact ENNReal.ofReal_le_ofReal hconseq

#print axioms exact_shell_bound_of_sectors

end CenteredCubeCovering
