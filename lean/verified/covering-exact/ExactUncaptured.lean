import UncapturedAggregate
import NormalizedWeight
import CubeNormalization
import GreedyCover

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

theorem uncaptured_actual_of_shell {n : ℕ} (picked : List (Space n × ℝ))
    (x : Space n) {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (q : ℕ → Space n × ℝ) (hq : q = fun i => picked.getD i default)
    (s : Finset ℕ) (k : ℕ)
    (hR : 0 < (q k).2) (hx : x ∈ dilQ a (q k))
    (hi : ∀ i ∈ s, i < picked.length) (hr : ∀ i ∈ s, (q k).2 ≤ (q i).2)
    (hxi : ∀ i ∈ s, x ∈ dilQ a (q i))
    (hU : ∀ i ∈ s, (q k).1 ∉ dilQ (a*(1+1/t)) (q i)) (P : ℝ≥0∞)
    (hP : ∀ u : Space n, ‖u‖ < a/(a+1) →
      (∫⁻ z in {z : Space n | ‖z‖ < t ∧
       ((a*(1+1/t)-1)/(a+1))*max 1 ‖z‖ ≤ ‖u-z‖},
        (ENNReal.ofReal (max 1 ‖z‖)^n)⁻¹ ∂volume) ≤ P) :
    (∑ i ∈ s, incWeight a picked i) ≤
      ENNReal.ofReal ((a+1)/(2*a)) ^ n *
        P := by
  classical
  have ha' : 0 < a := by linarith
  have hb' : 0 < a*(1+1/t) := by positivity
  let R := (q k).2
  let e : Space n ≃ₜ Space n := (Homeomorph.subRight x).trans
    (Homeomorph.smulOfNeZero R⁻¹ (by positivity))
  have he (p : Space n) : e p = R⁻¹ • (p-x) := rfl
  let J : ℕ → Set (Space n) := fun i => e '' increment picked i
  let r : ℕ → ℝ := fun i => (q i).2 / R
  let y : ℕ → Space n := fun i => e (q i).1
  have hdist (p z : Space n) : ‖e p - e z‖ = ‖p-z‖ / R := by
    rw [he, he, norm_normalize_sub x p z hR]
  have hx0 : e x = 0 := by simp [he]
  have hcenter : ∀ i, ‖e (q i).1‖ = ‖x-(q i).1‖ / R := by
    intro i
    simpa [hx0, norm_sub_rev x (q i).1] using hdist (q i).1 x
  have hky : ‖y k‖ < a := by
    rw [show ‖y k‖ = ‖e (q k).1‖ by rfl, hcenter, div_lt_iff₀ hR]
    exact (mem_openCube_radius_iff (mul_pos ha' hR)).mp (by
      simpa [dilQ, mul_assoc] using hx)
  have hJ : ∀ i ∈ s, MeasurableSet (J i) := fun i hi' =>
    e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_increment picked (Finset.mem_range.mpr (hi i hi')))
  have hD : Set.PairwiseDisjoint (↑s : Set ℕ) J := by
    intro i his j hjs hij
    have hdis : Disjoint (increment picked i) (increment picked j) := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact increment_disjoint picked (hi i his) (hi j hjs) h
      · exact (increment_disjoint picked (hi j hjs) (hi i his) h).symm
    exact Set.disjoint_image_of_injective e.injective hdis
  have hr' (i : ℕ) (his : i ∈ s) : 0 < (q i).2 := hR.trans_le (hr i his)
  have hY (i : ℕ) (his : i ∈ s) : ‖y i‖ < a*r i := by
    have hnorm : ‖x-(q i).1‖ < a*(q i).2 :=
      (mem_openCube_radius_iff (mul_pos ha' (hr' i his))).mp (by
        simpa [dilQ, mul_assoc] using hxi i his)
    change ‖e (q i).1‖ < a*((q i).2/R)
    rw [hcenter, ← mul_div_assoc, div_lt_div_iff_of_pos_right hR]
    exact hnorm
  have hI (i : ℕ) (his : i ∈ s) (p : Space n) (hp : p ∈ J i) : ‖p-y i‖ < r i := by
    obtain ⟨z, hz, rfl⟩ := hp
    change ‖e z-e (q i).1‖ < (q i).2/R
    rw [hdist, div_lt_div_iff_of_pos_right hR]
    have hmem := increment_subset picked (hi i his) hz
    exact (mem_openCube_radius_iff (hr' i his)).mp (by
      simpa [selQ, hq] using hmem)
  have hU' (i : ℕ) (his : i ∈ s) : a*(1+1/t)*r i ≤ ‖y k-y i‖ := by
    change _ ≤ ‖e (q k).1-e (q i).1‖
    rw [hdist, show a*(1+1/t)*r i = (a*(1+1/t)*(q i).2)/R by rw [mul_div_assoc]]
    rw [div_le_div_iff_of_pos_right hR]
    apply le_of_not_gt
    intro hh
    apply hU i his
    have hh' := (mem_openCube_radius_iff (mul_pos hb' (hr' i his))).mpr hh
    simpa [dilQ, mul_assoc] using hh'
  have hc : 0 ≤ (a*(1+1/t)-1)/(a+1) := by
    apply div_nonneg _ (by positivity)
    have h : 0 ≤ a*(1/t) := by positivity
    nlinarith
  have hbound := uncaptured_subfamily_integral s J r y (y k) ha' ht hky hJ hD
    (fun i his => (le_div_iff₀ hR).mpr (by simpa using hr i his)) hY hI hU' hc
  let D : Set (Space n) := {z | ‖z‖ < t ∧
    ((a*(1+1/t)-1)/(a+1))*max 1 ‖z‖ ≤ ‖(a+1)⁻¹ • y k - z‖}
  have hd : 0 < a+1 := by positivity
  have hu : ‖(a+1)⁻¹ • y k‖ < a/(a+1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_mul_inv, mul_comm a]
    exact mul_lt_mul_of_pos_left hky (inv_pos.mpr hd)
  have hSub := hP ((a+1)⁻¹ • y k) hu
  change _ ≤ ENNReal.ofReal ((a+1)/(2*a))^n *
    (∫⁻ z in D, (ENNReal.ofReal (max 1 ‖z‖)^n)⁻¹ ∂volume) at hbound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hSub bot_le)
  refine le_trans ?_ hbound
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i his
  unfold incWeight
  rw [dif_pos (hi i his)]
  simpa [J, r, he, R, hq] using
    (normalized_inc_weight_eq x hR a (q i).2 (measurableSet_increment picked (Finset.mem_range.mpr (hi i his)))).symm

#print axioms uncaptured_actual_of_shell

end CenteredCubeCovering
