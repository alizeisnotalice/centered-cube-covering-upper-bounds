import ExactUncaptured
import CapturedLoad

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- The pointwise bound limits all actual greedy increments. It relaxes the
exclusion kernel to its containing ball, which suffices for the strict
eventual leading coefficient. -/
theorem greedy_point_load_of_shell {n : ℕ} (input : Finset (Space n × ℝ))
    (hpos : ∀ p ∈ input, 0 < p.2) (x : Space n) {a t tau : ℝ}
    (ha : 1 ≤ a) (ht : 0 < t) (P : ℝ≥0∞)
    (hP : ∀ u : Space n, ‖u‖ < a/(a+1) →
      (∫⁻ z in {z : Space n | ‖z‖ < t ∧
       ((a*(1+1/t)-1)/(a+1))*max 1 ‖z‖ ≤ ‖u-z‖},
        (ENNReal.ofReal (max 1 ‖z‖)^n)⁻¹ ∂volume) ≤ P) :
    let b := a*(1+1/t)
    let picked := greedySelect a b tau input
    (∑ i ∈ Finset.range picked.length,
      (dilQ a (picked.getD i default)).indicator
        (fun _ => incWeight a picked i) x) ≤
      ENNReal.ofReal tau + (ENNReal.ofReal a ^ n)⁻¹ +
      ENNReal.ofReal ((a+1)/(2*a)) ^ n *
        P := by
  classical
  let b := a*(1+1/t)
  let picked := greedySelect a b tau input
  let q := fun i => picked.getD i default
  let s := (Finset.range picked.length).filter (fun i => x ∈ dilQ a (q i))
  change (∑ i ∈ Finset.range picked.length,
      (dilQ a (q i)).indicator (fun _ => incWeight a picked i) x) ≤ _
  have hs0 : ∀ i ∈ s, i < picked.length ∧ x ∈ dilQ a (q i) := by
    intro i hi
    simpa [s] using hi
  have hs : (∑ i ∈ s, incWeight a picked i) =
      ∑ i ∈ Finset.range picked.length,
        (dilQ a (q i)).indicator (fun _ => incWeight a picked i) x := by
    dsimp only [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x ∈ dilQ a (q i) <;> simp [h]
  rw [← hs]
  by_cases hsne : s.Nonempty
  · let k := s.max' hsne
    have hk : k ∈ s := Finset.max'_mem s hsne
    have hklt := (hs0 k hk).1
    have H := greedySelect_valid_and_sorted a b tau input
    change ValidEligibilityHistory a b tau picked ∧
      picked.Pairwise (fun p z => z.2 ≤ p.2) at H
    have hR : 0 < (q k).2 := by
      apply hpos
      have hmem : q k ∈ picked := by
        dsimp [q]
        rw [List.getD_eq_getElem _ _ hklt]
        exact List.getElem_mem _
      exact (mem_selectAux_or_initial a b tau input [] hmem).resolve_right (by simp)
    let prior := s.erase k
    let cap := prior.filter (fun i => (q k).1 ∈ dilQ b (q i))
    let uncap := prior.filter (fun i => (q k).1 ∉ dilQ b (q i))
    have hp (i : ℕ) (hi : i ∈ prior) : i < k ∧ i ∈ s := by
      have hi' := Finset.mem_erase.mp hi
      exact ⟨lt_of_le_of_ne (Finset.le_max' s i hi'.2) hi'.1, hi'.2⟩
    have hc := captured_weight_le_threshold a b tau picked H.1 hklt cap
      (fun _ hi => Finset.mem_range.mpr (hp _ (Finset.mem_filter.mp hi).1).1)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hu := uncaptured_actual_of_shell picked x ha ht q rfl uncap k hR (hs0 k hk).2
      (fun _ hi => (hs0 _ (hp _ (Finset.mem_filter.mp hi).1).2).1)
      (fun i hi => by
        have hp' := hp i (Finset.mem_filter.mp hi).1
        dsimp [q]
        rw [List.getD_eq_getElem _ _ hklt, List.getD_eq_getElem _ _ (hs0 _ hp'.2).1]
        exact List.pairwise_iff_getElem.mp H.2 i k (hs0 _ hp'.2).1 hklt hp'.1)
      (fun _ hi => (hs0 _ (hp _ (Finset.mem_filter.mp hi).1).2).2)
      (fun _ hi => (Finset.mem_filter.mp hi).2) P hP
    have hkW := incWeight_le_inverse_dilation a (by linarith) picked hklt hR
    have hsall : (∑ i ∈ s, incWeight a picked i) =
        (∑ i ∈ cap, incWeight a picked i) + incWeight a picked k +
          ∑ i ∈ uncap, incWeight a picked i := by
      rw [← Finset.sum_erase_add _ _ hk]
      have h := Finset.sum_filter_add_sum_filter_not
        (s := prior) (fun i => (q k).1 ∈ dilQ b (q i)) (incWeight a picked)
      change (∑ i ∈ cap, incWeight a picked i) +
        (∑ i ∈ uncap, incWeight a picked i) =
        (∑ i ∈ s.erase k, incWeight a picked i) at h
      rw [← h, add_right_comm]
    rw [hsall]
    exact add_le_add (add_le_add hc hkW) hu
  · rw [Finset.not_nonempty_iff_eq_empty.mp hsne, Finset.sum_empty]
    exact bot_le

#print axioms greedy_point_load_of_shell

end CenteredCubeCovering
