import GreedyPointwise
import FiniteCoverUnion

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

theorem mem_selectAux_or_initial (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) {q : Space n × ℝ}
    (hq : q ∈ selectAux a b tau remaining picked) :
    q ∈ remaining ∨ q ∈ picked := by
  classical
  induction remaining using Finset.strongInductionOn generalizing picked
  next rem ih =>
    rw [selectAux] at hq
    dsimp only at hq
    by_cases hne : (rem.filter (eligible a b tau picked)).Nonempty
    · simp only [dif_pos hne] at hq
      let x := Classical.choose (Finset.exists_max_image
        (rem.filter (eligible a b tau picked)) (fun z => z.2) hne)
      have hx : x ∈ rem := (Finset.mem_filter.mp
        (greedy_step_max a b tau rem picked hne).1).1
      have hrec : q ∈ rem.erase x ∨ q ∈ picked ++ [x] :=
        ih _ (Finset.erase_ssubset hx) (picked ++ [x]) hq
      rcases hrec with hqr | hqp
      · exact Or.inl (Finset.mem_erase.mp hqr).2
      · rcases List.mem_append.mp hqp with hqp | hqx
        · exact Or.inr hqp
        · exact Or.inl (List.mem_singleton.mp hqx ▸ hx)
    · simp only [dif_neg hne] at hq
      exact Or.inr hq

/-- Manuscript lemma cover, for the actual greedy procedure of Greedy.lean.
    No extra threshold-witness or radius hypothesis on the selected list. -/
theorem greedy_cover_volume (a b tau : ℝ)
    (input : Finset (Space n × ℝ)) (ha : 0 < a) (hb : 0 ≤ b + 1) (ht : 0 < tau)
    (hr : ∀ q ∈ input, 0 < q.2) :
    let picked := greedySelect a b tau input
    volume (⋃ q ∈ input, selQ q) ≤
      (1 + ENNReal.ofReal ((b + 1) / a) ^ n / ENNReal.ofReal tau) *
      ∑ j ∈ Finset.range picked.length, volume (increment picked j) := by
  classical
  let picked := greedySelect a b tau input
  let T := ⋃ q ∈ input, selQ q
  let S := ⋃ j ∈ Finset.range picked.length, selQ (picked.getD j (default : Space n × ℝ))
  let cubes := fun j : ℕ => picked.getD j (default : Space n × ℝ)
  let v := fun j : ℕ => volume (increment picked j)
  change volume T ≤
      (1 + ENNReal.ofReal ((b + 1) / a) ^ n / ENNReal.ofReal tau) *
      ∑ j ∈ Finset.range picked.length, v j
  rw [← Fin.sum_univ_eq_sum_range v]
  have hr' (j : Fin picked.length) : 0 < (cubes j).2 := by
    apply hr
    have hm : cubes j ∈ picked := by
      dsimp [cubes]
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact List.getElem_mem _
    exact (mem_selectAux_or_initial a b tau input [] hm).resolve_right (by simp)
  apply finite_cover_of_rejected_threshold (fun j : Fin picked.length => (cubes j).1)
      (fun j => (cubes j).2) (fun j => v j) ha hb hr' (by positivity) (by finiteness) (S := S)
  · rw [Fin.sum_univ_eq_sum_range v]
    exact (sum_volume_increments_eq picked).symm.le
  · intro z hz
    rcases mem_iUnion₂.mp hz.1 with ⟨q, hq, hqz⟩
    have hqout : q ∉ picked := by
      intro h
      obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem h
      apply hz.2
      refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
      rwa [List.getD_eq_getElem _ _ hj, hjq]
    have hp := greedy_rejected_pointwise a b tau input q hq hqout z hqz
    dsimp only at hp
    refine le_of_lt (hp.trans_le ?_)
    let W := fun j : ℕ => (openCube (cubes j).1 (2 * (b + 1) * (cubes j).2)).indicator
      (fun _ => v j / ENNReal.ofReal (2 * a * (cubes j).2) ^ n) z
    change _ ≤ ∑ j : Fin picked.length, W j
    rw [Fin.sum_univ_eq_sum_range W]
    apply Finset.sum_le_sum
    intro j hj
    simp [incWeight, Finset.mem_range.mp hj, dilQ, cubes, v, W, picked]

#print axioms mem_selectAux_or_initial
#print axioms greedy_cover_volume

end CenteredCubeCovering
