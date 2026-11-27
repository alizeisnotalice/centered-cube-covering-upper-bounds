import EligibilityTransport
import GreedyRejection
import PrefixWeights

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- Every point of an actual rejected input cube satisfies the transported
    threshold in the actual final greedy history. -/
theorem greedy_rejected_pointwise {n : ℕ} (a b tau : ℝ)
    (input : Finset (Space n × ℝ)) (q : Space n × ℝ) (hq : q ∈ input)
    (hqout : q ∉ greedySelect a b tau input)
    (z : Space n) (hz : z ∈ selQ q) :
    let picked := greedySelect a b tau input
    ENNReal.ofReal tau < ∑ j ∈ Finset.range picked.length,
      (dilQ (b + 1) (picked.getD j (default : Space n × ℝ))).indicator
        (fun _ => incWeight a picked j) z := by
  classical
  obtain ⟨pre, hp, hlarge, hfail⟩ :=
    selectAux_rejected_prefix a b tau input [] hq (by simp) hqout
  let picked := greedySelect a b tau input
  change pre <+: picked at hp
  change ENNReal.ofReal tau < ∑ j ∈ Finset.range picked.length,
      (dilQ (b + 1) (picked.getD j (default : Space n × ℝ))).indicator
        (fun _ => incWeight a picked j) z
  let cubes := fun j => picked.getD j (default : Space n × ℝ)
  have hr : ∀ j ∈ Finset.range pre.length, q.2 ≤ (cubes j).2 := by
    intro j hj
    have hpj := Finset.mem_range.mp hj
    change q.2 ≤ (picked.getD j (default : Space n × ℝ)).2
    rw [← prefix_getD_eq hp hpj, List.getD_eq_getElem _ _ hpj]
    exact hlarge _ (List.getElem_mem _)
  have hfailed : ENNReal.ofReal tau < ∑ j ∈ Finset.range pre.length,
      (openCube (cubes j).1 (2 * b * (cubes j).2)).indicator
        (fun _ => incWeight a picked j) q.1 := by
    unfold eligible at hfail
    have heq : (∑ j ∈ Finset.range pre.length,
        (dilQ b (pre.getD j (default : Space n × ℝ))).indicator
          (fun _ => incWeight a pre j) q.1) =
        ∑ j ∈ Finset.range pre.length,
        (openCube (cubes j).1 (2 * b * (cubes j).2)).indicator
          (fun _ => incWeight a picked j) q.1 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [prefix_getD_eq hp (Finset.mem_range.mp hj),
        incWeight_eq_of_prefix a hp (Finset.mem_range.mp hj)]
      rfl
    exact heq ▸ lt_of_not_ge hfail
  exact rejected_cube_threshold (Finset.range pre.length) (Finset.range picked.length)
    (Finset.range_mono hp.length_le) (fun j => (cubes j).1)
    (fun j => (cubes j).2) (incWeight a picked) hr hz hfailed

#print axioms greedy_rejected_pointwise

end CenteredCubeCovering
