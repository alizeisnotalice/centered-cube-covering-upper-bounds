import EligibleHistory
import GreedyCover

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

def RemainingEligibleRadiusBound (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) : Prop :=
  ∀ q ∈ remaining, eligible a b tau picked q → ∀ p ∈ picked, q.2 ≤ p.2

/-- Every appended choice is eligible at its true historical prefix and the
    chosen radii are nonincreasing. The induction maintains the stronger
    bound on each still-eligible remaining radius. -/
theorem selectAux_valid_and_sorted (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) (hvalid : ValidEligibilityHistory a b tau picked)
    (hsort : picked.Pairwise (fun x y => y.2 ≤ x.2))
    (hbound : RemainingEligibleRadiusBound a b tau remaining picked) :
    let out := selectAux a b tau remaining picked
    ValidEligibilityHistory a b tau out ∧ out.Pairwise (fun x y => y.2 ≤ x.2) := by
  classical
  induction remaining using Finset.strongInductionOn generalizing picked
  next rem ih =>
    dsimp only
    rw [selectAux]
    dsimp only
    by_cases hne : (rem.filter (eligible a b tau picked)).Nonempty
    · simp only [dif_pos hne]
      let x := Classical.choose (Finset.exists_max_image
        (rem.filter (eligible a b tau picked)) (fun q => q.2) hne)
      have hmax := greedy_step_max a b tau rem picked hne
      obtain ⟨hx, hxe⟩ := Finset.mem_filter.mp hmax.1
      have he : picked <+: picked ++ [x] := List.prefix_append picked [x]
      have hsort' : (picked ++ [x]).Pairwise (fun x y => y.2 ≤ x.2) := by
        rw [List.pairwise_append]
        refine ⟨hsort, by simp, ?_⟩
        intro p hp q hq
        rw [List.mem_singleton.mp hq]
        exact hbound x hx hxe p hp
      have hbound' : RemainingEligibleRadiusBound a b tau (rem.erase x) (picked ++ [x]) := by
        intro q hq heq p hp
        have hqr := (Finset.mem_erase.mp hq).2
        have hqe := eligible_of_prefix he a b tau q heq
        rcases List.mem_append.mp hp with hp | hp
        · exact hbound q hqr hqe p hp
        · rw [List.mem_singleton.mp hp]
          exact hmax.2 q (Finset.mem_filter.mpr ⟨hqr, hqe⟩)
      exact ih _ (Finset.erase_ssubset hx) _ (hvalid.snoc hxe) hsort' hbound'
    · simp only [dif_neg hne]
      exact ⟨hvalid, hsort⟩

theorem greedySelect_valid_and_sorted (a b tau : ℝ) (input : Finset (Space n × ℝ)) :
    let out := greedySelect a b tau input
    ValidEligibilityHistory a b tau out ∧ out.Pairwise (fun x y => y.2 ≤ x.2) := by
  exact selectAux_valid_and_sorted a b tau input [] (by intro j hj; simp at hj)
    (by simp) (by intro q hq he p hp; simp at hp)

#print axioms selectAux_valid_and_sorted
#print axioms greedySelect_valid_and_sorted

end CenteredCubeCovering
