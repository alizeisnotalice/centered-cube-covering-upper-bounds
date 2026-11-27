import PrefixWeights

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

variable {n : ℕ}

theorem eligible_of_prefix {pre full : List (Space n × ℝ)}
    (h : pre <+: full) (a b tau : ℝ) (q : Space n × ℝ)
    (helig : eligible a b tau full q) : eligible a b tau pre q := by
  unfold eligible at helig ⊢
  refine le_trans ?_ helig
  calc
    _ = ∑ j ∈ Finset.range pre.length,
        (dilQ b (full.getD j (default : Space n × ℝ))).indicator
          (fun _ => incWeight a full j) q.1 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [prefix_getD_eq h (Finset.mem_range.mp hj),
          incWeight_eq_of_prefix a h (Finset.mem_range.mp hj)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h.length_le) (by intros; positivity)

def ValidEligibilityHistory (a b tau : ℝ) (picked : List (Space n × ℝ)) : Prop :=
  ∀ j : ℕ, j < picked.length →
    eligible a b tau (picked.take j) (picked.getD j (default : Space n × ℝ))

theorem ValidEligibilityHistory.snoc {a b tau : ℝ} {picked : List (Space n × ℝ)}
    {q : Space n × ℝ} (h : ValidEligibilityHistory a b tau picked)
    (hQ : eligible a b tau picked q) :
    ValidEligibilityHistory a b tau (picked ++ [q]) := by
  intro j hj
  by_cases hbefore : j < picked.length
  · have hTake := List.take_append_of_le_length (l₂ := [q]) hbefore.le
    rw [hTake, ← prefix_getD_eq (List.prefix_append picked [q]) hbefore]
    exact h j hbefore
  · have heq : j = picked.length := by simp at hj; omega
    subst j
    have hTake := List.take_append_of_le_length (l₁ := picked) (l₂ := [q]) (i := picked.length) le_rfl
    rw [hTake, List.take_length]
    simpa [List.getD_eq_getElem?_getD] using hQ

#print axioms eligible_of_prefix
#print axioms ValidEligibilityHistory.snoc

end CenteredCubeCovering
