import Greedy

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

theorem selectAux_extends_picked (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) : picked <+: selectAux a b tau remaining picked := by
  classical
  induction remaining using Finset.strongInductionOn generalizing picked
  next remaining ih =>
    rw [selectAux]
    dsimp only
    split
    · rename_i hne
      let x := Classical.choose (Finset.exists_max_image
        (remaining.filter (eligible a b tau picked)) (fun q => q.2) hne)
      have hxmem : x ∈ remaining := (Finset.mem_filter.mp
        (greedy_step_max a b tau remaining picked hne).1).1
      exact (List.prefix_append picked [x]).trans
        (ih _ (Finset.erase_ssubset hxmem) (picked ++ [x]))
    · exact List.prefix_rfl

/-- For a rejected input cube, find the actual prefix at its first smaller
    selection (or at termination). Eligibility fails on that prefix, and
    every selected radius in the prefix is at least the rejected radius. -/
theorem selectAux_rejected_prefix (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) {q : Space n × ℝ}
    (hq : q ∈ remaining) (hlarge : ∀ y ∈ picked, q.2 ≤ y.2)
    (hqout : q ∉ selectAux a b tau remaining picked) :
    ∃ pre : List (Space n × ℝ),
      pre <+: selectAux a b tau remaining picked ∧
      (∀ y ∈ pre, q.2 ≤ y.2) ∧ ¬ eligible a b tau pre q := by
  classical
  induction remaining using Finset.strongInductionOn generalizing picked
  next remaining ih =>
    rw [selectAux] at hqout ⊢
    dsimp only at hqout ⊢
    by_cases hne₁ : (remaining.filter (eligible a b tau picked)).Nonempty
    · simp only [dif_pos hne₁] at hqout ⊢
      let x := Classical.choose (Finset.exists_max_image
        (remaining.filter (eligible a b tau picked)) (fun q => q.2) hne₁)
      have hx := greedy_step_max a b tau remaining picked hne₁
      have hxmem : x ∈ remaining := (Finset.mem_filter.mp hx.1).1
      change q ∉ selectAux a b tau (remaining.erase x) (picked ++ [x]) at hqout
      change ∃ pre : List (Space n × ℝ),
        pre <+: selectAux a b tau (remaining.erase x) (picked ++ [x]) ∧
        (∀ y ∈ pre, q.2 ≤ y.2) ∧ ¬ eligible a b tau pre q
      have hp := selectAux_extends_picked a b tau (remaining.erase x) (picked ++ [x])
      by_cases hqle : q.2 ≤ x.2
      · have hxq : q ≠ x := by
          intro he
          apply hqout
          apply hp.subset
          simp [he]
        have hqe : q ∈ remaining.erase x := Finset.mem_erase.mpr ⟨hxq, hq⟩
        apply ih _ (Finset.erase_ssubset hxmem) (picked ++ [x]) hqe _ hqout
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hlarge y hy
        · simpa using (show q.2 ≤ y.2 by
            rw [List.mem_singleton.mp hy]
            exact hqle)
      · refine ⟨picked, (List.prefix_append picked [x]).trans hp, hlarge, ?_⟩
        intro he
        exact hqle (hx.2 q (Finset.mem_filter.mpr ⟨hq, he⟩))
    · simp only [dif_neg hne₁]
      refine ⟨picked, List.prefix_rfl, hlarge, ?_⟩
      intro he
      exact hne₁ ⟨q, Finset.mem_filter.mpr ⟨hq, he⟩⟩

#print axioms selectAux_extends_picked
#print axioms selectAux_rejected_prefix

end CenteredCubeCovering
