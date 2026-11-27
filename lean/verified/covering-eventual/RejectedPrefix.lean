import Definitions

open Set
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- First smaller selected radius, or termination if none occurs.
    Every preceding radius is large enough to transport the rejected center's
    eligibility deficit to its entire cube. No sortedness is needed here. -/
theorem first_smaller_prefix {N : ℕ} (R : ℕ → ℝ) (r : ℝ) :
    ∃ k ≤ N, (k = N ∨ (k < N ∧ R k < r)) ∧ ∀ i < k, r ≤ R i := by
  classical
  let P : ℕ → Prop := fun k => k = N ∨ (k < N ∧ R k < r)
  have hP : ∃ k, P k := ⟨N, Or.inl rfl⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  have hkN : k ≤ N := Nat.find_min' hP (show P N from Or.inl rfl)
  refine ⟨k, hkN, hk, ?_⟩
  intro i hik
  have hi := Nat.find_min hP hik
  by_contra! hsmall
  exact hi (Or.inr ⟨lt_of_lt_of_le hik hkN, hsmall⟩)

/-- Failure at the first smaller selection, or at termination, produces
    the exact sufficient-radius witness set. The hypotheses directly express
    the two greedy-history eligibility checks. -/
theorem rejected_prefix_certificate {N : ℕ} (R : ℕ → ℝ) (r : ℝ)
    (w : ℕ → ℝ≥0∞) {τ : ℝ≥0∞}
    (hend : τ < ∑ i ∈ Finset.range N, w i)
    (hstep : ∀ k < N, R k < r → τ < ∑ i ∈ Finset.range k, w i) :
    ∃ s : Finset ℕ, s ⊆ Finset.range N ∧
      (∀ i ∈ s, r ≤ R i) ∧ τ < ∑ i ∈ s, w i := by
  obtain ⟨k, hk, hc, hr⟩ := first_smaller_prefix (N := N) R r
  refine ⟨Finset.range k, Finset.range_mono hk, ?_, ?_⟩
  · intro i hi
    exact hr i (Finset.mem_range.mp hi)
  · rcases hc with he | ⟨hsmall, hrad⟩
    · simpa [he] using hend
    · exact hstep k hsmall hrad

#print axioms first_smaller_prefix
#print axioms rejected_prefix_certificate

end CenteredCubeCovering
