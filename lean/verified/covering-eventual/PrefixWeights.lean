import Greedy

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

variable {n : ℕ}

/-- Earlier choices and all their increments remain unchanged when the
    selection history is extended. Hence the failed eligibility sum can use
    the actual final history's weights instead of recomputed alternatives. -/
theorem prefix_getD_eq {α : Type*} {pre full : List α} (h : pre <+: full)
    {j : ℕ} (hj : j < pre.length) (d : α) : pre.getD j d = full.getD j d := by
  rw [List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (lt_of_lt_of_le hj h.length_le)]
  exact h.getElem hj

theorem increment_eq_of_prefix {pre full : List (Space n × ℝ)}
    (h : pre <+: full) {j : ℕ} (hj : j < pre.length) :
    increment pre j = increment full j := by
  unfold increment
  rw [dif_pos hj, dif_pos (lt_of_lt_of_le hj h.length_le), prefix_getD_eq h hj]
  congr 1
  ext x
  simp only [mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, by simpa only [prefix_getD_eq h (lt_trans hi hj)] using hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, by simpa only [prefix_getD_eq h (lt_trans hi hj)]⟩

theorem incWeight_eq_of_prefix (a : ℝ) {pre full : List (Space n × ℝ)}
    (h : pre <+: full) {j : ℕ} (hj : j < pre.length) :
    incWeight a pre j = incWeight a full j := by
  unfold incWeight
  rw [dif_pos hj, dif_pos (lt_of_lt_of_le hj h.length_le),
      increment_eq_of_prefix h hj, prefix_getD_eq h hj]

#print axioms prefix_getD_eq
#print axioms increment_eq_of_prefix
#print axioms incWeight_eq_of_prefix

end CenteredCubeCovering
