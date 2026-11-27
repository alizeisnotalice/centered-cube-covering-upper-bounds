import Mathlib

namespace CenteredCubeCovering

/-- The finite covering cost after the enlargement parameter tends to infinity. -/
def cost (A B τ : Rat) : Rat := (1 + A / τ) * (τ + B)

/-- Multiplying the excess over A+B+2s by τ gives a square if s²=AB. -/
theorem cost_gap (A B s τ : Rat) (hτ : τ ≠ 0) (hs : s * s = A * B) :
    (cost A B τ - (A + B + 2 * s)) * τ = (τ - s) * (τ - s) := by
  have hcancel := Rat.div_mul_cancel (a := A) hτ
  unfold cost
  grind

/-- The scalar balancing step, conditional on a rational balancing point s. -/
theorem balanced_cost (A B s τ : Rat) (hτ : 0 < τ) (hs : s * s = A * B) :
    A + B + 2 * s ≤ cost A B τ := by
  have hne : τ ≠ 0 := by grind
  have hgap := cost_gap A B s τ hne hs
  have hsq : 0 ≤ (τ - s) * (τ - s) := by
    by_cases h : 0 ≤ τ - s
    · exact Rat.mul_nonneg h h
    · have hn : 0 ≤ s - τ := by grind
      have hp := Rat.mul_nonneg hn hn
      grind
  apply Rat.le_of_mul_le_mul_right (c := τ) _ hτ
  grind

/-- Expanding the covering cost; the four terms are the manuscript's scalar budget. -/
lemma cost_expand (A B τ : Rat) (hτ : τ ≠ 0) :
    cost A B τ = τ + B + A + A * B / τ := by
  unfold cost
  field_simp [hτ]
  ring

/-- A deficit subtracted from B lowers the cost by the same factor times the deficit. -/
lemma cost_sub_deficit (A B D τ : Rat) :
    cost A (B - D) τ = cost A B τ - D * (1 + A / τ) := by
  unfold cost
  ring

/-- At a positive rational square root s of AB the cost is exactly A+B+2s. -/
lemma cost_at_balance (A B s : Rat) (hs : s * s = A * B) (hs0 : 0 < s) :
    cost A B s = A + B + 2 * s := by
  have hsne : s ≠ 0 := ne_of_gt hs0
  have hgap : (cost A B s - (A + B + 2 * s)) * s = 0 := by
    simpa using cost_gap A B s s hsne hs
  have hsub : cost A B s - (A + B + 2 * s) = 0 :=
    (mul_eq_zero.mp hgap).resolve_right hsne
  exact sub_eq_zero.mp hsub

/-- The rational discriminant criterion behind the finite-dimensional certificates. -/
lemma lt_of_discriminant_rat {A B U s : Rat}
    (hsq : s * s = A * B) (hs0 : 0 ≤ s)
    (hgap : 0 ≤ U - A - B) (hdisc : 4 * A * B < (U - A - B) * (U - A - B)) :
    A + B + 2 * s < U := by
  by_contra hnot
  have hle : U - A - B ≤ 2 * s := by linarith
  have hsum : 0 ≤ (U - A - B) + 2 * s := by nlinarith
  have hdiff : (U - A - B) - 2 * s ≤ 0 := by linarith
  have hprod : ((U - A - B) - 2 * s) * ((U - A - B) + 2 * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hdiff hsum
  have hsquare : (U - A - B) * (U - A - B) ≤ (2 * s) * (2 * s) := by
    nlinarith [hprod]
  nlinarith [hsq, hdisc, hsquare]

/-- The real version, used for the true square-root cost function. -/
lemma lt_of_discriminant_real {A B U s : ℝ}
    (hsq : s * s = A * B) (hs0 : 0 ≤ s)
    (hgap : 0 ≤ U - A - B) (hdisc : 4 * A * B < (U - A - B) * (U - A - B)) :
    A + B + 2 * s < U := by
  by_contra hnot
  have hle : U - A - B ≤ 2 * s := by linarith
  have hsum : 0 ≤ (U - A - B) + 2 * s := by nlinarith
  have hdiff : (U - A - B) - 2 * s ≤ 0 := by linarith
  have hprod : ((U - A - B) - 2 * s) * ((U - A - B) + 2 * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hdiff hsum
  have hsquare : (U - A - B) * (U - A - B) ≤ (2 * s) * (2 * s) := by
    nlinarith [hprod]
  nlinarith [hsq, hdisc, hsquare]

/-- The real version of the covering cost. -/
noncomputable def costR (A B τ : ℝ) : ℝ := (1 + A / τ) * (τ + B)

lemma costR_at_balance (A B s : ℝ) (hs : s * s = A * B) (hs0 : 0 < s) :
    costR A B s = A + B + 2 * s := by
  unfold costR
  field_simp [ne_of_gt hs0]
  nlinarith

end CenteredCubeCovering

#print axioms CenteredCubeCovering.cost_gap
#print axioms CenteredCubeCovering.balanced_cost
#print axioms CenteredCubeCovering.cost_expand
#print axioms CenteredCubeCovering.cost_sub_deficit
#print axioms CenteredCubeCovering.cost_at_balance
#print axioms CenteredCubeCovering.lt_of_discriminant_rat
#print axioms CenteredCubeCovering.lt_of_discriminant_real
