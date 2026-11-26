import Std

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

end CenteredCubeCovering

#print axioms CenteredCubeCovering.cost_gap
#print axioms CenteredCubeCovering.balanced_cost
