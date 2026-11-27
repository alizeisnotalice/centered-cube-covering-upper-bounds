import Definitions

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

variable {n : ℕ}

/-- A rejected center captured by a selected cube of no smaller radius forces
    every point of the rejected cube into the next dilation of the selected cube. -/
theorem rejected_cube_subset_next_dilation {x y : Space n} {r R b : ℝ}
    (hrR : r ≤ R) (hxy : x ∈ openCube y (2 * b * R)) :
    openCube x (2 * r) ⊆ openCube y (2 * (b + 1) * R) := by
  intro z hz i
  have h1 := hxy i
  have h2 := hz i
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Translate failed eligibility at a center to a pointwise threshold bound on
    the entire rejected cube, using only the earlier terms with adequate radius. -/
theorem rejected_cube_threshold
    {ι : Type*} [DecidableEq ι] (S T : Finset ι) (hST : S ⊆ T)
    (y : ι → Space n) (R : ι → ℝ) (w : ι → ℝ≥0∞)
    {x z : Space n} {r b : ℝ} {τ : ℝ≥0∞}
    (hR : ∀ i ∈ S, r ≤ R i) (hz : z ∈ openCube x (2 * r))
    (hfail : τ < ∑ i ∈ S, (openCube (y i) (2 * b * R i)).indicator (fun _ => w i) x) :
    τ < ∑ i ∈ T, (openCube (y i) (2 * (b + 1) * R i)).indicator (fun _ => w i) z := by
  classical
  refine hfail.trans_le ?_
  calc
    _ ≤ ∑ i ∈ S, (openCube (y i) (2 * (b + 1) * R i)).indicator (fun _ => w i) z := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hxi : x ∈ openCube (y i) (2 * b * R i)
      · have hzi := rejected_cube_subset_next_dilation (hR i hi) hxi hz
        simp [Set.indicator_of_mem, hxi, hzi]
      · simp [Set.indicator_of_notMem, hxi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; positivity)

#print axioms rejected_cube_subset_next_dilation
#print axioms rejected_cube_threshold

end CenteredCubeCovering
