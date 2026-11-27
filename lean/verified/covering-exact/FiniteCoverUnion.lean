import DilationWeightIntegral
import FiniteCovering

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- The union-volume inequality using exact selected-increment mass and the
    transported threshold on each unselected point. This isolates the purely
    measure-theoretic part of manuscript lemma cover from the greedy invariant. -/
theorem finite_cover_of_rejected_threshold {n : ℕ} {ι : Type*} [Fintype ι]
    (y : ι → Space n) (r : ι → ℝ) (v : ι → ℝ≥0∞)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b + 1) (hr : ∀ i, 0 < r i)
    {τ : ℝ≥0∞} (ht : 0 < τ) (htop : τ ≠ ∞)
    {S T : Set (Space n)}
    (hS : volume S ≤ ∑ i, v i)
    (hT : ∀ z ∈ T \ S, τ ≤ ∑ i,
      (openCube (y i) (2 * (b + 1) * r i)).indicator
          (fun _ => v i / ENNReal.ofReal (2 * a * r i) ^ n) z) :
    volume T ≤ (1 + ENNReal.ofReal ((b + 1) / a) ^ n / τ) * ∑ i, v i := by
  let α : ℝ≥0∞ := ENNReal.ofReal ((b + 1) / a) ^ n
  let E := fun i => openCube (y i) (2 * (b + 1) * r i)
  let w := fun i => v i / ENNReal.ofReal (2 * a * r i) ^ n
  have hI : (∫⁻ z, ∑ i, (E i).indicator (fun _ => w i) z ∂volume)
      ≤ α * ∑ i, v i :=
    (integrated_dilation_weights Finset.univ y r v ha hb (by intro i hi; exact hr i)).le
  have hD : volume (T \ S) ≤ (α * ∑ i, v i) / τ :=
    measure_le_of_weight volume ht htop w E
      (fun i => (isOpen_openCube _ _).measurableSet) hT hI
  calc
    volume T ≤ volume (S ∪ (T \ S)) := by
      apply measure_mono
      intro z hz
      by_cases hs : z ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨hz, hs⟩
    _ ≤ volume S + volume (T \ S) := measure_union_le _ _
    _ ≤ (∑ i, v i) + (α * ∑ i, v i) / τ := add_le_add hS hD
    _ = (1 + α / τ) * ∑ i, v i := by
      rw [add_mul, one_mul, div_eq_mul_inv, div_eq_mul_inv]
      ring

#print axioms finite_cover_of_rejected_threshold

end CenteredCubeCovering
