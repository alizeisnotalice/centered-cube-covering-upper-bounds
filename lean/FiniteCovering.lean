import Mathlib

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- The measure-theoretic core of the covering lemma. If a nonnegative weight function W
    dominates a positive threshold τ on `t \ s`, and its total integral is bounded by C,
    then the measure of `t \ s` is bounded by C/τ. -/
theorem measure_le_of_weight {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {tau C : ℝ≥0∞} (htau : 0 < tau) (htauTop : tau ≠ ∞)
    {s t : Set α}
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0∞) (E : ι → Set α)
    (hEm : ∀ i, MeasurableSet (E i))
    (hpoint : ∀ x ∈ t \ s, tau ≤ ∑ i, (E i).indicator (fun _ => w i) x)
    (hbound : (∫⁻ x, ∑ i, (E i).indicator (fun _ => w i) x ∂μ) ≤ C) :
    μ (t \ s) ≤ C / tau := by
  let W : α → ℝ≥0∞ := fun x => ∑ i, (E i).indicator (fun _ => w i) x
  have hWmeas : Measurable W := by
    dsimp [W]
    measurability
  have hle1 : tau * μ (t \ s) ≤ ∫⁻ x in t \ s, W x ∂μ := by
    rw [← setLIntegral_const (t \ s) tau]
    apply setLIntegral_mono hWmeas
    intro x hx
    exact hpoint x hx
  have hle2 : (∫⁻ x in t \ s, W x ∂μ) ≤ ∫⁻ x, W x ∂μ := by
    exact setLIntegral_le_lintegral (t \ s) W
  have hmain : tau * μ (t \ s) ≤ C := hle1.trans (hle2.trans hbound)
  have hmul : (tau * μ (t \ s)) * tau⁻¹ ≤ C * tau⁻¹ := by
    gcongr
  have hres : μ (t \ s) ≤ C * tau⁻¹ := by
    calc
      μ (t \ s) = tau * (tau⁻¹ * μ (t \ s)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel htau.ne' htauTop, one_mul]
      _ = (tau * μ (t \ s)) * tau⁻¹ := by ring
      _ ≤ C * tau⁻¹ := hmul
  simpa [div_eq_mul_inv] using hres

end CenteredCubeCovering
