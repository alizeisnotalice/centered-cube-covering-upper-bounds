import Mathlib

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

/-- The double integral of a kernel against two measures. -/
noncomputable def energy {α : Type*} [MeasurableSpace α]
    (K : α → α → ℝ≥0∞) (ν η : Measure α) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ z, K w z ∂η ∂ν

/-- The abstract two-sided energy deficit lemma of the R77 manuscript.
    The deficit measure σ is supplied explicitly with lam0 = μ + σ, avoiding
    any dependence on measure-subtraction APIs. -/
theorem energy_deficit_bound {α : Type*} [MeasurableSpace α]
    (lam0 μ σ : Measure α) [SFinite lam0] [SFinite μ] [SFinite σ]
    (hlam : lam0 = μ + σ) (hmulam : μ ≤ lam0)
    {A P : Set α} (hA : MeasurableSet A) (hP : MeasurableSet P) (hdisj : Disjoint A P)
    (K : α → α → ℝ≥0∞) (hKmeas : Measurable (Function.uncurry K))
    (hKsupp : ∀ w z, K w z ≠ 0 → w ∈ A ∧ z ∈ P)
    (M tau : ℝ≥0∞)
    (hrow : ∀ w, ∫⁻ z, K w z ∂lam0 ≤ M)
    (hcolMu : ∀ z, ∫⁻ w, K w z ∂μ ≤ M)
    (hmurow : ∀ w, w ∈ A → ∫⁻ z, K w z ∂μ ≤ tau) :
    energy K lam0 lam0 ≤ tau * lam0 A + M * σ univ := by
  have hmumu : energy K μ μ ≤ tau * lam0 A := by
    calc
      energy K μ μ ≤ ∫⁻ w, A.indicator (fun _ => tau) w ∂μ := by
        apply lintegral_mono
        intro w
        by_cases hw : w ∈ A
        · simpa [Set.indicator_of_mem hw] using hmurow w hw
        · have hzero : ∫⁻ z, K w z ∂μ = 0 := by
            apply lintegral_eq_zero_of_ae_eq_zero
            filter_upwards with z
            by_contra hnz
            exact hw (hKsupp w z hnz).1
          simp [Set.indicator, hw, hzero]
      _ = tau * μ A := by simp [lintegral_indicator, hA]
      _ ≤ tau * lam0 A := by gcongr
  have hsigmaLam : energy K σ lam0 ≤ M * σ A := by
    calc
      energy K σ lam0 ≤ ∫⁻ w, A.indicator (fun _ => M) w ∂σ := by
        apply lintegral_mono
        intro w
        by_cases hw : w ∈ A
        · simpa [Set.indicator_of_mem hw] using hrow w
        · have hzero : ∫⁻ z, K w z ∂lam0 = 0 := by
            apply lintegral_eq_zero_of_ae_eq_zero
            filter_upwards with z
            by_contra hnz
            exact hw (hKsupp w z hnz).1
          simp [Set.indicator, hw, hzero]
      _ = M * σ A := by simp [lintegral_indicator, hA]
  have hmuSigma : energy K μ σ ≤ M * σ P := by
    rw [energy]
    rw [lintegral_lintegral_swap]
    · calc
        (∫⁻ z, ∫⁻ w, K w z ∂μ ∂σ) ≤ ∫⁻ z, P.indicator (fun _ => M) z ∂σ := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ P
          · simpa [Set.indicator_of_mem hz] using hcolMu z
          · have hzero : ∫⁻ w, K w z ∂μ = 0 := by
              apply lintegral_eq_zero_of_ae_eq_zero
              filter_upwards with w
              by_contra hnz
              exact hz (hKsupp w z hnz).2
            simp [Set.indicator, hz, hzero]
        _ = M * σ P := by simp [lintegral_indicator, hP]
    · exact hKmeas.aemeasurable
  have hexpand1 : energy K lam0 lam0 = energy K μ lam0 + energy K σ lam0 := by
    unfold energy
    rw [hlam]
    simp only [lintegral_add_measure]
  have hexpand2 : energy K μ lam0 = energy K μ μ + energy K μ σ := by
    unfold energy
    rw [hlam]
    simp only [lintegral_add_measure]
    rw [lintegral_add_left' (by fun_prop)]
  rw [hexpand1, hexpand2]
  have hAP : σ A + σ P ≤ σ univ := by
    have hle : σ (A ∪ P) ≤ σ univ := measure_mono (subset_univ _)
    have hsum : σ (A ∪ P) = σ A + σ P := by
      rw [measure_union hdisj hP]
    rw [← hsum]
    exact hle
  calc
    energy K μ μ + energy K μ σ + energy K σ lam0
        ≤ tau * lam0 A + M * σ P + M * σ A := by gcongr
    _ = tau * lam0 A + M * (σ A + σ P) := by ring
    _ ≤ tau * lam0 A + M * σ univ := by gcongr

end CenteredCubeCovering
