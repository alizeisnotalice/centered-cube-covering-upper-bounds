import Mathlib
import Global

set_option maxHeartbeats 800000

open Set MeasureTheory Filter Topology
open scoped ENNReal Interval

namespace CenteredCubeCovering

/-- Finite-a corner integral. -/
noncomputable def Ja (n : ℕ) (a t : ℝ) : ℝ :=
  ∫ ρ in (1 : ℝ)..t, ellA a t ρ ^ (n - 1) / ρ

/-- Limiting corner integral. -/
noncomputable def Ilim (n : ℕ) (t : ℝ) : ℝ :=
  ∫ ρ in (1 : ℝ)..t, (1 + 1 / (2 * t) - 1 / (2 * ρ)) ^ (n - 1) / ρ

lemma ellA_formula {a t ρ : ℝ} (ha : a + 1 ≠ 0) (ht : t ≠ 0) (hr : ρ ≠ 0) :
    ellA a t ρ = a * (2 + 1 / t - 1 / ρ) / (2 * (a + 1)) := by
  unfold ellA
  field_simp [ha, ht, hr]
  ring_nf

lemma ellA_nonneg_of_large {a t ρ : ℝ} (ha : 2 * t < a) (ht : 0 < t)
    (hρ1 : 1 ≤ ρ) (hρt : ρ ≤ t) : 0 ≤ ellA a t ρ := by
  have ha0 : 0 < a := by nlinarith
  have ha1 : a + 1 ≠ 0 := by positivity
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hinv : 1 / ρ ≤ 1 := (div_le_one hρ0).mpr hρ1
  have hbr : 0 ≤ 2 + 1 / t - 1 / ρ := by
    have : 0 < 1 / t := by positivity
    linarith
  rw [ellA_formula ha1 (ne_of_gt ht) (ne_of_gt hρ0)]
  exact div_nonneg (mul_nonneg (le_of_lt ha0) hbr) (by positivity)

lemma ellA_le_one_of_large {a t ρ : ℝ} (ha : 2 * t < a) (ht : 0 < t)
    (hρ1 : 1 ≤ ρ) (hρt : ρ ≤ t) : ellA a t ρ ≤ 1 := by
  have ha0 : 0 < a := by nlinarith
  have ha1 : a + 1 ≠ 0 := by positivity
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hinv : 1 / t ≤ 1 / ρ := one_div_le_one_div_of_le hρ0 hρt
  have hbr : 2 + 1 / t - 1 / ρ ≤ 2 := by linarith
  rw [ellA_formula ha1 (ne_of_gt ht) (ne_of_gt hρ0)]
  have hmul : a * (2 + 1 / t - 1 / ρ) ≤ a * 2 := by
    exact mul_le_mul_of_nonneg_left hbr (le_of_lt ha0)
  have hden : 0 < 2 * (a + 1) := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

/-- The finite-a corner integral converges to the limiting corner integral. -/
theorem tendsto_Ja {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) :
    Tendsto (fun a : ℝ => Ja n a t) atTop (𝓝 (Ilim n t)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let F : ℝ → ℝ → ℝ := fun a ρ => ellA a t ρ ^ (n - 1) / ρ
  let f : ℝ → ℝ := fun ρ => (1 + 1 / (2 * t) - 1 / (2 * ρ)) ^ (n - 1) / ρ
  let μ : Measure ℝ := volume.restrict (Ioc (1 : ℝ) t)
  have hMeas : ∀ᶠ a in atTop, AEStronglyMeasurable (fun ρ => F a ρ) μ := by
    filter_upwards with a
    dsimp [F]
    have hm : Measurable (fun ρ : ℝ => ellA a t ρ ^ (n - 1) / ρ) := by
      unfold ellA
      measurability
    exact hm.aestronglyMeasurable
  have hBoundInt : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    dsimp [μ]
    have hfin : volume (Ioc (1 : ℝ) t) ≠ ∞ := by
      rw [Real.volume_Ioc]
      simp
    exact integrableOn_const hfin
  have hBound : ∀ᶠ a in atTop, ∀ᵐ ρ ∂μ, ‖F a ρ‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (2 * t)] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hρ1 : 1 ≤ ρ := le_of_lt hρ.1
    have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ.1
    have hnonneg := ellA_nonneg_of_large ha ht0 hρ1 hρ.2
    have hle := ellA_le_one_of_large ha ht0 hρ1 hρ.2
    have hp : 0 ≤ ellA a t ρ ^ (n - 1) := pow_nonneg hnonneg _
    have hp_le : ellA a t ρ ^ (n - 1) ≤ 1 := pow_le_one₀ hnonneg hle
    have hdiv : ellA a t ρ ^ (n - 1) / ρ ≤ 1 := by
      rw [div_le_iff₀ hρ0]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (le_of_lt hρ0))]
    exact hdiv
  have hLim : ∀ᵐ ρ ∂μ, Tendsto (fun a : ℝ => F a ρ) atTop (𝓝 (f ρ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hρ0 : ρ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hρ.1)
    have hbase := tendsto_ellA (ne_of_gt ht0) hρ0
    dsimp [F, f]
    exact (hbase.pow (n - 1)).div_const ρ
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := f) (fun _ : ℝ => (1 : ℝ))
    hMeas hBound hBoundInt hLim
  have hJa : ∀ a : ℝ, Ja n a t = ∫ ρ, F a ρ ∂μ := by
    intro a
    dsimp [Ja, F, μ]
    rw [intervalIntegral.integral_of_le (le_of_lt ht)]
  have hIlim : Ilim n t = ∫ ρ, f ρ ∂μ := by
    dsimp [Ilim, f, μ]
    rw [intervalIntegral.integral_of_le (le_of_lt ht)]
  simpa only [hJa, hIlim] using hDCT

end CenteredCubeCovering
