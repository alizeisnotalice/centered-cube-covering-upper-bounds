import Mathlib
import Limit

set_option maxHeartbeats 800000

open Set MeasureTheory Filter Topology
open scoped ENNReal Interval

namespace CenteredCubeCovering

/-- The full finite-a corner quantity J_a(t) of the manuscript. -/
noncomputable def Jfull (n : ℕ) (t a : ℝ) : ℝ :=
  1 - ellA a t 1 ^ n + (n : ℝ) * Real.log t - ((n : ℝ) / 2) * Ja n a t

/-- The R77 finite-parameter cost, before letting a → ∞. -/
noncomputable def finiteCost (n : ℕ) (t tau a : ℝ) : ℝ :=
  (1 + ((1 + 1 / t + 1 / a) ^ n) / tau) *
    (tau + 1 / (a ^ n) + (1 / (alphaParam a ^ n)) * Jfull n t a)

/-- J_a(t) tends to B_n(t). -/
theorem tendsto_Jfull {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) :
    Tendsto (fun a : ℝ => Jfull n t a) atTop (𝓝 (Bfun n t)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hbase := tendsto_ellA (ne_of_gt ht0) (by norm_num : (1 : ℝ) ≠ 0)
  have hbase' : Tendsto (fun a : ℝ => ellA a t 1) atTop
      (𝓝 ((1 + 1 / t) / 2)) := by
    convert hbase using 1
    field_simp [ne_of_gt ht0]
    ring
  have hpow := hbase'.pow n
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hnlog : Tendsto (fun _ : ℝ => (n : ℝ) * Real.log t) atTop
      (𝓝 ((n : ℝ) * Real.log t)) := tendsto_const_nhds
  have hcoef : Tendsto (fun _ : ℝ => ((n : ℝ) / 2)) atTop (𝓝 ((n : ℝ) / 2)) := tendsto_const_nhds
  have hJ := tendsto_Ja hn ht
  unfold Jfull Bfun
  exact ((hone.sub hpow).add hnlog).sub (hcoef.mul hJ)

/-- The limit of the finite cost is the R77 global cost. -/
theorem tendsto_finiteCost {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t)
    {tau : ℝ} (htau : 0 < tau) :
    Tendsto (fun a : ℝ => finiteCost n t tau a) atTop
      (𝓝 ((1 + Afun n t / tau) * (tau + Bfun n t))) := by
  have hinv : Tendsto (fun a : ℝ => 1 / a) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hbase : Tendsto (fun a : ℝ => 1 + 1 / t + 1 / a) atTop (𝓝 (1 + 1 / t)) := by
    have hc : Tendsto (fun _ : ℝ => 1 + 1 / t) atTop (𝓝 (1 + 1 / t)) := tendsto_const_nhds
    simpa using hc.add hinv
  have hA : Tendsto (fun a : ℝ => (1 + 1 / t + 1 / a) ^ n) atTop
      (𝓝 (Afun n t)) := by
    simpa [Afun] using hbase.pow n
  have hcoef : Tendsto (fun a : ℝ => 1 + (1 + 1 / t + 1 / a) ^ n / tau) atTop
      (𝓝 (1 + Afun n t / tau)) := by
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact hc.add (hA.div_const tau)
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)
  have haInvPow : Tendsto (fun a : ℝ => 1 / (a ^ n)) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div, inv_pow, zero_pow hn0] using hinv.pow n
  have halpha : Tendsto (fun a : ℝ => alphaParam a) atTop (𝓝 1) := by
    simpa [alphaParam, div_eq_mul_inv] using tendsto_linear_frac 1 0
  have halphaInv : Tendsto (fun a : ℝ => 1 / (alphaParam a ^ n)) atTop (𝓝 1) := by
    have hone : (1 : ℝ) ^ n ≠ 0 := by simp
    simpa [one_div] using (halpha.pow n).inv₀ hone
  have hJ := tendsto_Jfull hn ht
  have htauC : Tendsto (fun _ : ℝ => tau) atTop (𝓝 tau) := tendsto_const_nhds
  have hsum := ((htauC.add haInvPow).add (halphaInv.mul hJ))
  have hprod := hcoef.mul hsum
  simpa [finiteCost, zero_pow hn0] using hprod

/-- If the finite-parameter cost inequality holds eventually in a, then the global cost bound holds. -/
theorem weakConstant_le_cost_of_finiteCost {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t)
    {tau : ℝ} (htau : 0 < tau)
    (hfin : ∀ᶠ a in atTop,
      weakConstant n ≤ ENNReal.ofReal (finiteCost n t tau a)) :
    weakConstant n ≤ ENNReal.ofReal ((1 + Afun n t / tau) * (tau + Bfun n t)) := by
  have hlim := tendsto_finiteCost hn ht htau
  have hlimE : Tendsto (fun a : ℝ => ENNReal.ofReal (finiteCost n t tau a)) atTop
      (𝓝 (ENNReal.ofReal ((1 + Afun n t / tau) * (tau + Bfun n t)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimE hfin

/-- The R77 global bound modulo the finite-parameter cost inequality for every τ. -/
theorem global_R77_from_finiteCosts {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t)
    (hfin : ∀ tau : ℝ, 0 < tau → ∀ᶠ a in atTop,
      weakConstant n ≤ ENNReal.ofReal (finiteCost n t tau a)) :
    weakConstant n ≤ ENNReal.ofReal (Ffun (Afun n t) (Bfun n t)) := by
  have hA : 0 < Afun n t := by
    unfold Afun
    positivity
  have hB := Bfun_pos hn ht
  apply weakConstant_le_F_of_cost_bound hA hB
  intro tau htau
  exact weakConstant_le_cost_of_finiteCost hn ht htau (hfin tau htau)

end CenteredCubeCovering
