import Mathlib
import TopLevel
import Covering
import Certificates

set_option maxHeartbeats 800000

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Interval

namespace CenteredCubeCovering

open Certificates

/-- The R77 parameters, in the same closed-cube side-length convention as the lower-bound project. -/
noncomputable def Afun (n : ℕ) (t : ℝ) : ℝ := (1 + 1 / t) ^ n

noncomputable def Bfun (n : ℕ) (t : ℝ) : ℝ :=
  1 - ((1 + 1 / t) / 2) ^ n + (n : ℝ) * Real.log t
    - ((n : ℝ) / 2) * ∫ ρ in (1 : ℝ)..t,
        (1 + 1 / (2 * t) - 1 / (2 * ρ)) ^ (n - 1) / ρ

noncomputable def Ffun (A B : ℝ) : ℝ := (Real.sqrt A + Real.sqrt B) ^ 2

/-- The dilation parameter α = a/(a+1). -/
noncomputable def alphaParam (a : ℝ) : ℝ := a / (a + 1)

/-- The corner base at scale a, before taking a → ∞. -/
noncomputable def ellA (a t ρ : ℝ) : ℝ :=
  (1 + ((a * (1 + 1 / t) - 1) / (a + 1)) - (a / (a + 1)) / ρ) / 2

/-- The exact identity used in the manuscript: the finite-a corner base is
    α times the limiting corner base. -/
lemma ellA_eq_alpha_mul_ell {a t ρ : ℝ} (ha : a + 1 ≠ 0) (ht : t ≠ 0) (hr : ρ ≠ 0) :
    ellA a t ρ = alphaParam a * (1 + 1 / (2 * t) - 1 / (2 * ρ)) := by
  unfold ellA alphaParam
  field_simp [ha, ht, hr]
  ring

/-- A linear fractional function tends to the ratio of leading coefficients. -/
lemma tendsto_linear_frac (c d : ℝ) :
    Tendsto (fun a : ℝ => (a * c + d) / (a + 1)) atTop (𝓝 c) := by
  have hden : Tendsto (fun a : ℝ => a + 1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hzero : Tendsto (fun a : ℝ => (d - c) / (a + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have heq : (fun a : ℝ => (a * c + d) / (a + 1)) =ᶠ[atTop]
      (fun a : ℝ => c + (d - c) / (a + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hne : a + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hc : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa using (hc.add hzero).congr' heq.symm

/-- Pointwise convergence of the finite-a corner base to the limiting corner base. -/
lemma tendsto_ellA {t ρ : ℝ} (ht : t ≠ 0) (hr : ρ ≠ 0) :
    Tendsto (fun a : ℝ => ellA a t ρ) atTop
      (𝓝 (1 + 1 / (2 * t) - 1 / (2 * ρ))) := by
  have hfrac : Tendsto (fun a : ℝ => (a * (1 + 1 / t) - 1) / (a + 1)) atTop
      (𝓝 (1 + 1 / t)) := by
    simpa [mul_comm, sub_eq_add_neg] using tendsto_linear_frac (1 + 1 / t) (-1)
  have halpha : Tendsto (fun a : ℝ => a / (a + 1)) atTop (𝓝 1) := by
    simpa using tendsto_linear_frac 1 0
  unfold ellA
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := (hone.add hfrac).sub (halpha.div_const ρ)
  have hlim2 := hlim.div_const 2
  convert hlim2 using 1
  · field_simp [ht, hr]
    ring

/-- Positivity of the R77 source mass B_n(t). -/
lemma Bfun_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) : 0 < Bfun n t := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let ell : ℝ → ℝ := fun ρ => 1 + 1 / (2 * t) - 1 / (2 * ρ)
  have hell_bounds : ∀ ρ ∈ Set.Icc (1 : ℝ) t, 0 < ell ρ ∧ ell ρ ≤ 1 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ.1
    have hinv_le : 1 / (2 * ρ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hρ.1]
    have hinv_ge : 1 / (2 * t) ≤ 1 / (2 * ρ) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t) (by positivity : (0 : ℝ) < 2 * ρ)]
      nlinarith [hρ.2]
    have hpos_inv : 0 < 1 / (2 * t) := by positivity
    constructor
    · dsimp [ell]
      linarith
    · dsimp [ell]
      linarith
  have hInt_nonneg : 0 ≤ ∫ ρ in (1 : ℝ)..t, ell ρ ^ (n - 1) / ρ := by
    apply intervalIntegral.integral_nonneg (le_of_lt ht)
    intro ρ hρ
    have hb := hell_bounds ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ.1
    have hpow : 0 ≤ ell ρ ^ (n - 1) := pow_nonneg (le_of_lt hb.1) _
    exact div_nonneg hpow (le_of_lt hρ0)
  have hmono : ∀ ρ ∈ Set.Icc (1 : ℝ) t, ell ρ ^ (n - 1) / ρ ≤ 1 / ρ := by
    intro ρ hρ
    have hb := hell_bounds ρ hρ
    have hp : ell ρ ^ (n - 1) ≤ 1 := pow_le_one₀ (le_of_lt hb.1) hb.2
    have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ.1
    exact (div_le_div_iff_of_pos_right hρ0).mpr (by simpa using hp)
  have hden1 : ∀ x ∈ Set.Icc (1 : ℝ) t, (2 : ℝ) * x ≠ 0 := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    positivity
  have hell_cont : ContinuousOn ell (Set.Icc (1 : ℝ) t) := by
    dsimp [ell]
    exact (continuousOn_const.add continuousOn_const).sub
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id) hden1)
  have hden0 : ∀ x ∈ Set.Icc (1 : ℝ) t, x ≠ 0 := by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hint1 : IntervalIntegrable (fun ρ : ℝ => ell ρ ^ (n - 1) / ρ) volume (1 : ℝ) t := by
    exact ((hell_cont.pow (n - 1)).div continuousOn_id hden0).intervalIntegrable_of_Icc (le_of_lt ht)
  have hint2 : IntervalIntegrable (fun ρ : ℝ => 1 / ρ) volume (1 : ℝ) t := by
    exact (continuousOn_const.div continuousOn_id hden0).intervalIntegrable_of_Icc (le_of_lt ht)
  have hInt_le : (∫ ρ in (1 : ℝ)..t, ell ρ ^ (n - 1) / ρ) ≤ Real.log t := by
    have hle := intervalIntegral.integral_mono_on (le_of_lt ht) hint1 hint2 hmono
    simpa [one_div, integral_inv_of_pos zero_lt_one ht0] using hle
  have hbase_lt : ((1 + 1 / t) / 2) ^ n < 1 := by
    have hb0 : 0 ≤ (1 + 1 / t) / 2 := by positivity
    have hb1 : (1 + 1 / t) / 2 < 1 := by
      field_simp [ht0.ne']
      linarith
    exact pow_lt_one₀ hb0 hb1 (by omega)
  have hlog : 0 < Real.log t := Real.log_pos ht
  unfold Bfun
  dsimp [ell] at hInt_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  nlinarith

/-- The global scalar step: a cost bound for every enlargement parameter implies the R77 bound. -/
theorem weakConstant_le_F_of_cost_bound {n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hcost : ∀ τ : ℝ, 0 < τ →
      weakConstant n ≤ ENNReal.ofReal ((1 + A / τ) * (τ + B))) :
    weakConstant n ≤ ENNReal.ofReal (Ffun A B) := by
  let τ : ℝ := Real.sqrt (A * B)
  have hτ : 0 < τ := Real.sqrt_pos.2 (mul_pos hA hB)
  have h := hcost τ hτ
  have hs : τ * τ = A * B := by
    dsimp [τ]
    nlinarith [Real.sq_sqrt (le_of_lt (mul_pos hA hB))]
  have hcost_eq : (1 + A / τ) * (τ + B) = Ffun A B := by
    change costR A B τ = Ffun A B
    rw [costR_at_balance A B τ hs hτ]
    dsimp [τ]
    rw [Real.sqrt_mul (le_of_lt hA) B]
    unfold Ffun
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hA), Real.sq_sqrt (le_of_lt hB)]
    ring
  exact h.trans_eq (by rw [hcost_eq])

/-- R77 global theorem modulo the finite-covering cost inequality supplied by the manuscript. -/
theorem global_R77 {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t)
    (hcost : ∀ τ : ℝ, 0 < τ →
      weakConstant n ≤ ENNReal.ofReal ((1 + Afun n t / τ) * (τ + Bfun n t))) :
    weakConstant n ≤ ENNReal.ofReal (Ffun (Afun n t) (Bfun n t)) := by
  have hA : 0 < Afun n t := by
    unfold Afun
    positivity
  have hB := Bfun_pos hn ht
  exact weakConstant_le_F_of_cost_bound hA hB hcost

/-- Seven-dimensional consequence, using the Lean-verified rational certificate. -/
theorem seven_dim_global
    (hcost : ∀ τ : ℝ, 0 < τ →
      weakConstant 7 ≤ ENNReal.ofReal ((1 + Afun 7 (t7 : ℝ) / τ) * (τ + Bfun 7 (t7 : ℝ))))
    (hB_le : Bfun 7 (t7 : ℝ) ≤ (BUpper7 : ℝ)) :
    weakConstant 7 ≤ ENNReal.ofReal (U7 : ℝ) := by
  have ht : (1 : ℝ) < (t7 : ℝ) := by
    norm_num [t7]
  have hglobal := global_R77 (n := 7) (by norm_num) ht hcost
  have hAeq : Afun 7 (t7 : ℝ) = (A7 : ℝ) := by
    norm_num [Afun, A7, t7]
  have hFlt : Ffun (Afun 7 (t7 : ℝ)) (Bfun 7 (t7 : ℝ)) < (U7 : ℝ) := by
    have h := seven_dim_sqrt (Bfun 7 (t7 : ℝ))
      (Bfun_pos (n := 7) (by norm_num) ht) hB_le
    simpa [Ffun, hAeq] using h
  exact hglobal.trans (ENNReal.ofReal_le_ofReal (le_of_lt hFlt))

end CenteredCubeCovering
