import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open Filter Topology
namespace CenteredCubeCover

theorem eventual_half_scale_bound :
    ∀ᶠ n : ℕ in atTop,
      1 < (n : ℝ) / 2 ∧
      (Real.sqrt ((1 + 1 / ((n : ℝ) / 2)) ^ n) +
        Real.sqrt (1 + (n : ℝ) * Real.log ((n : ℝ) / 2))) ^ 2 <
          (n : ℝ) * Real.log (n : ℝ) := by
  let E : ℝ := Real.exp 2
  let d : ℝ := Real.log 2
  have he : 0 < E := Real.exp_pos _
  have hd : 0 < d := Real.log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
    simpa only [add_div, one_div, zero_add] using
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).add hlog)
  have hsmall := (hlim.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually
    (gt_mem_nhds (show 0 < d ^ 2 / (16 * E) by positivity))
  have hbig : ∀ᶠ n : ℕ in atTop, max 2 (2 * (E + 1) / d) < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_gt_atTop _
  filter_upwards [hsmall, hbig] with n hs hb
  let x : ℝ := n
  have hx2 : 2 < x := lt_of_le_of_lt (le_max_left _ _) hb
  have hx : 0 < x := by linarith
  have ht : 1 < x / 2 := by linarith
  have hlinear : E + 1 < x * d / 2 := by
    have h := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hb)
    linarith
  refine ⟨ht, ?_⟩
  let A : ℝ := (1 + 1 / (x / 2)) ^ n
  let B : ℝ := 1 + x * Real.log (x / 2)
  change (Real.sqrt A + Real.sqrt B) ^ 2 < x * Real.log x
  have hp : 0 < 1 + 1 / (x / 2) := by positivity
  have ha : 0 ≤ A := pow_nonneg hp.le _
  have hA : A ≤ E := by
    have h := Real.log_le_sub_one_of_pos hp
    have hmul : x * Real.log (1 + 1 / (x / 2)) ≤ 2 := by
      calc
        _ ≤ x * (1 + 1 / (x / 2) - 1) := mul_le_mul_of_nonneg_left h hx.le
        _ = 2 := by field_simp <;> ring
    have h := Real.exp_le_exp.mpr hmul
    rw [show x = (n : ℝ) by rfl, Real.exp_nat_mul, Real.exp_log hp] at h
    exact h
  have hB : 0 ≤ B := by
    have := Real.log_pos ht
    dsimp [B]
    positivity
  have hBeq : B = 1 + x * (Real.log x - d) := by
    rw [show B = 1 + x * Real.log (x / 2) by rfl, Real.log_div hx.ne' (by norm_num)]
  change (1 + Real.log x) / x < d ^ 2 / (16 * E) at hs
  have hS : x * (1 + Real.log x) < x ^ 2 * (d ^ 2 / (16 * E)) := by
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hx).mp hs) hx
    convert h using 1 <;> ring
  have hB_le : B ≤ x * (1 + Real.log x) := by
    rw [hBeq]
    nlinarith [mul_nonneg hx.le hd.le]
  have hsq : 4 * E * B < (x * d / 2) ^ 2 := by
    have h := mul_lt_mul_of_pos_left (hB_le.trans_lt hS) (show 0 < 4 * E by positivity)
    convert h using 1
    field_simp
    <;> ring
  have hcross_le : 4 * A * B ≤ 4 * E * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hB
  have hsA := Real.sq_sqrt ha
  have hsB := Real.sq_sqrt hB
  have hp_sq : (2 * Real.sqrt A * Real.sqrt B) ^ 2 = 4 * A * B := by
    rw [mul_pow, mul_pow, hsA, hsB]
    ring
  have hcross : 2 * Real.sqrt A * Real.sqrt B < x * d / 2 := by
    have h := hcross_le.trans_lt hsq
    rw [← hp_sq] at h
    by_contra! hc
    have hz : 0 ≤ x * d / 2 := by positivity
    exact (not_le_of_gt h) (pow_le_pow_left₀ hz hc _)
  nlinarith [hBeq]
#print axioms eventual_half_scale_bound
end CenteredCubeCover
