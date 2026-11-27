import CrudeFinite
import ScalarEndgame

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace CenteredCubeCovering

theorem weak_constant_le_crude_limit {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 1 < t) :
    weakConstant n ≤ ENNReal.ofReal
      ((Real.sqrt ((1+1/t)^n) + Real.sqrt (crudeB n t))^2) := by
  let A : ℝ := (1+1/t)^n
  let B : ℝ := crudeB n t
  have ht' : 0 < t := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by
    have := Real.log_pos ht
    dsimp [B, crudeB]
    positivity
  let tau := Real.sqrt (A*B)
  have htau : 0 < tau := Real.sqrt_pos_of_pos (mul_pos hA hB)
  let G : ℝ → ℝ := fun a =>
    (1+(((a*(1+1/t)+1)/a)^n)/tau) * (tau+(a^n)⁻¹+((a+1)/a)^n*B)
  have hEq : ∀ a : ℝ, 1 < a → crudeK n a t tau = ENNReal.ofReal (G a) := by
    intro a ha
    have ha' : 0 < a := by linarith
    unfold G crudeK
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos htau, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add htau.le (by positivity), ENNReal.ofReal_inv_of_pos (pow_pos ha' n),
      ENNReal.ofReal_pow ha'.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
  have hinv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hone : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hconst : Tendsto (fun _ : ℝ => (1+1/t : ℝ)) atTop (𝓝 (1+1/t)) := tendsto_const_nhds
  have hF : Tendsto (fun a : ℝ => (a*(1+1/t)+1)/a) atTop (𝓝 (1+1/t)) := by
    refine (by simpa only [add_zero] using hconst.add hinv :
      Tendsto (fun a : ℝ => (1+1/t)+a⁻¹) atTop (𝓝 (1+1/t))).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    have hn : a ≠ 0 := by linarith
    field_simp
  have hJ : Tendsto (fun a : ℝ => (a+1)/a) atTop (𝓝 1) := by
    refine (by simpa only [add_zero] using hone.add hinv :
      Tendsto (fun a : ℝ => 1+a⁻¹) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    have hn : a ≠ 0 := by linarith
    field_simp
  have hP : Tendsto (fun a : ℝ => (a^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow hn] using hinv.pow n
  have htauC : Tendsto (fun _ : ℝ => tau) atTop (𝓝 tau) := tendsto_const_nhds
  have hBC : Tendsto (fun _ : ℝ => B) atTop (𝓝 B) := tendsto_const_nhds
  have hLim : Tendsto G atTop (𝓝 ((1+A/tau)*(tau+B))) := by
    simpa only [G, A, one_pow, add_zero, one_mul] using
      (hone.add ((hF.pow n).div_const tau)).mul
        ((htauC.add hP).add ((hJ.pow n).mul hBC))
  have hLim' : Tendsto (fun a => ENNReal.ofReal (G a)) atTop
      (𝓝 (ENNReal.ofReal ((1+A/tau)*(tau+B)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hLim
  have hLe : weakConstant n ≤ ENNReal.ofReal ((1+A/tau)*(tau+B)) := by
    apply ge_of_tendsto hLim'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
    rw [← hEq a ha]
    exact weakConstant_le_of_finiteCoverBound_unconditional_levels ha
      (crude_finite_bound hn ha ht htau)
  have hTau : tau = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA.le B
  have hAs := Real.sq_sqrt hA.le
  have hBs := Real.sq_sqrt hB.le
  have htEq : (1+A/tau)*(tau+B) = (Real.sqrt A + Real.sqrt B)^2 := by
    field_simp [htau.ne']
    rw [hTau]
    calc
      _ = (Real.sqrt A * Real.sqrt B + (Real.sqrt A)^2) *
          (Real.sqrt A * Real.sqrt B + (Real.sqrt B)^2) := by rw [hAs, hBs]
      _ = _ := by ring
  rw [htEq] at hLe
  exact hLe

/-- Full continuous maximal constant, all sufficiently large integer dimensions. -/
theorem eventual_strict_centered_cube_bound :
    ∀ᶠ n : ℕ in atTop,
      weakConstant n < ENNReal.ofReal ((n:ℝ)*Real.log (n:ℝ)) := by
  filter_upwards [CenteredCubeCover.eventual_half_scale_bound] with n hn
  have hn' : n ≠ 0 := by
    intro h; have H := hn.1; norm_num [h] at H
  have H := weak_constant_le_crude_limit hn' hn.1
  refine H.trans_lt ?_
  apply (ENNReal.ofReal_lt_ofReal_iff ?_).mpr
  · exact hn.2
  · have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn'
    have hg : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith [hn.1])
    positivity

/-- Equivalent quantifier form, with no restriction on the sufficiently large integers. -/
theorem exists_threshold_strict_centered_cube_bound :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      weakConstant n < ENNReal.ofReal ((n:ℝ)*Real.log (n:ℝ)) :=
  Filter.eventually_atTop.mp eventual_strict_centered_cube_bound

#print axioms weak_constant_le_crude_limit
#print axioms eventual_strict_centered_cube_bound
#print axioms exists_threshold_strict_centered_cube_bound

end CenteredCubeCovering
