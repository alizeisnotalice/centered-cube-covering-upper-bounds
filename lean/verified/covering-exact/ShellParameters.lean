import ExactShellBound
import ExactSectorIntegral
import FiniteLimit

open Set MeasureTheory
open scoped ENNReal Interval
namespace CenteredCubeCovering

noncomputable def shellC (a t : ℝ) : ℝ := (a*(1+1/t)-1)/(a+1)

theorem exact_shell_parameters {k : ℕ} {a t : ℝ} (ht : 1 < t) (ha : 2*t < a)
    (u : Space (k+1)) (hu : ‖u‖ ≤ alphaParam a) :
    0 ≤ Jfull (k+1) t a ∧
    (∫⁻ z in uncapturedRegion t (shellC a t) u,
       (ENNReal.ofReal (max 1 ‖z‖)^(k+1))⁻¹ ∂volume) ≤
      ENNReal.ofReal (2^(k+1) * Jfull (k+1) t a) := by
  have ht' : 0 < t := by linarith
  have ha' : 0 < a := by linarith
  have hd : 0 < a+1 := by positivity
  have hα : 0 < alphaParam a := by unfold alphaParam; positivity
  have hα' : alphaParam a < 1 := by
    unfold alphaParam
    rw [div_lt_iff₀ hd, one_mul]
    linarith
  have hcEq : shellC a t - 1 = (a/t-2)/(a+1) := by
    unfold shellC
    field_simp
    <;> ring
  have hc : 1 < shellC a t := by
    suffices 0 < shellC a t - 1 by linarith
    rw [hcEq]
    apply div_pos _ hd
    rw [sub_pos, lt_div_iff₀ ht']
    exact ha
  have hm : (shellC a t - 1)*t < alphaParam a := by
    rw [hcEq]
    unfold alphaParam
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hd]
    have HH : a/t*t = a := div_mul_cancel₀ _ ht'.ne'
    rw [sub_mul, HH]
    linarith
  have hJ : shellCost k t (shellC a t) (alphaParam a) = Jfull (k+1) t a := by
    unfold shellCost Jfull sectorMoment Ja ellA shellC alphaParam
    simp
  have H := exact_shell_bound_of_sectors ht hc hα hα' hm u hu
    (fun i => by
      unfold sectorMoment
      exact positiveSectorIntegral_core i hc hα hα' hm ht)
  rw [hJ] at H
  simpa only [radial_ofReal] using H

#print axioms exact_shell_parameters

end CenteredCubeCovering
