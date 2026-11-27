import Definitions

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

/-- An uncaptured source in the normalized load calculation must have
    radius less than the manuscript parameter t. -/
theorem uncaptured_source_radius_lt {n : ℕ} {y₀ y₁ : Space n} {a t r : ℝ}
    (ha : 0 < a) (ht : 0 < t)
    (h₀ : ‖y₀‖ < a) (h₁ : ‖y₁‖ < a * r)
    (huncap : a * (1 + 1 / t) * r ≤ ‖y₀ - y₁‖) :
    r < t := by
  by_contra! htr
  have hone : (1 : ℝ) ≤ r / t := (le_div_iff₀ ht).2 (by simpa using htr)
  have hmul : a ≤ a * (r / t) := by
    simpa using mul_le_mul_of_nonneg_left hone ha.le
  have hup : ‖y₀ - y₁‖ < a + a * r :=
    (norm_sub_le _ _).trans_lt (add_lt_add h₀ h₁)
  have hbudget : a + a * r ≤ a * (1 + 1 / t) * r := by
    rw [div_eq_mul_inv] at hmul
    simp_rw [one_div]
    linarith only [hmul, show a * (1 + t⁻¹) * r = a * r + a * (r * t⁻¹) by ring]
  exact (not_lt_of_ge hbudget) (huncap.trans_lt hup)

/-- Pointwise localization from the uncaptured increment to the integration
    region H: after scaling, the radial weight max(1,‖z‖) is at most the
    source radius, the point lies strictly below t, and it meets the cutoff. -/
theorem uncaptured_point_in_cut_region {n : ℕ}
    {y₀ y₁ y : Space n} {a b t r c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hcdef : c = (b - 1) / (a + 1))
    (hr₁ : 1 ≤ r) (hrt : r < t)
    (h₁ : ‖y₁‖ < a * r) (hy : ‖y - y₁‖ < r)
    (huncap : b * r ≤ ‖y₀ - y₁‖) :
    let u := (a + 1)⁻¹ • y₀
    let z := (a + 1)⁻¹ • y
    max 1 ‖z‖ ≤ r ∧ ‖z‖ < t ∧ c * max 1 ‖z‖ < ‖u - z‖ := by
  have hd : 0 < a + 1 := by positivity
  have hy' : ‖y‖ < (a + 1) * r := by
    calc
      ‖y‖ = ‖(y - y₁) + y₁‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₁‖ + ‖y₁‖ := norm_add_le _ _
      _ < r + a * r := add_lt_add hy h₁
      _ = (a + 1) * r := by ring
  have hz : ‖(a + 1)⁻¹ • y‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hd).2 (by simpa [mul_comm] using hy')
  have hmax : max 1 ‖(a + 1)⁻¹ • y‖ ≤ r := max_le hr₁ hz.le
  refine ⟨hmax, hz.trans hrt, ?_⟩
  have hlower : (b - 1) * r < ‖y₀ - y‖ := by
    have htriangle : ‖y₀ - y₁‖ ≤ ‖y₀ - y‖ + ‖y - y₁‖ := by
      rw [show y₀ - y₁ = (y₀ - y) + (y - y₁) by abel]
      exact norm_add_le _ _
    linarith only [huncap, htriangle, hy, show (b - 1) * r = b * r - r by ring]
  have hscaled : c * r < ‖(a + 1)⁻¹ • y₀ - (a + 1)⁻¹ • y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
      ← div_eq_inv_mul, hcdef, div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right hd).2 hlower
  exact (mul_le_mul_of_nonneg_left hmax hc).trans_lt hscaled

#print axioms uncaptured_source_radius_lt
#print axioms uncaptured_point_in_cut_region

end CenteredCubeCovering
