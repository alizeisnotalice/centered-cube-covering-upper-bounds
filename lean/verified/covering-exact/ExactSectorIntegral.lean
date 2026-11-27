import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory
open scoped ENNReal Interval BigOperators

namespace CenteredCubeCovering

private def sectorBox {k : ℕ} (c α ρ : ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun _ => Ioo (α-c*ρ) ρ)

private def sectorProduct {k : ℕ} (c α t : ℝ) : Set (ℝ × (Fin k → ℝ)) :=
  {p | p.1 ∈ Ioo 1 t ∧ p.2 ∈ sectorBox c α p.1}

private theorem sectorBox_measurable {k : ℕ} (c α ρ : ℝ) :
    MeasurableSet (sectorBox (k := k) c α ρ) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

private theorem sectorProduct_measurable {k : ℕ} (c α t : ℝ) :
    MeasurableSet (sectorProduct (k := k) c α t) := by
  simp only [sectorProduct, sectorBox, mem_pi, mem_univ, forall_const]
  change MeasurableSet {p : ℝ × (Fin k → ℝ) |
    p.1 ∈ Ioo 1 t ∧ ∀ j : Fin k, p.2 j ∈ Ioo (α-c*p.1) p.1}
  change MeasurableSet (Prod.fst ⁻¹' (Ioo (1:ℝ) t) ∩ {p : ℝ × (Fin k → ℝ) |
    ∀ j : Fin k, p.2 j ∈ Ioo (α-c*p.1) p.1})
  apply MeasurableSet.inter (measurable_fst measurableSet_Ioo)
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h1 : Measurable (fun p : ℝ × (Fin k → ℝ) => α-c*p.1) := by fun_prop
  have h2 : Measurable (fun p : ℝ × (Fin k → ℝ) => p.2 j) := (measurable_pi_apply j).comp measurable_snd
  have h3 : Measurable (fun p : ℝ × (Fin k → ℝ) => p.1) := measurable_fst
  exact (measurableSet_lt h1 h2).inter (measurableSet_lt h2 h3)

private theorem sectorProduct_integral {k : ℕ} (c α t : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ p in sectorProduct (k := k) c α t, f p.1 ∂(volume.prod volume)) =
      ∫⁻ ρ in Ioo 1 t, f ρ * (ENNReal.ofReal ((1+c)*ρ-α))^k := by
  have hm : Measurable (fun p : ℝ × (Fin k → ℝ) => f p.1) := hf.comp measurable_fst
  rw [← lintegral_indicator (sectorProduct_measurable c α t), lintegral_prod _
    ((hm.indicator (sectorProduct_measurable c α t)).aemeasurable),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr (fun ρ => ?_)
  by_cases hρ : ρ ∈ Ioo 1 t
  · rw [indicator_of_mem hρ]
    trans ∫⁻ y : Fin k → ℝ, (sectorBox c α ρ).indicator (fun _ => f ρ) y
    · refine lintegral_congr (fun y => ?_)
      by_cases hy : y ∈ sectorBox c α ρ
      · rw [indicator_of_mem hy, indicator_of_mem (show (ρ,y) ∈ sectorProduct c α t from ⟨hρ,hy⟩)]
      · rw [indicator_of_notMem hy, indicator_of_notMem
          (show (ρ,y) ∉ sectorProduct c α t from fun h => hy h.2)]
    rw [lintegral_indicator_const (sectorBox_measurable c α ρ), sectorBox, volume_pi_pi]
    simp [Real.volume_Ioo, show ρ - (α - c * ρ) = (1+c)*ρ-α by ring]
  · rw [indicator_of_notMem hρ]
    trans ∫⁻ _y : Fin k → ℝ, 0
    · exact lintegral_congr (fun y => indicator_of_notMem (show (ρ,y) ∉ sectorProduct c α t from fun h => hρ h.1) _)
    · simp

private theorem sectorScalar {k : ℕ} {c α t : ℝ} (hc : 1 < c)
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 1 < t) :
    (∫⁻ ρ in Ioo 1 t, ENNReal.ofReal (((ρ ^ (k+1))⁻¹) : ℝ) *
      ENNReal.ofReal ((1+c)*ρ-α)^k) =
    ENNReal.ofReal ((2:ℝ)^k * ∫ ρ in 1..t, (((1+c-α/ρ)/2)^k / ρ)) := by
  have hρ {ρ : ℝ} (hp : ρ ∈ Icc 1 t) : 0 < ρ := zero_lt_one.trans_le hp.1
  have ha {ρ : ℝ} (hp : ρ ∈ Icc 1 t) : 0 ≤ (1+c)*ρ-α := by
    nlinarith [mul_nonneg (show 0 ≤ c from by linarith) (show 0 ≤ ρ-1 from by linarith [hp.1]), hp.1]
  have he {ρ : ℝ} (hp : ρ ∈ Icc 1 t) :
      ((ρ ^ (k+1))⁻¹) * ((1+c)*ρ-α)^k = (2:ℝ)^k * (((1+c-α/ρ)/2)^k / ρ) := by
    rw [← mul_div_assoc, ← mul_pow, show 2 * ((1+c-α/ρ)/2) = 1+c-α/ρ by ring]
    have hz := (hρ hp).ne'
    have hid : 1+c-α/ρ = ((1+c)*ρ-α)/ρ := by field_simp
    rw [hid, div_pow, pow_succ]
    field_simp
  have hcont : ContinuousOn (fun ρ : ℝ => ((1+c-α/ρ)/2)^k / ρ) (Icc 1 t) := by
    apply ContinuousOn.div _ continuousOn_id (fun ρ hp => (hρ hp).ne')
    apply ContinuousOn.pow _ _
    apply ContinuousOn.div_const
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun ρ hp => (hρ hp).ne'))
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) ht.le
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le,
    ← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hp
    have hp' : ρ ∈ Icc 1 t := ⟨hp.1.le,hp.2.le⟩
    rw [← ENNReal.ofReal_pow (ha hp'), ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (hρ hp').le _)), he hp']
  · rw [Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc]
    exact hint.1.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hp
    have hp' : ρ ∈ Icc 1 t := ⟨hp.1.le,hp.2.le⟩
    rw [← he hp']
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (hρ hp').le _)) (pow_nonneg (ha hp') _)

end CenteredCubeCovering

namespace CenteredCubeCovering

private def sectorSet {k : ℕ} (c α t : ℝ) (i : Fin (k+1)) : Set (Fin (k+1) → ℝ) :=
  {z | z i ∈ Ioo 1 t ∧ ∀ j : Fin k, z (i.succAbove j) ∈ Ioo (α-c*(z i)) (z i)}

theorem positiveSectorIntegral_core {k : ℕ} {c α t : ℝ} (i : Fin (k+1))
    (hc : 1 < c) (hα₀ : 0 < α) (hα₁ : α < 1) (hmargin : (c-1)*t < α)
    (ht : 1 < t) :
    (∫⁻ z in sectorSet c α t i, ENNReal.ofReal ((((max 1 ‖z‖)^(k+1))⁻¹) : ℝ)) =
      ENNReal.ofReal ((2:ℝ)^k * ∫ ρ in 1..t, (((1+c-α/ρ)/2)^k / ρ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hs : sectorSet c α t i = e ⁻¹' sectorProduct c α t := by
    ext z
    change (_ ∧ _) ↔ ((z i ∈ Ioo 1 t) ∧ (fun j => z (i.succAbove j)) ∈ sectorBox c α (z i))
    simp [sectorBox]
  have hm : MeasurableSet (sectorSet c α t i) := hs ▸ (e.measurable (sectorProduct_measurable c α t))
  have hn (z) (hz : z ∈ sectorSet c α t i) : ‖z‖ = z i := by
    have hi : z i ∈ Ioo 1 t := hz.1
    have hpos : 0 < z i := zero_lt_one.trans hi.1
    have hc' : 0 < c - 1 := sub_pos.mpr hc
    have hb : (c-1)*z i < α := (mul_lt_mul_of_pos_left hi.2 hc').trans hmargin
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hpos.le]
      intro j
      refine i.succAboveCases ?_ (fun l => ?_) j
      · rw [Real.norm_eq_abs, abs_of_pos hpos]
      · have hl := hz.2 l
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hl.1], hl.2.le⟩
    · have hh := norm_le_pi_norm z i
      simpa [Real.norm_eq_abs, abs_of_pos hpos] using hh
  let f : ℝ → ℝ≥0∞ := fun ρ => ENNReal.ofReal ((ρ^(k+1))⁻¹)
  have hf : Measurable f := by dsimp [f]; fun_prop
  calc
    _ = ∫⁻ z in sectorSet c α t i, f (z i) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      rw [hn z hz, max_eq_right hz.1.1.le]
    _ = ∫⁻ p in sectorProduct (k := k) c α t, f p.1 ∂(volume.prod volume) := by
      rw [← lintegral_indicator hm, ← lintegral_indicator (sectorProduct_measurable c α t)]
      have hp := he.lintegral_map_equiv ((sectorProduct (k := k) c α t).indicator (fun p => f p.1))
      rw [hp]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ sectorSet c α t i
      · have hz' : e z ∈ sectorProduct c α t := by rwa [hs] at hz
        rw [indicator_of_mem hz, indicator_of_mem hz']
        rfl
      · have hz' : e z ∉ sectorProduct c α t := by rwa [hs] at hz
        rw [indicator_of_notMem hz, indicator_of_notMem hz']
    _ = _ := (sectorProduct_integral c α t f hf).trans (sectorScalar hc hα₀ hα₁ ht)

#print axioms positiveSectorIntegral_core

end CenteredCubeCovering
