import CubeNormalization

open Set MeasureTheory
open scoped ENNReal Interval

namespace CenteredCubeCovering

noncomputable def radialReal {n : ℕ} (z : Space n) : ℝ :=
  ((max 1 ‖z‖) ^ n)⁻¹

theorem radialReal_nonneg {n : ℕ} (z : Space n) : 0 ≤ radialReal z := by
  unfold radialReal
  positivity

theorem radialReal_le_one {n : ℕ} (z : Space n) : radialReal z ≤ 1 := by
  unfold radialReal
  have h : (1:ℝ) ≤ (max 1 ‖z‖)^n := one_le_pow₀ (le_max_left _ _)
  exact inv_le_one_of_one_le₀ h

theorem radial_ofReal {n : ℕ} (z : Space n) :
    ENNReal.ofReal (radialReal z) = (ENNReal.ofReal (max 1 ‖z‖) ^ n)⁻¹ := by
  unfold radialReal
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]

theorem radial_measurable {n : ℕ} : Measurable (radialReal : Space n → ℝ) := by
  unfold radialReal
  fun_prop

theorem le_radial_threshold_norm {n : ℕ} (hn : n ≠ 0) {z : Space n}
    {u : ℝ} (hu : 0 < u) (hz : u ≤ radialReal z) :
    ‖z‖ ≤ (u⁻¹) ^ ((n : ℝ)⁻¹) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp : 0 < max 1 ‖z‖ ^ n := by positivity
  have hpow : (max 1 ‖z‖)^n ≤ u⁻¹ := by
    have h : u ≤ ((max 1 ‖z‖)^n)⁻¹ := hz
    rw [le_inv_comm₀ hu hp] at h
    exact h
  have hh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (max 1 ‖z‖)^n)
    hpow (inv_nonneg.mpr hn'.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ max 1 ‖z‖),
      mul_inv_cancel₀ hn'.ne', Real.rpow_one] at hh
  exact (le_max_right 1 ‖z‖).trans hh

theorem measureReal_radial_tail_le {n : ℕ} (hn : n ≠ 0)
    {t u : ℝ} (hu : 0 < u) :
    ((volume : Measure (Space n)).restrict {z | ‖z‖ < t}).real
      {z | u ≤ radialReal z} ≤ 2^n/u := by
  let r := (u⁻¹) ^ ((n : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hu) _
  have hS : MeasurableSet {z : Space n | u ≤ radialReal z} :=
    measurableSet_le measurable_const (radial_measurable (n:=n))
  have hlt : {z : Space n | u ≤ radialReal z} ⊆ cube 0 (2*r) := by
    intro z hz
    have hnz := le_radial_threshold_norm hn hu hz
    have H : dist z 0 ≤ r := by simpa [dist_eq_norm] using hnz
    have hc := (dist_pi_le_iff hr.le).mp H
    constructor <;> intro i
    · have hi := hc i
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] at hi
      change 0 - 2*r/2 ≤ z i
      linarith [hi.1]
    · have hi := hc i
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] at hi
      change z i ≤ 0 + 2*r/2
      linarith [hi.2]
  have H : ((volume : Measure (Space n)).restrict {z | ‖z‖ < t})
      {z | u ≤ radialReal z} ≤ ENNReal.ofReal (2*r)^n := by
    rw [Measure.restrict_apply hS]
    have H0 : (volume : Measure (Space n)) {z : Space n | u ≤ radialReal z} ≤
        volume (cube (0 : Space n) (2*r)) := measure_mono hlt
    rw [volume_cube] at H0
    exact (measure_mono inter_subset_left).trans H0
  have HF : ENNReal.ofReal (2*r)^n ≠ ∞ := by finiteness
  refine (ENNReal.toReal_mono HF H).trans_eq ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), mul_pow]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh : r ^ n = u⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hu.le),
        inv_mul_cancel₀ hn'.ne', Real.rpow_one]
  rw [hh, div_eq_mul_inv]


/-- The cutoff-free radial envelope. Its logarithmic coefficient is exact;
    no need to formalize the paper's sharper subtractions. -/
theorem radial_lintegral_bound {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : 1 < t) :
    (∫⁻ z in {z : Space n | ‖z‖ < t}, (ENNReal.ofReal (max 1 ‖z‖) ^ n)⁻¹ ∂volume)
      ≤ ENNReal.ofReal (2^n * (1 + (n:ℝ)*Real.log t)) := by
  let D : Set (Space n) := {z | ‖z‖ < t}
  let μ : Measure (Space n) := volume.restrict D
  have ht' : 0 < t := by linarith
  have hD : D = openCube 0 (2*t) := by
    ext z
    simp [D, mem_openCube_radius_iff ht']
  have hμ : μ Set.univ = ENNReal.ofReal (2*t)^n := by
    simp [μ, hD, volume_openCube]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; finiteness⟩
  have hf : Integrable (radialReal : Space n → ℝ) μ := by
    apply Integrable.of_bound radial_measurable.aestronglyMeasurable 1
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialReal_nonneg z)]
      exact radialReal_le_one z)
  have htail := hf.integral_eq_integral_Ioc_meas_le
    (ae_of_all _ radialReal_nonneg) (M := 1) (ae_of_all _ radialReal_le_one)
  let F : ℝ → ℝ := fun u => μ.real {z | u ≤ radialReal z}
  have hF : Antitone F := by
    intro u v huv
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    exact measure_mono (fun _ h => huv.trans h)
  have hFbound (u : ℝ) : F u ≤ (2*t)^n := by
    unfold F
    have H : μ {z | u ≤ radialReal z} ≤ ENNReal.ofReal (2*t)^n := by
      rw [← hμ]
      exact measure_mono (subset_univ _)
    have hh := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (2*t)^n ≠ ⊤) H
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*t)] at hh
    exact hh
  have hFb (u : ℝ) : ‖F u‖ ≤ (2*t)^n := by
    have hnon : 0 ≤ F u := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    exact hFbound u
  let q : ℝ := (t^n)⁻¹
  have hq : 0 < q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht.le)
  have hFInt (l r : ℝ) : IntervalIntegrable F volume l r := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure (volume.restrict (uIoc l r)) := by unfold uIoc; infer_instance
    exact Integrable.of_bound hF.measurable.aestronglyMeasurable _ (ae_of_all _ hFb)
  have hsmall : (∫ u in (0:ℝ)..q, F u) ≤ (2*t)^n*q := by
    have h := intervalIntegral.integral_mono_on hq.le (hFInt 0 q)
      (intervalIntegrable_const (c := (2*t)^n)) (fun u _ => hFbound u)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hden (u : ℝ) (hu : u ∈ Icc q 1) : u ≠ 0 := (hq.trans_le hu.1).ne'
  have hcont : ContinuousOn (fun u : ℝ => (2:ℝ)^n/u) (Icc q 1) :=
    continuousOn_const.div continuousOn_id hden
  have hbig : (∫ u in q..(1:ℝ), F u) ≤ (2:ℝ)^n * (-Real.log q) := by
    have h := intervalIntegral.integral_mono_on hq1 (hFInt q 1)
      (hcont.intervalIntegrable_of_Icc hq1) (fun u hu =>
        measureReal_radial_tail_le hn (t:=t) (hq.trans_le hu.1))
    convert h using 1
    rw [show (fun u : ℝ => (2:ℝ)^n / u) = fun u => (2:ℝ)^n * u⁻¹ by
      funext u; rw [div_eq_mul_inv], intervalIntegral.integral_const_mul,
      integral_inv_of_pos hq zero_lt_one]
    simp
  have hqlog : -Real.log q = (n:ℝ)*Real.log t := by simp [q, Real.log_pow]
  have hqval : (2*t)^n*q = (2:ℝ)^n := by
    dsimp [q]
    rw [mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht'.ne'), mul_one]
  have hmain : (∫ z, radialReal z ∂μ) ≤ (2:ℝ)^n * (1+(n:ℝ)*Real.log t) := by
    rw [htail]
    change (∫ u in Ioc (0:ℝ) 1, F u) ≤ _
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hFInt 0 q) (hFInt q 1)]
    rw [hqval] at hsmall
    rw [hqlog] at hbig
    rw [mul_add, mul_one]
    exact add_le_add hsmall hbig
  simp_rw [← radial_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ radialReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal hmain

#print axioms measureReal_radial_tail_le
#print axioms radial_lintegral_bound

end CenteredCubeCovering
