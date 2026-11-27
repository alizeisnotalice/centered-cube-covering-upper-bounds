import ExactShellGeometry

open Set MeasureTheory
open scoped ENNReal
namespace CenteredCubeCovering

noncomputable def signReflect {n : ℕ} (u z : Space n) : Space n :=
  fun i => if 0 ≤ u i then z i else -z i

theorem signReflect_mpres {n : ℕ} (u : Space n) :
    MeasurePreserving (signReflect u) := by
  refine volume_preserving_pi (f := fun i (v : ℝ) => if 0 ≤ u i then v else -v) ?_
  intro i
  by_cases h : 0 ≤ u i
  · simp only [ite_eq_left h]
    change MeasurePreserving (id : ℝ → ℝ)
    exact MeasurePreserving.id _
  · simpa [h] using (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem signReflect_center {n : ℕ} (u : Space n) (i : Fin n) :
    signReflect u u i = |u i| := by
  unfold signReflect
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]

theorem signReflect_abs {n : ℕ} (u z : Space n) (i : Fin n) :
    |signReflect u z i| = |z i| := by
  simp only [signReflect]
  split_ifs <;> simp [abs_neg]

theorem signReflect_norm {n : ℕ} (u z : Space n) :
    ‖signReflect u z‖ = ‖z‖ := by
  apply le_antisymm
  · apply (norm_le_iff_abs (norm_nonneg z)).mpr
    intro i
    rw [signReflect_abs]
    exact norm_coord_le _ i
  · apply (norm_le_iff_abs (norm_nonneg (signReflect u z))).mpr
    intro i
    rw [← signReflect_abs u z i]
    exact norm_coord_le _ i

theorem signReflect_sub {n : ℕ} (u x y : Space n) :
    signReflect u (x-y) = signReflect u x - signReflect u y := by
  ext i
  simp only [signReflect, Pi.sub_apply]
  split_ifs <;> ring

theorem measurable_uncapturedRegion {n : ℕ} (t c : ℝ) (u : Space n) :
    MeasurableSet (uncapturedRegion t c u) := by
  change MeasurableSet ({z : Space n | ‖z‖ < t} ∩
    {z : Space n | c * max 1 ‖z‖ ≤ ‖u-z‖})
  apply MeasurableSet.inter
  · apply measurableSet_lt <;> fun_prop
  · apply measurableSet_le <;> fun_prop

theorem reflect_uncaptured_lintegral {n : ℕ} (t c : ℝ) (u : Space n) :
    (∫⁻ z in uncapturedRegion t c u, ENNReal.ofReal (radialReal z) ∂volume) =
    (∫⁻ z in uncapturedRegion t c (signReflect u u), ENNReal.ofReal (radialReal z) ∂volume) := by
  let S := uncapturedRegion t c (signReflect u u)
  let f : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal (radialReal z)
  have hS : MeasurableSet S := measurable_uncapturedRegion _ _ _
  have hf : Measurable f := radial_measurable.ennreal_ofReal
  have hS' : MeasurableSet (uncapturedRegion t c u) := measurable_uncapturedRegion _ _ _
  rw [← lintegral_indicator hS', ← lintegral_indicator hS]
  rw [← (signReflect_mpres u).lintegral_comp (hf.indicator hS)]
  apply lintegral_congr
  intro z
  have hmem : signReflect u z ∈ S ↔ z ∈ uncapturedRegion t c u := by
    change (‖signReflect u z‖ < t ∧ _ ≤ ‖signReflect u u-signReflect u z‖) ↔ _
    simp only [← signReflect_sub, signReflect_norm, uncapturedRegion, mem_setOf_eq]
  have hval : f (signReflect u z) = f z := by
    simp only [f, radialReal, signReflect_norm]
  by_cases hm : z ∈ uncapturedRegion t c u
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.mpr hm), hval]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun H => hm (hmem.mp H))]
 
#print axioms reflect_uncaptured_lintegral

end CenteredCubeCovering
