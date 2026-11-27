import CubeBoundary
import Greedy

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- The weighted averaging and integral step for any selection history. -/
theorem witness_load_mass {n : ℕ} (a : ℝ) (ha : 0 < a)
    (picked : List (Space n × ℝ)) (f : Space n → ℝ) (hf : Integrable f volume)
    (lam : ℝ≥0∞) (K : ℝ≥0∞)
    (hr : ∀ j ∈ Finset.range picked.length, 0 < (picked.getD j default).2)
    (hw : ∀ j ∈ Finset.range picked.length,
      lam ≤ cubeAverage f (picked.getD j default).1 (2*a*(picked.getD j default).2))
    (hL : ∀ x : Space n, (∑ j ∈ Finset.range picked.length,
      (dilQ a (picked.getD j default)).indicator
        (fun _ => incWeight a picked j) x) ≤ K) :
    lam * (∑ j ∈ Finset.range picked.length, volume (increment picked j)) ≤ K * absMass f := by
  let s := Finset.range picked.length
  let g := fun x => ENNReal.ofReal |f x|
  let A := fun j => dilQ a (picked.getD j default)
  let W := fun j => incWeight a picked j
  let F := fun j x => (A j).indicator (fun _ => W j) x * g x
  have hg : AEMeasurable g volume := hf.aemeasurable.abs.ennreal_ofReal
  have hy : ∀ j, MeasurableSet (A j) := fun j =>
    (isOpen_openCube (picked.getD j default).1 _).measurableSet
  have hF : ∀ j ∈ s, AEMeasurable (F j) volume := by
    intro j hj
    apply AEMeasurable.mul _ hg
    exact (measurable_const.indicator (hy j)).aemeasurable
  have hFi (j : ℕ) (hj : j ∈ s) :
      lam * volume (increment picked j) ≤ ∫⁻ x, F j x ∂volume := by
    have hEq : F j = (A j).indicator (fun x => W j * g x) := by
      funext x
      by_cases hh : x ∈ A j <;> simp [F, hh]
    rw [hEq, lintegral_indicator (hy j), lintegral_const_mul'' _ hg.restrict]
    have h' := hw j hj
    rw [cubeAverage_eq_openCube] at h'
    change lam ≤ (∫⁻ y in A j, g y ∂volume) /
      ENNReal.ofReal (2*a*(picked.getD j default).2)^n at h'
    have hpos : 0 < ENNReal.ofReal (2*a*(picked.getD j default).2)^n := by
      have hp := hr j hj
      positivity
    have hfin : ENNReal.ofReal (2*a*(picked.getD j default).2)^n ≠ ⊤ := by finiteness
    have hop := (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hfin)).mp h'
    have hh := mul_le_mul_of_nonneg_left hop
      (bot_le : 0 ≤ volume (increment picked j) / ENNReal.ofReal (2*a*(picked.getD j default).2)^n)
    unfold W incWeight
    rw [dif_pos (Finset.mem_range.mp hj)]
    change _ ≤ _ at hh
    have hcancel : (volume (increment picked j) /
        ENNReal.ofReal (2*a*(picked.getD j default).2)^n) *
        (lam * ENNReal.ofReal (2*a*(picked.getD j default).2)^n) =
        lam * volume (increment picked j) := by
      rw [mul_left_comm, ENNReal.div_mul_cancel hpos.ne' hfin]
    rw [hcancel] at hh
    exact hh
  calc
    lam * (∑ j ∈ s, volume (increment picked j)) =
        ∑ j ∈ s, lam * volume (increment picked j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ s, ∫⁻ x, F j x ∂volume := Finset.sum_le_sum hFi
    _ = ∫⁻ x, ∑ j ∈ s, F j x ∂volume := (lintegral_finsetSum' s hF).symm
    _ ≤ ∫⁻ x, K * g x ∂volume := by
      apply lintegral_mono
      intro x
      simp only [F, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hL x) bot_le
    _ = K * absMass f := lintegral_const_mul'' _ hg

#print axioms witness_load_mass

end CenteredCubeCovering
