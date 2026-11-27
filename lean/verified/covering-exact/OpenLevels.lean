import Definitions

open Set MeasureTheory
open scoped ENNReal NNReal

namespace CenteredCubeCovering

/-- Strict maximal level sets are open, even without measurability of f.
Enlarge a witnessing cube slightly, using continuity of the denominator,
and then move its center while still containing the original closed cube. -/
theorem isOpen_lt_maximal {n : ℕ} (f : Space n → ℝ) (a : ℝ≥0∞) :
    IsOpen {x | a < maximal f x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  change a < maximal f x at hx
  obtain ⟨r, hr, hwr⟩ := (lt_maximal_iff f x).mp hx
  let M := ∫⁻ y in cube x r, ENNReal.ofReal |f y| ∂volume
  have hwr' : a * ENNReal.ofReal r ^ n < M := by
    exact ENNReal.mul_lt_of_lt_div hwr
  have ha : a ≠ ∞ := ne_of_lt (lt_of_lt_of_le hx le_top)
  have hc : Continuous (fun R : ℝ => a * ENNReal.ofReal R ^ n) :=
    (ENNReal.continuous_const_mul ha).comp ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal)
  have ho : IsOpen {R : ℝ | a * ENNReal.ofReal R ^ n < M} :=
    isOpen_lt hc continuous_const
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp ho r hwr'
  let R := r + ε / 2
  have hRr : r < R := by dsimp [R]; linarith
  have hR : 0 < R := hr.trans hRr
  have hMR : a * ENNReal.ofReal R ^ n < M := he (by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [R]
    rw [show r + ε / 2 - r = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith)
  refine ⟨(R - r) / 2, by positivity, ?_⟩
  intro z hz
  change a < maximal f z
  apply (lt_maximal_iff f z).mpr
  refine ⟨R, hR, ?_⟩
  have hsub : cube x r ⊆ cube z R := by
    intro y hy
    change (∀ i, x i - r / 2 ≤ y i) ∧ (∀ i, y i ≤ x i + r / 2) at hy
    change (∀ i, z i - R / 2 ≤ y i) ∧ (∀ i, y i ≤ z i + R / 2)
    have hcoord (i : Fin n) : |z i - x i| < (R - r) / 2 := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist z x i).trans_lt (Metric.mem_ball.mp hz)
    constructor
    · intro i
      linarith [(abs_lt.mp (hcoord i)).2, hy.1 i]
    · intro i
      linarith [(abs_lt.mp (hcoord i)).1, hy.2 i]
  have hmono : M ≤ ∫⁻ y in cube z R, ENNReal.ofReal |f y| ∂volume :=
    lintegral_mono_set hsub
  unfold cubeAverage
  apply (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
  exact hMR.trans_le hmono

theorem measurableSet_lt_maximal {n : ℕ} (f : Space n → ℝ) (a : ℝ≥0∞) :
    MeasurableSet {x | a < maximal f x} :=
  (isOpen_lt_maximal f a).measurableSet

#print axioms isOpen_lt_maximal
#print axioms measurableSet_lt_maximal

end CenteredCubeCovering
