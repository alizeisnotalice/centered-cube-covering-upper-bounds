import Mathlib

open Set MeasureTheory
open scoped ENNReal NNReal

namespace CenteredCubeCovering

/-! ## Weak-type constant, aligned with the centered-cube lower-bound project. -/

abbrev Space (n : ℕ) := Fin n → ℝ

/-- Axis-parallel closed cube centered at x, with side length r. -/
noncomputable def cube {n : ℕ} (x : Space n) (r : ℝ) : Set (Space n) :=
  Icc (fun i => x i - r / 2) (fun i => x i + r / 2)

/-- The corresponding open cube, used for compact-subset coverings. -/
noncomputable def openCube {n : ℕ} (x : Space n) (r : ℝ) : Set (Space n) :=
  {y | ∀ i : Fin n, x i - r / 2 < y i ∧ y i < x i + r / 2}

theorem isOpen_openCube {n : ℕ} (x : Space n) (r : ℝ) : IsOpen (openCube x r) := by
  have hset : openCube x r = ⋂ i : Fin n,
      ({y : Space n | x i - r / 2 < y i} ∩ {y : Space n | y i < x i + r / 2}) := by
    ext y
    simp [openCube]
  rw [hset]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

theorem self_mem_openCube {n : ℕ} (x : Space n) {r : ℝ} (hr : 0 < r) : x ∈ openCube x r := by
  intro i
  constructor <;> linarith

theorem measurableSet_cube {n : ℕ} (x : Space n) (r : ℝ) : MeasurableSet (cube x r) :=
  isClosed_Icc.measurableSet

theorem volume_cube {n : ℕ} (x : Space n) (r : ℝ) :
    volume (cube x r) = ENNReal.ofReal r ^ n := by
  rw [cube, Real.volume_Icc_pi]
  have h (i : Fin n) : x i + r / 2 - (x i - r / 2) = r := by ring
  simp [h]

theorem volume_openCube {n : ℕ} (x : Space n) (r : ℝ) :
    volume (openCube x r) = ENNReal.ofReal r ^ n := by
  have hset : openCube x r =
      Set.univ.pi (fun i : Fin n => Ioo (x i - r / 2) (x i + r / 2)) := by
    ext y
    simp [openCube]
  rw [hset, Real.volume_pi_Ioo]
  have h (i : Fin n) : x i + r / 2 - (x i - r / 2) = r := by ring
  simp [h]

noncomputable def absMass {n : ℕ} (f : Space n → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal |f y| ∂volume

noncomputable def cubeAverage {n : ℕ} (f : Space n → ℝ) (x : Space n) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in cube x r, ENNReal.ofReal |f y| ∂volume) / ENNReal.ofReal r ^ n

noncomputable def maximal {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ≥0∞ :=
  ⨆ r : Ioi (0 : ℝ), cubeAverage f x r

noncomputable def weakRatio {n : ℕ} (f : Space n → ℝ) (threshold : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal threshold * volume {x | ENNReal.ofReal threshold < maximal f x} / absMass f

noncomputable def weakConstant (n : ℕ) : ℝ≥0∞ :=
  ⨆ f : {f : Space n → ℝ // Integrable f volume ∧ 0 < absMass f},
    ⨆ threshold : Ioi (0 : ℝ), weakRatio f.val threshold

theorem average_le_maximal {n : ℕ} (f : Space n → ℝ) (x : Space n) {r : ℝ}
    (hr : 0 < r) : cubeAverage f x r ≤ maximal f x :=
  le_iSup (fun r : Ioi (0 : ℝ) => cubeAverage f x r) ⟨r, hr⟩

theorem lt_maximal_iff {n : ℕ} (f : Space n → ℝ) (x : Space n) {a : ℝ≥0∞} :
    a < maximal f x ↔ ∃ r : ℝ, 0 < r ∧ a < cubeAverage f x r := by
  constructor
  · intro h
    rcases lt_iSup_iff.mp h with ⟨r, hr⟩
    exact ⟨r.1, r.2, hr⟩
  · rintro ⟨r, hr, h⟩
    exact h.trans_le (average_le_maximal f x hr)

theorem weakRatio_le_constant {n : ℕ} (f : Space n → ℝ)
    (hf : Integrable f volume) (hm : 0 < absMass f) {threshold : ℝ} (hthreshold : 0 < threshold) :
    weakRatio f threshold ≤ weakConstant n := by
  unfold weakConstant
  exact le_trans (le_iSup (fun t : Ioi (0 : ℝ) => weakRatio f t) ⟨threshold, hthreshold⟩)
    (le_iSup (fun g : {g : Space n → ℝ // Integrable g volume ∧ 0 < absMass g} =>
      ⨆ t : Ioi (0 : ℝ), weakRatio g.val t) ⟨f, hf, hm⟩)

end CenteredCubeCovering
