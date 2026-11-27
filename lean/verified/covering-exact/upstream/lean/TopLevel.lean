import Mathlib
import Definitions

open Set MeasureTheory
open scoped ENNReal NNReal

namespace CenteredCubeCovering

/-- The finite-covering input of the R77 transfer: every finite family of witness
    cubes satisfies the covering inequality with constant K. -/
def FiniteCoverBound (n : ℕ) (A : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ (f : Space n → ℝ), Integrable f volume →
  ∀ (lam : ℝ), 0 < lam →
  ∀ (s : Finset (Space n × ℝ)),
    (∀ p ∈ s, 0 < p.2) →
    (∀ p ∈ s, ENNReal.ofReal lam < cubeAverage f p.1 (A * p.2)) →
    ENNReal.ofReal lam * volume (⋃ p ∈ (s : Set (Space n × ℝ)), openCube p.1 p.2)
      ≤ K * absMass f

/-- The structural transfer from finite witnesses to general L¹ input and all scales.
    The finite covering selection and load estimate supply `FiniteCoverBound`; this theorem
    supplies the compactness and inner-regularity part of the top-level conclusion. -/
theorem weakConstant_le_of_finiteCoverBound {n : ℕ} {A : ℝ} {K : ℝ≥0∞}
    (hA : 1 < A)
    (hMeas : ∀ (f : Space n → ℝ) (lam : ℝ),
      MeasurableSet {x | ENNReal.ofReal lam < maximal f x})
    (hFinite : FiniteCoverBound n A K) :
    weakConstant n ≤ K := by
  rw [weakConstant]
  refine iSup_le fun f => iSup_le fun t => ?_
  let a : ℝ≥0∞ := ENNReal.ofReal t.val
  have htpos : 0 < t.val := t.property
  have hfint : Integrable f.val volume := f.property.1
  have hmpos : 0 < absMass f.val := f.property.2
  have hmass_top : absMass f.val ≠ ∞ := by
    have hfi : HasFiniteIntegral f.val volume := hfint.hasFiniteIntegral
    simpa [absMass, Real.eNorm_eq_ofReal_abs] using (ne_of_lt hfi)
  have hApos : 0 < A := lt_trans zero_lt_one hA
  have hcompact :
      ∀ (F : Set (Space n)), F ⊆ {x | a < maximal f.val x} → IsCompact F →
        a * volume F ≤ K * absMass f.val := by
    intro F hFE hFc
    choose R hRpos hR using
      (fun x : F => (lt_maximal_iff f.val x.1).mp (hFE x.2))
    have hcov : F ⊆ ⋃ x : F, openCube x.1 (R x / A) := by
      intro y hy
      refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
      exact self_mem_openCube y (div_pos (hRpos ⟨y, hy⟩) hApos)
    obtain ⟨tfin, htfin⟩ := hFc.elim_finite_subcover
      (fun x : F => openCube x.1 (R x / A))
      (fun x => isOpen_openCube x.1 (R x / A)) hcov
    let s : Finset (Space n × ℝ) := tfin.image (fun x : F => (x.1, R x / A))
    have hsvol : volume F ≤ volume (⋃ p ∈ (s : Set (Space n × ℝ)), openCube p.1 p.2) := by
      apply measure_mono
      intro y hy
      have hycov := htfin hy
      rcases mem_iUnion.mp hycov with ⟨x, hxpart⟩
      rcases mem_iUnion.mp hxpart with ⟨hxt, hyopen⟩
      exact mem_iUnion₂.mpr ⟨(x.1, R x / A), by
        exact Finset.mem_image.mpr ⟨x, hxt, rfl⟩, hyopen⟩
    have hspos : ∀ p ∈ s, 0 < p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hxt, rfl⟩
      exact div_pos (hRpos x) hApos
    have hwit : ∀ p ∈ s, a < cubeAverage f.val p.1 (A * p.2) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hxt, rfl⟩
      have hAneq : A ≠ 0 := ne_of_gt hApos
      have hAR : A * (R x / A) = R x := by field_simp [hAneq]
      simpa [a, hAR] using hR x
    have hfin := hFinite f.val hfint t.val htpos s hspos hwit
    have hmono : a * volume F ≤
        a * volume (⋃ p ∈ (s : Set (Space n × ℝ)), openCube p.1 p.2) := by
      gcongr
    exact hmono.trans hfin
  have hEeq := (hMeas f.val t.val).measure_eq_iSup_isCompact volume
  have hmain : a * volume {x | a < maximal f.val x} ≤ K * absMass f.val := by
    rw [hEeq]
    simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun F => iSup_le fun hFE => iSup_le fun hFc => ?_
    exact hcompact F hFE hFc
  have hmul : (a * volume {x | a < maximal f.val x}) * (absMass f.val)⁻¹
      ≤ (K * absMass f.val) * (absMass f.val)⁻¹ := by
    gcongr
  have hfinish : a * volume {x | a < maximal f.val x} / absMass f.val ≤ K := by
    simpa [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hmpos.ne' hmass_top] using hmul
  simpa [weakRatio, a] using hfinish

end CenteredCubeCovering
