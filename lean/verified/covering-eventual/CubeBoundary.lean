import Definitions

open Set MeasureTheory
open scoped ENNReal

namespace CenteredCubeCovering

theorem openCube_subset_cube {n : ℕ} (x : Space n) (r : ℝ) :
    openCube x r ⊆ cube x r := by
  intro y hy
  exact ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩

/-- The mathematical paper uses open cubes and the weak constant file
    closed cubes. On product Lebesgue measure the restrictions agree
    exactly: both cubes have the same finite volume and one is contained
    in the other. This also handles dimension zero. -/
theorem restrict_openCube_eq_restrict_cube {n : ℕ} (x : Space n) (r : ℝ) :
    (volume : Measure (Space n)).restrict (openCube x r) = volume.restrict (cube x r) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set]
  have hsub := openCube_subset_cube x r
  constructor
  · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  · rw [measure_sdiff hsub (isOpen_openCube x r).measurableSet.nullMeasurableSet
      (by rw [volume_openCube]; finiteness), volume_openCube, volume_cube, tsub_self]

theorem cubeAverage_eq_openCube {n : ℕ} (f : Space n → ℝ) (x : Space n) (r : ℝ) :
    cubeAverage f x r =
      (∫⁻ y in openCube x r, ENNReal.ofReal |f y| ∂volume) / ENNReal.ofReal r ^ n := by
  rw [cubeAverage, restrict_openCube_eq_restrict_cube]

#print axioms openCube_subset_cube
#print axioms restrict_openCube_eq_restrict_cube
#print axioms cubeAverage_eq_openCube

end CenteredCubeCovering
