import Mathlib
import Definitions

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- The selection cube Q(y,r) in side-length convention: an open cube of side 2r. -/
noncomputable def selQ (q : Space n × ℝ) : Set (Space n) :=
  openCube q.1 (2 * q.2)

/-- The d-fold dilation of Q(y,r), with side 2dr. -/
noncomputable def dilQ (d : ℝ) (q : Space n × ℝ) : Set (Space n) :=
  openCube q.1 (2 * d * q.2)

/-- The increment I_j at position j of a selection history. -/
noncomputable def increment (picked : List (Space n × ℝ)) (j : ℕ) : Set (Space n) :=
  if _h : j < picked.length then
    selQ (picked.getD j (default : Space n × ℝ)) \
      ⋃ i ∈ Finset.range j, selQ (picked.getD i (default : Space n × ℝ))
  else ∅

/-- The increment weight w_j = |I_j| / |a Q_j|. -/
noncomputable def incWeight (a : ℝ) (picked : List (Space n × ℝ)) (j : ℕ) : ℝ≥0∞ :=
  if _h : j < picked.length then
    volume (increment picked j) /
      (ENNReal.ofReal (2 * a * (picked.getD j (default : Space n × ℝ)).2)) ^ n
  else 0

/-- Eligibility of a candidate center under the current selection history. -/
noncomputable def eligible (a b tau : ℝ) (picked : List (Space n × ℝ))
    (q : Space n × ℝ) : Prop :=
  (∑ j ∈ Finset.range picked.length,
      (dilQ b (picked.getD j (default : Space n × ℝ))).indicator
        (fun _ => incWeight a picked j) q.1) ≤ ENNReal.ofReal tau

/-- Greedy selection: repeatedly take a radius-maximal eligible cube. -/
noncomputable def selectAux (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) : List (Space n × ℝ) :=
  let elig := remaining.filter (eligible a b tau picked)
  if hne : elig.Nonempty then
    let x := Classical.choose (Finset.exists_max_image elig (fun q => q.2) hne)
    selectAux a b tau (remaining.erase x) (picked ++ [x])
  else picked
termination_by remaining.card
decreasing_by
  have hxelig : x ∈ elig := (Classical.choose_spec (Finset.exists_max_image elig (fun q => q.2) hne)).1
  have hxmem : x ∈ remaining := (Finset.mem_filter.mp hxelig).1
  exact Finset.card_erase_lt_of_mem hxmem

/-- The full greedy selection from a finite input family. -/
noncomputable def greedySelect (a b tau : ℝ) (input : Finset (Space n × ℝ)) :
    List (Space n × ℝ) :=
  selectAux a b tau input []

/-- Two increments with distinct selection indices are disjoint. -/
lemma increment_disjoint (picked : List (Space n × ℝ)) {i j : ℕ}
    (hi : i < picked.length) (hj : j < picked.length) (hij : i < j) :
    Disjoint (increment picked i) (increment picked j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  unfold increment at hxi hxj
  simp only [dif_pos hi] at hxi
  simp only [dif_pos hj] at hxj
  have hxi' : x ∈ selQ (picked.getD i (default : Space n × ℝ)) := by
    simpa [List.getD_eq_getElem _ _ hi] using hxi.1
  have hxUnion : x ∈ ⋃ k ∈ Finset.range j, selQ (picked.getD k (default : Space n × ℝ)) := by
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hij, hxi'⟩
  have hnot : x ∉ ⋃ k ∈ Finset.range j, selQ (picked.getD k (default : Space n × ℝ)) := hxj.2
  exact hnot hxUnion

/-- Each increment is contained in its selection cube. -/
lemma increment_subset (picked : List (Space n × ℝ)) {j : ℕ}
    (hj : j < picked.length) :
    increment picked j ⊆ selQ (picked.getD j (default : Space n × ℝ)) := by
  intro x hx
  unfold increment at hx
  simp only [dif_pos hj] at hx
  exact hx.1

/-- Increments are measurable. -/
lemma measurableSet_increment (picked : List (Space n × ℝ)) {j : ℕ}
    (hj : j ∈ Finset.range picked.length) : MeasurableSet (increment picked j) := by
  unfold increment
  simp only [dif_pos (Finset.mem_range.mp hj)]
  exact (isOpen_openCube _ _).measurableSet.diff
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (isOpen_openCube _ _).measurableSet)

/-- The sum of increment volumes is at most the volume of the union of selected cubes. -/
lemma sum_volume_increments_le (picked : List (Space n × ℝ)) :
    (∑ j ∈ Finset.range picked.length, volume (increment picked j)) ≤
      volume (⋃ j ∈ Finset.range picked.length,
        selQ (picked.getD j (default : Space n × ℝ))) := by
  let I := Finset.range picked.length
  have hd : PairwiseDisjoint (↑I : Set ℕ) (fun j => increment picked j) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact increment_disjoint picked (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    · exact (increment_disjoint picked (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) hji).symm
  have hm : ∀ j ∈ I, MeasurableSet (increment picked j) := by
    intro j hj
    exact measurableSet_increment picked hj
  have heq : volume (⋃ j ∈ I, increment picked j) =
      ∑ j ∈ I, volume (increment picked j) := measure_biUnion_finset hd hm
  rw [← heq]
  apply measure_mono
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨j, hj, hxinc⟩
  exact mem_iUnion₂.mpr ⟨j, hj, increment_subset picked (Finset.mem_range.mp hj) hxinc⟩

/-- Every selected cube is covered by some increment (take the minimal index). -/
lemma iUnion_cubes_subset_iUnion_increments (picked : List (Space n × ℝ)) :
    (⋃ j ∈ Finset.range picked.length,
        selQ (picked.getD j (default : Space n × ℝ))) ⊆
      ⋃ j ∈ Finset.range picked.length, increment picked j := by
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨j, hj, hxQ⟩
  let S : Finset ℕ := (Finset.range picked.length).filter
    (fun k => x ∈ selQ (picked.getD k (default : Space n × ℝ)))
  have hSne : S.Nonempty := by
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hxQ⟩⟩
  let k := S.min' hSne
  have hkS : k ∈ S := Finset.min'_mem S hSne
  have hklt : k < picked.length := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
  have hxQk : x ∈ selQ (picked.getD k (default : Space n × ℝ)) := (Finset.mem_filter.mp hkS).2
  have hkmin : ∀ i < k, x ∉ selQ (picked.getD i (default : Space n × ℝ)) := by
    intro i hi hxi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hi hklt), hxi⟩
    exact not_lt_of_ge (Finset.min'_le S i hiS) hi
  have hxinc : x ∈ increment picked k := by
    unfold increment
    simp only [dif_pos hklt]
    constructor
    · exact hxQk
    · intro hxUnion
      rcases mem_iUnion₂.mp hxUnion with ⟨i, hi, hxi⟩
      exact hkmin i (Finset.mem_range.mp hi) hxi
  exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hklt, hxinc⟩

/-- The measure of the increment union is the sum of the increment measures. -/
lemma volume_iUnion_increments_eq_sum (picked : List (Space n × ℝ)) :
    volume (⋃ j ∈ Finset.range picked.length, increment picked j) =
      ∑ j ∈ Finset.range picked.length, volume (increment picked j) := by
  let I := Finset.range picked.length
  have hd : PairwiseDisjoint (↑I : Set ℕ) (fun j => increment picked j) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact increment_disjoint picked (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    · exact (increment_disjoint picked (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) hji).symm
  have hm : ∀ j ∈ I, MeasurableSet (increment picked j) := by
    intro j hj
    exact measurableSet_increment picked hj
  exact measure_biUnion_finset hd hm

/-- The total increment volume equals the volume of the selected-cube union. -/
lemma sum_volume_increments_eq (picked : List (Space n × ℝ)) :
    (∑ j ∈ Finset.range picked.length, volume (increment picked j)) =
      volume (⋃ j ∈ Finset.range picked.length,
        selQ (picked.getD j (default : Space n × ℝ))) := by
  apply le_antisymm
  · exact sum_volume_increments_le picked
  · have hle : volume (⋃ j ∈ Finset.range picked.length,
        selQ (picked.getD j (default : Space n × ℝ))) ≤
        volume (⋃ j ∈ Finset.range picked.length, increment picked j) := by
      exact measure_mono (iUnion_cubes_subset_iUnion_increments picked)
    rw [volume_iUnion_increments_eq_sum] at hle
    exact hle

/-- The chosen maximum property at one greedy step. -/
lemma greedy_step_max (a b tau : ℝ) (remaining : Finset (Space n × ℝ))
    (picked : List (Space n × ℝ)) (hne : (remaining.filter (eligible a b tau picked)).Nonempty) :
    let elig := remaining.filter (eligible a b tau picked)
    let x := Classical.choose (Finset.exists_max_image elig (fun q => q.2) hne)
    x ∈ elig ∧ ∀ y ∈ elig, y.2 ≤ x.2 := by
  dsimp only
  exact Classical.choose_spec (Finset.exists_max_image _ _ hne)

end CenteredCubeCovering
