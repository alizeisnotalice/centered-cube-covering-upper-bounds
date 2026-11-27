import RadialBound

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace CenteredCubeCovering

def positiveSector {k : ℕ} (c α t : ℝ) (i : Fin (k+1)) : Set (Space (k+1)) :=
  {z | z i ∈ Ioo 1 t ∧ ∀ j : Fin k, z (i.succAbove j) ∈ Ioo (α-c*(z i)) (z i)}

def capturedCore {n : ℕ} (c α : ℝ) : Set (Space n) :=
  Set.pi univ (fun _ => Ioo (α-c) 1)

def radialBall {n : ℕ} (t : ℝ) : Set (Space n) := {z | ‖z‖ < t}

def uncapturedRegion {n : ℕ} (t c : ℝ) (u : Space n) : Set (Space n) :=
  {z | ‖z‖ < t ∧ c * max 1 ‖z‖ ≤ ‖u-z‖}

theorem measurable_positiveSector {k : ℕ} (c α t : ℝ) (i : Fin (k+1)) :
    MeasurableSet (positiveSector c α t i) := by
  classical
  have hEq : positiveSector c α t i = {z | z i ∈ Ioo 1 t} ∩
      ⋂ j : Fin k, {z | α-c*(z i) < z (i.succAbove j) ∧ z (i.succAbove j) < z i} := by
    ext z
    simp [positiveSector]
  rw [hEq]
  apply MeasurableSet.inter
  · exact (measurable_pi_apply i) measurableSet_Ioo
  · apply MeasurableSet.iInter
    intro j
    change MeasurableSet ({z : Space (k+1) | α-c*(z i) < z (i.succAbove j)} ∩
      {z : Space (k+1) | z (i.succAbove j) < z i})
    apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop

theorem measurable_capturedCore {n : ℕ} (c α : ℝ) :
    MeasurableSet (capturedCore c α : Set (Space n)) :=
  MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioo)

theorem norm_coord_le {n : ℕ} (z : Space n) (i : Fin n) : |z i| ≤ ‖z‖ := by
  have hh := (dist_pi_le_iff (norm_nonneg z)).mp (show dist z 0 ≤ ‖z‖ by simp [dist_eq_norm]) i
  simpa [Real.dist_eq] using hh

theorem norm_lt_iff_abs {n : ℕ} {z : Space n} {ρ : ℝ} (hρ : 0 < ρ) :
    ‖z‖ < ρ ↔ ∀ i, |z i| < ρ := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using
    (dist_pi_lt_iff hρ : dist z 0 < ρ ↔ ∀ i, dist (z i) ((0 : Space n) i) < ρ)

theorem norm_le_iff_abs {n : ℕ} {z : Space n} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖z‖ ≤ ρ ↔ ∀ i, |z i| ≤ ρ := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using
    (dist_pi_le_iff hρ : dist z 0 ≤ ρ ↔ ∀ i, dist (z i) ((0 : Space n) i) ≤ ρ)

theorem positiveSector_norm {k : ℕ} {c α t : ℝ} (hc : 1 < c)
    (hcorner : (c-1)*t < α) {i : Fin (k+1)} {z : Space (k+1)}
    (hz : z ∈ positiveSector c α t i) : ‖z‖ = z i := by
  have hi : z i ∈ Ioo (1:ℝ) t := hz.1
  have hzi : 0 ≤ z i := by linarith [hi.1]
  apply le_antisymm
  · apply (norm_le_iff_abs hzi).mpr
    apply (Fin.forall_iff_succAbove (P := fun j => |z j| ≤ z i) i).mpr
    refine ⟨by simp [abs_of_nonneg hzi], ?_⟩
    intro j
    have hj := hz.2 j
    have H := mul_lt_mul_of_pos_left hi.2 (sub_pos.mpr hc)
    have hleft : -(z i) < α-c*(z i) := by nlinarith
    exact (abs_lt.mpr ⟨hleft.trans hj.1,hj.2⟩).le
  · simpa [abs_of_nonneg hzi] using norm_coord_le z i

theorem positiveSector_disjoint {k : ℕ} (c α t : ℝ) :
    Pairwise (fun i j => Disjoint (positiveSector (k:=k) c α t i) (positiveSector c α t j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨w,hw⟩ := Fin.exists_succAbove_eq hij.symm
  have hp := (hi.2 w).2
  have hq := (hj.2 v).2
  rw [hw] at hp
  rw [hv] at hq
  exact (lt_asymm hp hq)

theorem core_norm_lt {n : ℕ} {c α t : ℝ} (hc : 1 < c) (ht : 1 < t)
    (hcorner : (c-1)*t < α) {z : Space n} (hz : z ∈ capturedCore c α) : ‖z‖ < 1 := by
  apply (norm_lt_iff_abs zero_lt_one).mpr
  intro i
  have hi := hz i (mem_univ i)
  have h := mul_lt_mul_of_pos_left ht (sub_pos.mpr hc)
  have hleft : -(1:ℝ) < α-c := by nlinarith
  exact abs_lt.mpr ⟨hleft.trans hi.1, hi.2⟩

theorem captured_coordinate {c α r z v : ℝ} (hc : 1 < c) (hr : 0 < r)
    (hv : 0 ≤ v ∧ v ≤ α) (hz : α-c*r < z ∧ z ≤ r) : |v-z| < c*r := by
  have h := mul_lt_mul_of_pos_right hc hr
  rw [one_mul] at h
  exact abs_lt.mpr ⟨by linarith [hv.1,hz.2], by linarith [hv.2,hz.1]⟩

theorem core_is_captured {n : ℕ} {c α t : ℝ} (hc : 1 < c) (ht : 1 < t)
    (hcorner : (c-1)*t < α) (u : Space n) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ α) :
    capturedCore c α ⊆ radialBall t \ uncapturedRegion t c u := by
  intro z hz
  have hb := core_norm_lt hc ht hcorner hz
  refine ⟨hb.trans ht, ?_⟩
  have H : ‖u-z‖ < c := by
    apply (norm_lt_iff_abs (by linarith : 0<c)).mpr
    intro i
    have hi := hz i (mem_univ i)
    simpa using captured_coordinate hc zero_lt_one (hu i)
      ⟨by simpa using hi.1, hi.2.le⟩
  intro h
  have H' := h.2
  rw [max_eq_left hb.le, mul_one] at H'
  exact (not_lt_of_ge H') H

theorem positiveSector_is_captured {k : ℕ} {c α t : ℝ}
    (hc : 1 < c) (hα : α < 1) (hcorner : (c-1)*t < α)
    (u : Space (k+1)) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ α) (i : Fin (k+1)) :
    positiveSector c α t i ⊆ radialBall t \ uncapturedRegion t c u := by
  intro z hz
  have hn := positiveSector_norm hc hcorner hz
  have hi : z i ∈ Ioo (1:ℝ) t := hz.1
  have hr : 0 < z i := lt_trans zero_lt_one hi.1
  refine ⟨?_, ?_⟩
  · change ‖z‖ < t
    rw [hn]
    exact hi.2
  have H : ‖u-z‖ < c*(z i) := by
    apply (norm_lt_iff_abs (mul_pos (by linarith) hr)).mpr
    apply (Fin.forall_iff_succAbove (P := fun j => |(u-z) j| < c*z i) i).mpr
    constructor
    · exact captured_coordinate hc hr (hu i) ⟨by
        have hh := mul_pos (by linarith : 0 < c) hr
        linarith [hi.1], le_rfl⟩
    · intro j
      have hj := hz.2 j
      exact captured_coordinate hc hr (hu _) ⟨hj.1,hj.2.le⟩
  intro h
  have h' := h.2
  rw [hn, max_eq_right hi.1.le] at h'
  exact (not_lt_of_ge h') H

theorem core_disjoint_sector {k : ℕ} {c α t : ℝ} (hc : 1 < c) (ht : 1 < t)
    (hcorner : (c-1)*t < α) (i : Fin (k+1)) :
    Disjoint (capturedCore c α) (positiveSector c α t i) := by
  rw [Set.disjoint_left]
  intro z hi hj
  exact (not_lt_of_ge (by rw [positiveSector_norm hc hcorner hj]; exact hj.1.1.le))
    (core_norm_lt hc ht hcorner hi)

#print axioms positiveSector_is_captured
#print axioms core_is_captured
#print axioms positiveSector_disjoint

end CenteredCubeCovering
