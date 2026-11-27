import LoadGeometry
import LoadScaling
import LoadIntegral

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

/-- The complete integral bound for the uncaptured subfamily in the
    terminal normalization. The hypotheses describe each actual increment
    directly; history selection and the reduction to unit terminal radius
    are separate from this integration theorem. -/
theorem uncaptured_subfamily_integral {n : ℕ} {ι : Type*}
    (s : Finset ι) (I : ι → Set (Space n)) (r : ι → ℝ) (y : ι → Space n)
    (y₀ : Space n) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hy₀ : ‖y₀‖ < a)
    (hI : ∀ i ∈ s, MeasurableSet (I i))
    (hD : Set.PairwiseDisjoint (↑s : Set ι) I)
    (hr : ∀ i ∈ s, 1 ≤ r i)
    (hy : ∀ i ∈ s, ‖y i‖ < a * r i)
    (hInc : ∀ i ∈ s, ∀ p ∈ I i, ‖p - y i‖ < r i)
    (hU : ∀ i ∈ s, a * (1 + 1 / t) * r i ≤ ‖y₀ - y i‖)
    (hc : 0 ≤ (a * (1 + 1 / t) - 1) / (a + 1)) :
    let d := a + 1
    let u := d⁻¹ • y₀
    let c := (a * (1 + 1 / t) - 1) / d
    let D := {z | ‖z‖ < t ∧ c * max 1 ‖z‖ ≤ ‖u - z‖}
    (∑ i ∈ s, volume (I i) / ENNReal.ofReal (2 * a * r i) ^ n) ≤
      ENNReal.ofReal (d / (2 * a)) ^ n *
        (∫⁻ z in D, (ENNReal.ofReal (max 1 ‖z‖) ^ n)⁻¹ ∂volume) := by
  classical
  let d := a + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let c := (a * (1 + 1 / t) - 1) / d
  let u := d⁻¹ • y₀
  let D := {z : Space n | ‖z‖ < t ∧ c * max 1 ‖z‖ ≤ ‖u - z‖}
  let e : Space n ≃ₜ Space n := Homeomorph.smulOfNeZero d⁻¹ (by positivity)
  let J : ι → Set (Space n) := fun i => e '' (I i)
  have hJ : ∀ i ∈ s, MeasurableSet (J i) := by
    intro i hi
    exact e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (hI i hi)
  have hDis : Set.PairwiseDisjoint (↑s : Set ι) J := by
    intro i hi j hj hij
    change Disjoint (J i) (J j)
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨x, hx, hxp⟩ := hp
    obtain ⟨z, hz, hzp⟩ := hq
    have hxz : x = z := e.injective (hxp.trans hzp.symm)
    exact Set.disjoint_left.mp (hD hi hj hij) hx (hxz ▸ hz)
  have hgeo (i : ι) (hi : i ∈ s) {z : Space n} (hz : z ∈ J i) :
      max 1 ‖z‖ ≤ r i ∧ z ∈ D := by
    obtain ⟨p, hp, rfl⟩ := hz
    have hrt := uncaptured_source_radius_lt ha ht hy₀ (hy i hi) (hU i hi)
    have hc' : 0 ≤ c := hc
    have hh := uncaptured_point_in_cut_region ha hc' rfl
      (hr i hi) hrt (hy i hi) (hInc i hi p hp) (hU i hi)
    exact ⟨hh.1, hh.2.1, hh.2.2.le⟩
  have hbnd := disjoint_increment_radial_weight s J r D hJ hDis
    (fun i hi _ hz => (hgeo i hi hz).2) (fun i hi _ hz => (hgeo i hi hz).1)
  have hscale (i : ι) (hi : i ∈ s) :
      volume (I i) = ENNReal.ofReal d ^ n * volume (J i) := by
    have H := volume_dilation_image hd (hJ i hi)
    have heq : (fun x : Space n => d • x) '' J i = I i := by
      change (fun x : Space n => d • x) '' ((fun x : Space n => d⁻¹ • x) '' I i) = I i
      rw [Set.image_image]
      simp [Function.comp_def, smul_smul, mul_inv_cancel₀ hd.ne']
    rwa [heq] at H
  have h2a : 0 < 2 * a := by positivity
  have hdiv : (ENNReal.ofReal d / ENNReal.ofReal (2 * a)) ^ n =
      ENNReal.ofReal d ^ n / ENNReal.ofReal (2 * a) ^ n := by
    rw [← ENNReal.ofReal_div_of_pos h2a, ← ENNReal.ofReal_pow (div_nonneg hd.le h2a.le),
      div_pow, ENNReal.ofReal_div_of_pos (pow_pos h2a n), ENNReal.ofReal_pow hd.le,
      ENNReal.ofReal_pow h2a.le]
  have hsum :
      (∑ i ∈ s, volume (I i) / ENNReal.ofReal (2 * a * r i) ^ n) =
        ENNReal.ofReal (d / (2 * a)) ^ n *
          (∑ i ∈ s, volume (J i) / ENNReal.ofReal (r i) ^ n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hscale i hi, ENNReal.ofReal_mul h2a.le, mul_pow, ENNReal.ofReal_div_of_pos h2a,
      hdiv, ENNReal.mul_div_mul_comm (Or.inr (by finiteness)) (Or.inl (by finiteness))]
  change _ ≤ ENNReal.ofReal (d / (2 * a)) ^ n *
    (∫⁻ z in D, (ENNReal.ofReal (max 1 ‖z‖) ^ n)⁻¹ ∂volume)
  rw [hsum]
  gcongr

#print axioms uncaptured_subfamily_integral

end CenteredCubeCovering
