import GreedyLoad
import WitnessLoad
import RadialBound
import GlobalTransfer

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

noncomputable def crudeB (n : ℕ) (t : ℝ) : ℝ := 1+(n:ℝ)*Real.log t

noncomputable def crudeK (n : ℕ) (a t tau : ℝ) : ℝ≥0∞ :=
  (1 + ENNReal.ofReal ((a*(1+1/t)+1)/a)^n / ENNReal.ofReal tau) *
  (ENNReal.ofReal tau + (ENNReal.ofReal a ^ n)⁻¹ +
    ENNReal.ofReal ((a+1)/a)^n * ENNReal.ofReal (crudeB n t))

theorem crude_finite_bound {n : ℕ} (hn : n ≠ 0) {a t tau : ℝ}
    (ha : 1 < a) (ht : 1 < t) (htau : 0 < tau) :
    FiniteCoverBound n a (crudeK n a t tau) := by
  classical
  intro f hf lam hlam s hs hsW
  let input := s.image (fun p => (p.1,p.2/2))
  let b := a*(1+1/t)
  have hapos : 0 < a := by linarith
  have htpos : 0 < t := by linarith
  have hab : a ≤ b := by
    unfold b
    have hh : 0 ≤ a*(1/t) := by positivity
    nlinarith
  have hin : ∀ q ∈ input, 0 < q.2 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact div_pos (hs p hp) (by norm_num)
  let picked := greedySelect a b tau input
  have hpicked (j : ℕ) (hj : j ∈ Finset.range picked.length) :
      picked.getD j default ∈ input := by
    have hh := Finset.mem_range.mp hj
    have hmem : picked.getD j default ∈ picked := by
      rw [List.getD_eq_getElem _ _ hh]
      exact List.getElem_mem _
    exact (mem_selectAux_or_initial a b tau input [] hmem).resolve_right (by simp)
  have hW (j : ℕ) (hj : j ∈ Finset.range picked.length) :
      ENNReal.ofReal lam ≤ cubeAverage f (picked.getD j default).1 (2*a*(picked.getD j default).2) := by
    obtain ⟨p,hp,hq⟩ := Finset.mem_image.mp (hpicked j hj)
    rw [← hq]
    change ENNReal.ofReal lam ≤ cubeAverage f p.1 (2*a*(p.2/2))
    rw [show 2*a*(p.2/2) = a*p.2 by ring]
    exact (hsW p hp).le
  have hU : (⋃ p ∈ (s : Set (Space n × ℝ)), openCube p.1 p.2) =
      (⋃ q ∈ input, selQ q) := by
    ext z
    simp only [mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨p,hp,hz⟩
      refine ⟨(p.1,p.2/2),Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
      simpa [selQ, show 2*(p.2/2) = p.2 by ring] using hz
    · rintro ⟨q,hq,hz⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p,hp,by simpa [selQ, show 2*(p.2/2) = p.2 by ring] using hz⟩
  let L := ENNReal.ofReal tau + (ENNReal.ofReal a ^ n)⁻¹ +
    ENNReal.ofReal ((a+1)/a)^n * ENNReal.ofReal (crudeB n t)
  have hL (x : Space n) : (∑ j ∈ Finset.range picked.length,
      (dilQ a (picked.getD j default)).indicator
        (fun _ => incWeight a picked j) x) ≤ L := by
    have hh := greedy_point_load input hin x (tau:=tau) ha.le htpos
    have hr := radial_lintegral_bound (n:=n) hn ht
    change _ ≤ L
    refine hh.trans ?_
    have heq : ENNReal.ofReal ((a+1)/(2*a))^n *
        ENNReal.ofReal (2^n * crudeB n t) =
        ENNReal.ofReal ((a+1)/a)^n * ENNReal.ofReal (crudeB n t) := by
      have hc : 0 ≤ (a+1)/(2*a) := by positivity
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^n),
        ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc,
        ← mul_pow, ← ENNReal.ofReal_mul hc]
      congr 3
      field_simp
    unfold L
    rw [← heq]
    gcongr
    exact hr
  have hmass := witness_load_mass a hapos picked f hf (ENNReal.ofReal lam) L
    (fun j hj => hin _ (hpicked j hj)) hW hL
  have hc := greedy_cover_volume a b tau input hapos (by linarith) htau hin
  rw [hU]
  unfold crudeK
  rw [mul_assoc]
  change ENNReal.ofReal lam * _ ≤
    (1 + ENNReal.ofReal ((b+1)/a)^n / ENNReal.ofReal tau) * (L * absMass f)
  calc
    _ ≤ ENNReal.ofReal lam *
        ((1 + ENNReal.ofReal ((b+1)/a)^n / ENNReal.ofReal tau) *
          ∑ j ∈ Finset.range picked.length, volume (increment picked j)) :=
            mul_le_mul_of_nonneg_left hc bot_le
    _ = (1 + ENNReal.ofReal ((b+1)/a)^n / ENNReal.ofReal tau) *
          (ENNReal.ofReal lam * ∑ j ∈ Finset.range picked.length, volume (increment picked j)) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass bot_le

#print axioms crude_finite_bound

end CenteredCubeCovering
