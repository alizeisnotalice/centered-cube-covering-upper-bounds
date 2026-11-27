import ExactGreedyLoad
import WitnessLoad
import ShellParameters
import GlobalTransfer

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace CenteredCubeCovering

theorem exact_finite_bound_succ {k : ℕ} {a t tau : ℝ}
    (ha : 2*t < a) (ht : 1 < t) (htau : 0 < tau) :
    FiniteCoverBound (k+1) a (ENNReal.ofReal (finiteCost (k+1) t tau a)) := by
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
  have hU : (⋃ p ∈ (s : Set (Space (k+1) × ℝ)), openCube p.1 p.2) =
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
  let L := ENNReal.ofReal tau + (ENNReal.ofReal a ^ (k+1))⁻¹ +
    ENNReal.ofReal ((a+1)/a)^(k+1) * ENNReal.ofReal (Jfull (k+1) t a)
  let P := ENNReal.ofReal (2^(k+1) * Jfull (k+1) t a)
  have hP (u : Space (k+1)) (hu : ‖u‖ < a/(a+1)) :
      (∫⁻ z in {z : Space (k+1) | ‖z‖ < t ∧
       ((a*(1+1/t)-1)/(a+1))*max 1 ‖z‖ ≤ ‖u-z‖},
        (ENNReal.ofReal (max 1 ‖z‖)^(k+1))⁻¹ ∂volume) ≤ P :=
    (exact_shell_parameters ht ha u hu.le).2
  have hL (x : Space (k+1)) : (∑ j ∈ Finset.range picked.length,
      (dilQ a (picked.getD j default)).indicator
        (fun _ => incWeight a picked j) x) ≤ L := by
    have hh := greedy_point_load_of_shell input hin x (tau:=tau) (by linarith) htpos P hP
    refine hh.trans ?_
    have heq : ENNReal.ofReal ((a+1)/(2*a))^(k+1) *
        ENNReal.ofReal (2^(k+1) * Jfull (k+1) t a) =
        ENNReal.ofReal ((a+1)/a)^(k+1) * ENNReal.ofReal (Jfull (k+1) t a) := by
      have hc : 0 ≤ (a+1)/(2*a) := by positivity
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^(k+1)),
        ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc,
        ← mul_pow, ← ENNReal.ofReal_mul hc]
      congr 3
      field_simp
    unfold L P at *
    rw [heq]
  have hmass := witness_load_mass a hapos picked f hf (ENNReal.ofReal lam) L
    (fun j hj => hin _ (hpicked j hj)) hW hL
  have hc := greedy_cover_volume a b tau input hapos (by linarith) htau hin
  rw [hU]
  have hJ : 0 ≤ Jfull (k+1) t a :=
    (exact_shell_parameters ht ha (0 : Space (k+1)) (by
      rw [norm_zero]
      unfold alphaParam
      positivity)).1
  have hβ : 0 ≤ (b+1)/a := by unfold b; positivity
  have hbEq : 1+1/t+1/a = (b+1)/a := by unfold b; field_simp <;> ring
  have hαEq : (1 / alphaParam a ^ (k+1)) = ((a+1)/a)^(k+1) := by
    unfold alphaParam
    rw [one_div, ← inv_pow, inv_div]
  have hCost :
      ENNReal.ofReal (finiteCost (k+1) t tau a) =
        (1+ENNReal.ofReal ((b+1)/a)^(k+1)/ENNReal.ofReal tau) * L := by
    unfold finiteCost L
    rw [hbEq, hαEq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos htau, ENNReal.ofReal_pow hβ,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add htau.le (by positivity), one_div,
      ENNReal.ofReal_inv_of_pos (pow_pos hapos _),
      ENNReal.ofReal_pow hapos.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
  rw [hCost, mul_assoc]
  calc
    _ ≤ ENNReal.ofReal lam *
        ((1 + ENNReal.ofReal ((b+1)/a)^(k+1) / ENNReal.ofReal tau) *
          ∑ j ∈ Finset.range picked.length, volume (increment picked j)) :=
            mul_le_mul_of_nonneg_left hc bot_le
    _ = (1 + ENNReal.ofReal ((b+1)/a)^(k+1) / ENNReal.ofReal tau) *
          (ENNReal.ofReal lam * ∑ j ∈ Finset.range picked.length, volume (increment picked j)) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass bot_le

theorem exact_finite_cost {n : ℕ} (hn : 1 ≤ n) {a t tau : ℝ}
    (ha : 2*t < a) (ht : 1 < t) (htau : 0 < tau) :
    weakConstant n ≤ ENNReal.ofReal (finiteCost n t tau a) := by
  cases n with
  | zero => omega
  | succ k =>
    exact weakConstant_le_of_finiteCoverBound_unconditional_levels (by linarith)
      (exact_finite_bound_succ (k:=k) ha ht htau)

/-- The exact all-dimensional, all-parameter covering main theorem. -/
theorem main_covering_exact {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 1 < t) :
    0 < Bfun n t ∧ weakConstant n ≤ ENNReal.ofReal (Ffun (Afun n t) (Bfun n t)) := by
  refine ⟨Bfun_pos hn ht, global_R77_from_finiteCosts hn ht ?_⟩
  intro tau htau
  filter_upwards [Filter.eventually_gt_atTop (2*t)] with a ha
  exact exact_finite_cost hn ha ht htau

#print axioms exact_finite_bound_succ
#print axioms exact_finite_cost
#print axioms main_covering_exact

end CenteredCubeCovering
