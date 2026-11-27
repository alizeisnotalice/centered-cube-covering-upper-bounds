import Mathlib
import Covering

open scoped BigOperators

namespace CenteredCubeCovering.Certificates

open CenteredCubeCovering

/-- The rational incarnation of the seven-dimensional certificate in verification/. -/
def t7 : Rat := 3391749 / 524288
def U7 : Rat := 4910992105193 / 200000000000
def N7 : Nat := 128

/-- Upper bound for log v from the positive atanh series and its geometric tail. -/
def atanhUpper (v : Rat) (n : Nat) : Rat :=
  let z := (v - 1) / (v + 1)
  2 * (∑ j ∈ Finset.range n, z ^ (2 * j + 1) / (2 * j + 1 : Rat))
    + 2 * z ^ (2 * n + 1) / ((2 * n + 1 : Rat) * (1 - z * z))

def logUpper7 : Rat := 1867059844875499887 / 1000000000000000000

theorem atanhUpper_t7_le : atanhUpper t7 N7 ≤ logUpper7 := by
  native_decide

def q7 : Rat := 1 + 1 / (2 * t7)
def h7 : Rat := (1 + 1 / t7) / 2
def beta7 : Rat := 7 - (7 / 2) * q7 ^ 6
def A7 : Rat := (1 + 1 / t7) ^ 7

/-- The six terms coming from the expansion of (1 - t^{-j}) in the certificate. -/
def inverseTerms7 : Rat :=
  ∑ j ∈ Finset.range 6,
    ((Nat.choose 6 (j + 1) : Rat) / (j + 1 : Rat)) * q7 ^ (6 - (j + 1)) *
      (-1 / 2 : Rat) ^ (j + 1) * (1 - (1 / t7) ^ (j + 1))

def gamma7 : Rat := 1 - h7 ^ 7 - (7 / 2) * inverseTerms7
def BUpper7 : Rat := gamma7 + beta7 * logUpper7
def discGap7 : Rat := U7 - A7 - BUpper7

theorem beta7_pos : 0 < beta7 := by
  norm_num [beta7, q7, t7]

theorem BUpper7_pos : 0 < BUpper7 := by
  native_decide

theorem discGap7_pos : 0 < discGap7 := by
  native_decide

theorem discGap7_sq : 4 * A7 * BUpper7 < discGap7 * discGap7 := by
  native_decide

/-- The rational certificate: any B at most BUpper7 gives a cost below U7. -/
theorem seven_dim_rational (B s : Rat) (hB : 0 < B) (hB_le : B ≤ BUpper7)
    (hs : s * s = A7 * B) (hs0 : 0 ≤ s) :
    A7 + B + 2 * s < U7 := by
  apply lt_of_discriminant_rat hs hs0
  · have hgap := discGap7_pos
    unfold discGap7 at hgap
    linarith
  · have hgap := discGap7_pos
    have hA0 : 0 ≤ A7 := by norm_num [A7, t7]
    have hgapB : discGap7 ≤ U7 - A7 - B := by
      unfold discGap7
      linarith
    have hgapB0 : 0 ≤ U7 - A7 - B := by linarith
    have hmono : discGap7 * discGap7 ≤ (U7 - A7 - B) * (U7 - A7 - B) := by
      nlinarith [hgapB, le_of_lt hgap, hgapB0]
    nlinarith [discGap7_sq, hmono, hA0, hB_le]

/-- The manuscript's seven-dimensional bound, using the real square root. -/
theorem seven_dim_sqrt (B : ℝ) (hB : 0 < B) (hB_le : B ≤ (BUpper7 : ℝ)) :
    (Real.sqrt (A7 : ℝ) + Real.sqrt B) ^ 2 < (U7 : ℝ) := by
  have hA0 : 0 ≤ (A7 : ℝ) := by exact_mod_cast (show 0 ≤ A7 by norm_num [A7, t7])
  let s : ℝ := Real.sqrt ((A7 : ℝ) * B)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s * s = (A7 : ℝ) * B := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (mul_nonneg hA0 (le_of_lt hB))]
  have hdiscGap_eq : (discGap7 : ℝ) = (U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ) := by
    norm_num [discGap7]
  have hdisc0 : 4 * (A7 : ℝ) * (BUpper7 : ℝ) < (discGap7 : ℝ) * (discGap7 : ℝ) := by
    exact_mod_cast discGap7_sq
  have hgap : 0 ≤ (U7 : ℝ) - (A7 : ℝ) - B := by
    have hp : 0 < (discGap7 : ℝ) := by exact_mod_cast discGap7_pos
    rw [hdiscGap_eq] at hp
    linarith
  have hdisc : 4 * (A7 : ℝ) * B <
      ((U7 : ℝ) - (A7 : ℝ) - B) * ((U7 : ℝ) - (A7 : ℝ) - B) := by
    rw [hdiscGap_eq] at hdisc0
    have hdUp : 0 ≤ (U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ) := by
      have hp : 0 < (discGap7 : ℝ) := by exact_mod_cast discGap7_pos
      rw [hdiscGap_eq] at hp
      exact le_of_lt hp
    have hdB : 0 ≤ (U7 : ℝ) - (A7 : ℝ) - B := hgap
    have hmonoGap : (U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ) ≤
        (U7 : ℝ) - (A7 : ℝ) - B := by linarith
    have hprod : 0 ≤ (((U7 : ℝ) - (A7 : ℝ) - B) -
          ((U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ))) *
          (((U7 : ℝ) - (A7 : ℝ) - B) +
          ((U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ))) := by
      exact mul_nonneg (sub_nonneg.mpr hmonoGap) (add_nonneg hdB hdUp)
    have hgapMono : ((U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ)) *
          ((U7 : ℝ) - (A7 : ℝ) - (BUpper7 : ℝ)) ≤
        ((U7 : ℝ) - (A7 : ℝ) - B) * ((U7 : ℝ) - (A7 : ℝ) - B) := by
      nlinarith [hprod]
    have hAB : 4 * (A7 : ℝ) * B ≤ 4 * (A7 : ℝ) * (BUpper7 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hB_le (by positivity)
    exact lt_of_le_of_lt hAB (lt_of_lt_of_le hdisc0 hgapMono)
  have hmain : (A7 : ℝ) + B + 2 * s < (U7 : ℝ) :=
    lt_of_discriminant_real hs_sq hs0 hgap hdisc
  have hsqrt_mul : Real.sqrt (A7 : ℝ) * Real.sqrt B = s := by
    dsimp [s]
    rw [← Real.sqrt_mul hA0 B]
  calc
    (Real.sqrt (A7 : ℝ) + Real.sqrt B) ^ 2
        = (A7 : ℝ) + B + 2 * (Real.sqrt (A7 : ℝ) * Real.sqrt B) := by
            rw [sq]
            nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt (le_of_lt hB)]
    _ = (A7 : ℝ) + B + 2 * s := by rw [hsqrt_mul]
    _ < (U7 : ℝ) := hmain

/-- The exact rational gate used in the Cantelli endgame. -/
theorem cantelli_scalar_identity :
    (291 / 1000 : Rat) - 257 / 2500 - 47 / 250 = 1 / 5000 := by
  norm_num

/-- The rational gate H_+(256/231) < 257/2500 from the manuscript. -/
theorem atanhUpper_256_231_lt : atanhUpper (256 / 231) 64 < 257 / 2500 := by
  native_decide

end CenteredCubeCovering.Certificates

#print axioms CenteredCubeCovering.Certificates.atanhUpper_t7_le
#print axioms CenteredCubeCovering.Certificates.discGap7_sq
#print axioms CenteredCubeCovering.Certificates.seven_dim_rational
#print axioms CenteredCubeCovering.Certificates.seven_dim_sqrt
#print axioms CenteredCubeCovering.Certificates.cantelli_scalar_identity
#print axioms CenteredCubeCovering.Certificates.atanhUpper_256_231_lt
