import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R4
import Mathlib

/-
Proof of `Goormaghtigh.goormaghtigh_conjecture.R4.H1` (consecutive-square sandwiches for
`(m, n) = (5, 3)` and `(m, n) = (7, 3)`).

1. For `(m, n) = (5, 3)`: `4 * (repunit x 5) - 3 = (2 * y + 1)^2` satisfies
   `(2 x^2 + x)^2 < (2 y + 1)^2 ≤ (2 x^2 + x + 1)^2`, with strict inequality on the right for
   all `x ≥ 3` (impossible between consecutive squares) and equality at `x = 2`, giving
   `repunit 2 5 = 31` uniquely.
2. For `(m, n) = (7, 3)`: `16 * (4 * repunit x 7 - 3) = (8 y + 4)^2` satisfies
   `(8 x^3 + 4 x^2 + 3 x + 2)^2 < (8 y + 4)^2 < (8 x^3 + 4 x^2 + 3 x + 3)^2` for all `x ≥ 6`,
   and direct checks rule out `x ∈ {2, 3, 4, 5}`.
-/

open Goormaghtigh

private lemma repunit_three_val (y : ℕ) : repunit y 3 = 1 + y + y ^ 2 := by
  simp [repunit, Finset.sum_range_succ]

private lemma repunit_five_val (x : ℕ) : repunit x 5 = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
  simp [repunit, Finset.sum_range_succ]

private lemma repunit_seven_val (x : ℕ) :
    repunit x 7 = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 := by
  simp [repunit, Finset.sum_range_succ]

private lemma not_sq_of_between {a b : ℕ} (h1 : a ^ 2 < b ^ 2) (h2 : b ^ 2 < (a + 1) ^ 2) :
    False := by
  have hlt1 : a < b := by nlinarith
  have hlt2 : b < a + 1 := by nlinarith
  omega

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R4.H1 := by
  intro x y m n hx hxy _ _ hmn heq
  rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case `(m, n) = (5, 3)`
    rw [repunit_five_val] at heq ⊢
    rw [repunit_three_val] at heq
    by_cases hx2 : x = 2
    · subst hx2; left; norm_num
    · exfalso
      have hx3 : 3 ≤ x := by omega
      have hsq : (2 * y + 1) ^ 2 = 4 * x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 + 4 * x + 1 := by
        nlinarith
      have hlo : (2 * x ^ 2 + x) ^ 2 < (2 * y + 1) ^ 2 := by nlinarith
      have hhi : (2 * y + 1) ^ 2 < (2 * x ^ 2 + x + 1) ^ 2 := by
        have hdiff : (4 * x ^ 4 + 4 * x ^ 3 + 4 * x ^ 2 + 4 * x + 1) + x * (x - 2) =
            (2 * x ^ 2 + x + 1) ^ 2 := by
          zify [show 2 ≤ x by omega]; ring
        have hpos : 0 < x * (x - 2) := Nat.mul_pos (by omega) (by omega)
        nlinarith
      exact not_sq_of_between hlo hhi
  · -- Case `(m, n) = (7, 3)`
    exfalso
    rw [repunit_seven_val, repunit_three_val] at heq
    by_cases hx6 : 6 ≤ x
    · have hsq : (8 * y + 4) ^ 2 =
          64 * x ^ 6 + 64 * x ^ 5 + 64 * x ^ 4 + 64 * x ^ 3 + 64 * x ^ 2 + 64 * x + 16 := by
        nlinarith
      have hlo : (8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 2) ^ 2 < (8 * y + 4) ^ 2 := by
        have hxpos : 0 < x := by omega
        have hx2 : 0 < x ^ 2 := by positivity
        have hx3 : 0 < x ^ 3 := by positivity
        nlinarith
      have hhi : (8 * y + 4) ^ 2 < (8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 3) ^ 2 := by
        have hxz : (6 : ℤ) ≤ x := by exact_mod_cast hx6
        have hdiff : ((8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 3 : ℤ) ^ 2) -
            (64 * (x : ℤ) ^ 6 + 64 * (x : ℤ) ^ 5 + 64 * (x : ℤ) ^ 4 + 64 * (x : ℤ) ^ 3 +
              64 * (x : ℤ) ^ 2 + 64 * (x : ℤ) + 16) =
            8 * (x : ℤ) ^ 3 - 31 * (x : ℤ) ^ 2 - 46 * (x : ℤ) - 7 := by ring
        have hpos : (0 : ℤ) < 8 * (x : ℤ) ^ 3 - 31 * (x : ℤ) ^ 2 - 46 * (x : ℤ) - 7 := by
          have h1 : (0 : ℤ) < (x : ℤ) ^ 2 * (8 * (x : ℤ) - 31) - 46 * (x : ℤ) - 7 := by
            have h2 : (36 : ℤ) ≤ (x : ℤ) ^ 2 := by nlinarith
            have h3 : (17 : ℤ) ≤ 8 * (x : ℤ) - 31 := by omega
            nlinarith
          linarith
        have hsqz : ((8 * y + 4 : ℤ) ^ 2) =
            64 * (x : ℤ) ^ 6 + 64 * (x : ℤ) ^ 5 + 64 * (x : ℤ) ^ 4 + 64 * (x : ℤ) ^ 3 +
              64 * (x : ℤ) ^ 2 + 64 * (x : ℤ) + 16 := by exact_mod_cast hsq
        have hltz : ((8 * y + 4 : ℤ) ^ 2) < ((8 * x ^ 3 + 4 * x ^ 2 + 3 * x + 3 : ℤ) ^ 2) := by
          linarith
        exact_mod_cast hltz
      exact not_sq_of_between hlo hhi
    · interval_cases x
      · -- x = 2: 1 + y + y^2 = 127 -> y(y+1) = 126 (10*11=110, 11*12=132)
        have : y * (y + 1) = 126 := by nlinarith
        have hy10 : y ≤ 10 ∨ 11 ≤ y := by omega
        rcases hy10 with h | h <;> nlinarith
      · -- x = 3: 1 + y + y^2 = 1093 -> y(y+1) = 1092 (32*33=1056, 33*34=1122)
        have : y * (y + 1) = 1092 := by nlinarith
        have hy32 : y ≤ 32 ∨ 33 ≤ y := by omega
        rcases hy32 with h | h <;> nlinarith
      · -- x = 4: 1 + y + y^2 = 5461 -> y(y+1) = 5460 (73*74=5402, 74*75=5550)
        have : y * (y + 1) = 5460 := by nlinarith
        have hy73 : y ≤ 73 ∨ 74 ≤ y := by omega
        rcases hy73 with h | h <;> nlinarith
      · -- x = 5: 1 + y + y^2 = 19531 -> y(y+1) = 19530 (139*140=19460, 140*141=19740)
        have : y * (y + 1) = 19530 := by nlinarith
        have hy139 : y ≤ 139 ∨ 140 ≤ y := by omega
        rcases hy139 with h | h <;> nlinarith
