import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
A palindrome has matching outer blocks of every width. Use two more than twice the
decimal length of the exponent as the width. The trailing block can be
computed modulo a power of ten, and the leading block is determined
by the fractional part of a real logarithm. Unless the base is divisible
by eleven, only even integer parts are relevant. The remaining question
is avoidance of one explicit interval for each exponent.
-/

namespace OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a339624

def H1 : Prop := ∀ m : ℕ, 0 < m → Pal m →
  ¬ 10 ∣ m ∧ (Even (Nat.digits 10 m).length → 11 ∣ m) ∧
  ∀ t : ℕ, t ≤ (Nat.digits 10 m).length →
    m / 10^((Nat.digits 10 m).length-t) =
      Nat.ofDigits 10 (Nat.digitsAppend 10 t (m%10^t)).reverse

def H2 : Prop := ∀ n k : ℕ, 10 ≤ n → 40 < k →
  let t := 2*(Nat.log 10 k+2)
  let x := (k:ℝ) * Real.logb 10 n
  let L := (Nat.digits 10 (n^k)).length
  L = ⌊x⌋₊+1 ∧ t ≤ L ∧
    ∀ a : ℕ, n^k / 10^(L-t) = a →
      Real.logb 10 a ≤ Int.fract x + (t:ℝ) - 1 ∧
        Int.fract x + (t:ℝ) - 1 < Real.logb 10 ((a:ℝ)+1)

def H3 : Prop := ∀ n k : ℕ, 60 < n → n ≤ 75 → 40 < k → ¬ 10 ∣ n →
  let x := (k:ℝ) * Real.logb 10 n
  let t := 2*(Nat.log 10 k+2)
  let a : ℕ := Nat.ofDigits 10 (Nat.digitsAppend 10 t (n^k%10^t)).reverse
  (11 ∣ n ∨ Even ⌊x⌋₊) →
    Int.fract x + (t:ℝ) - 1 ∉ Set.Ico (Real.logb 10 a) (Real.logb 10 ((a:ℝ)+1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro outer logs avoid n k hu hn _ hk hp
  obtain ⟨h10,h11,hblock⟩ := outer (n^k) (by positivity) hp
  have hten : ¬ 10 ∣ n := fun h => h10 (h.trans (dvd_pow_self n (by omega)))
  obtain ⟨hL,ht,hint⟩ := logs n k (by omega) hk
  have he : 11 ∣ n ∨ Even ⌊(k:ℝ)*Real.logb 10 n⌋₊ := by
    by_cases h : Even (Nat.digits 10 (n^k)).length
    · exact Or.inl ((show Nat.Prime 11 by decide).dvd_of_dvd_pow (h11 h))
    · right
      rw [hL,Nat.even_add_one] at h
      exact not_not.mp h
  exact avoid n k hn hu hk hten he (hint _ (hblock _ ht))

end OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

