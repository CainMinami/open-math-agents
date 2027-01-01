import OMAReductions.R_oeis_a083462_R2_H1_R1
import Mathlib

open OMA.S_oeis_a083462
namespace OMA.R_oeis_a083462_R2_H1_R1_H2_R1

/-- Each possible half-width gives at most four exponents. -/
def H1 : Prop :=
  ∀ e o d : ℕ, 1000 ≤ e → o ≤ 1000 →
    (Nat.digits 10 (o+2^e)).length = d+d →
    151 ≤ d ∧ d ≤ e ∧ ∃ j : ℕ, j ≤ 3 ∧ e+j = Nat.log 2 (10^(d+d))

/-- The leading block and the reflected block are determined by
Euclidean division by 5^d. Adapted from the decimal packing
argument of the parent R2, now at half of the total width. -/
def H2 : Prop :=
  ∀ e o d : ℕ, 10 ≤ d → d ≤ e → o ≤ 1000 →
    (Nat.digits 10 (o+2^e)).length = d+d → isPalindrome (o+2^e) →
    let z := 2^(e-d)
    Nat.ofDigits 10 (Nat.digits 10 (z/5^d)).reverse = o + 2^d*(z%5^d)

/-- Split off the ten low binary bits and compute the independent
period-ten residue test implied by even decimal length. -/
def H3 : Prop :=
  ∀ e o d r b : ℕ, 10 ≤ d → o ≤ 1000 → 11 ∣ o+2^e → b = o+2^d*r →
    b%1024=o ∧ b/1024=2^(d-10)*r ∧ (b%1024+2^(e%10))%11=0

/-- Four quotient tests per half-width. The only decimal operation
left is reversing the quotient. Its upper binary bits must exactly
match a scaled remainder modulo 5^d. -/
def H4 : Prop :=
  ∀ d j : ℕ, 151 ≤ d → j ≤ 3 →
    let e := Nat.log 2 (10^(d+d)) - j
    let z := 2^(e-d)
    let b := Nat.ofDigits 10 (Nat.digits 10 (z/5^d)).reverse
    b/1024 = 2^(d-10)*(z%5^d) →
    b%1024 ≤ 1000 → (b%1024+2^(e%10))%11 = 0 → b%1024 ∈ knownPositives

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a083462_R2_H1_R1.H2 := by
  intro widths halves bits test e he high r m o le small even eleven mid
  have pal : isPalindrome (o+2^e) :=
    (OMA.R_oeis_a083462_R2.outer_inner e o (by omega) small).mpr
      ⟨show r+o=m from by unfold o; omega,mid⟩
  obtain ⟨d,hd⟩ := even
  obtain ⟨dl,de,j,hj,ej⟩ := widths e o d he small hd
  have eq := halves e o d (by omega) de small hd pal
  obtain ⟨low,top,mod11⟩ := bits e o d _ _ (by omega) small eleven eq
  have h := test d j dl hj
  rw [←ej,Nat.add_sub_cancel] at h
  rw [←low]
  exact h top (low.trans_le small) mod11

end OMA.R_oeis_a083462_R2_H1_R1_H2_R1

