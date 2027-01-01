import OMAReductions.R_oeis_a220848_R1_H1_R1_H2_R1
import Mathlib

/-!
# Eliminating the third prime from the shared divisor collision

For fixed p and b the collision equation determines h modulo p^5.
The map F gains one power of p at each iteration, since subtracting
two values produces a factor p times the difference of the inputs.
The term omitted from the equation is a multiple of p^5.
The size bounds then recover h exactly from this single residue.

The remaining problem is a divisibility test on a pair of primes.
In particular b must divide 1+p*h for the computed residue, a filter
which can be applied before testing h for primality.
-/

namespace OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p b h : ℕ, p.Prime → b.Prime → b < p^2 →
    h*(1+p*h) = b*(1+p^2+p^3*b+p^5*b^2) →
    let F : ℤ → ℤ := fun x => b*(1+(p:ℤ)^2+(p:ℤ)^3*b)-(p:ℤ)*x^2
    p^2*b < h ∧ h = (F^[5] 0 % (p:ℤ)^5).toNat

def H2 : Prop :=
  ∀ p b : ℕ, p.Prime → b.Prime → Odd p → p < b → b < p^2 →
    let F : ℤ → ℤ := fun x => b*(1+(p:ℤ)^2+(p:ℤ)^3*b)-(p:ℤ)*x^2
    let x := (F^[5] 0 % (p:ℤ)^5).toNat
    p^2*b < x → b ∣ 1+p*x → x.Prime → ¬ x ∣ 1+p^2+p^3*b+p^5*b^2

theorem main : H1 → H2 → OMA.R_oeis_a220848_R1_H1_R1_H2_R1.H1 := by
  intro liftTest forbid p b h hp hb hh odd lt hb2 large eq
  obtain ⟨big, form⟩ := liftTest p b h hp hb hb2 eq
  have ne : h ≠ b := by nlinarith [hp.two_le, hb.pos]
  have db : b ∣ 1+p*h := by
    have hd : b ∣ h*(1+p*h) := by rw [eq]; exact dvd_mul_right _ _
    exact (hb.dvd_mul.mp hd).resolve_left (fun u => ne ((Nat.prime_dvd_prime_iff_eq hb hh).mp u).symm)
  have dh : h ∣ 1+p^2+p^3*b+p^5*b^2 := by
    have hd : h ∣ b*(1+p^2+p^3*b+p^5*b^2) := by rw [← eq]; exact dvd_mul_right _ _
    exact (hh.dvd_mul.mp hd).resolve_left (fun u => ne ((Nat.prime_dvd_prime_iff_eq hh hb).mp u))
  rw [form] at big db hh dh
  exact forbid p b hp hb odd lt hb2 big db hh dh

end OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H1_R1
