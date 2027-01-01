import OMAReductions.R_oeis_a257109_R1
import Mathlib

/-!
# Modular square tests for the squarefree part of A257109

In residue one modulo three, separate the coordinate prime to three
from the two divisible terms. Their residual binary norm is handled
by the square root of minus three in H3. Residue two calls for a
Gaussian norm. H4 removes the coprimality restriction on its shift
throughout the class five modulo twelve.
-/

namespace OMA.R_oeis_a257109_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 3 = 1 →
    n ∉ ({1, 10, 31, 34, 166, 451} : Finset ℕ) →
    ∃ t d m : ℕ, n = t^2 + 3*d^2*m ∧ ¬3 ∣ d*m ∧ Odd m ∧ IsSquare (-3 : ZMod m)

def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 3 = 2 →
    n ∉ ({2, 26, 47, 59, 278} : Finset ℕ) →
    ∃ x d m : ℕ, n = 3*x^2 + d^2*m ∧ (n%4 = 1 ∨ ¬3 ∣ x) ∧ IsSquare (-1 : ZMod m)

def H3 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare (-3 : ZMod m) → ∃ a b : ℕ, m = a^2 + 3*b^2

def H4 : Prop :=
  ∀ n x y z : ℕ, n%3 = 2 → n = 3*x^2 + y^2 + z^2 → (n%4 = 1 ∨ ¬3 ∣ x) →
    ∃ u v w : ℕ, Nat.gcd 3 u = 1 ∧ n = 3*u^2+v^2+w^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257109_R1.H1 := by
  intro one two norm rotate n sf hn ex
  simp only [Finset.mem_insert,Finset.mem_singleton] at ex
  by_cases h : n%3 = 1
  · obtain ⟨t,d,m,eq,nd,odd,sq⟩ := one n sf h (by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
    obtain ⟨a,b,ab⟩ := norm m odd sq
    have co : Nat.gcd 3 (d*a) = 1 := by
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      intro dv
      apply nd
      rw [ab,mul_add,pow_two a,← mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_left dv _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    refine ⟨d*a,t,3*d*b,co,?_⟩
    rw [eq,ab]
    ring
  · have h2 : n%3 = 2 := by omega
    obtain ⟨x,d,m,eq,shift,sq⟩ := two n sf h2 (by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega)
    obtain ⟨a,b,ab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one sq
    apply rotate n x (d*a) (d*b) h2 _ shift
    rw [eq,ab]
    ring

end OMA.R_oeis_a257109_R1_H1_R2
