import OMAReductions.R_mo_360417_R1
import Mathlib.Tactic

-- Reduction mo-360417.R1.H2.R1 of step mo-360417.R1.H2
-- Credit: @joseantoniovegaruiz2
--
-- H1: the good-prime existence statement for odd prime degree:
-- for every special polynomial of odd prime degree p >= 5 there is a prime q
-- such that f mod q is squarefree and factors as one irreducible quadratic
-- factor and all other irreducible factors of odd degree.
--
-- H2: the Dedekind-Frobenius criterion: a special polynomial of odd prime degree
-- with such a good prime has Galois group S_p.

namespace OMA.R_mo_360417_R1_H2_R1

open OMA.S_mo_360417
open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, p % 2 ≠ 0 → p.Prime → 5 ≤ p →
    ∀ f : ℤ[X], Special f → f.natDegree = p →
      ∃ q : ℕ, q.Prime ∧
        ∃ s : Multiset (Polynomial (ZMod q)),
          (∀ r ∈ s, r.Monic ∧ Irreducible r) ∧
          s.Nodup ∧
          s.prod = f.map (Int.castRingHom (ZMod q)) ∧
          s.countP (fun r => r.natDegree = 2) = 1 ∧
          ∀ r ∈ s, r.natDegree = 2 ∨ r.natDegree % 2 = 1

def H2 : Prop :=
  ∀ p : ℕ, p % 2 ≠ 0 → p.Prime → 5 ≤ p →
    ∀ f : ℤ[X], Special f → f.natDegree = p →
      (∃ q : ℕ, q.Prime ∧
        ∃ s : Multiset (Polynomial (ZMod q)),
          (∀ r ∈ s, r.Monic ∧ Irreducible r) ∧
          s.Nodup ∧
          s.prod = f.map (Int.castRingHom (ZMod q)) ∧
          s.countP (fun r => r.natDegree = 2) = 1 ∧
          ∀ r ∈ s, r.natDegree = 2 ∨ r.natDegree % 2 = 1) →
      Nonempty ((f.map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin p))

theorem main : H1 → H2 → OMA.R_mo_360417_R1.H2 := by
  intro hGood hFrob p hpodd hprime hp5 f hf hdeg
  exact hFrob p hpodd hprime hp5 f hf hdeg (hGood p hpodd hprime hp5 f hf hdeg)

end OMA.R_mo_360417_R1_H2_R1
