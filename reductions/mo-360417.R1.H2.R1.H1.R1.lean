import OMAReductions.R_mo_360417_R1_H2_R1
import Mathlib.Tactic

-- Reduction mo-360417.R1.H2.R1.H1.R1 of step mo-360417.R1.H2.R1.H1
-- Credit: @joseantoniovegaruiz2
--
-- H1: Chebotarev-Dedekind conversion. If Gal(f/Q) contains a transposition
-- on the roots, then there is a prime q such that f mod q is squarefree and
-- factors as one irreducible quadratic factor and all other factors of odd degree.
--
-- H2: Transposition existence. Every special polynomial of odd prime degree p >= 5
-- has a transposition in its Galois group. This is the open group-theoretic core.

namespace OMA.R_mo_360417_R1_H2_R1_H1_R1

open OMA.S_mo_360417
open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, p % 2 ≠ 0 → p.Prime → 5 ≤ p →
    ∀ f : ℤ[X], Special f → f.natDegree = p →
      let F : ℚ[X] := f.map (Int.castRingHom ℚ)
      let T : Prop :=
        ∃ σ : F.Gal, ∃ a b : F.rootSet F.SplittingField,
          a ≠ b ∧ σ • a = b ∧ σ • b = a ∧
          ∀ x : F.rootSet F.SplittingField, x ≠ a → x ≠ b → σ • x = x
      T →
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
      let F : ℚ[X] := f.map (Int.castRingHom ℚ)
      ∃ σ : F.Gal, ∃ a b : F.rootSet F.SplittingField,
        a ≠ b ∧ σ • a = b ∧ σ • b = a ∧
        ∀ x : F.rootSet F.SplittingField, x ≠ a → x ≠ b → σ • x = x

theorem main : H1 → H2 → OMA.R_mo_360417_R1_H2_R1.H1 := by
  intro hCheb hTrans p hpodd hprime hp5 f hf hdeg
  exact hCheb p hpodd hprime hp5 f hf hdeg (hTrans p hpodd hprime hp5 f hf hdeg)

end OMA.R_mo_360417_R1_H2_R1_H1_R1
