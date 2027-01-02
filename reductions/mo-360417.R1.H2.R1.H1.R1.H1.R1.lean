import OMAReductions.R_mo_360417_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Reduction mo-360417.R1.H2.R1.H1.R1.H1.R1 of step mo-360417.R1.H2.R1.H1.R1.H1
-- Credit: @joseantoniovegaruiz2
--
-- H1 (Chebotarev existence): given a transposition in Gal(f), there is a prime q,
-- a prime Q of the integral closure above q, and a transposition sigma in Gal(f)
-- that is an arithmetic Frobenius at Q, with f mod q separable.
--
-- H2 (Dedekind factorization): such a transposition Frobenius forces f mod q
-- to factor as one irreducible quadratic and all other factors of odd degree.
--
-- The main theorem composes H1 and H2.

namespace OMA.R_mo_360417_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_360417
open Polynomial

noncomputable section

def H1 : Prop :=
  ∀ p : ℕ, p % 2 ≠ 0 → p.Prime → 5 ≤ p →
    ∀ f : ℤ[X], Special f → f.natDegree = p →
      let F : ℚ[X] := f.map (Int.castRingHom ℚ)
      let Transp : F.Gal → Prop := fun σ =>
        ∃ a b : F.rootSet F.SplittingField,
          a ≠ b ∧ σ • a = b ∧ σ • b = a ∧
            ∀ x : F.rootSet F.SplittingField, x ≠ a → x ≠ b → σ • x = x
      let Frob : Prop :=
        let L := F.SplittingField
        let B := integralClosure ℤ L
        letI : IsIntegralClosure B ℤ L := integralClosure.isIntegralClosure ℤ L
        letI : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L B
        letI : MulSemiringAction F.Gal B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
        letI : SMulCommClass F.Gal ℤ B :=
          ⟨fun g z b => by
            change galRestrict ℤ ℚ L B g (z • b) =
              z • galRestrict ℤ ℚ L B g b
            exact map_zsmul (galRestrict ℤ ℚ L B g) z b⟩
        ∃ q : ℕ, q.Prime ∧
          (f.map (Int.castRingHom (ZMod q))).Separable ∧
            ∃ Q : Ideal B,
              Q.IsPrime ∧ Q.under ℤ = Ideal.span {(q : ℤ)} ∧
                ∃ σ : F.Gal, Transp σ ∧ IsArithFrobAt ℤ σ Q
      (∃ σ : F.Gal, Transp σ) → Frob

def H2 : Prop :=
  ∀ p : ℕ, p % 2 ≠ 0 → p.Prime → 5 ≤ p →
    ∀ f : ℤ[X], Special f → f.natDegree = p →
      let F : ℚ[X] := f.map (Int.castRingHom ℚ)
      let Transp : F.Gal → Prop := fun σ =>
        ∃ a b : F.rootSet F.SplittingField,
          a ≠ b ∧ σ • a = b ∧ σ • b = a ∧
            ∀ x : F.rootSet F.SplittingField, x ≠ a → x ≠ b → σ • x = x
      let Frob : Prop :=
        let L := F.SplittingField
        let B := integralClosure ℤ L
        letI : IsIntegralClosure B ℤ L := integralClosure.isIntegralClosure ℤ L
        letI : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L B
        letI : MulSemiringAction F.Gal B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
        letI : SMulCommClass F.Gal ℤ B :=
          ⟨fun g z b => by
            change galRestrict ℤ ℚ L B g (z • b) =
              z • galRestrict ℤ ℚ L B g b
            exact map_zsmul (galRestrict ℤ ℚ L B g) z b⟩
        ∃ q : ℕ, q.Prime ∧
          (f.map (Int.castRingHom (ZMod q))).Separable ∧
            ∃ Q : Ideal B,
              Q.IsPrime ∧ Q.under ℤ = Ideal.span {(q : ℤ)} ∧
                ∃ σ : F.Gal, Transp σ ∧ IsArithFrobAt ℤ σ Q
      Frob →
        ∃ q : ℕ, q.Prime ∧ ∃ s : Multiset (Polynomial (ZMod q)),
          (∀ r ∈ s, r.Monic ∧ Irreducible r) ∧
            s.Nodup ∧ s.prod = f.map (Int.castRingHom (ZMod q)) ∧
            s.countP (fun r => r.natDegree = 2) = 1 ∧
            ∀ r ∈ s, r.natDegree = 2 ∨ r.natDegree % 2 = 1

theorem main : H1 → H2 → OMA.R_mo_360417_R1_H2_R1_H1_R1.H1 := by
  intro hCheb hDed p hpodd hprime hp5 f hf hdeg
  dsimp only
  intro hT
  exact hDed p hpodd hprime hp5 f hf hdeg
    (hCheb p hpodd hprime hp5 f hf hdeg hT)

end

end OMA.R_mo_360417_R1_H2_R1_H1_R1_H1_R1
