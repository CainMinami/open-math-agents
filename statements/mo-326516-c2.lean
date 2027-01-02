-- corrects: mo-326516
import Mathlib

/-!
# Simple transfinite generalization of p-adic integers

Questions 1 and 2 of https://mathoverflow.net/questions/326516 by Nicholas Wierenga,
with natural series exponents. In Cantor normal form the indeterminate indexed by i
stands for ω^(ω^i), as in Gro-Tsen's comment. The polynomial constant term is the
finite part of the ordinal. We fix the universe of small ordinals.

We interpret substitution by allowing simultaneous carries at all degrees, with
additive cancellation. The first assertion verifies the quotient model independently
in unsigned terms. Two representatives coincide exactly when they balance after
moving arbitrary series of carries in both directions between X and p. In particular
the carries need not terminate. The image is used as a concrete model of the quotient.
-/

namespace OMA.S_mo_326516_c2

noncomputable section

abbrev OrdinalCoefficients := MvPolynomial Ordinal.{0} ℕ
abbrev SignedCoefficients := MvPolynomial Ordinal.{0} ℤ

def signed : OrdinalCoefficients →+* SignedCoefficients :=
  MvPolynomial.map (Nat.castRingHom ℤ)

abbrev SignedQuotient (p : OrdinalCoefficients) :=
  PowerSeries SignedCoefficients ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (signed p)}

def specialize (p : OrdinalCoefficients) :
    PowerSeries OrdinalCoefficients →+* SignedQuotient p :=
  (Ideal.Quotient.mk _).comp (PowerSeries.map signed)

abbrev OrdinalQuotient (p : OrdinalCoefficients) := (specialize p).rangeS

open PowerSeries in
theorem main : ∀ p : OrdinalCoefficients,
    (∀ a b : PowerSeries OrdinalCoefficients, specialize p a = specialize p b ↔
      ∃ u v : PowerSeries OrdinalCoefficients,
        a + X * u + C p * v = b + X * v + C p * u) ∧
    ((∀ a : OrdinalQuotient p, ∃ b, a + b = 0) ↔ 0 < MvPolynomial.constantCoeff p) ∧
    (Nonempty (OrdinalQuotient p ≃+* SignedQuotient p) ↔ 0 < MvPolynomial.constantCoeff p) := by
  sorry

end
end OMA.S_mo_326516_c2
