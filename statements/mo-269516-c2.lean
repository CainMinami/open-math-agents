-- corrects: mo-269516
import Mathlib

/-!
For a primitive irreducible equation f = ∑ cⱼ(x)tʲ of positive t-degree,
AdjoinRoot f is ℂ[x,w] by Gauss's lemma. No monicity is required.
The obstruction below uses only polynomial identities over ℂ. Expanding the
two divisibilities gives two Bézout equations in the coefficients of f
and auxiliary polynomials, with no degree bound on the latter.
-/

namespace OMA.S_mo_269516_c2

open Polynomial

def pointCertificate (f : (ℂ[X])[X]) : Prop :=
  ∃ (a b : ℂ) (g u v : (ℂ[X])[X]),
    f.eval₂ (evalRingHom a) b = 0 ∧
    g.eval₂ (evalRingHom a) b = 0 ∧
    f ∣ C X - C (C a) - g * u ∧
    f ∣ X - C (C b) - g * v

theorem main :
    ∀ f : (ℂ[X])[X], Irreducible f → 0 < f.natDegree →
      ((∀ p : AdjoinRoot f, ¬ Prime p) ↔ ¬ pointCertificate f) := by sorry

end OMA.S_mo_269516_c2
