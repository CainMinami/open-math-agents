-- corrects: mo-420531
import Mathlib

open Polynomial

namespace OMA.S_mo_420531_c2

/-! Group moduli by the two division quotients. Write the quotient vector
as s times a primitive vector (a,b), completed by Bezout coefficients u,v.
Within each group H and L are fixed. For H nonzero the test uses only
sR modulo H to select a monic divisor D of H, then tests R ∣ gcd(P,Q) - D.
For H zero the selector simply normalizes L - sR. -/
theorem main : ∀ (K : Type) [Field K] [Finite K] [DecidableEq K] (P Q R : K[X]),
    gcd P Q % R = gcd (P % R) (Q % R) ↔
      ∃ s a b u v : K[X], P / R = s * a ∧ Q / R = s * b ∧ u * a + v * b = 1 ∧
        let H := b * P - a * Q
        let L := u * P + v * Q
        R ∣ gcd P Q - gcd H (L - s * R) := by sorry

end OMA.S_mo_420531_c2
