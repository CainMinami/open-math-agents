-- corrects: mo-430561
import Mathlib

/-!
Higher Artin–Schreier homomorphism?  MathOverflow 430561.

Write the Witt length as m + 1. We work over every ring of characteristic
p^(m+1), in particular the truncated Witt ring of a field of characteristic p.
Use affine functors of points. On a field the constant cyclic scheme has
points ZMod (p^(m+1)). On a general algebra a section is a partition of unity
by orthogonal idempotents e i, with image ∑ i, i.val * e i under 1 ↦ 1.

No short exact sequence can start with this inclusion. Moreover even after
passing to its image, no additive polynomial killing 1 can be a quotient
onto the additive group. Its values are killed by p^m, so 1 has no lift
over any algebra with injective structure map (in particular any faithfully
flat cover). In the forward direction the displayed nonzero additive
polynomial is invariant under all sections, hence descends to the quotient.
-/
namespace OMA.S_mo_430561_c2
open Polynomial

def additiveOn (R : Type) [CommRing R] (F : R[X]) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (x y : A),
    aeval (x + y) F = aeval x F + aeval y F

theorem main : ∀ (p m : ℕ) (hp : Nat.Prime p) (hm : 0 < m)
    (R : Type) [CommRing R] [CharP R (p ^ (m + 1))],
    letI : NeZero p := ⟨hp.ne_zero⟩
    (∀ (K : Type) [Field K] [Algebra R K],
      ¬ Function.Injective (fun i : ZMod (p ^ (m + 1)) => (i.val : K))) ∧
    (∀ F : R[X], additiveOn R F → aeval (1 : R) F = 0 →
      ∀ (A : Type) [CommRing A] [Algebra R A],
        (∀ x : A, (p : A) ^ m * aeval x F = 0) ∧
        (Function.Injective (algebraMap R A) → ¬ ∃ x : A, aeval x F = 1)) ∧
    (let F : R[X] := C ((p : R) ^ m) * (X ^ p - X)
     F ≠ 0 ∧ additiveOn R F ∧
       ∀ (A : Type) [CommRing A] [Algebra R A] (x : A)
         (e : ZMod (p ^ (m + 1)) → A),
         (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) →
         (∑ i, e i) = 1 →
         aeval (x + ∑ i, (i.val : A) * e i) F = aeval x F) := by sorry

end OMA.S_mo_430561_c2
