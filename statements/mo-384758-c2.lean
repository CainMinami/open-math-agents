-- corrects: mo-384758
import Mathlib

/-!
# Intersections of strict transforms
MathOverflow 384758, https://mathoverflow.net/questions/384758

We give a necessary and sufficient condition on the original ideals, local on X.
Apply it on each affine open Spec R with Y = V(I), Z₁ = V(J), Z₂ = V(K).
It works for arbitrary rings, hence also for the complex lci varieties with
the additional dimension, incidence and smoothness assumptions in the question.

The standard opens D₊(at) of Proj (⊕ Iⁿtⁿ), for a ∈ I, cover the blowup.
Their rings are R[I/a] inside R[1/a]. The strict transform of V(J) is cut
out by the kernel of the map to (R/J)[1/a]. Its fractions can be written
f/aⁿ with f ∈ Iⁿ ∩ J, since one may multiply numerator and denominator
by a power of a to clear a-torsion. Thus equality of the chart ideals
below is scheme-theoretic equality, including embedded components.

The criterion says that every f ∈ Iⁿ ∩ (J + K) splits into a J-part and
a K-part of the required I-adic order after multiplying by a power of a.
In particular ordinary distributivity in all sufficiently large degrees
suffices, a condition involving only the ideals downstairs.
-/

namespace OMA.S_mo_384758_c2

variable {R : Type} [CommRing R]

noncomputable def frac (a f : R) (n : ℕ) : Localization.Away a :=
  algebraMap R (Localization.Away a) f * IsLocalization.Away.invSelf a ^ n

def pieces (I J : Ideal R) (a : R) : Set (Localization.Away a) :=
  {x | ∃ (n : ℕ) (f : R), f ∈ I ^ n ⊓ J ∧ frac a f n = x}

def blowupChart (I : Ideal R) (a : R) : Subring (Localization.Away a) :=
  Subring.closure (pieces I ⊤ a)

def strictTransform (I J : Ideal R) (a : R) : Ideal (blowupChart I a) :=
  Ideal.span {x | x.val ∈ pieces I J a}

theorem main : ∀ (R : Type) [CommRing R] (I J K : Ideal R),
    (∀ a ∈ I, strictTransform I J a ⊔ strictTransform I K a =
      strictTransform I (J ⊔ K) a) ↔
    ∀ a ∈ I, ∀ (n : ℕ) (f : R), f ∈ I ^ n ⊓ (J ⊔ K) →
      ∃ m : ℕ, a ^ m * f ∈ (I ^ (n + m) ⊓ J) ⊔ (I ^ (n + m) ⊓ K) := by sorry

end OMA.S_mo_384758_c2
