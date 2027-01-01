-- corrects: mo-198735
import Mathlib

/-!
# Flatness and derived completion

https://mathoverflow.net/questions/198735

We use the derived-completion interpretation of the question. For each element
of the maximal ideal the telescope complex computing RHom(A[1/f], M) must
be acyclic. Its two terms are products of copies of M in degrees 0 and 1.
The degree-zero derived completion of A is specified by its universal map
to such modules (Stacks Project, tags 091N and 0GLN). For finitely generated
ideals this is H⁰ of the derived reflector.

We state the negative answer by asking for one non-Noetherian local ring
where faithful flatness fails for both this universal map and the literal
R⁰lim of the quotient tower. The latter uses the two-term Roos complex
in degrees 0 and 1. Its degree-zero cycles form a subring under pointwise
operations, and there are no boundaries in that degree.
-/

namespace OMA.S_mo_198735_c2

def DerivedComplete (A M : Type) [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] : Prop :=
  ∀ f ∈ IsLocalRing.maximalIdeal A,
    Function.Bijective (fun u : ℕ → M => fun n => u n - f • u (n + 1))

/-- Restriction along the unit gives Hom(B,M) ≃ Hom(A,M) for complete M. -/
def IsDerivedCompletionH0 (A B : Type) [CommRing A] [IsLocalRing A]
    [CommRing B] [Algebra A B] : Prop :=
  DerivedComplete A B ∧
    ∀ (M : Type) [AddCommGroup M] [Module A M], DerivedComplete A M →
      Function.Bijective (fun g : B →ₗ[A] M => g.comp (Algebra.linearMap A B))

noncomputable section
section Tower
variable {A : Type} [CommRing A] (I : Ideal A)

abbrev Level (n : ℕ) := A ⧸ I ^ n

def shift : (∀ n, Level I n) →+* (∀ n, Level I n) :=
  RingHom.pi fun n => (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) n.le_succ)).comp
    (Pi.evalRingHom (Level I) (n+1))

/-- The Roos complex has differential 1 - shift from degree 0 to degree 1.
There are no degree-zero boundaries. -/
def differential := (RingHom.id (∀ n, Level I n)).toAddMonoidHom - (shift I).toAddMonoidHom

def roosH0 := (RingHom.id (∀ n, Level I n)).eqLocus (shift I)

def unitMap : A →+* roosH0 I :=
  (RingHom.pi fun n : ℕ => Ideal.Quotient.mk (I ^ n)).codRestrict (roosH0 I)
    (fun _ => by apply RingHom.mem_eqLocus.mpr; funext n; rfl)

end Tower
end

theorem main : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A),
    ¬ IsNoetherianRing A ∧ (∃ t : A, IsLocalRing.maximalIdeal A = Ideal.span {t}) ∧
    (∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
      IsDerivedCompletionH0 A B ∧ ¬ (algebraMap A B).FaithfullyFlat) ∧
    ¬ (unitMap (IsLocalRing.maximalIdeal A)).FaithfullyFlat := by sorry

end OMA.S_mo_198735_c2
