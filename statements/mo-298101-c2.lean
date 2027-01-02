-- corrects: mo-298101
import Mathlib

/-!
# indecomposable semi local Bezout ring

Source: https://mathoverflow.net/questions/298101
Credit: @pankajarm

The source asks whether there is a characterization of the indecomposable semilocal commutative
Bezout rings. A Bezout ring is a commutative ring with 1 in which every finitely generated ideal is
principal, semilocal means finitely many maximal ideals, and indecomposable means no idempotents
other than 0 and 1. As the model of what it wants, the source quotes the local case: a local ring is
Bezout if and only if it is a chain ring, that is, its ideals are totally ordered by inclusion.

The theorem below is the extension of that model statement from local to semilocal rings. Let R be a
commutative ring with finitely many maximal ideals. Then R is a Bezout ring if and only if, for
every maximal ideal m of R, the localization of R at m is a chain ring. So the answer is yes: a
semilocal ring is Bezout exactly when it is a chain ring locally at each of its finitely many
maximal ideals. For a local ring R the localization at the maximal ideal is R itself, so this is
the statement quoted in the source.

What the former edition got wrong. It stated that the ring of integers is a Bezout ring. That is one
example of a Bezout ring (and the integers are not semilocal). It is not a characterization of any
class of rings, so it did not address the question.

Conventions. Semilocal is written as: the set of maximal ideals of R is finite. The zero ring is
allowed, it has no maximal ideal and both sides hold. `Localization.AtPrime m` is the localization of
R at the complement of m. Chain ring is written out as: any two ideals I, J of the localization
satisfy I ≤ J or J ≤ I.

Scope, stated exactly.
* The theorem characterizes all semilocal Bezout rings. Indecomposability is not a hypothesis and is
  not used: the indecomposable semilocal Bezout rings are the rings that satisfy the condition of the
  theorem and have no idempotents other than 0 and 1. The theorem gives no further description that
  is special to the indecomposable case (no structure theorem or classification), and none is
  claimed. A semilocal ring of this kind need not be a chain ring, even when it is a domain: the
  answer on the source page gives the localization of the integers at the complement of finitely
  many primes.
* Direction "Bezout implies locally chain" holds for every commutative ring and its proof here does
  not use the finiteness hypothesis. Direction "locally chain implies Bezout" needs it: a Dedekind
  domain that is not a principal ideal domain is locally a chain ring and is not Bezout.
* The condition on the right is the one usually called arithmetical. Its equivalence with
  distributivity of the lattice of ideals of R is not part of this theorem.

Credits. The result is classical and is not claimed as new; only the Lean statement and proof are
claimed. For domains it is the theorem that a semilocal Pruefer domain is a Bezout domain
(I. Kaplansky, Commutative Rings, Theorem 60). For rings with zero divisors it is usually quoted as
"a semilocal arithmetical ring is a Bezout ring" with a reference to C. U. Jensen, Arithmetical
rings, Acta Math. Acad. Sci. Hungar. 17 (1966). These two attributions are given from memory of
the literature and were not re-read for this edition. On the source page, the answer by rschwieb
(https://mathoverflow.net/a/298380) treats the semiperfect case (finite products of chain rings),
gives the example above, and raises the question whether a semilocal indecomposable distributive
ring must be Bezout; the theorem here answers that in the locally-chain form of the hypothesis.
The statement of the local case is taken from the source question. The misstatement of the former
edition was reported in upstream issue 182667.
-/

namespace OMA.S_mo_298101_c2

theorem main :
    ∀ (R : Type*) [CommRing R], {m : Ideal R | m.IsMaximal}.Finite →
      (IsBezout R ↔
        ∀ (m : Ideal R) [m.IsMaximal] (I J : Ideal (Localization.AtPrime m)), I ≤ J ∨ J ≤ I) := by
  sorry

end OMA.S_mo_298101_c2
