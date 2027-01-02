-- corrects: mo-70882
import Mathlib

/-!
Annulators for minimal primes in group cohomology, https://mathoverflow.net/questions/70882
Credit: @pankajarm
Background result in commutative algebra, for the model situation in which the ring is a finite product
of integral domains (one factor per index, as Quillen's correspondence attaches one minimal prime to each
conjugacy class of maximal elementary abelian subgroups): the kernel of the i-th projection is a prime
ideal, it is minimal, it is exactly the annihilator of the explicit idempotent `Pi.single i 1`, distinct
indices give distinct ideals, and every minimal prime arises this way. Group cohomology itself, the ring
H^{2*}(G; F_p), Quillen's theorem and the construction of an annihilator element there are not covered.
-/

namespace OMA.S_mo_70882_c2

/-- The kernel of the projection to the `i`-th factor. -/
def proj (ι : Type) (R : ι → Type) [∀ i, CommRing (R i)] (i : ι) : Ideal (∀ j, R j) :=
  RingHom.ker (Pi.evalRingHom R i)

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ι → Type) [∀ i, CommRing (R i)]
      [∀ i, IsDomain (R i)],
      (∀ i : ι, (proj ι R i).IsPrime ∧
          (∀ x : ∀ j, R j, x * Pi.single i 1 = 0 ↔ x ∈ proj ι R i) ∧
          (∀ Q : Ideal (∀ j, R j), Q.IsPrime → Q ≤ proj ι R i → Q = proj ι R i)) ∧
        (∀ i j : ι, proj ι R i = proj ι R j → i = j) ∧
        (∀ Q : Ideal (∀ j, R j), Q.IsPrime →
          (∀ Q' : Ideal (∀ j, R j), Q'.IsPrime → Q' ≤ Q → Q' = Q) →
          ∃ i : ι, Q = proj ι R i) := by sorry

end OMA.S_mo_70882_c2
