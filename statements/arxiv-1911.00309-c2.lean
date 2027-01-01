-- corrects: arxiv-1911.00309
import Mathlib

/-!
# The conjecture on NIP fields

Source: Sylvy Anscombe and Franziska Jahnke, *Characterizing NIP henselian fields*,
https://arxiv.org/abs/1911.00309v3, Section 1, Conjecture 1.1.

Quote: "Let K be an infinite NIP field. Then K is separably closed, real closed or admits a
non-trivial henselian valuation."

**What was wrong.** The previous version stated Lemma 6.4, which the paper proves: the largest
convex `p`-divisible subgroup of an ordered abelian group is definable. It contained no field.

**What changed.** `main` is now Conjecture 1.1.

Notes.
* `IsNIP K`: no formula `φ(x; y)` in the language of rings has the independence property in `K`.
  The tuples `x` and `y` are finite. A formula has the independence property in the theory of `K`
  exactly when it shatters a set of every finite size in `K`, so no larger model is needed.
  Parameters can be moved into `y`, so formulas without parameters suffice.
* `FirstOrder.Ring.CompatibleRing K` is the structure of `K` in the language of rings. It exists
  for every field and is unique.
* A valuation is given by its valuation ring `A`. It is non-trivial when `A ≠ ⊤` and henselian when
  `A` is a henselian local ring.
-/

namespace OMA.S_arxiv_1911_00309_c2

open FirstOrder

/-- No formula of the language of rings has the independence property in `K`. -/
def IsNIP (K : Type) [Field K] [FirstOrder.Ring.CompatibleRing K] : Prop :=
  ∀ (m n : ℕ) (φ : Language.ring.Formula (Fin m ⊕ Fin n)),
    ∃ k : ℕ, ¬ ∃ (a : Fin k → Fin m → K) (b : Set (Fin k) → Fin n → K),
      ∀ (i : Fin k) (S : Set (Fin k)), φ.Realize (Sum.elim (a i) (b S)) ↔ i ∈ S

/-- Conjecture 1.1 of arXiv:1911.00309. -/
theorem main :
    ∀ (K : Type) [Field K] [Infinite K] [FirstOrder.Ring.CompatibleRing K], IsNIP K →
      IsSepClosed K ∨ IsRealClosed K ∨
        ∃ A : ValuationSubring K, A ≠ ⊤ ∧ HenselianLocalRing A := by
  sorry

end OMA.S_arxiv_1911_00309_c2
