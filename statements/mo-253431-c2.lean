-- corrects: mo-253431
import Mathlib

/-!
Geometric consequences of Kreisel–Putnam in simplicial sets.
Source https://mathoverflow.net/questions/253431

A subobject of Δ[n] is specified by its nondegenerate faces, closed under
subfaces. Indeed each monotone map into [n] factors through its image face
by a split surjection. Thus this model also describes the pullback of any
simplicial subset along any simplex. Heyting negation is the largest
disjoint subcomplex, not the point-set complement in the realization.
-/

namespace OMA.S_mo_253431_c2

abbrev Face (n : ℕ) := {s : Finset (Fin (n + 1)) // s.Nonempty}

structure Sieve (n : ℕ) where
  mem : Face n → Prop
  down : ∀ {s t : Face n}, t.val ⊆ s.val → mem s → mem t

def neg {n : ℕ} (A : Sieve n) : Sieve n where
  mem s := ∀ t : Face n, t.val ⊆ s.val → ¬ A.mem t
  down h hs t ht := hs t (ht.trans h)

/-- Union of closed geometric faces in barycentric coordinates. -/
def realization {n : ℕ} (D : Sieve n) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (n + 1)) ∧
    ∃ s : Face n, D.mem s ∧ ∀ i, i ∉ s.val → x i = 0}

/-- On each standard simplex the realization of a negated subobject
is convex and, whenever inhabited, contractible. -/
theorem main : ∀ (n : ℕ) (A : Sieve n),
    Convex ℝ (realization (neg A)) ∧
    ((realization (neg A)).Nonempty → ContractibleSpace ↥(realization (neg A))) := by sorry

end OMA.S_mo_253431_c2
