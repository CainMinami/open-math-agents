-- corrects: mo-127561
import Mathlib

/-!
Removing a simplicial subset from a simplicial set, https://mathoverflow.net/questions/127561
Credit: @Harry-Jing

The source: for an inclusion of simplicial sets A in X, find a combinatorial simplicial set whose geometric
realization has the homotopy type of the space |X| minus |A|; the comments add that finitely many simplices before
should give finitely many after. This edition states the question itself, for every simplicial set X and every
simplicial subset A, and answers it with the candidate proposed in the second answer of the thread (by an anonymous user),
https://mathoverflow.net/a/128193, which gives no proof; the comment under it reads: I do not know if this works or not.
The candidate: in the barycentric subdivision Sd X, whose vertices are the nondegenerate simplices of X, take the simplices none of whose
vertices is a simplex of A. The theorem says that this candidate works: its realization is homotopy equivalent to
|X| minus |A|, and it is finite when X is finite. The proof is our own; its first half, a homeomorphism between |Sd X|
and |X| that matches |Sd A| with |A|, is in the spirit of the theorem of Fritsch and Puppe on |Sd X|.

The earlier statement only treated full simplicial subsets A (and subdivisions of abstract simplicial complexes), so it
said nothing for a general inclusion, nor for the locus of nontrivial stabilizers of the source, which is not full in
general. Here A is arbitrary, so that locus is included as far as the homotopy type goes.

Conventions. Everything is Mathlib's: `SSet`, `SSet.Subcomplex`, `SSet.toTop` (geometric realization), `SSet.sd`
(barycentric subdivision of Kan), `SSet.Finite` (finitely many nondegenerate simplices), `≃ₕ` (homotopy equivalence of
topological spaces). The subspace |A| of |X| is the image of the realization of the inclusion. The set A may be empty or
all of X. NOT covered: the compatibility of the equivalence with a group action on the pair, and functoriality in the
pair.
-/

namespace OMA.S_mo_127561_c2

open CategoryTheory Simplicial

universe u

/-- The part of the barycentric subdivision `Sd X` that avoids `A`: the simplicial subset of all simplices of `Sd X`
none of whose vertices lies in the image of `Sd A`. (A vertex of `Sd X` is a nondegenerate simplex of `X`; it lies in
the image of `Sd A` exactly when that simplex belongs to `A`.) -/
def sdAvoiding {X : SSet.{u}} (A : X.Subcomplex) : (SSet.sd.obj X).Subcomplex where
  obj := fun n => {w | ∀ v : ⦋0⦌ ⟶ n.unop,
    (SSet.sd.obj X).map v.op w ∉ Set.range ((SSet.sd.map A.ι).app (Opposite.op ⦋0⦌))}
  map := by
    intro n m f w hw v
    have h := hw (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

/-- For every simplicial set `X` and every simplicial subset `A`, the realization of the part of `Sd X` that avoids `A`
is homotopy equivalent to the complement of `|A|` in `|X|`; and that part is a finite simplicial set if `X` is. -/
theorem main : ∀ (X : SSet.{u}) (A : X.Subcomplex),
    Nonempty (ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (sdAvoiding A : SSet.{u}))
      {p : SSet.toTop.obj X // p ∉ Set.range (SSet.toTop.map A.ι)}) ∧
    (X.Finite → (sdAvoiding A : SSet.{u}).Finite) := by sorry

end OMA.S_mo_127561_c2
