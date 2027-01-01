-- corrects: mo-70812
import Mathlib

/-!
# Linear changes of indices in multiple sums

MathOverflow 70812 asks how to generate bounds and strides for prescribed linear
coordinates. Both examples have integer polyhedral domains C x ≤ b (include
nonnegativity as rows). Use ordered rows of A for the new coordinates, for
instance (λ, μ, n) or (δ, μ, p, p-k-σ, n, k). A single nonzero prescribed
form can be completed by retaining every coordinate except one with nonzero
coefficient. Constant shifts of coordinates can be added after enumeration.

Loop over the finite residue box of side D = |det A|, discarding residues
outside the image lattice. In each branch y = r + D z, so the stride is D.
Each transformed inequality contributes a floor upper or ceiling lower bound
at its last nonzero column. Intersect bounds by taking the greatest lower
and least upper limits, leaving missing ends infinite. Prefixes may have
empty inner ranges. This method need not minimize the number of branches.

The subtype sum denotes the multiple sum over these ranges. Nonnegative
extended values allow arbitrary regrouping even when the total is infinite.
-/

namespace OMA.S_mo_70812_c2
open Matrix

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

variable {d q : ℕ}

def stride (A : Sq d) : ℤ := |A.det|

def back (A : Sq d) : Sq d :=
  if 0 ≤ A.det then A.adjugate else -A.adjugate

def offset (A : Sq d) (r : Vec d) : Vec d :=
  fun i => (back A *ᵥ r) i / stride A

def oldIndex (A : Sq d) (r z : Vec d) : Vec d :=
  offset A r + back A *ᵥ z

def newIndex (A : Sq d) (r z : Vec d) : Vec d :=
  r + stride A • z

def limits (a : Vec d) (b : ℤ) (z : Vec d) : Prop :=
  ((∀ j, a j = 0) → 0 ≤ b) ∧
  ∀ i, a i ≠ 0 → (∀ j, i < j → a j = 0) →
    let t := b - ∑ j : Fin d, if j < i then a j * z j else 0
    if 0 < a i then z i ≤ t / a i else -(t / (-a i)) ≤ z i

def ranges (A : Sq d) (C : Matrix (Fin q) (Fin d) ℤ) (b : Vec q)
    (r z : Vec d) : Prop :=
  (∀ i, 0 ≤ r i ∧ r i < stride A) ∧ A *ᵥ offset A r = r ∧
  ∀ j, limits ((C * back A) j) (b j - (C *ᵥ offset A r) j) z

theorem main : ∀ (d q : ℕ) (A : Sq d) (_ : A.det ≠ 0)
    (C : Matrix (Fin q) (Fin d) ℤ) (b : Vec q),
    ∃ e : {p : Vec d × Vec d // ranges A C b p.1 p.2} ≃
        {x : Vec d // C *ᵥ x ≤ b},
      (∀ p, (e p).val = oldIndex A p.val.1 p.val.2 ∧
        A *ᵥ (e p).val = newIndex A p.val.1 p.val.2) ∧
      ∀ f : Vec d → Vec d → ENNReal,
        (∑' x : {x : Vec d // C *ᵥ x ≤ b}, f x.val (A *ᵥ x.val)) =
        ∑' p : {p : Vec d × Vec d // ranges A C b p.1 p.2},
          f (oldIndex A p.val.1 p.val.2) (newIndex A p.val.1 p.val.2) := by
  sorry

end OMA.S_mo_70812_c2
