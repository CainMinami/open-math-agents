-- corrects: mo-485444
import Mathlib

namespace OMA.S_mo_485444_c2

/-!
MO 485444.  The restriction of a species need not specify its extension.
We evaluate the entire fibre at M.  The formula uses only finite tables of
complex numbers, the module operations and isomorphisms, and the input
trivial-source species.  It applies to every M, in particular to individual
non-trivial-source summands of an almost split middle term.

Right actions are left actions of the opposite group.  We present the
complexified split Green ring directly on finite-dimensional modules.
Only direct sums, not arbitrary short exact sequences, impose additivity.
-/

noncomputable section
open MvPolynomial
open scoped TensorProduct

structure RepMod (k G : Type) [Field k] [Group G] where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module k V]
  [finV : FiniteDimensional k V]
  ρ : Representation k Gᵐᵒᵖ V

variable {k G : Type} [Field k] [Group G] in
instance (A : RepMod k G) : AddCommGroup A.V := A.addV

variable {k G : Type} [Field k] [Group G] in
instance (A : RepMod k G) : Module k A.V := A.modV

variable {k G : Type} [Field k] [Group G] in
instance (A : RepMod k G) : FiniteDimensional k A.V := A.finV

variable (k G : Type) [Field k] [Group G]

def line : RepMod k G where
  V := k
  ρ := Representation.trivial k Gᵐᵒᵖ k

variable {k G}

def plus (A B : RepMod k G) : RepMod k G where
  V := A.V × B.V
  ρ := A.ρ.prod B.ρ

def times (A B : RepMod k G) : RepMod k G where
  V := A.V ⊗[k] B.V
  ρ := A.ρ.tprod B.ρ

/-- A p-permutation module, equivalently a summand of a permutation module. -/
def TrivialSource (A : RepMod k G) : Prop :=
  ∃ (B : RepMod k G) (n : ℕ) (b : Module.Basis (Fin n) k (A.V × B.V)),
    ∀ g : Gᵐᵒᵖ, ∀ i, ∃ j, (A.ρ.prod B.ρ) g (b i) = b j

variable (k G)
abbrev Budget := RepMod k G → ℕ
abbrev Test := MvPolynomial (RepMod k G) ℂ × (Budget k G → ℝ)

/-- The second coordinate bounds the error per unit of mesh when rounding
each variable in its prescribed disk. Only the first enters the ideal. -/
def relations : Set (Test k G) :=
  {q | q = (X (line k G) - 1, fun _ => 1) ∨
    (∃ A B : RepMod k G, Nonempty (Representation.Equiv A.ρ B.ρ) ∧
      q = (X A - X B, fun _ => 2)) ∨
    (∃ A B : RepMod k G, q = (X (plus A B) - (X A + X B), fun _ => 3)) ∨
    (∃ A B : RepMod k G, q = (X (times A B) - X A * X B,
      fun r => 1 + (r A : ℝ) + (r B : ℝ)))}

def greenIdeal : Ideal (MvPolynomial (RepMod k G) ℂ) :=
  Ideal.span (Prod.fst '' relations k G)

abbrev Green := MvPolynomial (RepMod k G) ℂ ⧸ greenIdeal k G

variable {k G}
def cls (A : RepMod k G) : Green k G :=
  Ideal.Quotient.mkₐ ℂ (greenIdeal k G) (X A)

variable (k G)
def trivialRing : Subalgebra ℂ (Green k G) :=
  Algebra.adjoin ℂ (cls '' {A : RepMod k G | TrivialSource A})

variable {k G}
def trCls (A : RepMod k G) (h : TrivialSource A) : trivialRing k G :=
  ⟨cls A, Algebra.subset_adjoin ⟨A, h, rfl⟩⟩

def tests (t : trivialRing k G →ₐ[ℂ] ℂ) : Set (Test k G) :=
  relations k G ∪ {q | ∃ (A : RepMod k G) (h : TrivialSource A),
    q = (X A - C (t (trCls A h)), fun _ => 1)}

abbrev Mesh := {d : ℝ // 0 < d}
abbrev Grid := ℕ → Mesh → Finset ℂ

def IsGrid (D : Grid) : Prop :=
  ∀ (r : ℕ) (d : Mesh), (∀ w ∈ D r d, ‖w‖ ≤ (r : ℝ)) ∧
    ∀ z : ℂ, ‖z‖ ≤ (r : ℝ) → ∃ w ∈ D r d, dist z w ≤ d.val

variable (t : trivialRing k G →ₐ[ℂ] ℂ) (M : RepMod k G)

/- Exactly the finitely many module coordinates needed in this table. -/
open scoped Classical in
def coords (F : Finset (tests t)) : Finset (RepMod k G) :=
  insert M (F.biUnion fun q => q.val.1.vars)

open scoped Classical in
def entries (S : Finset (RepMod k G)) (D : Grid) (r : Budget k G) (d : Mesh)
    (a : ∀ i : S, ↥(D (r i.val) d)) (A : RepMod k G) : ℂ :=
  if h : A ∈ S then (a ⟨A, h⟩).val else 0

/-- A finite union of disks. Each centre comes from a finite grid table
passing the indicated polynomial tests with the stated error margins. -/
def disks (D : Grid) (r : Budget k G) (F : Finset (tests t)) (d : Mesh) : Set ℂ :=
  {z | ∃ a : ∀ i : ↥(coords t M F), ↥(D (r i.val) d),
    let y := entries (coords t M F) D r d a
    dist z (y M) ≤ d.val ∧
    ∀ q ∈ F, ‖eval y q.val.1‖ ≤ d.val * q.val.2 r}

/-- The fibre evaluated at M with prescribed upper bounds on the moduli
of the values on all modules. -/
def boundedValues (r : Budget k G) : Set ℂ :=
  {z | ∃ s : Green k G →ₐ[ℂ] ℂ, s.comp (trivialRing k G).val = t ∧ s (cls M) = z ∧
    ∀ A, ‖s (cls A)‖ ≤ (r A : ℝ)}

/-- Intersections refine the finite tables at all positive mesh sizes.
The outer union allows species with no uniform growth bound.
For fixed bounds a single finite table suffices to certify containment
in any open region containing the entire bounded set of values. -/
theorem main :
    (∃ D : Grid, IsGrid D) ∧
    ∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
      (p : ℕ) [Fact p.Prime] [CharP k p], p ∣ Fintype.card G →
    ∀ (t : trivialRing k G →ₐ[ℂ] ℂ) (M : RepMod k G) (D : Grid), IsGrid D →
      ({z : ℂ | ∃ s : Green k G →ₐ[ℂ] ℂ, s.comp (trivialRing k G).val = t ∧ s (cls M) = z} =
        ⋃ r : Budget k G, ⋂ F : Finset (tests t), ⋂ d : Mesh, disks t M D r F d) ∧
      ∀ (r : Budget k G) (U : Set ℂ), IsOpen U →
        (boundedValues t M r ⊆ U ↔ ∃ F d, disks t M D r F d ⊆ U) := by
  sorry

end
end OMA.S_mo_485444_c2
