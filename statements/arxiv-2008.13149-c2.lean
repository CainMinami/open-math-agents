-- corrects: arxiv-2008.13149
import Mathlib

/-!
On cohomology in symmetric tensor categories in prime characteristic, https://arxiv.org/abs/2008.13149
Credit: @Harry-Jing

The main conjecture of the paper (D. Benson, P. Etingof) says that, over a field `k` of characteristic
`p`, the graded algebra `Ext(1,1)` of the symmetric tensor category `Ver_{p^(n+1)}` is isomorphic to
an explicit graded commutative algebra `E_n(p)`. For general `n` this is open.

This edition is a PARTIAL answer: it is the case `n = 1` of the conjecture, for every prime `p`, with
the product structure. The paper singles this case out and records it as true (Introduction: in all
characteristics, this is true for `n ≤ 1`; last section: the case `n = 1` can be computed using the
theory of Brauer tree algebras). So the result is that of Benson and Etingof, with the Brauer tree
computation there attributed to O. Dudas.

How `Ver_{p^2}` enters: as in the last section of the paper, through the explicit description of the
block of the unit object. That block is the module category of the chain-shaped Brauer tree algebra
of length `N = p - 1` (no exceptional vertex), and the unit object is the simple module at the end
`X_0` of the chain. For `p = 2` this is the algebra `k[s]/(s^2)`, as in the paper. The equivalence of
the block with this module category is quoted from the literature (Benson, Etingof, Ostrik,
https://arxiv.org/abs/2003.10499), it is not proved here; objects outside the block do not change
`Ext(1,1)`.

The earlier statement was only an auxiliary identity for a sum over conjugates of a root of unity and
did not mention `Ext`; here the `Ext` algebra and `E_n(p)` are both defined and compared.

NOT covered: the conjecture for `n ≥ 2` (open), the trivial case `n = 0`, the identification of the
block of `Ver_{p^2}` with the module category, and the assertion on the inclusion functors.

Conventions: the variables `x_1, ..., x_n` are indexed by `Fin n` from `0`, so `x_(i+1)` is `X i`.
`E_n(p)` is given by its homogeneous parts of integer degree inside `R(n,p)`, whose grading takes
values in the rational numbers. Modules are left modules, not necessarily finitely generated (this
does not affect `Ext` between finite dimensional modules). `Ext` is the one of Mathlib, and the product
is its composition `Ext X X a × Ext X X b → Ext X X (a + b)`, the Yoneda product.
-/

namespace OMA.S_arxiv_2008_13149_c2

open CategoryTheory CategoryTheory.Abelian TensorProduct

universe u

/-- The edges `i` and `j` of the chain `0 - 1 - ... - (N-1)` are neighbours. -/
def Adj {N : ℕ} (i j : Fin N) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Generators of the chain-shaped Brauer tree algebra of length `N`: an idempotent `e i` for every
`i`, an arrow `a i j` for every pair of neighbours, and the socle element `s i` for every `i`. -/
inductive Gen (N : ℕ) : Type
  | e (i : Fin N) : Gen N
  | a (i j : Fin N) (h : Adj i j) : Gen N
  | s (i : Fin N) : Gen N

/-- The defining relations: the `e i` are orthogonal idempotents with sum `1`; `a i j` runs between the
vertices `i` and `j`, and `s i` is a loop at `i`; a path of length two `i, j, l` is zero if `i ≠ l`, and
is the socle element `s i` if `i = l`; products of a socle element with arrows or socle elements
vanish. For `N ≥ 2` every `s i` is a product of two arrows; for `N = 1` the algebra is `k[s]/(s^2)`. -/
inductive Rel (N : ℕ) (k : Type u) [Field k] :
    FreeAlgebra k (Gen N) → FreeAlgebra k (Gen N) → Prop
  | one : Rel N k (∑ i, FreeAlgebra.ι k (Gen.e i)) 1
  | ee_same (i : Fin N) :
      Rel N k (FreeAlgebra.ι k (Gen.e i) * FreeAlgebra.ι k (Gen.e i)) (FreeAlgebra.ι k (Gen.e i))
  | ee_ne (i j : Fin N) (h : i ≠ j) :
      Rel N k (FreeAlgebra.ι k (Gen.e i) * FreeAlgebra.ι k (Gen.e j)) 0
  | ea (i j : Fin N) (h : Adj i j) :
      Rel N k (FreeAlgebra.ι k (Gen.e i) * FreeAlgebra.ι k (Gen.a i j h))
        (FreeAlgebra.ι k (Gen.a i j h))
  | ae (i j : Fin N) (h : Adj i j) :
      Rel N k (FreeAlgebra.ι k (Gen.a i j h) * FreeAlgebra.ι k (Gen.e j))
        (FreeAlgebra.ι k (Gen.a i j h))
  | es (i : Fin N) :
      Rel N k (FreeAlgebra.ι k (Gen.e i) * FreeAlgebra.ι k (Gen.s i)) (FreeAlgebra.ι k (Gen.s i))
  | se (i : Fin N) :
      Rel N k (FreeAlgebra.ι k (Gen.s i) * FreeAlgebra.ι k (Gen.e i)) (FreeAlgebra.ι k (Gen.s i))
  | aa_same (i j : Fin N) (h : Adj i j) (h' : Adj j i) :
      Rel N k (FreeAlgebra.ι k (Gen.a i j h) * FreeAlgebra.ι k (Gen.a j i h'))
        (FreeAlgebra.ι k (Gen.s i))
  | aa_ne (i j l : Fin N) (h : Adj i j) (h' : Adj j l) (hne : i ≠ l) :
      Rel N k (FreeAlgebra.ι k (Gen.a i j h) * FreeAlgebra.ι k (Gen.a j l h')) 0
  | as (i j : Fin N) (h : Adj i j) :
      Rel N k (FreeAlgebra.ι k (Gen.a i j h) * FreeAlgebra.ι k (Gen.s j)) 0
  | sa (i j : Fin N) (h : Adj i j) :
      Rel N k (FreeAlgebra.ι k (Gen.s i) * FreeAlgebra.ι k (Gen.a i j h)) 0
  | ss (i : Fin N) :
      Rel N k (FreeAlgebra.ι k (Gen.s i) * FreeAlgebra.ι k (Gen.s i)) 0

/-- The chain-shaped Brauer tree algebra of length `N` over `k`, without exceptional vertex. For
`N = p - 1` its modules form the block of the unit object of `Ver_{p^2}`. -/
abbrev BrauerChain (N : ℕ) (k : Type u) [Field k] : Type u := RingQuot (Rel N k)

/-- The character of the Brauer tree algebra through which it acts on the simple module at `i`: it
sends `e i` to `1` and all other generators to `0`. -/
def character (N : ℕ) (k : Type u) [Field k] (i : Fin N) : BrauerChain N k →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun g => match g with
    | Gen.e j => if j = i then 1 else 0
    | Gen.a _ _ _ => 0
    | Gen.s _ => 0), by
      intro x y h
      induction h with
      | ee_ne i' j' h' => by_cases h1 : i' = i <;> by_cases h2 : j' = i <;> simp_all
      | _ => simp_all⟩

/-- The simple module `X_i` of the Brauer tree algebra: the field `k`, with action through the
character at `i`. The unit object of `Ver_{p^2}` corresponds to `X_0`. -/
noncomputable def simpleModule (N : ℕ) (k : Type u) [Field k] (i : Fin N) :
    ModuleCat.{u} (BrauerChain N k) :=
  (ModuleCat.restrictScalars (character N k i).toRingHom).obj (ModuleCat.of k k)

/-- The part of integer degree `d` of `E_n(2)`: here `R(n,2)` is the polynomial algebra
`k[x_1, ..., x_n]` with `x_i` in degree `(2^i - 1)/2^i`. -/
noncomputable def EvenE (k : Type u) [Field k] (n d : ℕ) : Submodule k (MvPolynomial (Fin n) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k
    (fun i : Fin n => ((2 : ℚ) ^ (i.val + 1) - 1) / 2 ^ (i.val + 1)) (d : ℚ)

/-- The part of integer degree `d` of `E_n(p)` for odd `p`: here `R(n,p)` is the tensor product of the
polynomial algebra `k[x_1, ..., x_n]` and the exterior algebra on `ξ_1, ..., ξ_n`, with `x_i` in degree
`2(p^i - 1)/p^i` and `ξ_i` in degree `(p^i - 2)/p^i`. The part of degree `d` is spanned by the products
of a monomial in the `x_i` and a word in the `ξ_i` whose total degree is `d`. -/
noncomputable def OddE (p : ℕ) (k : Type u) [Field k] (n d : ℕ) :
    Submodule k (MvPolynomial (Fin n) k ⊗[k] ExteriorAlgebra k (Fin n → k)) :=
  Submodule.span k {m | ∃ (b : Fin n →₀ ℕ) (l : List (Fin n)),
    (∑ i, (b i : ℚ) * (2 * ((p : ℚ) ^ (i.val + 1) - 1) / (p : ℚ) ^ (i.val + 1)))
      + (l.map (fun i => ((p : ℚ) ^ (i.val + 1) - 2) / (p : ℚ) ^ (i.val + 1))).sum = (d : ℚ) ∧
    m = MvPolynomial.monomial b (1 : k) ⊗ₜ[k]
      (l.map (fun i => ExteriorAlgebra.ι k (Pi.single i (1 : k) : Fin n → k))).prod}

/-- The `Ext` algebra of the object `X` is isomorphic, as a graded algebra, to the graded algebra with
homogeneous parts `E d`, `d = 0, 1, 2, ...` (subspaces of an algebra `A`): there are linear
isomorphisms `E d ≃ Ext X X d` in all degrees `d`, which take `1` to the identity of `X` and products
to Yoneda products. -/
def ExtAlgebraIso {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]
    (E : ℕ → Submodule k A) {B : Type u} [Ring B] [Algebra k B] (X : ModuleCat.{u} B) : Prop :=
  ∃ φ : ∀ d : ℕ, E d ≃ₗ[k] Ext.{u} X X d,
    (∃ h : (1 : A) ∈ E 0, φ 0 ⟨1, h⟩ = Ext.mk₀ (𝟙 X)) ∧
    ∀ (a b c : ℕ) (hc : a + b = c) (x : E a) (y : E b),
      ∃ h : (x : A) * (y : A) ∈ E c, φ c ⟨(x : A) * (y : A), h⟩ = (φ a x).comp (φ b y) hc

/-- The Benson-Etingof conjecture for `n = 1` and every prime `p`: for a field `k` of characteristic `p`,
the `Ext` algebra of the unit object of `Ver_{p^2}`, that is, of the simple module at the end of the
chain-shaped Brauer tree algebra of length `p - 1`, is isomorphic as a graded algebra to `E_1(p)`. -/
theorem main : ∀ (p : ℕ) (hp : p.Prime) (k : Type u) [Field k] [CharP k p],
    (p = 2 → ExtAlgebraIso (EvenE k 1)
      (simpleModule (p - 1) k ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩)) ∧
    (p ≠ 2 → ExtAlgebraIso (OddE p k 1)
      (simpleModule (p - 1) k ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩)) := by sorry

end OMA.S_arxiv_2008_13149_c2
