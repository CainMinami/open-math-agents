-- corrects: arxiv-1811.06188
import Mathlib

/-!
# Gaitsgory's central sheaves via the diagrammatic Hecke category: the flattening on braids and the central class it predicts

Source: https://arxiv.org/abs/1811.06188 (Ben Elias, November 2018)
Credit: @pankajarm

## The question
Abstract: 'We conjecture that the complex associated to the standard representation can be flattened to a central complex in finite
type A, which is the complex sought after in a conjecture of Gorsky-Negut-Rasmussen.'
Introduction: 'The flattening of V, the Gaitsgory central complex for the standard representation (constructed in this paper), is a
complex E which satisfies the requirements of Gorsky-Negut-Rasmussen's conjecture.' This is a statement about complexes of
Soergel bimodules. The paper says it is easy to verify for n = 2.

## What is stated
This is BACKGROUND: the statement on the level of braids and of the Hecke algebra that the conjecture lifts to complexes. For
every n ≥ 3:
1. There is a homomorphism flat from the cylindrical braid group to the finite braid group with flat(f_i) = f_i for 1 ≤ i ≤ n - 1,
   flat(ω) = f_1 f_2 ... f_(n-1) and flat(f_0) = flat(ω)^(-1) f_1 flat(ω). It sends the translation y_i attached to the i-th weight
   of the standard representation to the Jucys-Murphy braid j_i = f_i ... f_(n-1) f_(n-1) ... f_i, for 1 ≤ i ≤ n.
2. The braids j_1, ..., j_n commute with each other, and their product is central in the finite braid group.
3. Over every commutative ring R with a unit v, every power sum j_1^k + ... + j_n^k is central in the finite Hecke algebra, which
   is the group algebra of the finite braid group modulo (f_i + v)(f_i - v^(-1)) = 0. For k = 1 this is the flattened character
   of the standard representation, the class that the flattened central complex should have.
Here y_i = f_(i-1)^(-1) ... f_1^(-1) ω f_(n-1) ... f_i.
Not covered: the conjecture itself. No Soergel bimodule, no complex and no flattening functor appears here, and the centrality of
a class does not give the centrality of a complex. That the product of the j_i is the image of ω^n, and the elementary
symmetric polynomials of degree strictly between 1 and n, are not stated either.

## How it is settled
1: with h = f_1 ... f_(n-1) one has h f_i = f_(i+1) h, and h f_(n-1) h^(-1) = h^(-1) f_1 h by induction; the other relations follow by
conjugation; the value on y_i telescopes. 2 and 3: j_i = f_i j_(i+1) f_i, and f_i commutes with j_l for l not in {i, i+1}. Then
the quadratic relation gives that f_i commutes with j_i + j_(i+1); it commutes with j_i j_(i+1) already in the braid group.

## Earlier work
The facts are stated in the paper without detailed proof (Section 2, on flattening, and the introduction) and are classical; only
the Lean proof is new. The parent statement is Proposition 2.11 of the paper, a criterion for a cylindrical translation to lie in
the affine braid group; it does not mention flattening or centrality. Review issue 197122 by mradon1337 and jswiergo.
-/

namespace OMA.S_arxiv_1811_06188_c2

/-- The braid relations of type `A` with `n` strands; the letter `i : Fin (n - 1)` is the crossing `f_(i+1)`. -/
def finRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {w | ∃ i j : Fin (n - 1),
    (i.val + 1 = j.val ∧ w = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∨
    (i.val + 1 < j.val ∧ w = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹)}

/-- The finite braid group on `n` strands. -/
abbrev BrFin (n : ℕ) := PresentedGroup (finRels n)

/-- The crossing `f_i` for `1 ≤ i ≤ n - 1`; the value is `1` for other `i`, which the statement does not use. -/
def f (n i : ℕ) : BrFin n :=
  if h : 1 ≤ i ∧ i < n then PresentedGroup.of ⟨i - 1, by omega⟩ else 1

/-- Relations of the cylindrical braid group for `n ≥ 3`. The letter `some i` with `i : ZMod n` is the crossing `f_i`, and the
letter `none` is the rotation `ω`, with `ω f_i ω⁻¹ = f_(i+1)`. -/
def cylRels (n : ℕ) : Set (FreeGroup (Option (ZMod n))) :=
  {w | (∃ i : ZMod n, w = FreeGroup.of (some i) * FreeGroup.of (some (i + 1)) * FreeGroup.of (some i) *
      (FreeGroup.of (some (i + 1)) * FreeGroup.of (some i) * FreeGroup.of (some (i + 1)))⁻¹) ∨
    (∃ i j : ZMod n, i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i ∧
      w = FreeGroup.of (some i) * FreeGroup.of (some j) * (FreeGroup.of (some j) * FreeGroup.of (some i))⁻¹) ∨
    (∃ i : ZMod n, w = FreeGroup.of none * FreeGroup.of (some i) * (FreeGroup.of none)⁻¹ * (FreeGroup.of (some (i + 1)))⁻¹)}

/-- The cylindrical braid group on `n` strands. -/
abbrev BrCyl (n : ℕ) := PresentedGroup (cylRels n)

/-- The crossing `f_i` on the cylinder. -/
def c (n : ℕ) (i : ZMod n) : BrCyl n := PresentedGroup.of (some i)

/-- The rotation `ω`. -/
def ω (n : ℕ) : BrCyl n := PresentedGroup.of none

/-- The translation `y_i = f_(i-1)⁻¹ ... f_1⁻¹ ω f_(n-1) ... f_i`. -/
def y (n i : ℕ) : BrCyl n :=
  ((List.range' 1 (i - 1)).map fun k : ℕ => c n (k : ZMod n)).prod⁻¹ * ω n *
    ((List.range' i (n - i)).reverse.map fun k : ℕ => c n (k : ZMod n)).prod

/-- The Jucys-Murphy braid `j_i = f_i f_(i+1) ... f_(n-1) f_(n-1) ... f_(i+1) f_i`. -/
def jm (n i : ℕ) : BrFin n :=
  ((List.range' i (n - i)).map (f n)).prod * ((List.range' i (n - i)).reverse.map (f n)).prod

/-- The quadratic relations `(f_i + v) (f_i - v⁻¹) = 0` in the group algebra of the finite braid group. -/
inductive HeckeRel (n : ℕ) (R : Type) [CommRing R] (v : Rˣ) :
    MonoidAlgebra R (BrFin n) → MonoidAlgebra R (BrFin n) → Prop
  | quad (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) :
      HeckeRel n R v ((MonoidAlgebra.of R (BrFin n) (f n i) + algebraMap R _ (v : R)) *
        (MonoidAlgebra.of R (BrFin n) (f n i) - algebraMap R _ ((v⁻¹ : Rˣ) : R))) 0

/-- The finite Hecke algebra. -/
abbrev Hecke (n : ℕ) (R : Type) [CommRing R] (v : Rˣ) := RingQuot (HeckeRel n R v)

/-- The image of a braid in the Hecke algebra. -/
noncomputable def cls (n : ℕ) (R : Type) [CommRing R] (v : Rˣ) (b : BrFin n) : Hecke n R v :=
  RingQuot.mkAlgHom R (HeckeRel n R v) (MonoidAlgebra.of R (BrFin n) b)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∃ flat : BrCyl n →* BrFin n,
      (∀ i : ℕ, 1 ≤ i → i < n → flat (c n (i : ZMod n)) = f n i) ∧
      flat (ω n) = ((List.range' 1 (n - 1)).map (f n)).prod ∧
      flat (c n 0) = (flat (ω n))⁻¹ * f n 1 * flat (ω n) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → flat (y n i) = jm n i) ∧
    ((∀ i k : ℕ, 1 ≤ i → i ≤ n → 1 ≤ k → k ≤ n → Commute (jm n i) (jm n k)) ∧
      ((List.range' 1 n).map (jm n)).prod ∈ Subgroup.center (BrFin n)) ∧
    (∀ (R : Type) [CommRing R] (v : Rˣ) (k : ℕ),
      ∑ i ∈ Finset.Icc 1 n, cls n R v (jm n i) ^ k ∈ Subring.center (Hecke n R v)) := by
  sorry

end OMA.S_arxiv_1811_06188_c2
