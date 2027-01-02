-- corrects: arxiv-2003.06929
import Mathlib

/-!
Asymptotic behaviour of Kac polynomials, https://arxiv.org/abs/2003.06929 (Lucien Hennecart)

The question, Conjecture 3.1: the valuation (order of vanishing at 0) of the Kac polynomial `A_{Q,d}(q)`, when it
is nonzero, is the sum over the vertices `i` with at least one loop of `1 + d_i (g_i - 1)`, `g_i` the number of
loops at `i`.

Partial answer: `main` proves this for every quiver with two vertices and dimension vector `d = (1, 1)`, with any
numbers of loops and of arrows in both directions. It also gives the polynomial: with `g_0`, `g_1` loops and `m`
arrows in total between the two vertices, `X^(g_0 + g_1) (1 + X + ... + X^(m-1))` is the Kac polynomial, and it is
the only one. Other dimension vectors and more vertices are not treated.
This is an easy case; the count of toric representations behind it is standard. A review comment on the parent
mentions a later preprint (hexagonmath.org, 2612.00540) said to prove the corrected formula; we did not check it.

Correction: the printed sum runs over all looped vertices even if `d_i = 0`, which fails for trivial reasons (this
was what the accepted disproof of the parent used). Here the sum is over looped vertices with `d_i > 0`; for
`d = (1, 1)` both readings agree.
Modelling: `IsKacPolynomial` says that `P(|K|)` is the number of isomorphism classes of absolutely indecomposable
representations over `K`, for every finite field `K`. A representation is absolutely indecomposable when it is
nonzero and over the algebraic closure has only the idempotent endomorphisms 0 and 1. These definitions are
taken from the parent statement.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2003_06929_c2

/-- `a i j` is the number of arrows from `i` to `j`. -/
abbrev Arrows (n : ℕ) := Fin n → Fin n → ℕ

/-- A representation in bases of its vertex spaces. -/
abbrev QuiverRep (K : Type) {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) :=
  ∀ i j, Fin (a i j) → Matrix (Fin (d j)) (Fin (d i)) K

def Isomorphic {K : Type} [Field K] {n : ℕ} {a : Arrows n} {d : Fin n → ℕ}
    (M N : QuiverRep K a d) : Prop :=
  ∃ g : ∀ i, (Matrix (Fin (d i)) (Fin (d i)) K)ˣ,
    ∀ i j k, (g j).val * M i j k = N i j k * (g i).val

def AbsolutelyIndecomposable {K : Type} [Field K] {n : ℕ} {a : Arrows n}
    {d : Fin n → ℕ} (M : QuiverRep K a d) : Prop :=
  (∃ i, 0 < d i) ∧
    ∀ e : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (AlgebraicClosure K),
      (∀ i, e i * e i = e i) →
      (∀ i j k, e j * (M i j k).map (algebraMap K (AlgebraicClosure K)) =
          (M i j k).map (algebraMap K (AlgebraicClosure K)) * e i) →
      (∀ i, e i = 0) ∨ (∀ i, e i = 1)

abbrev AbsoluteRep (K : Type) [Field K] {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) :=
  {M : QuiverRep K a d // AbsolutelyIndecomposable M}

/-- Isomorphism classes of absolutely indecomposable representations. -/
abbrev IsoClasses (K : Type) [Field K] {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) :=
  Quot (fun M N : AbsoluteRep K a d => Isomorphic M.val N.val)

def IsKacPolynomial {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K], P.eval (Nat.card K : ℤ) = (Nat.card (IsoClasses K a d) : ℤ)

/-- The dimension vector `(1, 1)`. -/
abbrev ones : Fin 2 → ℕ := fun _ => 1

open Polynomial in
theorem main : ∀ a : Arrows 2,
    IsKacPolynomial a ones
      (X ^ (a 0 0 + a 1 1) * ∑ i ∈ Finset.range (a 0 1 + a 1 0), X ^ i) ∧
    ∀ P : ℤ[X], IsKacPolynomial a ones P →
      P = X ^ (a 0 0 + a 1 1) * ∑ i ∈ Finset.range (a 0 1 + a 1 0), X ^ i ∧
      (P ≠ 0 → P.natTrailingDegree =
        ∑ i, if 0 < a i i ∧ 0 < ones i then 1 + ones i * (a i i - 1) else 0) := by sorry

end OMA.S_arxiv_2003_06929_c2
