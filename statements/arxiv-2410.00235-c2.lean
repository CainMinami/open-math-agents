-- corrects: arxiv-2410.00235
import Mathlib

/-!
Exotic Spaltenstein varieties, https://arxiv.org/abs/2410.00235
Authors: Daniele Rosso, Neil Saunders.

Question: "We conjecture that this description of the irreducible components holds for nilpotent endomorphisms of arbitrary
order." Conjecture 2.19: for (v, x) of exotic Jordan type (mu, nu) and a composition alpha of n, the components of top
dimension of the exotic Spaltenstein variety C^alpha_(v,x) correspond to the semistandard bitableaux of shape (mu, nu) and
content alpha. The paper proves it when x^2 = 0.

Partial answer: `main` proves the conjecture for the shape (mu, nu) = ((n), empty), for every n >= 1 and every
composition alpha of n. Here x has nilpotency order n, so x^2 is not 0 for n >= 3. If alpha = (1, ..., 1) the variety
is one point and there is exactly one semistandard bitableau; otherwise the variety is empty and there is none. The
predicted dimension is 0 in the first case. What stays open: all other shapes with x^2 not 0. For alpha = (1, ..., 1)
the variety is an exotic Springer fibre, where the conjecture was known; the emptiness for other alpha is a short
argument, and we did not check whether it is in the literature.

Model. V has dimension 2n over the complex numbers with a nondegenerate alternating form B, and x is self-adjoint for B.
The pair (v, x) has type ((n), empty) exactly when x^n = 0 and x^(n-1) v is not 0. A partial symplectic flag is given by its
first half F 0 <= ... <= F m with F m equal to its own orthogonal; the second half consists of the orthogonals of the F i,
and the condition x(F_(i+1)) in F_i is imposed on both halves. A bitableau of shape ((n), empty) is a strictly monotone
filling of one row by 1, ..., m (read right to left, as in the paper), using the number i exactly alpha i times.
The parent stated Lemma 3.4 of the paper, a linear algebra fact, not the conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2410_00235_c2

/-- The exotic Spaltenstein variety `C^α_(v,x)` (Definition 2.12), as a set of flags. -/
def spaltenstein {V : Type} [AddCommGroup V] [Module ℂ V] (B : LinearMap.BilinForm ℂ V) (x : Module.End ℂ V) (v : V)
    {m : ℕ} (α : Fin m → ℕ) : Set (Fin (m + 1) → Submodule ℂ V) :=
  {F | Monotone F ∧ (∀ i, Module.finrank ℂ (F i) = ∑ j : Fin m, if j.val < i.val then α j else 0) ∧
    B.orthogonal (F (Fin.last m)) = F (Fin.last m) ∧ v ∈ F (Fin.last m) ∧
    (∀ i : Fin m, ∀ u ∈ F i.succ, x u ∈ F i.castSucc) ∧
    (∀ i : Fin m, ∀ u ∈ B.orthogonal (F i.castSucc), x u ∈ B.orthogonal (F i.succ))}

/-- Semistandard bitableaux of shape `((n), ∅)` and content `α` (Definition 2.16). -/
def tableaux (n : ℕ) {m : ℕ} (α : Fin m → ℕ) : Set (Fin n → Fin m) :=
  {T | StrictMono T ∧ ∀ i, (Finset.univ.filter (fun k => T k = i)).card = α i}

theorem main : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V], 1 ≤ n →
    Module.finrank ℂ V = 2 * n → ∀ B : LinearMap.BilinForm ℂ V, B.Nondegenerate → B.IsAlt →
    ∀ x : Module.End ℂ V, (∀ u w, B (x u) w = B u (x w)) → ∀ v : V, x ^ n = 0 → (x ^ (n - 1)) v ≠ 0 →
    ∀ (m : ℕ) (α : Fin m → ℕ), (∀ j, 1 ≤ α j) → ∑ j, α j = n →
      ((∀ j, α j = 1) → (∃ F, spaltenstein B x v α = {F}) ∧ ∃ T, tableaux n α = {T}) ∧
      ((∃ j, α j ≠ 1) → spaltenstein B x v α = ∅ ∧ tableaux n α = ∅) := by sorry

end OMA.S_arxiv_2410_00235_c2
