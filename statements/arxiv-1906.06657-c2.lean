-- corrects: arxiv-1906.06657
import Mathlib

/-!
Hypergraphs without exponents, https://arxiv.org/abs/1906.06657
Credit: @Harry-Jing

What the source asks: for which uniformities k is there a single k-uniform hypergraph H without exponent, that is,
whose Turan number ex_k(n, H) is not of order n ^ α for any real α? The paper of Z. Furedi and D. Gerbner proves that
such an H exists for every k ≥ 5 and conjectures that it also exists for k = 3 and k = 4.

What this edition states: a partial answer, namely the main result of the paper, as in its abstract, for every k ≥ 5
and with the explicit hypergraph of the paper, H = Q_k(3) (Definition 3.2 there; for k = 5 it is the hypergraph
{12346, 12457, 12358} of Frankl and Furedi, 1987): ex_k(n, H) = o(n ^ (k - 1)), and for each c > 0 one has
ex_k(n, H) > n ^ (k - 1 - c) for all large n; hence ex_k(n, H) has no exponent.
Whose result: Furedi and Gerbner, https://arxiv.org/abs/1906.06657 (the case k = 5: Frankl and Furedi, 1987).

What the earlier statement got wrong: it stated only an inner lemma of the construction (a certain edge set contains
no Q_k(3)), with no Turan number and no exponent in it.

What is NOT covered: the conjecture for k = 3 and k = 4, which stays open, and the values of ex_k(n, Q_k(r)) for
r ≥ 4 in Theorem 3.3 of the paper.

Conventions: a hypergraph on a vertex type V is a finite set of finite subsets of V (its edges). The host hypergraphs
have vertex set Fin n and all their edges have exactly k elements. A copy is a not necessarily induced subhypergraph.
Exponents are real numbers, and Theta and little-o are taken as n tends to infinity.
-/

namespace OMA.S_arxiv_1906_06657_c2

/-- The vertices of `Q_k(r)`: the disjoint union of `A = {a_1, …, a_{k-r}}`, `B = {b_1, …, b_r}` and
`C = {c_1, …, c_r}`, in this order. -/
abbrev QVert (k r : ℕ) : Type := Fin (k - r) ⊕ (Fin r ⊕ Fin r)

/-- The edge `A ∪ (B \ {b_i}) ∪ {c_i}` of `Q_k(r)`. -/
def QEdge (k r : ℕ) (i : Fin r) : Finset (QVert k r) :=
  (Finset.univ.image fun a => Sum.inl a) ∪
    ((Finset.univ.erase i).image fun b => Sum.inr (Sum.inl b)) ∪ {Sum.inr (Sum.inr i)}

/-- The hypergraph `Q_k(r)` of Furedi and Gerbner: its edges are the sets `A ∪ (B \ {b_i}) ∪ {c_i}`, `1 ≤ i ≤ r`. -/
def Q (k r : ℕ) : Finset (Finset (QVert k r)) :=
  Finset.univ.image (QEdge k r)

/-- `H` contains a copy of `F`: an injection of the vertices of `F` into those of `H` takes edges to edges. -/
def ContainsCopy {W V : Type} (F : Finset (Finset W)) (H : Finset (Finset V)) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ F, e.map f ∈ H

open Classical in
/-- The Turan number `ex_k(n, F)`: the largest number of edges of a `k`-uniform hypergraph on `n` vertices
that contains no copy of `F`. -/
noncomputable def ex (k n : ℕ) {W : Type} (F : Finset (Finset W)) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter fun H => ¬ ContainsCopy F H).sup Finset.card

/-- `f` has no exponent: there is no real `α` with `f(n) = Θ(n ^ α)`. -/
def HasNoExponent (f : ℕ → ℕ) : Prop :=
  ¬ ∃ α : ℝ, (fun n : ℕ => (f n : ℝ)) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) ^ α

/-- For every `k ≥ 5` the `k`-uniform hypergraph `H = Q_k(3)` satisfies `ex_k(n, H) = o(n ^ (k - 1))`, for every
`c > 0` one has `ex_k(n, H) > n ^ (k - 1 - c)` once `n > n₀(k, c)`, and `ex_k(n, H)` has no exponent. -/
theorem main : ∀ k : ℕ, 5 ≤ k →
    (∀ e ∈ Q k 3, e.card = k) ∧
    (fun n : ℕ => (ex k n (Q k 3) : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (k - 1)) ∧
    (∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → (n : ℝ) ^ ((k : ℝ) - 1 - c) < (ex k n (Q k 3) : ℝ)) ∧
    HasNoExponent (fun n => ex k n (Q k 3)) := by sorry

end OMA.S_arxiv_1906_06657_c2
