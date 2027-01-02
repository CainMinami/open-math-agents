-- corrects: arxiv-2502.09072
import Mathlib

/-!
# Macdonald polynomials as equivariant traces of Yang-Baxter elements

Source: https://arxiv.org/abs/2502.09072 (version 2), Section 5.7. Conjecture 5.5: "The equivariant
trace of the Yang-Baxter element" Y_σ(v) for the permutation σ = σ_μ and the parameters v = v_μ
"normalized by the coefficient of" s_n "is equal to the Macdonald polynomial" H̃_μ((1 - q)X; q; t).
Conjecture 5.6 is the version with several variables t_1, ..., t_(r-1), for rectangular partitions.

**What was wrong.** The statement was Lemma 2.3 (6), a counting identity for ascents of packed
words. The source proves it.

**What changed.** Conjectures 5.5 and 5.6 are stated, for all partitions and for all rectangular
partitions.

Notes.
* The base field is the field of rational functions over ℚ in q = X_0 and t_j = X_j (j ≥ 1). In
  Conjecture 5.5 the only t is t_1, and t_j is replaced by t ^ j.
* The Hecke algebra (Section 5.4) has generators T_i with the braid relations and
  (T_i - q)(T_i + 1) = 0. The equivariant trace (Section 5.5) is the linear map with τ(ab) = τ(ba)
  that sends a product of disjoint connected elements with r_1 - 1, r_2 - 1, ... factors to the
  product of the θ_r, where θ_r = h_r((q - 1)X) / (q - 1). These rules determine it. The statement
  is made for all algebras with such elements T_i and all such maps τ. This is the same as the
  statement for the Hecke algebra itself, because it maps to all of them.
* The variables Y = (1 - q)X are used. Then h_r((q - 1)X) = (-1)^r e_r(Y), and the right-hand side
  is H̃_μ(Y). So no plethysm is needed. Identities are stated in N variables, for all N, with one
  scalar s ≠ 0 for all N. As the coefficient of s_n in H̃_μ is 1, this s is the coefficient of s_n.
* H̃_μ is given by the formula of Haglund, Haiman and Loehr, a sum over all fillings of μ. In the
  version with several variables the source replaces t ^ (1 + leg u) by t_(1 + leg u) (Definition
  5.1 and Proposition 5.2).
* Cells are (row, column), from 0, and row 0 is the longest row (the bottom row in the source).
  The values 1, ..., n of the source are 0, ..., n - 1 here, and T_1, ..., T_(n-1) are T 0, ...,
  T (n - 2).
* Y_σ is computed from a reduced word of σ by (71) and (72). It does not depend on the word.
* In (85) the source writes ω before H̃_μ. But this disagrees with Conjecture 5.5 for two rows
  (there both conjectures have the same left-hand side) and with the example for μ = 222 printed
  after (86). The form without ω is stated, in agreement with both.
* A computation modulo a large prime, at one random point (q, t), confirmed the first part for all
  partitions of size at most 5, and the second part for 222 and for columns with at most 5 cells.
  The source reports a check of Conjecture 5.5 up to size 8.
-/

namespace OMA.S_arxiv_2502_09072_c2

/-- Rational functions over ℚ in the variables q, t_1, t_2, ... -/
abbrev K : Type := FractionRing (MvPolynomial ℕ ℚ)

/-- The variable with number i. -/
noncomputable def var (i : ℕ) : K := algebraMap (MvPolynomial ℕ ℚ) K (MvPolynomial.X i)

/-- The parameter q. -/
noncomputable def q : K := var 0

/-! ### The modified Macdonald polynomial -/

/-- The cell u lies just above a cell with a smaller entry. -/
def IsDescent {μ : YoungDiagram} {N : ℕ} (f : μ.cells → Fin N) (u : μ.cells) : Prop :=
  ∃ w : μ.cells, u.1.1 = w.1.1 + 1 ∧ u.1.2 = w.1.2 ∧ f w < f u

/-- The cells u and w attack each other, u is read first, and its entry is larger. -/
def IsInversion {μ : YoungDiagram} {N : ℕ} (f : μ.cells → Fin N) (p : μ.cells × μ.cells) : Prop :=
  ((p.1.1.1 = p.2.1.1 ∧ p.1.1.2 < p.2.1.2) ∨ (p.1.1.1 = p.2.1.1 + 1 ∧ p.2.1.2 < p.1.1.2)) ∧
    f p.2 < f p.1

open Classical in
/-- The polynomial H̃_μ in N variables, with the weight t (1 + leg u) for a descent u. -/
noncomputable def macdonald (μ : YoungDiagram) (t : ℕ → K) (N : ℕ) : MvPolynomial (Fin N) K :=
  ∑ f : μ.cells → Fin N,
    MvPolynomial.C
      (q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => IsInversion f p)).card *
        ∏ u ∈ Finset.univ.filter (fun u : μ.cells => IsDescent f u),
          t (μ.colLen u.1.2 - u.1.1) * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
      ∏ u : μ.cells, MvPolynomial.X (f u)

/-! ### The Hecke algebra and the equivariant trace -/

/-- The elements T 0, ..., T (n - 2) satisfy the relations of the Hecke algebra of type A. -/
def IsHecke {A : Type} [Ring A] [Algebra K A] (n : ℕ) (T : ℕ → A) : Prop :=
  (∀ i, i + 1 < n → T i * T i = (q - 1) • T i + q • (1 : A)) ∧
  (∀ i, i + 2 < n → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)) ∧
  (∀ i j, i + 1 < j → j + 1 < n → T i * T j = T j * T i)

/-- For block sizes r_1, r_2, ... from the position s on: the product of the connected elements
T s ⋯ T (s + r_1 - 2), then the same for the next block. -/
def blockProduct {A : Type} [Ring A] (T : ℕ → A) : List ℕ → ℕ → A
  | [], _ => 1
  | r :: l, s => ((List.range (r - 1)).map fun i => T (s + i)).prod * blockProduct T l (s + r)

/-- θ_r = (-1)^r e_r(Y) / (q - 1). -/
noncomputable def theta (N r : ℕ) : MvPolynomial (Fin N) K :=
  MvPolynomial.C ((-1) ^ r / (q - 1)) * MvPolynomial.esymm (Fin N) K r

/-- The map τ is the equivariant trace, in N variables. -/
def IsEquivariantTrace {A : Type} [Ring A] [Algebra K A] (n N : ℕ) (T : ℕ → A)
    (τ : A →ₗ[K] MvPolynomial (Fin N) K) : Prop :=
  (∀ a b : A, τ (a * b) = τ (b * a)) ∧
  ∀ l : List ℕ, (∀ r ∈ l, 0 < r) → l.sum = n →
    τ (blockProduct T l 0) = (l.map (theta N)).prod

/-! ### Yang-Baxter elements -/

/-- The product of the factors Y_i(x, y) = (y / x - 1) T_i + q - 1 along a word. Here σ is the
permutation reached so far, in one-line notation, and u is the list of spectral parameters. -/
noncomputable def yangBaxter {A : Type} [Ring A] [Algebra K A] (T : ℕ → A) (u : ℕ → K) :
    List ℕ → (ℕ → ℕ) → A
  | [], _ => 1
  | i :: w, σ => ((u (σ (i + 1)) / u (σ i) - 1) • T i + (q - 1) • (1 : A)) *
      yangBaxter T u w (σ ∘ Equiv.swap i (i + 1))

/-- The permutation, in one-line notation, at the end of a word. -/
def endpoint : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], σ => σ
  | i :: w, σ => endpoint w (σ ∘ Equiv.swap i (i + 1))

/-- The word w is a reduced word of the permutation of 0, ..., n - 1 with the one-line notation L.
-/
def IsReducedWord (n : ℕ) (L w : List ℕ) : Prop :=
  (∀ i ∈ w, i + 1 < n) ∧ (∀ k < n, endpoint w id k = L.getD k 0) ∧
  w.length = ((Finset.range n ×ˢ Finset.range n).filter (fun p =>
    p.1 < p.2 ∧ L.getD p.2 0 < L.getD p.1 0)).card

/-- The number of the cell (i, j): rows from the longest one on, each from left to right. -/
def label (μ : YoungDiagram) (i j : ℕ) : ℕ := (∑ k ∈ Finset.range i, μ.rowLen k) + j

/-- The permutation σ_μ. First the cells with no cell above, from the top row down. Then the other
cells, from the bottom row up. Each row is read from right to left. -/
def sigma (μ : YoungDiagram) : List ℕ :=
  ((List.range (μ.colLen 0)).reverse.flatMap fun i =>
    ((List.range (μ.rowLen i)).reverse.filter fun j => decide ((i + 1, j) ∉ μ)).map (label μ i)) ++
  ((List.range (μ.colLen 0)).flatMap fun i =>
    ((List.range (μ.rowLen i)).reverse.filter fun j => decide ((i + 1, j) ∈ μ)).map (label μ i))

/-- The spectral parameters: the cell (i, j) has the parameter q ^ j * c i. -/
noncomputable def parameters (μ : YoungDiagram) (c : ℕ → K) (k : ℕ) : K :=
  ((List.range (μ.colLen 0)).flatMap fun i =>
    (List.range (μ.rowLen i)).map fun j => q ^ j * c i).getD k 1

/-- The equivariant trace of the Yang-Baxter element of σ_μ with the parameters given by c is a
non-zero scalar multiple of the Macdonald polynomial of μ with the weights t. -/
def TraceIsMacdonald (μ : YoungDiagram) (c t : ℕ → K) : Prop :=
  ∃ s : K, s ≠ 0 ∧
    ∀ (N : ℕ) (A : Type) [Ring A] [Algebra K A] (T : ℕ → A) (τ : A →ₗ[K] MvPolynomial (Fin N) K),
      IsHecke μ.card T → IsEquivariantTrace μ.card N T τ →
      ∀ w : List ℕ, IsReducedWord μ.card (sigma μ) w →
        τ (yangBaxter T (parameters μ c) w id) = MvPolynomial.C s * macdonald μ t N

/-- The variables t_0 = 1, t_1, t_2, ... -/
noncomputable def multiT (j : ℕ) : K := if j = 0 then 1 else var j

/-- Conjecture 5.5 for all partitions, and Conjecture 5.6 for all rectangular partitions. There the
row i (from 0) of the r rows has the parameter t_(r-1) / t_(r-1-i), with t_0 = 1. -/
theorem main :
    (∀ μ : YoungDiagram, TraceIsMacdonald μ (fun i => var 1 ^ i) (fun j => var 1 ^ j)) ∧
    (∀ (μ : YoungDiagram) (k : ℕ), (∀ i < μ.colLen 0, μ.rowLen i = k) →
      TraceIsMacdonald μ (fun i => multiT (μ.colLen 0 - 1) / multiT (μ.colLen 0 - 1 - i))
        multiT) := by
  sorry

end OMA.S_arxiv_2502_09072_c2
