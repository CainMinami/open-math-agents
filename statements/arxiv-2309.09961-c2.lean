-- corrects: arxiv-2309.09961
import Mathlib

/-!
# The long-step building blocks are straightforward with a parameter of order (1 + √2)^(-2k)

Source: https://arxiv.org/abs/2309.09961 (version 2), Section 3, Conjecture 3.1: "There exists
c > 0 such that for all k ≥ 1, the building block h^(k) / 2 is straightforward with
Δ^(k) ≥ c (1 + √2)^(-2k)."

**What was wrong.** The statement collected two results that the source proves in Section 3.3, on
patterns with one step and with three steps.

**What changed.** Conjecture 3.1 is stated, with the building blocks of Section 1.1.1. The question
of the abstract (can gradient descent reach the rate O(1/T^1.178), or O(1/T²)?) is not stated
because later papers answer it: the silver stepsizes reach O(1/T^1.2716), and arXiv:2611.30100
proves that no predetermined stepsizes do better. These papers do not give the parameter of the
building blocks.

Notes.
* Section 1.1.1: β_i = 1 + (1 + √2)^(i - 1) for i ≥ 0, so β_0 = √2. Then
  μ_i = 2 ∑_{l < i} α_l + ∑_{l < i - 1} 2 (2^(i - l - 1) - 1) β_l + 2, and α_i is the unique root
  larger than 1 of q_i(x) = 2 (x - 1)² + (μ_i - 1)(x - 1) - (β_{i+1} - 1)(μ_i - 1). The sequences
  α and μ enter as variables with these properties, which determine them. In the sum over l < i the
  term l = i - 1 has the factor 2^0 - 1 = 0, so the second sum may run over all l < i.
* π^(l) has the entries β_{ν(i)} for i = 1, ..., 2^l - 1, where ν(i) is the largest m such that 2^m
  divides i, and h^(k) = [α_0, π^(0), α_1, π^(1), ..., α_{k-1}, π^(k-1), μ_k, π^(k-1), α_{k-1},
  ..., π^(0), α_0]. For example h^(1) = [3/2, 5, 3/2]. Its length is 2^(k+1) - 1.
* Section 2.2: the pattern h with t steps is straightforward with parameter Δ if
  p_{L,D}(δ) ≤ δ - (∑ h_i) δ² / (L D²) for all δ in [0, L D² Δ]. Here p_{L,D}(δ) is the largest
  value of f(x_t) - f(x_*) for convex L-smooth f with ‖x_0 - x_*‖ ≤ D, f(x_0) - f(x_*) ≤ δ,
  ∇f(x_*) = 0 and x_{i+1} = x_i - (h_i / L) ∇f(x_i). The bound is stated for every instance, in
  every dimension.
* A pattern that is straightforward with parameter Δ is so with every smaller parameter. So it is
  enough to ask for the parameter c (1 + √2)^(-2k).
* Lemma 3.1 of the source proves this with (1 + √2)^(-4k), and numerical values for k ≤ 5 support
  the conjecture.
-/

namespace OMA.S_arxiv_2309_09961_c2

/-- The Euclidean space of dimension n. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- f is convex and L-smooth: differentiable with an L-Lipschitz gradient. -/
def IsSmoothConvex {n : ℕ} (L : ℝ) (f : E n → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
    ∀ x y : E n, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- The last point of gradient descent from x with the steps of the list h, the first entry
first. -/
noncomputable def descend {n : ℕ} (f : E n → ℝ) (L : ℝ) : List ℝ → E n → E n
  | [], x => x
  | a :: h, x => descend f L h (x - (a / L) • gradient f x)

/-- The pattern h is straightforward with parameter Δ. -/
def StraightforwardWith (h : List ℝ) (Δ : ℝ) : Prop :=
  ∀ L D : ℝ, 0 < L → 0 < D → ∀ δ ∈ Set.Icc (0 : ℝ) (L * D ^ 2 * Δ),
    ∀ (n : ℕ) (f : E n → ℝ) (x₀ xs : E n), IsSmoothConvex L f → ‖x₀ - xs‖ ≤ D →
      f x₀ - f xs ≤ δ → gradient f xs = 0 →
        f (descend f L h x₀) - f xs ≤ δ - h.sum / (L * D ^ 2) * δ ^ 2

/-- β_i = 1 + (1 + √2)^(i - 1). -/
noncomputable def β (i : ℕ) : ℝ := 1 + (1 + Real.sqrt 2) ^ ((i : ℤ) - 1)

/-- α and μ are the sequences of Section 1.1.1. -/
def IsAlphaMu (α μ : ℕ → ℝ) : Prop :=
  (∀ i, μ i = 2 * ∑ l ∈ Finset.range i, α l +
    ∑ l ∈ Finset.range i, 2 * ((2 : ℝ) ^ (i - l - 1) - 1) * β l + 2) ∧
  ∀ i, 1 < α i ∧
    2 * (α i - 1) ^ 2 + (μ i - 1) * (α i - 1) - (β (i + 1) - 1) * (μ i - 1) = 0

/-- π^(l), the list of β_{ν(i)} for i = 1, ..., 2^l - 1. -/
noncomputable def piBlock (l : ℕ) : List ℝ :=
  (List.range (2 ^ l - 1)).map fun i => β (padicValNat 2 (i + 1))

/-- The part [α_0, π^(0), ..., α_{k-1}, π^(k-1)] of h^(k). -/
noncomputable def half (α : ℕ → ℝ) (k : ℕ) : List ℝ :=
  (List.range k).flatMap fun l => α l :: piBlock l

/-- The building block h^(k). Its second half is the first one in the reverse order. -/
noncomputable def block (α μ : ℕ → ℝ) (k : ℕ) : List ℝ :=
  half α k ++ μ k :: (half α k).reverse

/-- There is c > 0 such that h^(k) / 2 is straightforward with parameter c (1 + √2)^(-2k) for all
k ≥ 1. -/
theorem main : ∀ α μ : ℕ → ℝ, IsAlphaMu α μ →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      StraightforwardWith ((block α μ k).map fun a => a / 2) (c / (1 + Real.sqrt 2) ^ (2 * k)) := by
  sorry

end OMA.S_arxiv_2309_09961_c2
