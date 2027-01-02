-- corrects: arxiv-1903.05527
import Mathlib

/-!
The average condition number of most tensor rank decomposition problems is infinite, https://arxiv.org/abs/1903.05527
Credit: @Harry-Jing

What the source asks. C. Beltran, P. Breiding and N. Vannieuwenhoven consider a random tensor `A` of rank at most `r`
in `ℝ^{n_1 × ... × n_d}` whose density on the set `σ_r` of such tensors is proportional to `exp (-‖A‖ ^ 2 / 2)` (a
Gaussian Identifiable Tensor), and the angular condition number `κ_ang(A)`: the sensitivity of the normalized rank-one
summands `A_i / ‖A_i‖` of `A = A_1 + ... + A_r` to perturbations of `A` inside `σ_r`. They prove that the expected value
of `κ_ang(A)` is finite for `r = 2`, write that they do not know whether this extends to higher rank, and conjecture
(the last conjecture of the section `Main results`) that it is finite for every rank `r`.

What this edition states: the QUESTION ITSELF, answered positively. For every order `d ≥ 3`, all dimensions
`n_1, ..., n_d ≥ 2` and EVERY rank `r`, if almost every tensor of `σ_r` is `r`-identifiable (the standing assumption of
the paper), then the integral of `κ_ang` against the Gaussian density over `σ_r` is finite. The total mass of the
density is finite too, so that the expected value is a genuine one. The same is proved for every density bounded by a
constant multiple of the Gaussian one: this contains all densities comparable to it and the uniform density on the unit
ball of `σ_r`, two of the three families in the last theorem of `Main results`.

Whose result. The conjecture and the case `r = 2` are due to Beltran, Breiding and Vannieuwenhoven,
https://arxiv.org/abs/1903.05527. The proof for all ranks that accompanies this statement is not taken from the paper.

What the earlier statement got wrong: it was only an auxiliary lemma of the paper (a one-dimensional shifted Gaussian
moment is finite and positive); it mentioned neither tensors nor condition numbers.

NOT covered: the uniform density on the unit sphere of `σ_r`, any explicit value or bound for the expected value, and
the paper's other conjecture, on the ordinary condition number. That the total mass of the Gaussian density on `σ_r` is
positive is implicit in the paper and is not part of this statement.

Conventions.
* A tensor is a real array with entries indexed by `(i_1, ..., i_d)`, `i_k < n k`, with the Euclidean norm.
* `Segre n` is the set of rank-one tensors, `sigma r n` the set of sums of `r` of them, exactly as in the paper.
* The paper integrates over `σ_r` for its volume as a manifold of dimension `r Σ`, `Σ = 1 + (n_1 - 1) + ... + (n_d - 1)`.
  Here this is the `r Σ`-dimensional Hausdorff measure restricted to `σ_r` (Mathlib does not normalize Hausdorff
  measure, which changes the volume by a positive constant factor only and is irrelevant here).
* The angular condition number at a decomposition `a = (a_1, ..., a_r)` is the paper's
  `lim_{ε → 0} sup ‖(p^r ∘ Φ_a⁻¹)(A) - (p^r ∘ Φ_a⁻¹)(A')‖ / ‖A - A'‖`, where `p` is the projection `x ↦ x / ‖x‖` to the
  sphere, `Φ` the addition map and `Φ_a⁻¹` its local inverse at `a`. As the local inverse inverts `Φ` near `a`, one
  writes `A' = Φ(b)` with `b` a tuple of rank-one tensors near `a`. The value may be `∞`.
* The paper leaves the condition number unspecified where the tensor is not identifiable. Accordingly the theorem holds
  for EVERY function `κ` that has the correct value at the identifiable tensors.
* The paper's standing assumption is that the format is generically COMPLEX `r`-identifiable, and it is used there to get
  that all real tensors of `σ_r` outside a set of measure zero are `r`-identifiable. Only the latter, weaker property is
  assumed here. In formats where it fails the theorem says nothing, as in the paper.
-/

open MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_arxiv_1903_05527_c2

/-- The space of real `n_1 × ... × n_d` tensors, with the Euclidean norm. -/
abbrev Tensor {d : ℕ} (n : Fin d → ℕ) : Type := EuclideanSpace ℝ ((k : Fin d) → Fin (n k))

/-- The tensor product `u^1 ⊗ ... ⊗ u^d`, whose entry at `(i_1, ..., i_d)` is `u^1_{i_1} ⋯ u^d_{i_d}`. -/
noncomputable def outer {d : ℕ} {n : Fin d → ℕ} (u : (k : Fin d) → Fin (n k) → ℝ) : Tensor n :=
  WithLp.toLp 2 (fun i => ∏ k, u k (i k))

/-- The Segre manifold: the set of rank-one tensors, that is of products of nonzero vectors. -/
def Segre {d : ℕ} (n : Fin d → ℕ) : Set (Tensor n) :=
  {A | ∃ u : (k : Fin d) → Fin (n k) → ℝ, (∀ k, u k ≠ 0) ∧ A = outer u}

/-- The rank-one decompositions of `A` of length `r`: the fibre over `A` of the addition map `Φ`. -/
def decompositions {d : ℕ} {n : Fin d → ℕ} (r : ℕ) (A : Tensor n) : Set (Fin r → Tensor n) :=
  {a | (∀ i, a i ∈ Segre n) ∧ ∑ i, a i = A}

/-- The set `σ_r` of tensors of rank bounded by `r`: the image of the addition map `Φ`. -/
def sigma {d : ℕ} (r : ℕ) (n : Fin d → ℕ) : Set (Tensor n) :=
  {A | (decompositions r A).Nonempty}

/-- `A` is `r`-identifiable: there is a unique set of `r` rank-one tensors whose sum is `A`. -/
def Identifiable {d : ℕ} {n : Fin d → ℕ} (r : ℕ) (A : Tensor n) : Prop :=
  ∃! s : Finset (Tensor n), s.card = r ∧ (∀ x ∈ s, x ∈ Segre n) ∧ ∑ x ∈ s, x = A

/-- The angular part `p(A) = A / ‖A‖` of a nonzero tensor: its projection to the unit sphere. -/
noncomputable def angular {d : ℕ} {n : Fin d → ℕ} (A : Tensor n) : Tensor n := ‖A‖⁻¹ • A

/-- The angular condition number at the decomposition `a = (a_1, ..., a_r)`: the upper limit, over tuples `b ≠ a` of
rank-one tensors tending to `a`, of `‖p(b) - p(a)‖ / ‖Φ(b) - Φ(a)‖`, where `p` acts on each summand. -/
noncomputable def angCondAt {d : ℕ} {n : Fin d → ℕ} {r : ℕ} (a : Fin r → Tensor n) : ℝ≥0∞ :=
  Filter.limsup
    (fun b : Fin r → Tensor n =>
      ENNReal.ofReal (Real.sqrt (∑ i, ‖angular (b i) - angular (a i)‖ ^ 2)) /
        ENNReal.ofReal ‖∑ i, b i - ∑ i, a i‖)
    (𝓝[{b | ∀ i, b i ∈ Segre n} \ {a}] a)

/-- The angular condition number `κ_ang(A)` of the rank decomposition of `A`. It is only used for identifiable `A`, all
of whose decompositions are reorderings of each other, so that the infimum is over equal values. -/
noncomputable def angCondNumber {d : ℕ} {n : Fin d → ℕ} (r : ℕ) (A : Tensor n) : ℝ≥0∞ :=
  ⨅ a ∈ decompositions r A, angCondAt a

theorem main : ∀ (d : ℕ), 3 ≤ d → ∀ n : Fin d → ℕ, (∀ k, 2 ≤ n k) → ∀ r : ℕ, 1 ≤ r →
    (∀ᵐ A ∂((μH[r * (1 + ∑ k, ((n k : ℝ) - 1))] : Measure (Tensor n)).restrict (sigma r n)), Identifiable r A) →
    ∀ κ : Tensor n → ℝ≥0∞, (∀ A ∈ sigma r n, Identifiable r A → κ A = angCondNumber r A) →
    ∀ (ρ : Tensor n → ℝ≥0∞) (c : ℝ), (∀ A ∈ sigma r n, ρ A ≤ ENNReal.ofReal (c * Real.exp (-‖A‖ ^ 2 / 2))) →
    ∫⁻ A in sigma r n, ρ A ∂(μH[r * (1 + ∑ k, ((n k : ℝ) - 1))] : Measure (Tensor n)) < ∞ ∧
    ∫⁻ A in sigma r n, κ A * ρ A ∂(μH[r * (1 + ∑ k, ((n k : ℝ) - 1))] : Measure (Tensor n)) < ∞ := by sorry

end OMA.S_arxiv_1903_05527_c2
