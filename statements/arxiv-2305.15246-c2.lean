-- corrects: arxiv-2305.15246
import Mathlib

/-!
Directed metric structure of the coalescing random walk distance, https://arxiv.org/abs/2305.15246
(Bálint Vető and Bálint Virág, *The geometry of coalescing random walks, the Brownian web distance and KPZ universality*)
Credit: @pankajarm

Background result for the conjectured convergence to the directed landscape; the convergence itself stays open.
A field of coin flips `ω` gives every lattice point an arrow up or down; following arrows gives coalescing walks.
`D ω s x t y` is the least number of steps against the arrows on a nearest neighbour path from `(s,x)` to `(t,y)`
(`⊤` if there is no path). For every realization `ω`, `main` proves three properties of this prelimit metric: it vanishes exactly
along the walks of the web, it satisfies the metric composition law at each intermediate time, and it satisfies
the quadrangle inequality for ordered endpoints on the same parity class. The last two are the (min-plus form of the)
deterministic identities that the directed landscape also satisfies. Nothing is proved about scaling limits.
-/

namespace OMA.S_arxiv_2305_15246_c2

/-- The step prescribed by the coin at time `k` and position `x`. -/
def arrow (ω : ℕ → ℤ → Bool) (k : ℕ) (x : ℤ) : ℤ := if ω k x then 1 else -1

/-- Position after `n` steps of the walk of the web started at time `s` in `x`. -/
def walk (ω : ℕ → ℤ → Bool) (s : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | n + 1 => walk ω s x n + arrow ω (s + n) (walk ω s x n)

/-- Nearest neighbour paths from `(s,x)` to `(t,y)`. -/
def Path (s : ℕ) (x : ℤ) (t : ℕ) (y : ℤ) : Type :=
  {γ : ℕ → ℤ // (∀ k, γ (k + 1) = γ k + 1 ∨ γ (k + 1) = γ k - 1) ∧ γ s = x ∧ γ t = y}

/-- Number of steps of `γ` between times `s` and `t` that do not follow the arrow (the jumps). -/
def jumps (ω : ℕ → ℤ → Bool) (γ : ℕ → ℤ) (s t : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico s t, if γ (k + 1) = γ k + arrow ω k (γ k) then 0 else 1

/-- The random walk web distance. -/
noncomputable def D (ω : ℕ → ℤ → Bool) (s : ℕ) (x : ℤ) (t : ℕ) (y : ℤ) : ℕ∞ :=
  ⨅ γ : Path s x t y, (jumps ω γ.1 s t : ℕ∞)

theorem main : ∀ ω : ℕ → ℤ → Bool,
    (∀ (s n : ℕ) (x y : ℤ), D ω s x (s + n) y = 0 ↔ y = walk ω s x n) ∧
    (∀ (s t u : ℕ) (x y : ℤ), s ≤ t → t ≤ u →
      D ω s x u y = ⨅ z : ℤ, D ω s x t z + D ω t z u y) ∧
    (∀ (s t : ℕ) (x₁ x₂ y₁ y₂ : ℤ), s ≤ t → x₁ ≤ x₂ → y₁ ≤ y₂ → Even (x₂ - x₁) →
      D ω s x₁ t y₁ + D ω s x₂ t y₂ ≤ D ω s x₁ t y₂ + D ω s x₂ t y₁) := by sorry

end OMA.S_arxiv_2305_15246_c2
