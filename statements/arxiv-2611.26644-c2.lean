-- corrects: arxiv-2611.26644
import Mathlib

/-!
# No lattice order on ℂ that is compatible with the ring operations and with real scalars

Source: https://arxiv.org/abs/2611.26644 (Zitian Zhu, 2026), on the question of Birkhoff and Pierce (1956):
does the field ℂ admit a lattice order compatible with its ring operations?
Credit: @pankajarm

A compatible partial order on ℂ is given by its positive cone `P` (`a ≤ b` iff `b - a ∈ P`), with `0 ∈ P`,
`P + P ⊆ P`, `P * P ⊆ P` and `P ∩ -P = {0}`, exactly as in the site text.

This is a partial answer. `main` settles the question for the orders that are also compatible with
multiplication by nonnegative real numbers (so that ℂ becomes a partially ordered algebra over the ordered
field ℝ): every such cone lies in the ray `[0, ∞)` of real numbers, so no such order is directed, and in
particular none is a lattice order. Orders in which some positive real number fails to scale positive
elements to positive elements are not covered; the Birkhoff-Pierce question for them stays open. Such orders
exist: the directed orders of Schwartz and Yang (2011) and of the paper are of this kind, by `main`.

Earlier edition. The edition arxiv-2611.26644 (flag of 2026-12-13, citing PR 124060) states the paper's
Theorem 3.3 on directed orders from leading coefficients, not the lattice question.
Earlier work. The lattice case is classical: DeMarr and Steger (On elements with negative squares, Proc.
Amer. Math. Soc. 31, 1972) showed that no element of a finite-dimensional lattice-ordered real algebra has
square -1. The proof here is self-contained and also covers directed orders (Re z > 0 on the nonzero
elements of the cone, and the ratio |Im z| / Re z at least doubles under squaring). No earlier Lean proof
found.
-/

namespace OMA.S_arxiv_2611_26644_c2

/-- `P` is the positive cone of a partial order on `ℂ` compatible with `+` and `*`. -/
def IsCompatibleCone (P : Set ℂ) : Prop :=
  (0 : ℂ) ∈ P ∧ (∀ a ∈ P, ∀ b ∈ P, a + b ∈ P) ∧ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) ∧
    (∀ a ∈ P, -a ∈ P → a = 0)

/-- The order with cone `P` is also compatible with multiplication by nonnegative reals. -/
def IsRealCone (P : Set ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ a ∈ P, (r : ℂ) * a ∈ P

/-- The order `a ≤ b ↔ b - a ∈ P` is directed: every two elements have a common upper bound. -/
def IsDirectedCone (P : Set ℂ) : Prop :=
  ∀ x y : ℂ, ∃ s : ℂ, s - x ∈ P ∧ s - y ∈ P

/-- The order `a ≤ b ↔ b - a ∈ P` is a lattice order: every two elements have a supremum and an
infimum. -/
def IsLatticeCone (P : Set ℂ) : Prop :=
  ∀ x y : ℂ,
    (∃ s : ℂ, s - x ∈ P ∧ s - y ∈ P ∧ ∀ u : ℂ, u - x ∈ P → u - y ∈ P → u - s ∈ P) ∧
    (∃ t : ℂ, x - t ∈ P ∧ y - t ∈ P ∧ ∀ u : ℂ, x - u ∈ P → y - u ∈ P → t - u ∈ P)

theorem main : ∀ P : Set ℂ, IsCompatibleCone P → IsRealCone P →
    (∀ z ∈ P, z.im = 0 ∧ 0 ≤ z.re) ∧ ¬ IsDirectedCone P ∧ ¬ IsLatticeCone P := by sorry

end OMA.S_arxiv_2611_26644_c2
