-- corrects: arxiv-2507.14009
import Mathlib

/-!
# Stable commutator length is rational on free rational groups

Source: https://arxiv.org/abs/2507.14009 (version 3), Introduction, Conjecture D: "scl is rational
on F_S^ℚ", where F_S^ℚ is the free ℚ-group on the set S. By Section 6 this means that scl(c) is
rational for every chain c with rational coefficients and finite scl.

**What was wrong.** scl was the infimum over n ≥ 1 of (number of commutators for the n-th powers) /
n. For chains this infimum may be 0 at n = 1 while scl is not 0: the chain g + h + (gh)⁻¹ needs 0
commutators at n = 1, and its scl is 1/2 if g, h are free generators. So the value in the statement
was not scl.

**What changed.** scl is the limit of cl(g₁ⁿ + ... + g_mⁿ) / n, which is the definition in Section 2
of the source.

Notes.
* A ℚ-group is a group in which every element has a unique n-th root for every n ≥ 1. The free
  ℚ-group is given by its universal property.
* cl(g₁ + ... + g_m) is the least number of commutators whose product is a product of conjugates of
  g₁, ..., g_m.
* Rational coefficients are covered: scl is homogeneous, so the denominators can be cleared, a term
  k g can be replaced by gᵏ, and a negative term by the inverse.
* The condition on the chain is that g₁ ⋯ g_m is a product of commutators. Then g₁ⁿ ⋯ g_mⁿ is one as
  well, and cl is defined at every n. A chain with finite scl satisfies this, if necessary after
  multiplication by a positive integer.
* The limit exists (Section 2 of the source). The statement says that it is a rational number.
* For free groups the rationality is known. If S is empty the group is trivial and the limit is 0.
-/

namespace OMA.S_arxiv_2507_14009_c2

open Filter Topology
open scoped commutatorElement

/-- ℚ-groups: every element has a unique n-th root for every n ≥ 1. -/
def IsRationalGroup (G : Type) [Group G] : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → ∃! x : G, x ^ n = g

/-- G with ι is the free ℚ-group on S. -/
def IsFreeRationalGroup {S G : Type} [Group G] (ι : S → G) : Prop :=
  IsRationalGroup G ∧
    ∀ (H : Type) [Group H], IsRationalGroup H → ∀ f : S → H,
      ∃! lift : G →* H, ∀ s : S, lift (ι s) = f s

/-- A product of conjugates of the n-th powers of the terms is a product of k commutators. -/
def HasCommutatorExpression {G : Type} [Group G] {m : ℕ} (chain : Fin m → G) (n k : ℕ) : Prop :=
  ∃ (t : Fin m → G) (a b : Fin k → G),
    (List.ofFn fun i => t i * chain i ^ n * (t i)⁻¹).prod =
      (List.ofFn fun j => ⁅a j, b j⁆).prod

/-- The commutator length of the chain g₁ⁿ + ... + g_mⁿ. -/
noncomputable def cl {G : Type} [Group G] {m : ℕ} (chain : Fin m → G) (n : ℕ) : ℕ :=
  sInf {k : ℕ | HasCommutatorExpression chain n k}

/-- On a free ℚ-group, the stable commutator length of every rational chain is rational. -/
theorem main : ∀ (S G : Type) [Group G] (ι : S → G), IsFreeRationalGroup ι →
    ∀ (m : ℕ) (chain : Fin m → G), (List.ofFn chain).prod ∈ commutator G →
      ∃ q : ℚ, Tendsto (fun n : ℕ => (cl chain n : ℝ) / (n : ℝ)) atTop (𝓝 (q : ℝ)) := by
  sorry

end OMA.S_arxiv_2507_14009_c2
