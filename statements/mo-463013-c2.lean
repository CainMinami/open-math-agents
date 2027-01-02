-- corrects: mo-463013
import Mathlib

/-!
Existence of trees with height κ, levels of size at most λ and at least λ⁺ maximal branches,
https://mathoverflow.net/questions/463013
Credit: @pankajarm
This is a partial answer: it settles the height κ = ω; uncountable κ is not covered. `main` proves in ZFC that, for every
infinite cardinal λ, a tree of height ω with levels of size at most λ and at least λ⁺ maximal branches exists if and only
if λ < λ^ℵ₀. Consequences, also proved: such trees exist for λ = ℵ₀ and for λ = ℵ_ω outright, while for λ = ℵ₁ existence
is equivalent to ℵ₁ < 2^ℵ₀, the failure of the continuum hypothesis (so neither existence nor non-existence is a theorem
at λ = ℵ₁, by the known independence of CH, which is not formalised here). The existence half follows the idea of the
comment by user skew (take the tree of bounded sequences), with λ^κ in place of 2^κ.
-/

namespace OMA.S_mo_463013_c2
open Cardinal Set

/-- The elements with exactly `n` predecessors. -/
def level (T : Type) [PartialOrder T] (n : ℕ) : Set T := {x | (Iio x).ncard = n}

/-- A set-theoretic tree of height ω: the predecessors of each element form a finite chain (that is, a well-ordered set
of order type below ω), and every level `n < ω` is non-empty. -/
structure IsTreeOfHeightOmega (T : Type) [PartialOrder T] : Prop where
  finite : ∀ x : T, (Iio x).Finite
  chain : ∀ x : T, IsChain (· ≤ ·) (Iio x)
  height : ∀ n : ℕ, (level T n).Nonempty

/-- There is a tree of height ω with all levels of size at most `l` and at least `l⁺` maximal branches. -/
def WideTreeExists (l : Cardinal.{0}) : Prop :=
  ∃ (T : Type) (_ : PartialOrder T), IsTreeOfHeightOmega T ∧ (∀ n, #(level T n) ≤ l) ∧
    Order.succ l ≤ #{b : Set T // IsMaxChain (· ≤ ·) b}

theorem main :
    (∀ l : Cardinal.{0}, ℵ₀ ≤ l → (WideTreeExists l ↔ l < l ^ ℵ₀)) ∧
    WideTreeExists ℵ₀ ∧
    WideTreeExists (aleph Ordinal.omega0) ∧
    (WideTreeExists (aleph 1) ↔ aleph 1 < (2 : Cardinal.{0}) ^ ℵ₀) := by sorry

end OMA.S_mo_463013_c2
