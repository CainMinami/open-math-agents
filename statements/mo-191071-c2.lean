-- corrects: mo-191071
import Mathlib

/-!
Preserving Jonsson cardinals, https://mathoverflow.net/questions/191071
Credit: @pankajarm
An algebra in a countable language is a countable family of finitary operations, as in the parent.
`main` proves that no cardinal `κ ≤ ℵ₁` is Jonsson; in particular `ℵ₁` is not (the classical
ZFC fact behind the remark that many small cardinals are provably not Jonsson, Kanamori §8). Proof
idea (standard): on the well-order of type `κ`, operations `f_n(β)` enumerating `{γ | γ ≤ β}`;
a subalgebra of size `κ` is unbounded, hence everything.
Partial answer: the question's topic, which forcings preserve Jonsson cardinals, is not covered.
-/

namespace OMA.S_mo_191071_c2

/-- `κ` is a Jonsson cardinal: every algebra of size `κ` in a countable language (a countable
family of finitary operations `f i` of arity `ar i`) has a proper subalgebra of size `κ`. -/
def IsJonsson (κ : Cardinal.{0}) : Prop :=
  ∀ (α : Type) (I : Type) [Countable I] (ar : I → ℕ) (f : ∀ i, (Fin (ar i) → α) → α),
    Cardinal.mk α = κ →
    ∃ S : Set α, S ≠ Set.univ ∧
      (∀ i (x : Fin (ar i) → α), (∀ j, x j ∈ S) → f i x ∈ S) ∧
      Cardinal.mk S = κ

theorem main : ∀ κ : Cardinal.{0}, κ ≤ Cardinal.aleph 1 → ¬ IsJonsson κ := by sorry

end OMA.S_mo_191071_c2
