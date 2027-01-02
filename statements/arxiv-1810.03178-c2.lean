-- corrects: arxiv-1810.03178
import Mathlib

/-!
A majority term is a strong Maltsev condition forcing meet-semidistributivity, https://arxiv.org/abs/1810.03178
Credit: @pankajarm
The question (Miroslav Olšák) asks for a strong Maltsev condition equivalent to congruence meet-semidistributivity.
`main` proves that the one-term condition "a ternary term `m` with `m(x,x,y) = m(x,y,x) = m(y,x,x) = x`" is sufficient:
on any set with such an operation, the equivalence relations compatible with `m` (these include all congruences of an
algebra in which `m` is a term operation, and joins are taken as equivalence relations, as for congruences) satisfy
`θ ∧ (φ ∨ ψ) ≤ (θ ∧ φ) ∨ (θ ∧ ψ)`, and hence meet-semidistributivity.
Background result: this is the classical fact that a majority term gives congruence distributivity (the argument with
`m(a, c_i, b)` along a chain, a special case of Jónsson's characterization). The condition is known not to be
necessary, and the question of a strong Maltsev condition both necessary and sufficient is not covered.
-/

namespace OMA.S_arxiv_1810_03178_c2

/-- `m` is a majority operation. -/
def IsMajority {A : Type} (m : A → A → A → A) : Prop :=
  ∀ x y, m x x y = x ∧ m x y x = x ∧ m y x x = x

/-- An equivalence relation compatible with the ternary operation `m`. -/
def Compat {A : Type} (m : A → A → A → A) (θ : Setoid A) : Prop :=
  ∀ a a' b b' c c', θ a a' → θ b b' → θ c c' → θ (m a b c) (m a' b' c')

theorem main : ∀ (A : Type) (m : A → A → A → A), IsMajority m →
    ∀ θ φ ψ : Setoid A, Compat m θ → Compat m φ → Compat m ψ →
      θ ⊓ (φ ⊔ ψ) ≤ (θ ⊓ φ) ⊔ (θ ⊓ ψ) ∧
      (θ ⊓ φ = θ ⊓ ψ → θ ⊓ φ = θ ⊓ (φ ⊔ ψ)) := by sorry

end OMA.S_arxiv_1810_03178_c2
