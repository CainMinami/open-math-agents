-- corrects: mo-384907
import Mathlib

/-!
MathOverflow 384907, Question 3. A construction and its limitation.
For any projective representation of positive degree n (including an irreducible
one), the nth power of each central element whose nth power is nontrivial
gives a nonidentity regular class. This applies in particular to every central
element of infinite order. Without extra conditions even an infinite abelian
group can have only the identity regular class.
-/

namespace OMA.S_mo_384907_c2

def Multiplier {k G : Type} [Field k] [Group G] (α : G → G → kˣ) : Prop :=
  (∀ s t r, α s t * α (s * t) r = α s (t * r) * α t r) ∧
  (∀ s, α 1 s = 1 ∧ α s 1 = 1)

def Regular {k G : Type} [Field k] [Group G] (α : G → G → kˣ) (a : G) : Prop :=
  ∀ x, x * a = a * x → α x a = α a x

theorem main :
    (∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G]
      (α : G → G → kˣ), Multiplier α →
      ∀ (n : ℕ), 0 < n → ∀ (π : G → Matrix.GeneralLinearGroup (Fin n) k),
      (∀ s t, (π s).val * (π t).val = (α s t : k) • (π (s * t)).val) →
      ∀ a : G, (∀ x, x * a = a * x) → a ^ n ≠ 1 →
      ∃ b : G, b = a ^ n ∧ b ≠ 1 ∧ ∀ c, IsConj b c → Regular α c) ∧
    (∃ (G : Type) (_ : CommGroup G), Infinite G ∧
      ∃ α : G → G → ℂˣ, Multiplier α ∧ ∀ a, Regular α a → a = 1) := by
  sorry

end OMA.S_mo_384907_c2
