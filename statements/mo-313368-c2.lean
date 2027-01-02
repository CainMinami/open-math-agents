-- corrects: mo-313368
import Mathlib

/-!
Does this element belong to ℂG?, https://mathoverflow.net/questions/313368
Credit: @pankajarm
Partial answer: for groups with unique products the answer is "no, except for scalars". Let G be a group with the
unique product property (Mathlib's `UniqueProds`; it holds for instance for left- or right-orderable groups, and it
implies torsion-freeness), and let α in ℂG have ‖α‖₁ < 1. Then β = ∑ (-1)^n α^n, summed coefficient by
coefficient, has finite support if and only if α is a scalar multiple c·1 of the identity. If moreover α* = α then
c is real and β = (1+c)⁻¹·1. The "if and only if" does not need α* = α. Torsion-free groups without unique products
are not covered; there the question stays open here. The method is the classical one that unique product groups have
only trivial units (with Strojnowski's theorem, in Mathlib, that one unique product gives two).
-/

namespace OMA.S_mo_313368_c2

/-- the `ℓ¹`-norm on the group algebra -/
noncomputable def l1 {G : Type} (α : MonoidAlgebra ℂ G) : ℝ :=
  ∑ g ∈ α.coeff.support, ‖α.coeff g‖

/-- `β` is the sum of the series `∑ (-1)^n α^n`, coefficient by coefficient -/
def IsAltSum {G : Type} [Group G] (α β : MonoidAlgebra ℂ G) : Prop :=
  ∀ g : G, HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (α ^ n).coeff g) (β.coeff g)

/-- `α* = α` -/
def SelfAdj {G : Type} [Group G] (α : MonoidAlgebra ℂ G) : Prop :=
  ∀ g : G, (starRingEnd ℂ) (α.coeff g⁻¹) = α.coeff g

theorem main : ∀ (G : Type) [Group G] [UniqueProds G] (α : MonoidAlgebra ℂ G), l1 α < 1 →
    ((∃ β : MonoidAlgebra ℂ G, IsAltSum α β) ↔ ∃ c : ℂ, α = MonoidAlgebra.single 1 c) ∧
    (SelfAdj α → ∀ β : MonoidAlgebra ℂ G, IsAltSum α β →
      ∃ r : ℝ, |r| < 1 ∧ α = MonoidAlgebra.single 1 (r : ℂ) ∧
        β = MonoidAlgebra.single 1 ((1 + r : ℂ)⁻¹)) := by sorry

end OMA.S_mo_313368_c2
