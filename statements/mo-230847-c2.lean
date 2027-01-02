-- corrects: mo-230847
import Mathlib

/-!
When is a crossed-product algebra a division algebra?, https://mathoverflow.net/questions/230847
Credit: @pankajarm
Partial answer. For every finite Galois extension L/K and 2-cocycle γ of G = Gal(L/K) in Lˣ: if
S(L,G,γ) is a division algebra, then condition (C) of the question holds (γ restricted to H is not
a coboundary for every nontrivial subgroup H). If |G| = 2, the converse holds too, so S(L,G,γ) is a
division algebra iff (C) iff the class of γ is nontrivial.
S(L,G,γ) is modelled as functions G → L with the multiplication of the question, and its
ring laws (associativity, unit) are part of `main`, and "division" means that every nonzero element
has a two-sided inverse. Sufficiency of (C) for |G| > 2 is not
covered. The necessity argument is the one in the question.
-/

namespace OMA.S_mo_230847_c2

open groupCohomology

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The product of `∑ a_g e_g` and `∑ b_g e_g`, where `(μ e_g)(ν e_h) = μ g(ν) γ(g,h) e_{gh}`. -/
noncomputable def cmul (γ : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ) (a b : (L ≃ₐ[K] L) → L) :
    (L ≃ₐ[K] L) → L :=
  fun k => ∑ g, a g * g (b (g⁻¹ * k)) * (γ (g, g⁻¹ * k) : L)

open Classical in
/-- The unit element `γ(1,1)⁻¹ e_1`. -/
noncomputable def cone (γ : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ) : (L ≃ₐ[K] L) → L :=
  Pi.single 1 ((γ (1, 1))⁻¹ : Lˣ).val

/-- Every nonzero element of `S(L,G,γ)` has a two-sided inverse. -/
def IsDivision (γ : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ) : Prop :=
  ∀ a : (L ≃ₐ[K] L) → L, a ≠ 0 → ∃ b, cmul γ a b = cone γ ∧ cmul γ b a = cone γ

/-- Condition (C): the restriction of `γ` to every nontrivial subgroup is not a coboundary. -/
def CondC (γ : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ) : Prop :=
  ∀ H : Subgroup (L ≃ₐ[K] L), H ≠ ⊥ →
    ¬ IsMulCoboundary₂ (fun p : H × H => γ ((p.1 : L ≃ₐ[K] L), (p.2 : L ≃ₐ[K] L)))

end

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
      (γ : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ), IsMulCocycle₂ γ →
      (∀ a b c, cmul γ (cmul γ a b) c = cmul γ a (cmul γ b c)) ∧
      (∀ a, cmul γ (cone γ) a = a ∧ cmul γ a (cone γ) = a) ∧
      (IsDivision γ → CondC γ) ∧
      (Nat.card (L ≃ₐ[K] L) = 2 →
        (IsDivision γ ↔ CondC γ) ∧ (IsDivision γ ↔ ¬ IsMulCoboundary₂ γ)) := by sorry

end OMA.S_mo_230847_c2
