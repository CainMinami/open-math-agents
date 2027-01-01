-- corrects: mo-326406
import Mathlib

/-!
# Difference set and structure of group
https://mathoverflow.net/questions/326406

We give necessary properties, as the question is open-ended. The development
with incidence x⁻¹y ∈ D admits a duality normalizing the regular left action.
For even u, every cyclic 2-group quotient has even counts of D above each
square fiber. In particular G itself cannot be a cyclic 2-group in this case.
The latter obstruction holds even without the equivalence assumption.
-/

namespace OMA.S_mo_326406_c2

def Difference {G : Type} [Group G] [DecidableEq G] (D : Finset G) (u : ℤ) : Prop :=
  (D.card : ℤ) = 2 * u ^ 2 - u ∧
  ∀ g : G, g ≠ 1 →
    (((D ×ˢ D).filter (fun p => p.1 * p.2⁻¹ = g)).card : ℤ) = u ^ 2 - u

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (u : ℤ) (hG : (Fintype.card G : ℤ) = 4 * u ^ 2)
    (hD : Difference D u) (hI : Difference (D.image Inv.inv) u)
    (he : ∃ ψ : G ≃* G, ∃ g : G, D.image ψ = (D.image Inv.inv).image (g * ·)),
    (∃ (σ : G ≃* G) (a b : Equiv.Perm G),
      (∀ x y : G, x⁻¹ * y ∈ D ↔ (b y)⁻¹ * a x ∈ D) ∧
      ∀ t x : G, a (t * x) = σ t * a x ∧ b (t * x) = σ t * b x) ∧
    (Even u →
      (∀ (H : Type) [CommGroup H] [Fintype H] [DecidableEq H] [IsCyclic H],
        (∃ n : ℕ, Fintype.card H = 2 ^ n) → ∀ (f : G →* H) (z : H),
          Even (D.filter (fun d => f d ^ 2 = z)).card) ∧
      ((∃ n : ℕ, Fintype.card G = 2 ^ n) → ¬ IsCyclic G)) := by
  sorry

end OMA.S_mo_326406_c2
