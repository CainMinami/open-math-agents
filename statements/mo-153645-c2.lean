-- corrects: mo-153645
import Mathlib

/-!
MathOverflow 153645. A group-theoretic application of nilpotent localization:
conjugacy in a finite nilpotent group is detected by its prime localizations.
We use the universal mapping property with respect to uniquely prime-to-p
divisible groups. The equation g * x = y * g expresses conjugacy.
-/
namespace OMA.S_mo_153645_c2

def LocalAt (p : ℕ) (L : Type) [Group L] : Prop :=
  ∀ n : ℕ, p.Coprime n → Function.Bijective (fun a : L => a ^ n)

def Localization (p : ℕ) {G L : Type} [Group G] [Group L] (f : G →* L) : Prop :=
  LocalAt p L ∧ ∀ (T : Type) [Group T], LocalAt p T →
    ∀ h : G →* T, ∃! k : L →* T, k.comp f = h

theorem main : ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (x y : G),
    (∃ g : G, g * x = y * g) ↔
    ∀ p : ℕ, p.Prime → ∀ (L : Type) [Group L] (f : G →* L),
      Localization p f → ∃ a : L, a * f x = f y * a := by sorry

end OMA.S_mo_153645_c2
