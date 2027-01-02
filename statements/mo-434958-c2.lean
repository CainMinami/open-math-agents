-- corrects: mo-434958
import Mathlib

/-!
MathOverflow 434958, B Merlot, https://mathoverflow.net/questions/434958
We answer the edited question about positive lower bounds for small positive
parameters. Even discarding any finite set of dimensions does not help.
Each Boolean string has mass 2⁻ᵈ under independent fair signs, so the common
mass cancels in the conditional mean over the nonempty event.
-/
namespace OMA.S_mo_434958_c2

abbrev Cube (d : ℕ) := Fin d → Bool

def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

def proj {d : ℕ} (u : Fin d → ℝ) (z : Cube d) : ℝ :=
  dot u (fun i => if z i then 1 else -1)

noncomputable def event {d : ℕ} (u : Fin d → ℝ) (t : ℝ) : Finset (Cube d) :=
  Finset.univ.filter fun z => t ≤ proj u z

theorem main :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < δ → 0 < c₂ → c₂ < δ →
      ∀ D : ℕ, ¬ ∃ L : ℝ, 0 < L ∧
        ∀ d : ℕ, D ≤ d → ∀ u v : Fin d → ℝ,
          dot u u = 1 → dot v v = 1 → c₁ ≤ dot u v → (event u c₂).Nonempty →
          L ≤ (∑ z ∈ event u c₂, proj v z) / ((event u c₂).card : ℝ) := by sorry

end OMA.S_mo_434958_c2
