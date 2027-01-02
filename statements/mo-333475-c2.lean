-- corrects: mo-333475
import Mathlib

/-!
https://mathoverflow.net/questions/333475
A real basis b specifies the full lattice by integer coordinates.
Finite lattice generating sets describe exactly the subspaces admitting
a lattice basis. V is specified by its defining least-space property.
Both loci are described in the relative topology of U, even for disconnected U.
-/
namespace OMA.S_mo_333475_c2

abbrev Space (m : ℕ) := Fin m → ℂ

noncomputable def plane {m : ℕ} (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    (s : Finset (Fin (2*m) → ℤ)) : Submodule ℝ (Space m) :=
  Submodule.span ℝ ((fun z : Fin (2*m) → ℤ => ∑ j, (z j : ℝ) • b j) '' (s : Set _))

def incidence {m k n : ℕ} (U : Set (Space k)) (f : Fin n → Space k → Space m)
    (W : Submodule ℝ (Space m)) : Set U :=
  {p | ∀ i, f i p.val ∈ W}

theorem main : ∀ (m k n : ℕ) (b : Module.Basis (Fin (2*m)) ℝ (Space m))
    (U : Set (Space k)) (hU : IsOpen U) (f : Fin n → Space k → Space m)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (V : U → Submodule ℝ (Space m))
    (hrat : ∀ p, ∃ s, V p = plane b s)
    (hmem : ∀ p, p ∈ incidence U f (V p))
    (hleast : ∀ p s, p ∈ incidence U f (plane b s) → V p ≤ plane b s)
    (p₀ : U) (hmax : ∀ p, Module.finrank ℝ (V p) ≤ Module.finrank ℝ (V p₀)),
    let D := {p : U | Module.finrank ℝ (V p) = Module.finrank ℝ (V p₀)}
    let E := {p : U | V p = V p₀}
    D = (⋂ s : {s // Module.finrank ℝ (plane b s) < Module.finrank ℝ (V p₀)},
      (incidence U f (plane b s.val))ᶜ) ∧
    E = D ∩ incidence U f (V p₀) ∧ IsGδ D ∧ IsGδ E := by sorry

end OMA.S_mo_333475_c2
