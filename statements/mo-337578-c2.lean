-- corrects: mo-337578
import Mathlib

/-!
https://mathoverflow.net/questions/337578

We use the transition function description of tensor powers and the
locally finite section description of the direct sum of module sheaves.
-/

open AlgebraicGeometry CategoryTheory
namespace OMA.S_mo_337578_c2

variable {X Y : Scheme.{0}}

/-- A system of powers of the globally generated line bundle P 1.
Around each point a global section frames P 1. The frames in degree d
transform by the d-th powers of the same transition functions, including
the constant transition 1 in degree zero. Requiring global extensions of
these frames costs nothing since tensor powers of global sections extend. -/
def LinePowers (P : ℕ → X.Modules) : Prop :=
  ∃ (U : X → X.Opens) (e : ∀ d : ℕ, X → Γ(P d, ⊤)),
    (∀ x, x ∈ U x) ∧
    (∀ d x (V : X.Opens), V ≤ U x →
      Function.Bijective (fun r : Γ(X, V) =>
        r • (P d).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (e d x))) ∧
    ∀ x y (V : X.Opens), V ≤ U x → V ≤ U y → ∀ r : Γ(X, V),
      let b := fun d z => (P d).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (e d z)
      b 1 x = r • b 1 y → ∀ d, b d x = (r ^ d) • b d y

/-- Sections of the sheaf direct sum inside the product. A single finite
set of degrees works throughout a neighborhood of each point. -/
def SumSection (P : ℕ → X.Modules) (U : X.Opens) (s : ∀ d, Γ(P d, U)) : Prop :=
  ∀ x : X, x ∈ U → ∃ (V : X.Opens) (h : V ≤ U) (D : Finset ℕ),
    x ∈ V ∧ ∀ d, d ∉ D → (P d).presheaf.map (homOfLE h).op (s d) = 0

/-- Both sides embed in the product of the direct images. The canonical
comparison is the identity on coordinate families, so it is an isomorphism
exactly when these section predicates agree on every open. -/
def Commutes (f : X ⟶ Y) (P : ℕ → X.Modules) : Prop :=
  ∀ (U : Y.Opens) (s : ∀ d, Γ(P d, f ⁻¹ᵁ U)),
    SumSection (fun d => (Scheme.Modules.pushforward f).obj (P d)) U s ↔
    SumSection P (f ⁻¹ᵁ U) s

theorem main :
    (¬ ∀ (X Y : Scheme.{0}) (_ : IsAffine Y) (f : X ⟶ Y) (P : ℕ → X.Modules),
        LinePowers P → Commutes f P) ∧
    (∀ (X Y : Scheme.{0}) (_ : IsAffine Y) (f : X ⟶ Y) (_ : QuasiCompact f)
      (P : ℕ → X.Modules), LinePowers P → Commutes f P) := by sorry

end OMA.S_mo_337578_c2
