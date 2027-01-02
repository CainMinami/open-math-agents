-- corrects: mo-136157
import Mathlib

namespace OMA.S_mo_136157_c2
open scoped InnerProductSpace
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

structure Condition where
  D : Submodule ℂ H
  finite : FiniteDimensional ℂ D
  A : D →L[ℂ] H
  small : ‖A‖ < 1
  escapes : ∀ E : Submodule ℂ H, E ≤ D →
    (∀ x : D, (x : H) ∈ E → A x ∈ E) → E = ⊥

def Extends (p q : Condition) : Prop :=
  ∀ x : q.D, ∃ h : (x : H) ∈ p.D, p.A ⟨x, h⟩ = q.A x

def Hits (p : Condition) (v w : H) : Prop :=
  ∃ (n : ℕ) (u : ℕ → H), u 0 = v ∧
    (∀ i < n, ∃ h : u i ∈ p.D, p.A ⟨u i, h⟩ = u (i+1)) ∧
    ⟪u n, w⟫_ℂ ≠ 0

theorem main : ∃ F : Set Condition, F.Nonempty ∧
    (∀ p ∈ F, ∀ q, Extends p q → q ∈ F) ∧
    (∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, Extends r p ∧ Extends r q) ∧
    ∀ v w : H, ‖v‖ = 1 → ‖w‖ = 1 → ∃ p ∈ F, Hits p v w := by sorry

end OMA.S_mo_136157_c2
