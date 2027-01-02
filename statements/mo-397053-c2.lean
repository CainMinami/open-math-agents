-- corrects: mo-397053
import Mathlib

/-!
For arbitrary initial sets (including singletons), characterize all reachable
tuples by scalar recurrence windows. Conversely, at every fixed register
length, every self-map occurs on an invariant set of such tuples, with
exactly the corresponding reachable sets.
Source: https://mathoverflow.net/questions/397053
-/
namespace OMA.S_mo_397053_c2

abbrev State (X : Type) (n : ℕ) := Fin (n + 1) → X

def step {X : Type} {n : ℕ} (f : State X n → X) (x : State X n) : State X n :=
  fun i => if h : i.val < n then x ⟨i.val + 1, by omega⟩ else f x

def window {X : Type} (n : ℕ) (u : ℕ → X) (t : ℕ) : State X n :=
  fun i => u (t + i.val)

def generated {Y : Type} (F : Y → Y) (A : Set Y) : Set Y :=
  {y | ∃ x ∈ A, ∃ t : ℕ, F^[t] x = y}

theorem main : ∀ (X : Type) (n : ℕ),
    (∀ (f : State X n → X) (A : Set (State X n)),
      generated (step f) A =
        {y | ∃ u : ℕ → X, window n u 0 ∈ A ∧
          (∀ t, u (t + (n + 1)) = f (window n u t)) ∧
          ∃ t, window n u t = y}) ∧
    (∀ g : X → X, ∃ (f : State X n → X) (e : X → State X n),
      Function.Injective e ∧ (∀ x, step f (e x) = e (g x)) ∧
      ∀ B : Set X, generated (step f) (e '' B) = e '' generated g B) := by sorry

end OMA.S_mo_397053_c2
