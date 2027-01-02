-- corrects: mo-290056
import Mathlib

namespace OMA.S_mo_290056_c2

/-!
MathOverflow 290056. Use maximum parity, with outer alternating binders
more significant. Positions include the vertex and subformula state.
After fixing the existential positional strategy, edges retain all opponent
choices. Non-unfolding steps have priority zero.
-/
inductive Event where
  | step
  | mu (level : ℕ)
  | nu (level : ℕ)

def priority : Event → ℕ
  | .step => 0
  | .mu k => 2*k+1
  | .nu k => 2*k+2

def Recurs (p : ℕ → Event) (e : Event) : Prop :=
  ∀ n, ∃ m ≥ n, p m = e

def Wins (p : ℕ → Event) : Prop :=
  ∃ k : ℕ, (∀ n, ∃ m ≥ n, priority (p m) = 2*k) ∧
    ∃ n, ∀ m ≥ n, priority (p m) ≤ 2*k

/-- One evaluation of the body under a fixed strategy. Safe means every
branch avoiding the bound variable wins (including infinite inner plays).
R x y means some branch first returns to the variable at y from x. -/
def body {V : Type} (Safe : Set V) (R : V → V → Prop) : Set V →o Set V where
  toFun S := {x | x ∈ Safe ∧ ∀ y, R x y → y ∈ S}
  monotone' := by
    intro A B h x hx
    exact ⟨hx.1, fun y hy => h (hx.2 y hy)⟩

/-- The play criterion for any bounded colouring, followed by its semantic
basis at a binder. The second clause compares the two interpretations
of the same body, allowing arbitrary branching and no uniform time bound. -/
theorem main :
    (∀ (p : ℕ → Event), (∃ b, ∀ n, priority (p n) ≤ b) →
      (Wins p ↔ ∀ i, Recurs p (.mu i) →
        ∃ j ≥ i, Recurs p (.nu j))) ∧
    (∀ (V : Type) (Safe : Set V) (R : V → V → Prop) (x : V),
      x ∈ (body Safe R).lfp ↔ x ∈ (body Safe R).gfp ∧
        ¬ ∃ f : ℕ → V, f 0 = x ∧ ∀ n, R (f n) (f (n+1))) := by sorry

end OMA.S_mo_290056_c2
