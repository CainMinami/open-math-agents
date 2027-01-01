-- corrects: mo-460685
import Mathlib

/-!
MathOverflow 460685 asks for tools for the market without transfers.
We use directed graph kernels. Matching and blocking follow Huang,
Firm-worker hypergraphs, section 3. Larger ranks mean strict preference.
-/
namespace OMA.S_mo_460685_c2

variable {F W : Type}

structure Market (F W : Type) where
  firm : F → (Finset W ↪ ℕ)
  worker : W → (Option F ↪ ℕ)

def Stable (m : Market F W) (a : W → Option F) (b : F → Finset W) : Prop :=
  (∀ f w, w ∈ b f ↔ a w = some f) ∧
  (∀ w, m.worker w none ≤ m.worker w (a w)) ∧
  (∀ f S, S ⊆ b f → m.firm f S ≤ m.firm f (b f)) ∧
  ¬ ∃ f S, m.firm f (b f) < m.firm f S ∧
    ∀ w ∈ S, m.worker w (a w) ≤ m.worker w (some f)

/-- All offers acceptable to their workers, including each firm's empty offer. -/
abbrev Offer (m : Market F W) :=
  {x : F × Finset W // ∀ w ∈ x.2, m.worker w none ≤ m.worker w (some x.1)}

/-- An arc points to an offer strictly preferred by a shared participant. -/
def Arc {m : Market F W} (x y : Offer m) : Prop :=
  (x.val.1 = y.val.1 ∧ m.firm x.val.1 x.val.2 < m.firm x.val.1 y.val.2) ∨
  ∃ w ∈ x.val.2, w ∈ y.val.2 ∧
    m.worker w (some x.val.1) < m.worker w (some y.val.1)

def HasKernel {V : Type} (R : V → V → Prop) : Prop :=
  ∃ K : Set V, (∀ x ∈ K, ∀ y ∈ K, ¬ R x y) ∧
    ∀ x ∉ K, ∃ y ∈ K, R x y

/-- A graph criterion for arbitrary finite preference profiles. -/
theorem main : ∀ (F W : Type) [Finite F] [Finite W] (m : Market F W),
    (∃ a b, Stable m a b) ↔ HasKernel (Arc (m := m)) := by sorry

end OMA.S_mo_460685_c2
