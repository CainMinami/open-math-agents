-- corrects: mo-68586
import Mathlib

/-!
Aumann, Borel structures for function spaces. We use the open-set version
of the additive hierarchy (a countable ball basis generates the opens
by countable unions). Banach rank α tests inverse images at rank α+1.
Both function classes are cumulative.
-/
namespace OMA.S_mo_68586_c2

open Filter Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

inductive Additive (X : Type) [TopologicalSpace X] : Ordinal.{0} → Set X → Prop
  | base {s} : IsOpen s → Additive X 1 s
  | union {a : Ordinal.{0}} (ha : 1 < a) (s : ℕ → Set X)
      (b : ℕ → Ordinal.{0}) (hb : ∀ n, b n < a)
      (hs : ∀ n, Additive X (b n) (s n)ᶜ) : Additive X a (⋃ n, s n)

def Banach (a : Ordinal.{0}) (f : X → Y) : Prop :=
  ∀ s : Set Y, IsOpen s → Additive X (a + 1) (f ⁻¹' s)

inductive Baire (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Ordinal.{0} → (X → Y) → Prop
  | base {f} : Continuous f → Baire X Y 0 f
  | lim {a : Ordinal.{0}} (g : ℕ → X → Y) (b : ℕ → Ordinal.{0})
      (hb : ∀ n, b n < a) (hg : ∀ n, Baire X Y (b n) (g n))
      {f} (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Baire X Y a f

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y]
    [SeparableSpace X] [SeparableSpace Y] [PathConnectedSpace Y],
    ∀ a : Ordinal.{0}, a.card ≤ Cardinal.aleph0 → ∀ f : X → Y,
      Baire X Y a f ↔ Banach a f := by sorry

end OMA.S_mo_68586_c2
