-- corrects: mo-510372
import Mathlib

/-!
A sequence presentation of the two limits. Equality on the discrete side is
eventual equality. On the compact side use the shortest distance between
normalized positions on two finite polygons, including wraparound.
All three operations are levelwise, before identification with standard groups.
-/
open Filter
open scoped Topology
namespace OMA.S_mo_510372_c2

abbrev Stage (n : ℕ) := ZMod (2 ^ n)
abbrev Stream := (n : ℕ) → Stage n

def Stable (u : Stream) : Prop :=
  ∃ a b : ℕ, ∀ᶠ n in atTop, u n = (a : Stage n) - b

noncomputable def pos (u : Stream) (n : ℕ) : ℝ :=
  (u n).val / ((2 ^ n : ℕ) : ℝ)

noncomputable def gap (u v : Stream) (m n : ℕ) : ℝ :=
  let d := |pos u m - pos v n|
  min d |d - 1|

def Coherent (u : Stream) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, gap u u m n < ε

def Same (u v : Stream) : Prop :=
  Tendsto (fun n => gap u v n n) atTop (𝓝 0)

/-- Surjectivity and the exact equality criteria present both quotients.
The metric formula identifies the compact topology. The product of residues
encodes the value of the finite character, in units of one polygon step. -/
theorem main :
    ∃ I : Stream → ℤ, ∃ C : Stream → UnitAddCircle,
      (∀ z, ∃ u, Stable u ∧ I u = z) ∧
      (∀ x, ∃ v, Coherent v ∧ C v = x) ∧
      (∀ u v, Stable u → Stable v →
        (I u = I v ↔ ∀ᶠ n in atTop, u n = v n) ∧ Stable (u + v) ∧ I (u + v) = I u + I v) ∧
      (∀ u v, Coherent u → Coherent v →
        (C u = C v ↔ Same u v) ∧ Coherent (u + v) ∧ C (u + v) = C u + C v ∧
        Tendsto (fun n => gap u v n n) atTop (𝓝 (dist (C u) (C v)))) ∧
      (∀ u v, Stable u → Coherent v → Coherent (u * v) ∧ C (u * v) = I u • C v) ∧
      (∃ D : UnitAddCircle ≃ₜ ContinuousAddMonoidHom ℤ UnitAddCircle,
        (∀ x y, D (x + y) = D x + D y) ∧
        ∀ u v, Stable u → Coherent v → C (u * v) = D (C v) (I u)) := by sorry

end OMA.S_mo_510372_c2
