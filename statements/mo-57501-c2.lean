-- corrects: mo-57501
import Mathlib

/-!
Quaternionic Veronese embedding (MathOverflow 57501).
We use left quaternionic lines with the quotient topology. Veronese type means
the ordinary degree n power curve in both affine charts, hence in particular
the classical Veronese on every complex slice. No global monomial formula
on arbitrary pairs of noncommuting representatives is assumed.
-/
namespace OMA.S_mo_57501_c2
open Projectivization
noncomputable section
abbrev H := Quaternion ℝ
abbrev V (n : ℕ) := Fin (n+1) → H
abbrev HP (n : ℕ) := Projectivization H (V n)
instance hpTopology (n : ℕ) : TopologicalSpace (HP n) :=
  TopologicalSpace.coinduced (mk' H (V := V n)) inferInstance

def front (n : ℕ) (q : H) : HP n :=
  mk H (fun i : Fin (n+1) => q ^ i.val) (by
    intro h
    simpa using congrFun h 0)

def back (n : ℕ) (q : H) : HP n :=
  mk H (fun i : Fin (n+1) => q ^ (n - i.val)) (by
    intro h
    simpa using congrFun h (Fin.last n))

theorem main : ∀ n : ℕ, 0 < n → ∃ f : HP 1 → HP n, Topology.IsEmbedding f ∧
    (∀ q : H, f (front 1 q) = front n q) ∧
    (∀ q : H, f (back 1 q) = back n q) := by sorry
end
end OMA.S_mo_57501_c2
