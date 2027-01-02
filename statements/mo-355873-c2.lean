-- corrects: mo-355873
import Mathlib

/-!
For each degree i, start at ξ^i. Replace the current monic polynomial value x
by x - y whenever y is a lower-degree polynomial value and this at least
halves the norm. Stop when no such y exists. The search primitive is
feasibility with a witness for a ball intersecting a lower-degree span.
No effective presentation of the valued field is assumed.

Every run terminates, and ANY terminal values give the displayed finite
product bound. This also covers inseparable extensions.
-/
namespace OMA.S_mo_355873_c2

variable {K L : Type} [NormedField K] [NormedField L] [NormedAlgebra K L]

def lower (B : PowerBasis K L) (i : Fin B.dim) : Submodule K L :=
  Submodule.span K (B.basis '' {j | j < i})

def CanReduce (B : PowerBasis K L) (i : Fin B.dim) (x : L) : Prop :=
  ∃ y ∈ lower B i, 2 * ‖x - y‖ ≤ ‖x‖

def Reduced (B : PowerBasis K L) (i : Fin B.dim) (x : L) : Prop :=
  B.gen ^ (i : ℕ) - x ∈ lower B i ∧ ¬ CanReduce B i x

theorem main :
    ∀ (K L : Type) [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
      [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L] (B : PowerBasis K L),
      (∀ i : Fin B.dim, (∃ x, Reduced B i x) ∧
        ¬ ∃ u : ℕ → L, u 0 = B.gen ^ (i : ℕ) ∧
          ∀ m, u m - u (m+1) ∈ lower B i ∧ 2 * ‖u (m+1)‖ ≤ ‖u m‖) ∧
      ∀ v : Fin B.dim → L, (∀ j, Reduced B j (v j)) →
        ∀ (a : Fin B.dim → K) (i : Fin B.dim),
          ‖a i‖ ≤ (∏ j : Fin B.dim, max 1
            (2 * max 1 ‖B.gen ^ (j : ℕ)‖ / ‖v j‖)) *
            ‖∑ j, a j • B.gen ^ (j : ℕ)‖ := by sorry

end OMA.S_mo_355873_c2
