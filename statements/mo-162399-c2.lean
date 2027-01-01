-- corrects: mo-162399
import Mathlib

namespace OMA.S_mo_162399_c2

open scoped ComplexConjugate
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def admissible (A : M) : Prop := ‖A.det‖ = 1 ∧ 2 < ‖A.trace‖

def good (S : Set M) : Prop :=
  ∀ w : List M, w ≠ [] → (∀ A ∈ w, A ∈ S) → 2 < ‖w.reverse.prod.trace‖

/-! A spectral characterization for arbitrary families, together with a
local sufficient condition in a common basis. The spectral test compares
radial distortion to the phase mismatch of a return multiplier. -/
def spectral (w : List M) : Prop :=
  ∃ z : ℂ, (w.reverse.prod - Matrix.scalar (Fin 2) z).det = 0 ∧
    ‖z - (w.map Matrix.det).prod * conj z‖ < |‖z‖ ^ 2 - 1|

theorem main :
    ∀ S : Set M, (∀ A ∈ S, admissible A) →
      (good S ↔ ∀ w : List M, w ≠ [] → (∀ A ∈ w, A ∈ S) → spectral w) ∧
      ((∃ P : M, P.det ≠ 0 ∧ ∀ A ∈ S, ∃ B : M,
        A * P = P * B ∧ B 1 0 = 0 ∧ 2 * ‖B 0 0‖ + 1 < ‖B 0 0‖ ^ 2) → good S) := by sorry

end OMA.S_mo_162399_c2
