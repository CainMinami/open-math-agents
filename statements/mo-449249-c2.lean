-- corrects: mo-449249
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Wellposedness of this parabolic PDE, https://mathoverflow.net/questions/449249
Credit: @pankajarm
The earlier statement concerns a claimed integral value. The question asks for
well-posedness. We show that the shifted data preclude even separate continuity at
(T,x,0) for 0 < x ≤ c. Arbitrarily near that corner one of the two traces differs
from its value there by at least 1. For general boundary data bounded above by 1,
as in Fawen90's bound, the obstruction is at least 1/2. This uses only the terminal
and one face condition. The integral bound itself and weaker solution notions are omitted.
-/

namespace OMA.S_mo_449249_c2

abbrev FieldValue := ℝ → ℝ → ℝ → ℝ

def terminal (v : FieldValue) (T : ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → v T x y = 2

def face (v : FieldValue) (T : ℝ) (b : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, 0 < t → t < T → 0 < x → v t x 0 = b t x

def separateAt (v : FieldValue) (T x : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y, 0 < y → y < δ →
    |v T x y - v T x 0| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < T → T - t < δ →
    |v t x 0 - v T x 0| < ε)

def gap (v : FieldValue) (T x r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t y : ℝ, 0 < t ∧ t < T ∧ T - t < δ ∧ 0 < y ∧ y < δ ∧
    (r ≤ |v T x y - v T x 0| ∨ r ≤ |v t x 0 - v T x 0|)

theorem main : ∀ (T : ℝ) (v : FieldValue), 0 < T → terminal v T →
    (∀ (b : ℝ → ℝ → ℝ), face v T b →
      (∀ t x, 0 < t → t < T → 0 < x → b t x ≤ 1) →
      ∀ x, 0 < x → gap v T x (1/2) ∧ ¬ separateAt v T x) ∧
    ∀ (c : ℝ) (f : ℝ → ℝ → ℝ), 0 < c →
      face v T (fun t x => if c < x then f t (x-c) else 0) →
      ∀ x, 0 < x → x ≤ c → gap v T x 1 ∧ ¬ separateAt v T x := by sorry

end OMA.S_mo_449249_c2
