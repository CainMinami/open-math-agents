-- corrects: mo-163514
import Mathlib

namespace OMA.S_mo_163514_c2
open Polynomial
noncomputable section

/-! 每个符号串的概率为 2^(-T)。余下 n+1 步时，若 n < P，
则本步出发点属于所考察的前 P 个位置。终点不计入。 -/
def walk (P : ℕ) : (n : ℕ) → (Fin n → Bool) → ℤ → ℤ × ℕ
  | 0, _, y => (y, 0)
  | n+1, s, y =>
    let w := walk P n (Fin.tail s) (if s 0 then y+1 else y-1)
    (w.1, (if n < P ∧ 0 < y then 1 else 0) + w.2)

def probability (T P Q : ℕ) (x : ℤ) : ℚ :=
  (∑ s : Fin T → Bool, if walk P T s 0 = (x,Q) then (1 : ℚ) else 0) /
  (∑ s : Fin T → Bool, if (walk P T s 0).1 = x then (1 : ℚ) else 0)

abbrev State (T : ℕ) := Fin (2*T+1)

def index (T : ℕ) (y : ℤ) : State T :=
  ⟨min (y + T).toNat (2*T), by omega⟩

/-- 行列按 -T 到 T 排列。每次从正位置出发时，标记矩阵多乘一个 X。 -/
def transfer (T : ℕ) (mark : Bool) : Matrix (State T) (State T) (Polynomial ℚ) :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then
      if mark = true ∧ T < i.val then X else 1
    else 0

/-- r 为到达 x 所需的向右步数，后两个条件保证终点可达。 -/
theorem main : ∀ (T P Q : ℕ) (x : ℤ) (r : ℕ), P ≤ T → 0 < x →
    r ≤ T → 2 * (r : ℤ) = T + x →
    probability T P Q x =
      ((transfer T false ^ (T-P) * transfer T true ^ P)
        (index T 0) (index T x)).coeff Q / (T.choose r : ℚ) := by sorry

end
end OMA.S_mo_163514_c2
