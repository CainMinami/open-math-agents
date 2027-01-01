-- corrects: mo-453356
import Mathlib

/-!
MathOverflow 453356. 用两个齐次多项式表示张量。第二个矩阵直接代入变量，
等价于让通常的逆代入作用遍历整个群。固定任一覆盖全部系数的顺序。
逐项考察保持此前系数不变的轨道点。有限值集取实部、虚部字典序最小元，
余有限值集取其中最小的自然数。每步只涉及多项式方程的投影，
可用代数闭域消元求出。正规形由这些条件直接刻画。
-/
namespace OMA.S_mo_453356_c2
open MvPolynomial
noncomputable section

abbrev I := Fin 2
abbrev Mat := Matrix I I ℂ
abbrev Pair := I → MvPolynomial I ℂ
abbrev Index := I × (I →₀ ℕ)

def change (A B : Mat) (v : Pair) : Pair := fun i =>
  ∑ j, C (A i j) * aeval (fun k => ∑ l, C (B k l) * X l) (v j)

def orbit (v : Pair) : Set Pair :=
  {w | ∃ A B : Mat, A.det = 1 ∧ B.det = 1 ∧ change A B v = w}

def coord (k : Index) (v : Pair) : ℂ := coeff k.2 (v k.1)

def preferred (S : Set ℂ) (z : ℂ) : Prop :=
  z ∈ S ∧ ((S.Finite ∧ ∀ w ∈ S, toLex (z.re, z.im) ≤ toLex (w.re, w.im)) ∨
    (Sᶜ.Finite ∧ ∃ n : ℕ, z = n ∧ ∀ m : ℕ, (m : ℂ) ∈ S → n ≤ m))

def reduce : List Index → Set Pair → Set Pair
  | [], S => S
  | k :: ks, S => reduce ks {v ∈ S | preferred (coord k '' S) (coord k v)}

theorem main : ∀ (d : ℕ) (L : List Index),
    (∀ i m, Finsupp.degree m = d → (i, m) ∈ L) →
    ∀ v : Pair, (∀ i, (v i).IsHomogeneous d) →
    ∃! w : Pair, w ∈ orbit v ∧ (∀ i, (w i).IsHomogeneous d) ∧
      w ∈ reduce L (orbit w) := by sorry

end
end OMA.S_mo_453356_c2
