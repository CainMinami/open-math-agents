-- corrects: mo-231675
import Mathlib

/-!
任意维坐标单纯形的 Ehrhart 正性判据。只需遍历一个余数盒，
每个余数向量按其高度贡献一行仅依赖维数和高度的有理权重。
来源 https://mathoverflow.net/questions/231675
-/
namespace OMA.S_mo_231675_c2
open Polynomial
noncomputable section
variable {n : ℕ}

def latticeCount (d : Fin n → ℕ) (t : ℕ) : ℕ :=
  Nat.card {x : Fin n → ℕ // ∑ i, (x i : ℚ) / d i ≤ (t : ℚ)}

def height (d : Fin n → ℕ) (r : ∀ i, Fin (d i)) : ℕ :=
  ⌈∑ i, ((r i).val : ℚ) / d i⌉₊

def weight (n h k : ℕ) : ℚ :=
  ((descPochhammer ℚ n).comp (X + C ((n : ℚ) - h))).coeff k

theorem main : ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, 0 < d i) →
    ∃ L : ℚ[X], (∀ t : ℕ, L.eval (t : ℚ) = (latticeCount d t : ℚ)) ∧
      ((∀ k ≤ n, 0 < L.coeff k) ↔
       ∀ k ≤ n, 0 < ∑ r : (∀ i, Fin (d i)), weight n (height d r) k) := by sorry

end
end OMA.S_mo_231675_c2
