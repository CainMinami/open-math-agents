-- corrects: mo-277383
import Mathlib

/-!
MathOverflow 277383 的 d 型下界。路径按遍历顺序列出顶点，长度按边数计。
可以取完全有向图作为公共底图。对每个 n ≥ 128^4，取满足
(128 m)^4 ≤ n < (128 (m+1))^4 的 m，得到 L_d(n) ≥ m。
-/
namespace OMA.S_mo_277383_c2

abbrev Paths (n m : ℕ) := Fin n ↪ (Fin (m + 1) ↪ Fin n)

def Before {n m : ℕ} (P : Paths n m) (p x y : Fin n) : Prop :=
  ∃ i j, i < j ∧ P p i = x ∧ P p j = y

def SquareD {n m : ℕ} (P : Paths n m) : Prop :=
  ∃ (x y z w a b c d : Fin n),
    [x,y,z,w].Nodup ∧ [a,b,c,d].Nodup ∧
    Before P a x y ∧ Before P b y z ∧ Before P c z w ∧ Before P d x w

theorem main : ∀ n m : ℕ, 1 ≤ m → (128 * m)^4 ≤ n → n < (128 * (m+1))^4 →
    ∃ P : Paths n m, ¬ SquareD P := by sorry

end OMA.S_mo_277383_c2
