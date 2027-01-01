-- corrects: mo-284241
import Mathlib

/-!
# 经典 Laver 表的兼容线性序计数
https://mathoverflow.net/questions/284241

用反向编号，原元素 i 对应 2^n - i。用严格序关系计数。
把不同元素组成的有向对作为顶点，每个未合并两端的左平移连一条无向边。
同一连通分量中的比较必须一致。用所有沿边不变的标签刻画连通性。
若某个有向对连通其反向，则计数为零。否则每对互为反向的分量
贡献一个独立的二元选择。这给出只依赖表的精确上下界及统一指数上界。
-/

namespace OMA.S_mo_284241_c2

variable {A : Type} (op : A → A → A)

def Stable (r : A → A → Prop) : Prop :=
  ∀ a x y, op a x ≠ op a y → (r x y ↔ r (op a x) (op a y))

def Orders := {r : A → A → Prop // IsStrictTotalOrder A r ∧
  ∀ a x y, r x y → op a x = op a y ∨ r (op a x) (op a y)}

def Linked (x y u v : A) : Prop :=
  ∀ r, Stable op r → (r x y ↔ r u v)

def Consistent : Prop := ∀ x y : A, x ≠ y → ¬ Linked op x y y x

abbrev Pair (A : Type) := {p : A × A // p.1 ≠ p.2}

/-- 忽略方向后的连通分量。 -/
def Components := Quot (fun p q : Pair A =>
  Linked op p.val.1 p.val.2 q.val.1 q.val.2 ∨
  Linked op p.val.1 p.val.2 q.val.2 q.val.1)

open scoped Classical in
theorem main :
    ∀ (n : ℕ) (op : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n)),
      (∀ x, (op x ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩).val =
        if x.val = 0 then 2 ^ n - 1 else x.val - 1) →
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      Nat.card (Orders op) =
        (if Consistent op then 2 ^ Nat.card (Components op) else 0) ∧
      Nat.card (Components op) ≤ 2 ^ n - 1 ∧
      Nat.card (Orders op) ≤ 2 ^ (2 ^ n - 1) := by sorry

end OMA.S_mo_284241_c2
