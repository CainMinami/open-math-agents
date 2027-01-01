-- corrects: mo-212276
import Mathlib

/-!
# Even cycle constrained edge coloring

Source https://mathoverflow.net/questions/212276

将两组互不相交的顶点分别用 L 和 R 编号，边 (i,j) 连接 L i 与 R j。
两个布尔函数给出两侧顶点的任意割标记。桥恰好是某个割唯一穿过的边。
非空无桥子图中每条边都在圈上，故极小非空无桥边集恰为简单圈。
二分图中的圈都是偶圈，反之任意简单偶圈可按交替次序分成等大的两侧。
圈长严格小于颜色数的两倍即为题设条件。常数向上取整不影响存在性。
-/

namespace OMA.S_mo_212276_c2

def Core {r : ℕ} (E : Finset (Fin r × Fin r)) : Prop :=
  E.Nonempty ∧ ∀ f g : Fin r → Bool, ∀ e ∈ E, f e.1 ≠ g e.2 →
    ∃ d ∈ E, d ≠ e ∧ f d.1 ≠ g d.2

def Cycle {r : ℕ} (E : Finset (Fin r × Fin r)) : Prop :=
  Core E ∧ ∀ D ⊂ E, ¬ Core D

theorem main : ∃ b : ℕ, 1 < b ∧ ∀ n : ℕ,
    ∃ c : Fin n → Fin n → Fin (b * n), (∀ x y, c x y = c y x) ∧
      ∀ r : ℕ, ∀ L R : Fin r ↪ Fin n, (∀ x y, L x ≠ R y) →
        ∀ E : Finset (Fin r × Fin r), Cycle E →
          E.card < 2 * (E.image fun e => c (L e.1) (R e.2)).card := by sorry

end OMA.S_mo_212276_c2
