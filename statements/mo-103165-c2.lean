-- corrects: mo-103165
import Mathlib

/-!
# Tatami 铺砌与二维符号动力系统

https://mathoverflow.net/questions/103165 征求 tatami 铺砌与其他数学领域的直接联系。
这里回答 Douglas Lind 在原帖评论中提出的周期点稠密性、熵与混合性问题。
每格标记为单格或指向同一块骨牌的另一格。有限矩形计数禁止骨牌越界。
计算拓扑熵时只计能延拓到全平面的图案，此时骨牌可跨越窗口边界。
-/

namespace OMA.S_mo_103165_c2

open Filter Topology

inductive Tile where
  | mono | east | west | north | south
  deriving DecidableEq

instance : Fintype Tile :=
  ⟨{.mono, .east, .west, .north, .south}, fun t => by cases t <;> simp⟩

instance : TopologicalSpace Tile := ⊥
instance : DiscreteTopology Tile := ⟨rfl⟩

abbrev Board := ℤ × ℤ → Tile

/-- 正方形的四条边上，配对必须双向一致，且至少一条边连接同一块骨牌的两格。 -/
def Legal (t : Board) (x y : ℤ) : Prop :=
  (t (x,y) = .east ↔ t (x+1,y) = .west) ∧
  (t (x,y+1) = .east ↔ t (x+1,y+1) = .west) ∧
  (t (x,y) = .north ↔ t (x,y+1) = .south) ∧
  (t (x+1,y) = .north ↔ t (x+1,y+1) = .south) ∧
  (t (x,y) = .east ∨ t (x,y+1) = .east ∨ t (x,y) = .north ∨ t (x+1,y) = .north)

abbrev Plane := {t : Board // ∀ x y, Legal t x y}

def shift (v : ℤ × ℤ) (t : Plane) : Plane :=
  ⟨fun p => t.val (v.1 + p.1, v.2 + p.2), fun x y => by
    simpa [Legal, add_assoc] using t.property (v.1+x) (v.2+y)⟩

/-- 有限平移轨道等价于存在两个坐标方向的公共正周期。 -/
def Periodic (t : Plane) : Prop :=
  ∃ n : ℕ, 0 < n ∧ shift (n,0) t = t ∧ shift (0,n) t = t

def Mixing : Prop :=
  ∀ U V : Set Plane, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∀ᶠ v : ℤ × ℤ in cofinite, ∃ t ∈ U, shift v t ∈ V

/-- 只检查窗口内完整的 2 × 2 方块。 -/
def Window (r c : ℕ) (t : Board) : Prop :=
  ∀ x y : ℤ, 0 ≤ x → x+1 < (r : ℤ) → 0 ≤ y → y+1 < (c : ℤ) → Legal t x y

/-- 矩形外补单格，全局配对约束排除越界骨牌，也适用于单行或单列。 -/
def Rectangle (r c : ℕ) (t : Board) : Prop :=
  Window r c t ∧
  (∀ x y : ℤ, (t (x,y) = .east ↔ t (x+1,y) = .west) ∧
    (t (x,y) = .north ↔ t (x,y+1) = .south)) ∧
  (∀ x y : ℤ, x < 0 ∨ (r : ℤ) ≤ x ∨ y < 0 ∨ (c : ℤ) ≤ y → t (x,y) = .mono)

def patch (r c : ℕ) (t : Board) (p : Fin r × Fin c) : Tile :=
  t (p.1.val, p.2.val)

noncomputable def rectangleCount (r c : ℕ) : ℕ :=
  (Set.range fun t : {t : Board // Rectangle r c t} => patch r c t.val).ncard

noncomputable def patternCount (n : ℕ) : ℕ :=
  (Set.range fun t : Plane => patch n n t.val).ncard

theorem main :
    (∀ r c : ℕ, rectangleCount r c ≤ (r + 1) ^ (4 * (r + c))) ∧
    Tendsto (fun n : ℕ => Real.log (patternCount n : ℝ) / (n : ℝ)^2) atTop (𝓝 0) ∧
    ¬ Dense {t : Plane | Periodic t} ∧ ¬ Mixing := by
  sorry

end OMA.S_mo_103165_c2
