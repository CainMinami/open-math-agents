-- corrects: mo-79644
import Mathlib

/-!
Ioannis Souldatos, https://mathoverflow.net/questions/79644
把可数无限结构的底集标为 ℕ。判据只涉及有限次方向选择和有限生成子结构的嵌入。
复制边时每条边可以独立选择嵌入，环也可以经过原点集之外的点。
-/

namespace OMA.S_mo_79644_c2

open FirstOrder

variable (L : FirstOrder.Language.{0,0}) [L.Structure ℕ]

/-- 自同构群上由离散空间 ℕ 的函数空间诱导的逐点收敛拓扑。 -/
abbrev pointwise : TopologicalSpace (ℕ ≃[L] ℕ) :=
  TopologicalSpace.induced (fun g : ℕ ≃[L] ℕ => fun x : ℕ => g x) inferInstance

/-- 沿有限生成子结构的嵌入复制给定的有向边。 -/
def Copies (E : Finset (ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ (S : L.Substructure ℕ) (_ : S.FG) (f : S ↪[L] ℕ) (a b : S),
    (a.val, b.val) ∈ E ∧ f a = u ∧ f b = v

/-- 对任意有限批点对，可为不同端点选方向，使全部复制边不产生有向环。 -/
def CycleTest : Prop :=
  ∀ F : Finset (ℕ × ℕ), ∃ E : Finset (ℕ × ℕ),
    E ⊆ F ∪ F.image Prod.swap ∧
    (∀ x y : ℕ, (x,y) ∈ F → x ≠ y → (x,y) ∈ E ∨ (y,x) ∈ E) ∧
    ∀ x, ¬ Relation.TransGen (Copies L E) x x

def Orders (D : Set (ℕ ≃[L] ℕ)) : Prop :=
  ∃ r : ℕ → ℕ → Prop, (∀ x, ¬ r x x) ∧
    (∀ x y z, r x y → r y z → r x z) ∧
    (∀ x y, x ≠ y → r x y ∨ r y x) ∧
    ∀ g ∈ D, ∀ x y, r x y ↔ r (g x) (g y)

/-- 全群保持某个严格线序当且仅当通过无环判据。任一逐点稠密子集给出相同结论。 -/
theorem main : ∀ (L : FirstOrder.Language.{0,0}) [M : L.Structure ℕ], L.IsUltrahomogeneous ℕ →
    (Orders L Set.univ ↔ CycleTest L) ∧
    (∀ D : Set (ℕ ≃[L] ℕ), @Dense _ (pointwise L) D → (Orders L D ↔ Orders L Set.univ)) := by sorry

end OMA.S_mo_79644_c2
