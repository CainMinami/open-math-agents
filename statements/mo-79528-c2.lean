-- corrects: mo-79528
import Mathlib

/-!
取任意群簇的可数秩相对自由群 F。这里采用内在刻画，生成族上的每个 F 值赋值
都能延拓为自同态。反过来，这样的 F 在它生成的群簇中相对自由，因为生成元
满足的每个关系都是 F 的恒等式。初段生成各低秩群，⊤ 表示可数无穷秩。
按原题中全体群的例子，目标秩从 2 开始，秩 1 的群是循环群。

充要条件为二生成相对自由群生成整个群簇（每个非平凡词都能通过二元代换检出），
且其中存在五个二元词，自由生成该簇中秩为 5 的相对自由群。
-/
namespace OMA.S_mo_79528_c2

variable {F : Type} [Group F]

def rankGroup (x : ℕ → F) (r : WithTop ℕ) : Subgroup F :=
  Subgroup.closure (x '' {i | (i : WithTop ℕ) < r})

def RelFree (x : ℕ → F) : Prop :=
  Subgroup.closure (Set.range x) = ⊤ ∧
  ∀ y : ℕ → F, ∃ f : F →* F, ∀ i, f (x i) = y i

def Detects (x : ℕ → F) : Prop :=
  ∀ z : F, z ≠ 1 → ∃ f : F →* rankGroup x 2, f z ≠ 1

def Embeds (x : ℕ → F) (m n : WithTop ℕ) : Prop :=
  ∃ f : rankGroup x m →* rankGroup x n, Function.Injective f

theorem main : ∀ (F : Type) [Group F] (x : ℕ → F), RelFree x →
    ((∀ m n : WithTop ℕ, 2 ≤ n → n < m → Embeds x m n) ↔
      Detects x ∧ Embeds x 5 2) := by sorry

end OMA.S_mo_79528_c2
