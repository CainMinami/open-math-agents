-- corrects: mo-33767
import Mathlib

/-!
# 含正规 Hall 子群的群在给定阶数下所占的比例

原题 https://mathoverflow.net/questions/33767/the-fraction-of-groups-with-normal-hall-subgroups

只计非平凡真正规 Hall 子群。对每个互素分解 n = a b，取两个较小阶的
同构类代表，枚举所有作用。对所得半直积的同构类取并集，消去不同作用
或不同分解带来的重复。给出逐阶计数上下界，并确定比例的两个渐近极值。
-/

namespace OMA.S_mo_33767_c2

noncomputable section

/-- 用所有同构副本组成的集合表示一个同构类。 -/
def isoClass (G : Type) [Group G] : Set GrpCat.{0} :=
  {K | Nonempty (G ≃* K)}

def classes (n : ℕ) : Set (Set GrpCat.{0}) :=
  {C | ∃ G : GrpCat.{0}, Finite G ∧ Nat.card G = n ∧ isoClass G = C}

def hallClasses (n : ℕ) : Set (Set GrpCat.{0}) :=
  {C | ∃ G : GrpCat.{0}, Finite G ∧ Nat.card G = n ∧ isoClass G = C ∧
    ∃ H : Subgroup G, H.Normal ∧ 1 < Nat.card H ∧ 1 < H.index ∧
      Nat.Coprime (Nat.card H) H.index}

def fraction (n : ℕ) : ℚ := ((hallClasses n).ncard : ℚ) / (classes n).ncard

def splits (n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisorsAntidiagonal.filter fun p => 1 < p.1 ∧ 1 < p.2 ∧ p.1.Coprime p.2

def rep {n : ℕ} (C : ↥(classes n)) : GrpCat.{0} := Classical.choose C.property

/-- 固定两个因子的阶，枚举半直积，按整个群的同构类去重。 -/
def products (a b : ℕ) : Set (Set GrpCat.{0}) :=
  ⋃ A : ↥(classes a), ⋃ B : ↥(classes b),
    Set.range fun φ : rep B →* MulAut (rep A) => isoClass (SemidirectProduct _ _ φ)

def splitClasses (n : ℕ) : Set (Set GrpCat.{0}) :=
  ⋃ p ∈ splits n, products p.1 p.2

/-- 所有互素分解中最大的直积计数，无此分解时取零。 -/
def maxPairs (n : ℕ) : ℕ :=
  (splits n).sup fun p => (classes p.1).ncard * (classes p.2).ncard

/-- 计数函数 f 满足 n^{O((log n)^k)} 型的渐近上界。 -/
def growthBound (f : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, f n ≤ n ^ (C * (Nat.log 2 n) ^ k)

/-- 上界中的对数以 2 为底，向下取整。每个分解的下界来自直积。 -/
theorem main :
    (∀ n : ℕ, 0 < n →
      (classes n).Finite ∧ 0 < (classes n).ncard ∧
      hallClasses n = splitClasses n ∧
      fraction n = ((splitClasses n).ncard : ℚ) / (classes n).ncard ∧
      (∀ p ∈ splits n, (classes p.1).ncard * (classes p.2).ncard ≤ (hallClasses n).ncard) ∧
      maxPairs n ≤ (hallClasses n).ncard ∧
      (hallClasses n).ncard ≤ maxPairs n * n ^ ((Nat.log 2 n) ^ 2 / 4 + 1) ∧
      (hallClasses n).ncard ≤ ∑ p ∈ splits n,
        (classes p.1).ncard * (classes p.2).ncard *
          p.1 ^ (Nat.log 2 p.1 * Nat.log 2 p.2)) ∧
    (∀ k : ℕ, growthBound (fun n => (hallClasses n).ncard) k ↔
      growthBound (fun n => (classes n).ncard) k) ∧
    (∀ N : ℕ, ∃ m n : ℕ, N < m ∧ N < n ∧ fraction m = 0 ∧ fraction n = 1) := by sorry

end

end OMA.S_mo_33767_c2
