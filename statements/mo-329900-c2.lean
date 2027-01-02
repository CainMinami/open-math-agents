-- corrects: mo-329900
import Mathlib

/-!
# 两种截断多项式代数的非零双边理想计数
https://mathoverflow.net/questions/329900

在 R 中，模 J^m 后的基是长度小于 m 的词，含空词。在 T 中，把词映到多重集，
恰好合并各变量重数相同的词。乘法分别用词拼接和多重集加法计算。次数达到 m
的乘积不对应任何基向量，因而在卷积中贡献为零。常数乘法就是标量乘法，
所以双边理想恰为对任意元素的左右乘法都封闭的 K 线性子空间。

令 q = |K|，N 为基的大小。对每个 1 ≤ d ≤ N，枚举 K 上的 N × d 满列秩矩阵 F。
对每个基单项式 i 和向量 v，要求左乘和右乘 i 后的 Fv 均能写成 F 的列的线性组合。
合格矩阵数除以 |GL_d(K)| 消去有序基的选择，再对 d 求和。计数包含单位理想，
不同子空间即使同构也分别计数。
-/

namespace OMA.S_mo_329900_c2
noncomputable section

def words (n m : ℕ) : Finset (List (Fin n)) :=
  (List.finite_length_lt (Fin n) m).toFinset

def monomials (n m : ℕ) : Finset (Multiset (Fin n)) :=
  (words n m).image (fun w : List (Fin n) => (w : Multiset (Fin n)))

variable (K : Type) [Field K] {α : Type} [DecidableEq α] (s : Finset α) (op : α → α → α)

def mul (x y : ↥s → K) : ↥s → K :=
  ∑ i : ↥s, ∑ j : ↥s, x i • y j •
    (fun k : ↥s => if op i.val j.val = k.val then (1 : K) else 0)

def idealCount : ℕ :=
  Nat.card {U : Submodule K (↥s → K) // U ≠ ⊥ ∧
    ∀ x ∈ U, ∀ y, mul K s op y x ∈ U ∧ mul K s op x y ∈ U}

def frames (d : ℕ) :=
  {F : (Fin d → K) →ₗ[K] (↥s → K) // Function.Injective F ∧
    ∀ (i : ↥s) (v : Fin d → K), ∃ a b : Fin d → K,
      F a = mul K s op (Pi.single i 1) (F v) ∧
      F b = mul K s op (F v) (Pi.single i 1)}

def formula : ℕ :=
  ∑ d : Fin (s.card + 1), if d.val = 0 then 0 else
    Nat.card (frames K s op d.val) / Nat.card ((Fin d.val → K) ≃ₗ[K] (Fin d.val → K))

theorem main : ∀ (K : Type) [Field K] [Finite K] (n m : ℕ), 2 ≤ n → 2 ≤ m →
    idealCount K (words n m) (· ++ ·) = formula K (words n m) (· ++ ·) ∧
    idealCount K (monomials n m) (· + ·) = formula K (monomials n m) (· + ·) := by
  sorry

end
end OMA.S_mo_329900_c2
