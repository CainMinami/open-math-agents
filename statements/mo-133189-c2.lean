-- corrects: mo-133189
import Mathlib

/-!
MathOverflow 133189  https://mathoverflow.net/questions/133189

采用原题给出的等价 BGG 表述。p_S 由全部 eᵢ 和 i ∈ S 的 fᵢ 生成，
因此只在 S 的简单余根上检验平凡权。G.a i j 是第 j 个简单根与第 i 个
简单余根的配对。图用任意有限阶广义 Cartan 矩阵表示。

反射词以左复合方式作用于权的简单余根坐标。ρ 的各坐标为 1。
wρ 在 S 上严格为正，等价于 w⁻¹ 将 S 的简单余根送到正余根，
即 w 是 W_S \ W 的极小代表。ρ 正则，所以 wρ = ρ 恰对应零次项，
其平凡系数贡献为 ℂ。其余代表无论长度奇偶都要检验。

分类判据只用图的数据。对每个 i ∉ S，在 S ∪ {i} 内选取包含 i 且与
S 的剩余部分无边相连的 U。若主子矩阵 A_U 将某个正整数向量映为
严格正向量，就称 U 为有限型。正次上同调消失当且仅当不存在这样的
有限型 U。等价地，每次加入一个顶点后，该顶点所在的连通分支均须为无限型。
-/
namespace OMA.S_mo_133189_c2

structure Diagram (n : ℕ) where
  a : Fin n → Fin n → ℤ
  diag : ∀ i, a i i = 2
  off : ∀ i j, i ≠ j → a i j ≤ 0
  zeros : ∀ i j, a i j = 0 → a j i = 0

variable {n : ℕ} (G : Diagram n)

def refl (i : Fin n) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun j => x j - G.a j i * x i

def act (w : List (Fin n)) (x : Fin n → ℤ) := w.foldr (refl G) x

def rho (n : ℕ) : Fin n → ℤ := fun _ => 1

def BGGVanishing (S : Finset (Fin n)) : Prop :=
  ∀ w : List (Fin n), act G w (rho n) ≠ rho n →
    (∀ j ∈ S, 0 < act G w (rho n) j) →
    ∃ j ∈ S, act G w (rho n) j - 1 ≠ 0

def FiniteType (U : Finset (Fin n)) : Prop :=
  ∃ d : Fin n → ℤ, (∀ j ∈ U, 0 < d j) ∧
    ∀ j ∈ U, 0 < ∑ k ∈ U, G.a j k * d k

theorem main : ∀ (n : ℕ) (G : Diagram n) (S : Finset (Fin n)),
    BGGVanishing G S ↔
    ∀ i ∉ S, ∀ U : Finset (Fin n), i ∈ U → U ⊆ insert i S →
      (∀ j ∈ S, j ∉ U → ∀ k ∈ U, G.a j k = 0) → ¬ FiniteType G U := by sorry

end OMA.S_mo_133189_c2
