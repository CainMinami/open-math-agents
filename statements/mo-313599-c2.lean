-- corrects: mo-313599
import Mathlib

/-!
# 用分解矩阵和 Brauer 特征标表示曲面群同态数

原题 https://mathoverflow.net/questions/313599

这里保留原题左端的全部同态，用分解矩阵 D 和模不可约表示的维数向量 x
给出任意属数的公式。令 d = D x，N = |G|。闭曲面的公式乘清分母后为
N · #Hom = ∑ᵢ dᵢ² ((N/dᵢ)²)^g。属数零时右端为 xᵀ Dᵀ D x，
属数一时仍计数全部共轭类。此版本用到整个 D，未声称仅凭 Cartan 矩阵即可恢复计数。

还给出一个边界分量的公式，将指定 p-正则边界值的解数按模不可约表示展开。
在这里各 Brauer 特征标在非单位元处的值也参与计算。
-/

namespace OMA.S_mo_313599_c2

noncomputable section

/-- 有限群的一套不可约表示，每个同构类恰好出现一次。 -/
def IsFullList {K G I : Type} [Field K] [Group G] {n : I → ℕ}
    (ρ : ∀ i, Representation K G (Fin (n i) → K)) : Prop :=
  (∀ i, (ρ i).IsIrreducible) ∧
  ∀ (V : Type) [AddCommGroup V] [Module K V] (τ : Representation K G V),
    τ.IsIrreducible → ∃! i, Nonempty (τ.Equiv (ρ i))

/-- 在 p-正则元素上，按重数将特征值乘法提升至复数后求和。 -/
def brauer {k G : Type} [Field k] [Group G] {m : ℕ}
    (L : k →*₀ ℂ) (σ : Representation k G (Fin m → k)) (z : G) : ℂ :=
  (((σ z).charpoly.roots).map L).sum

/-- 分解数的特征标定义，即普通不可约特征标限制到 p-正则元素后的展开系数。 -/
def IsDecompositionMatrix {k G I J : Type} [Field k] [Group G] [Fintype J]
    {n : I → ℕ} {x : J → ℕ} (p : ℕ) (L : k →*₀ ℂ)
    (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ))
    (σ : ∀ j, Representation k G (Fin (x j) → k)) (D : Matrix I J ℕ) : Prop :=
  ∀ i z, Nat.Coprime (orderOf z) p →
    (ρ i).character z = ∑ j, (D i j : ℂ) * brauer L (σ j) z

def degree {I J : Type} [Fintype J] (D : Matrix I J ℕ) (x : J → ℕ) (i : I) : ℂ :=
  ∑ j, (D i j : ℂ) * (x j : ℂ)

/-- 标准曲面群表示中的交换子乘积。 -/
def word {G : Type} [Group G] {g : ℕ} (t : Fin g → G × G) : G :=
  (List.ofFn (fun i => (t i).1 * (t i).2 * (t i).1⁻¹ * (t i).2⁻¹)).prod

open Classical in
def solutions {G : Type} [Group G] [Fintype G] (g : ℕ) (z : G) : ℕ :=
  (Finset.univ.filter (fun t : Fin g → G × G => word t * z = 1)).card

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime]
      (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
      (L : k →*₀ ℂ), Set.InjOn L {a : k | a ^ Fintype.card G = 1} →
    ∀ (I J : Type) [Fintype I] [Fintype J] (n : I → ℕ) (x : J → ℕ)
      (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ))
      (σ : ∀ j, Representation k G (Fin (x j) → k)) (D : Matrix I J ℕ),
      IsFullList ρ → IsFullList σ → IsDecompositionMatrix p L ρ σ D →
    ∀ g : ℕ,
      (Fintype.card G : ℂ) * solutions g (1 : G) =
        ∑ i, degree D x i ^ 2 * (((Fintype.card G : ℂ) / degree D x i) ^ 2) ^ g ∧
      ∀ z : G, Nat.Coprime (orderOf z) p →
        (Fintype.card G : ℂ) * solutions g z =
          ∑ j, brauer L (σ j) z * ∑ i, (D i j : ℂ) * degree D x i *
            (((Fintype.card G : ℂ) / degree D x i) ^ 2) ^ g := by sorry

end
end OMA.S_mo_313599_c2
