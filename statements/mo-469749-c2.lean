-- corrects: mo-469749
import Mathlib

/-!
# 有理数域上的阿代尔对数映射
https://mathoverflow.net/questions/469749
参见 Fleig 等人的预印本 arXiv:1511.04265，式 (5.100) 至 (5.104)。

直接使用约化群的阿代尔点所具备的 Iwasawa 数据。G 表示 G(𝔸)，
B = NA 是闭子群，K 紧，G = BK。X 是环面的有理特征格，χ 是特征在
阿代尔点上的取值，沿 B → A 延拓。结论对所有具备这些数据的群成立。
实向量空间 Hom_ℤ(X, ℝ) 在分裂情形就是实 Cartan 空间。在单余根构成基
的情形，对偶基的各个取值就是 H 的单余根坐标。一般情形取有理特征
所确定的实空间，无需假设单余根生成中心方向。

第一部分用每个特征的伊代尔模唯一刻画 H，涵盖同一元素的所有分解。
第二部分在每个有限处给出实分量为 1 的伊代尔，其对数模非零，
且它无法由逐处收敛的指数给出。此障碍已出现在单个分裂环面坐标上。
-/
namespace OMA.S_mo_469749_c2

open scoped RestrictedProduct
noncomputable section

scoped instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev FiniteQ := Πʳ p : Nat.Primes, [ℚ_[p.1], PadicInt.subring p.1]
abbrev AdeleQ := ℝ × FiniteQ
abbrev IdeleQ := AdeleQˣ

/-- 伊代尔及其逆元几乎处处整，因此乘积仅有有限多个非平凡因子。 -/
def modulus (t : IdeleQ) : ℝ :=
  ‖(t : AdeleQ).1‖ * ∏ᶠ p : Nat.Primes, ‖(t : AdeleQ).2 p‖

/-- 逐处的解析指数，只在各个有限处的幂级数确实收敛时才有意义。 -/
def IsExponential (u : AdeleQ) (t : IdeleQ) : Prop :=
  Real.exp u.1 = (t : AdeleQ).1 ∧
  ∀ p : Nat.Primes, HasSum (fun n : ℕ => (u.2 p) ^ n / (n.factorial : ℚ_[p.1]))
    ((t : AdeleQ).2 p)

theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
       (B K : Subgroup G) (N A : Subgroup B)
       (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
       (χ : X → B →* IdeleQ),
       IsClosed (B : Set G) → IsCompact (K : Set G) →
       (∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val) →
       (∀ b : B, ∃ n : N, ∃ a : A, b = n.val * a.val) →
       (∀ x, Continuous (χ x)) →
       (∀ x y, χ (x + y) = χ x * χ y) →
       (∀ (x : X) (n : N), χ x n.val = 1) →
       ∃! H : G → (X →+ ℝ), ∀ (n : N) (a : A) (k : K) (x : X),
         Real.exp (H ((n.val * a.val : B).val * k.val) x) = modulus (χ x a.val)) ∧
    (∀ p : Nat.Primes, ∃ t : IdeleQ, (t : AdeleQ).1 = 1 ∧
       (t : AdeleQ).2 p = (p.1 : ℚ_[p.1]) ∧
       Real.log (modulus t) = -Real.log (p.1 : ℝ) ∧
       ¬ ∃ u : AdeleQ, IsExponential u t) := by sorry

end
end OMA.S_mo_469749_c2
