-- corrects: mo-404084
import Mathlib

/-!
MathOverflow 404084 https://mathoverflow.net/questions/404084

在原理想的吹起上做 Cartier 论证。用分式表示模的严格变换，允许分母是零因子。
局部结论保留统一的清分母界，以便降回原环。最后在局部环上推出 Krull 交定理。
-/

namespace OMA.S_mo_404084_c2

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- 吹起的标准仿射图 D₊(at) 的坐标环 R[I/a] ⊆ R[1/a]。 -/
noncomputable def chart (I : Ideal R) (a : R) : Subalgebra R (Localization.Away a) :=
  Algebra.adjoin R ((fun b : R => algebraMap R (Localization.Away a) b *
    IsLocalization.Away.invSelf a) '' (I : Set R))

/-- 严格变换在图上的像，在 M[1/a] 内用分母为 1 的像生成。 -/
noncomputable def transform (I : Ideal R) (a : R) (N : Submodule R M) :
    Submodule (chart I a) (LocalizedModule (Submonoid.powers a) M) :=
  Submodule.span (chart I a) (LocalizedModule.mkLinearMap (Submonoid.powers a) M '' (N : Set M))

/-- 例外 Cartier 除子在严格变换上的 Artin–Rees 等式。 -/
def chartArtinRees (I : Ideal R) (N : Submodule R M) (a : R) : Prop :=
  let J := I.map (algebraMap R (chart I a))
  let P := transform I a (⊤ : Submodule R M)
  let Q := transform I a N
  ∃ k : ℕ, ∀ j ≥ k, J ^ j • P ⊓ Q = J ^ (j - k) • (J ^ k • P ⊓ Q)

/-- 在图上，x/aⁿ 属于 N 在 M[1/a] 中生成的 R[I/a] 子模。
分子分母同时乘 aˢ，因而这个条件也适用于有 a-扭元的模。 -/
def onChart (I : Ideal R) (N : Submodule R M) (a : R) (n : ℕ) (x : M) : Prop :=
  ∃ s : ℕ, a ^ s • x ∈ I ^ (n + s) • N

/-- 例外除子上的有界扭性。若 x/aⁿ 的类被 a 的某次幂消去，
则 aᵏ 就消去它，而且再乘 aˢ 即可统一清除分母。 -/
def chartBound (I : Ideal R) (N : Submodule R M) (a : R) : Prop :=
  ∃ k s : ℕ, ∀ (n : ℕ) (x : M), x ∈ I ^ n • (⊤ : Submodule R M) →
    (∃ j : ℕ, onChart I N a n (a ^ j • x)) →
    a ^ (s + k) • x ∈ I ^ (n + s) • N

/-- 每张吹起图上中心成为有效 Cartier 除子，严格变换的商具有统一的扭性界。
将这些图上的界降回原环，得到任意有限模的 Artin–Rees 等式及局部 Krull 交定理。 -/
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (∀ (I : Ideal R) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
        (N : Submodule R M),
      (∀ a ∈ I,
        (I.map (algebraMap R (chart I a)) =
          Ideal.span {algebraMap R (chart I a) a}) ∧
        IsRegular (algebraMap R (chart I a) a) ∧
        chartArtinRees I N a ∧ chartBound I N a) ∧
      (∃ k : ℕ, ∀ n ≥ k, I ^ n • ⊤ ⊓ N = I ^ (n - k) • (I ^ k • ⊤ ⊓ N))) ∧
    (∀ [IsLocalRing R], (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥) := by sorry

end OMA.S_mo_404084_c2
