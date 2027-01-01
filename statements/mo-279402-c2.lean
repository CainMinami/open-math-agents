-- corrects: mo-279402
import Mathlib

/-!
原题 https://mathoverflow.net/questions/279402 的一个充分条件。

三顶点 0 → 1 → 2，每段各有 I 标号的一组平行箭头，要求所有长度二的路径
满足 xᵢ yⱼ = xⱼ yᵢ。维数向量 (1,1,1)，权 (-2,1,1)，真非零子表示权为正。
于是稳定等价于由顶点 0 生成（不含 0 的子表示自动满足正性）。
在域上这恰好要求两组箭头各自不全为零。

取两段的第 i 支箭头都可逆的开集。沿这两支箭头识别三个线丛，消去
公共线丛扭转，得到两个第 i 项为 1 的标量族。故该开集上的细模问题
可直接用任意基代数上的归一化表示描述。下文证明这些开集覆盖稳定点、
归一化在换基轨道内唯一、细模坐标环存在且必为多项式环，并将光滑性
沿这样的细模开覆盖推广到整个概形。无需预设过渡映射的具体形式。
-/

namespace OMA.S_mo_279402_c2
open CategoryTheory AlgebraicGeometry

def Relations {I A : Type} [CommRing A] (x y : I → A) : Prop :=
  ∀ i j, x i * y j = x j * y i

/-- a,b,c 是三个顶点处子空间的维数。非零箭头强制相应的维数不等式。 -/
def Stable {I K : Type} [Field K] (x y : I → K) : Prop :=
  ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → 0 < a + b + c → a + b + c < 3 →
    (∀ j, x j ≠ 0 → a ≤ b) → (∀ j, y j ≠ 0 → b ≤ c) → 2 * a < b + c

def Slice {I A : Type} [CommRing A] (i : I) (x y : I → A) : Prop :=
  Relations x y ∧ x i = 1 ∧ y i = 1

def Fine (k : Type) [Field k] {I : Type} (i : I) (B : Type) [CommRing B]
    [Algebra k B] : Prop :=
  ∃ x y : I → B, Slice i x y ∧
    ∀ (A : Type) [CommRing A] [Algebra k A] (u v : I → A), Slice i u v →
      ∃! f : B →ₐ[k] A, ∀ j, f (x j) = u j ∧ f (y j) = v j

theorem main : ∀ (k I : Type) [Field k] [Fintype I] [Nontrivial I],
    (∀ (K : Type) [Field K] (x y : I → K), Relations x y →
      (Stable x y ↔ ∃ i, x i ≠ 0 ∧ y i ≠ 0)) ∧
    (∀ (A : Type) [CommRing A] (i : I) (x y : I → A), Relations x y →
      IsUnit (x i) → IsUnit (y i) →
      ∃! p : Aˣ × Aˣ, Slice i (fun j => ↑p.1 * x j) (fun j => ↑p.2 * y j)) ∧
    (∀ i : I, Fine k i (MvPolynomial {j : I // j ≠ i} k)) ∧
    (∀ (i : I) (B : Type) [CommRing B] [Algebra k B], Fine k i B →
      Nonempty (MvPolynomial {j : I // j ≠ i} k ≃ₐ[k] B)) ∧
    ∀ (M : Scheme.{0}) (π : M ⟶ Spec (CommRingCat.of k)) (𝒰 : M.OpenCover),
      (∀ j, ∃ (i : I) (B : Type) (_ : CommRing B) (_ : Algebra k B)
          (e : 𝒰.X j ≅ Spec (CommRingCat.of B)),
        Fine k i B ∧ 𝒰.f j ≫ π = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k B))) →
      Smooth π := by sorry

end OMA.S_mo_279402_c2
