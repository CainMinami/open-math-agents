-- corrects: mo-126214
import Mathlib

/-!
MathOverflow 126214（含作者在评论中的澄清）
https://mathoverflow.net/questions/126214/non-clean-fiber-products

在孤立降秩点附近，能否总是提取表示光滑相容截面芽的向量丛？
这里用局部平凡化表述。底空间为实三维空间，两个源丛的秩分别为一和二，靶丛的秩为一。
候选丛在原点外须同构于通常的纤维积，且原点处的所有光滑相容截面芽都须能提升。
与作者用 xy 表示生成元的例子一样，允许候选丛到直和丛的映射在原点失去单射性。
-/
namespace OMA.S_mo_126214_c2
open ContDiff Filter Topology

abbrev B := ℝ × ℝ × ℝ

def fiber (f : B → ℝ →ₗ[ℝ] ℝ) (g : B → (ℝ × ℝ) →ₗ[ℝ] ℝ) (p : B) : Set B :=
  {v | f p v.1 = g p v.2}

def hasSmoothPiece (f : B → ℝ →ₗ[ℝ] ℝ) (g : B → (ℝ × ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ (n : ℕ) (U : Set B) (F : B → (Fin n → ℝ) →L[ℝ] B),
    IsOpen U ∧ (0 : B) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
    (∀ p ∈ U, Set.range (F p) ⊆ fiber f g p) ∧
    (∀ p ∈ U, p ≠ 0 → Function.Injective (F p) ∧ Set.range (F p) = fiber f g p) ∧
    ∀ (s : B → B) (V : Set B), IsOpen V → (0 : B) ∈ V → ContDiffOn ℝ ∞ s V →
      (∀ p ∈ V, s p ∈ fiber f g p) →
      ∃ (a : B → Fin n → ℝ) (W : Set B), IsOpen W ∧ (0 : B) ∈ W ∧
        ContDiffOn ℝ ∞ a W ∧ ∀ᶠ p in 𝓝 (0 : B), F p (a p) = s p

theorem main :
    ∀ (f : B → ℝ →ₗ[ℝ] ℝ) (g : B → (ℝ × ℝ) →ₗ[ℝ] ℝ),
    ContDiff ℝ ∞ (fun z : B × ℝ => f z.1 z.2) →
    ContDiff ℝ ∞ (fun z : B × (ℝ × ℝ) => g z.1 z.2) →
    f 0 = 0 → g 0 = 0 →
    (∀ p ≠ 0, Function.Surjective (fun v : B => f p v.1 - g p v.2)) →
    hasSmoothPiece f g := by sorry

end OMA.S_mo_126214_c2
