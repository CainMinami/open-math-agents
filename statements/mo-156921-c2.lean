-- corrects: mo-156921
import Mathlib

/-!
MathOverflow 156921，精确独立情形。任意概率空间上的 X、Y 给出联合律。
Shannon 熵（自然对数）用有限可测分割的上确界表示，允许无穷。
这里分割可省略余集，因为补上余集只会增加非负项。
答案是 Y 空间上的加权集合打包值。逐个事件用联合律筛选，
再按不相交条件选取，毋须枚举输出空间或变换。有限字母表时这是有限优化。
-/
namespace OMA.S_mo_156921_c2
open MeasureTheory
noncomputable section

variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

def balanced (μ : Measure Ω) (X : Ω → A) (E : Set Ω) : Prop :=
  ∀ S, MeasurableSet S → μ ((X ⁻¹' S) ∩ E) = μ (X ⁻¹' S) * μ E

def independent (μ : Measure Ω) (X : Ω → A) (Z : Ω → B) : Prop :=
  ∀ T, MeasurableSet T → balanced μ X (Z ⁻¹' T)

def weight (μ : Measure Ω) (E : Set Ω) : ENNReal :=
  ENNReal.ofReal (-(μ E).toReal * Real.log (μ E).toReal)

def entropy (μ : Measure Ω) (Z : Ω → B) : ENNReal :=
  ⨆ (n : ℕ) (D : Fin n → Set B) (_ : ∀ i, MeasurableSet (D i))
    (_ : Pairwise (Function.onFun Disjoint D)), ∑ i, weight μ (Z ⁻¹' D i)

def packing (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) : ENNReal :=
  ⨆ (n : ℕ) (D : Fin n → Set B) (_ : ∀ i, MeasurableSet (D i))
    (_ : Pairwise (Function.onFun Disjoint D))
    (_ : ∀ i, balanced μ X (Y ⁻¹' D i)), ∑ i, weight μ (Y ⁻¹' D i)

theorem main :
    ∀ {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → A) (Y : Ω → B)
    (hX : Measurable X) (hY : Measurable Y),
    (⨆ (C : Type) (_ : MeasurableSpace C) (f : B → C) (_ : Measurable f)
      (_ : independent μ X (f ∘ Y)), entropy μ (f ∘ Y)) = packing μ X Y := by sorry

end
end OMA.S_mo_156921_c2
