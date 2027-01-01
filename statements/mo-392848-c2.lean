-- corrects: mo-392848
import Mathlib

/-!
https://mathoverflow.net/questions/392848

满射的纤维相交关系就是相等，故在 Z 上表述商度量。
Chain 允许在同一纤维内免费换点。一般判据要求不同纤维正分离，
且每条有限链都能在任意小误差内用一段替代。
若保持 f 的等距变换在各纤维上传递，则判据简化为纤维闭。
最后给出三角不等式成立但无法得到度量的例子。
-/

namespace OMA.S_mo_392848_c2

variable {X Z : Type} [MetricSpace X]

def values (f : X → Z) (a b : Z) : Set ℝ :=
  {r | ∃ x y, f x = a ∧ f y = b ∧ dist x y = r}

noncomputable def gap (f : X → Z) (a b : Z) : ℝ := sInf (values f a b)

inductive Chain (f : X → Z) : Z → Z → ℝ → Prop
  | segment (x y : X) : Chain f (f x) (f y) (dist x y)
  | join {a b c : Z} {r s : ℝ} :
      Chain f a b r → Chain f b c s → Chain f a c (r + s)

def symmetricFibers (f : X → Z) : Prop :=
  ∀ x y, f x = f y → ∃ T : X ≃ᵢ X, T x = y ∧ ∀ u, f (T u) = f u

theorem main :
    (∀ (X Z : Type) [MetricSpace X] (f : X → Z), Function.Surjective f →
      (∀ a b, (∃ x, f x = a ∧ f x = b) ↔ a = b) ∧
      ((∃ m : MetricSpace Z, m.dist = gap f) ↔
        (∀ a b, a ≠ b → ∃ δ : ℝ, 0 < δ ∧
          ∀ x y, f x = a → f y = b → δ ≤ dist x y) ∧
        (∀ a b r, Chain f a b r → ∀ ε : ℝ, 0 < ε →
          ∃ x y, f x = a ∧ f y = b ∧ dist x y < r + ε)) ∧
      (symmetricFibers f → ((∃ m : MetricSpace Z, m.dist = gap f) ↔
        ∀ a, IsClosed {x | f x = a}))) ∧
    (∃ f : ℝ → Bool, Function.Surjective f ∧
      (∀ a b c, gap f a c ≤ gap f a b + gap f b c) ∧
      ¬ ∃ m : MetricSpace Bool, m.dist = gap f) := by sorry

end OMA.S_mo_392848_c2
