-- corrects: mo-279890
import Mathlib

/-!
# 迭代纤维的多项式计数
https://mathoverflow.net/questions/279890

用一步原像上的求和算子刻画整个函数类。它在多项式标号上的作用
恰为变量平移。直积给出乘法构造，允许不同点的次数无统一上界。
-/

namespace OMA.S_mo_279890_c2

open Polynomial

def Counts {A : Type} (f : A → A) (P : A → ℝ[X]) : Prop :=
  ∀ x (k : ℕ), 1 ≤ k → ∃ s : Finset A,
    (∀ y, y ∈ s ↔ f^[k] y = x) ∧ (P x).eval (k : ℝ) = (s.card : ℝ)

def LocalRule {A : Type} (f : A → A) (P : A → ℝ[X]) : Prop :=
  ∀ x, ∃ s : Finset A, (∀ y, y ∈ s ↔ f y = x) ∧
    (P x).eval 1 = (s.card : ℝ) ∧ (P x).comp (X + 1) = ∑ y ∈ s, P y

theorem main :
    (∀ (A : Type) [Countable A] (f : A → A),
      (∀ x, ∃ p : ℝ[X], ∀ k : ℕ, 1 ≤ k → ∃ s : Finset A,
        (∀ y, y ∈ s ↔ f^[k] y = x) ∧ p.eval (k : ℝ) = (s.card : ℝ)) ↔
      ∃ P : A → ℝ[X], LocalRule f P) ∧
    (∀ (A B : Type) [Countable A] [Countable B] (f : A → A) (g : B → B)
      (P : A → ℝ[X]) (Q : B → ℝ[X]), Counts f P → Counts g Q →
      Counts (Prod.map f g) (fun z => P z.1 * Q z.2)) := by sorry

end OMA.S_mo_279890_c2
