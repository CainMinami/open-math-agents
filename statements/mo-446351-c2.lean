-- corrects: mo-446351
import Mathlib

/-!
MathOverflow 446351 的一组充分条件。取任意基空间 S 上的常值离散群丛
S × G → S。其与 X 的纤维积自然同胚于 G × X，所以相对连续作用恰由
ContinuousConstSMul 和投影不变性给出。无需假设 X 是乘积或纤维丛。

第一部分对该群丛的所有作用构造轨道商和基空间上的唯一分解。
第二部分在 X 局部紧 Hausdorff 且作用自由、适当不连续时给出覆盖映射，
以及指定初值的唯一路径提升和同伦提升。由于商映射保持投影，提升也
自动保持给定的基空间坐标。
-/

open Topology
open scoped unitInterval

namespace OMA.S_mo_446351_c2

theorem main :
    ∀ (S X G : Type) [TopologicalSpace S] [TopologicalSpace X]
      [Group G] [MulAction G X] [ContinuousConstSMul G X]
      (p : C(X, S)), (∀ (g : G) (x : X), p (g • x) = p x) →
    ∃ (Q : Type) (_ : TopologicalSpace Q) (q : C(X, Q)) (r : C(Q, S)),
      IsQuotientMap q ∧ (∀ x, r (q x) = p x) ∧
      (∀ (g : G) (x : X), q (g • x) = q x) ∧
      (∀ x y : X, q x = q y ↔ ∃ g : G, g • y = x) ∧
      (∀ (Y : Type) [TopologicalSpace Y] (s : C(Y, S)) (f : C(X, Y)),
        (∀ x, s (f x) = p x) → (∀ (g : G) (x : X), f (g • x) = f x) →
        ∃! d : C(Q, Y), (∀ z, s (d z) = r z) ∧ ∀ x, d (q x) = f x) ∧
      (∀ [LocallyCompactSpace X] [T2Space X] [IsCancelSMul G X]
        [ProperlyDiscontinuousSMul G X],
        IsCoveringMap q ∧
        (∀ (γ : C(I, Q)) (x : X), γ 0 = q x →
          ∃! δ : C(I, X), q ∘ δ = γ ∧ δ 0 = x) ∧
        (∀ (A : Type) [TopologicalSpace A] (H : C(I × A, Q)) (f : C(A, X)),
          (∀ a, H (0, a) = q (f a)) →
          ∃! L : C(I × A, X), q ∘ L = H ∧ ∀ a, L (0, a) = f a)) := by
  sorry

end OMA.S_mo_446351_c2
