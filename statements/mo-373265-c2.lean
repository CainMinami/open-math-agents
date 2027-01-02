-- corrects: mo-373265
import Mathlib

/-!
# 强双对偶上的弱星连续右逆

https://mathoverflow.net/questions/373265

按原帖所引选择定理及 Jochen Wengenroth 的勘误，要求 T ∘ g = id。
E 和 F 是实 Fréchet 空间，强双对偶也保留原题的 Fréchet 假设。
弱星拓扑取相对于各自强对偶的逐点收敛拓扑。对 g 不作线性要求。
-/
namespace OMA.S_mo_373265_c2

theorem main :
    ∀ (E F : Type)
      [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
      [FirstCountableTopology E] [CompleteSpace E] [Module ℝ E]
      [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
      [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [T2Space F]
      [FirstCountableTopology F] [CompleteSpace F] [Module ℝ F]
      [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
      [FirstCountableTopology (StrongDual ℝ (StrongDual ℝ E))]
      [CompleteSpace (StrongDual ℝ (StrongDual ℝ E))]
      [FirstCountableTopology (StrongDual ℝ (StrongDual ℝ F))]
      [CompleteSpace (StrongDual ℝ (StrongDual ℝ F))]
      (T : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ F)),
      Function.Surjective T →
      Continuous (fun x : WeakDual ℝ (StrongDual ℝ E) =>
        StrongDual.toWeakDual (T (WeakDual.toStrongDual x))) →
      ∃ g : WeakDual ℝ (StrongDual ℝ F) → WeakDual ℝ (StrongDual ℝ E),
        Continuous g ∧ ∀ y, StrongDual.toWeakDual (T (WeakDual.toStrongDual (g y))) = y := by sorry

end OMA.S_mo_373265_c2
