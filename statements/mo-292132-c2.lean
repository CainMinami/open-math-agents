-- corrects: mo-292132
import Mathlib

/-!
# 有限 Kac 代数的公共循环对称基

MathOverflow 292132, https://mathoverflow.net/questions/292132

展开 CStarAlgebra 的各项条件，使其与 HopfAlgebra 共用同一个复代数结构。
CStarRing 对两个张量所用的同一个星运算施加 C* 恒等式。
这里无需假设 Haar 迹的存在或 antipode 的对合性。
-/

open HopfAlgebra Bialgebra
open scoped TensorProduct

namespace OMA.S_mo_292132_c2

def IsCyclic {n : ℕ} (t : Fin n → Fin n → Fin n → ℂ) : Prop :=
  ∀ i j k, t i j k = t j k i

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H]

noncomputable def mulStarConstants {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (i j k : Fin n) : ℂ :=
  b.repr (star (b i * b j)) k

noncomputable def comulAntipodeStarConstants {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (i j k : Fin n) : ℂ :=
  (b.tensorProduct b).repr (comulAlgHom ℂ H (antipode ℂ (star (b k)))) (i, j)

theorem main :
    ∀ (A : Type) [NormedRing A] [HopfAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
      [CompleteSpace A] [CStarRing A] [Module.Finite ℂ A],
      (∀ (r : ℂ) (x : A), ‖r • x‖ ≤ ‖r‖ * ‖x‖) →
      (∀ x : A, comulAlgHom ℂ A (star x) = star (comulAlgHom ℂ A x)) →
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ A),
        IsCyclic (mulStarConstants b) ∧ IsCyclic (comulAntipodeStarConstants b) := by
  sorry

end OMA.S_mo_292132_c2
