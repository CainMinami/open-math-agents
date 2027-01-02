-- corrects: mo-143809
import Mathlib

/-!
# 用有限维子空间上的多线性延拓性质刻画 proper Banach 空间

原题 https://mathoverflow.net/questions/143809

左侧要求每个阶数 n ≥ 2 的代数张量幂上的投射半范数都是范数。
右侧给出不涉及张量积的充要判据。对任意有限维子空间 V 和 Banach 空间 F，
每个从 V 的 n 次笛卡尔积到 F 的多线性映射，在将 F 线性单射到某个
Banach 空间 G 后，都能延拓到整个 E 上。单射不增大范数，
延拓的值的范数以各变量范数的乘积为界。G 和单射可随原映射改变。
显式写出范数界使判据也适用于平凡赋值域。
-/

namespace OMA.S_mo_143809_c2

theorem main :
    ∀ (K : Type) [NormedField K] [CompleteSpace K]
      (E : Type) [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E],
    (∀ n : ℕ, 2 ≤ n → ∀ t : PiTensorProduct K (fun _ : Fin n => E),
      PiTensorProduct.projectiveSeminorm t = 0 → t = 0) ↔
    (∀ n : ℕ, 2 ≤ n → ∀ (V : Submodule K E) [FiniteDimensional K V]
      (F : Type) [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
      (f : MultilinearMap K (fun _ : Fin n => V) F),
      ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace K G) (_ : CompleteSpace G)
        (j : F →ₗ[K] G) (g : MultilinearMap K (fun _ : Fin n => E) G),
        Function.Injective j ∧ (∀ y, ‖j y‖ ≤ ‖y‖) ∧
        (∀ x, ‖g x‖ ≤ ∏ i, ‖x i‖) ∧
        ∀ x : Fin n → V, g (fun i => (x i : E)) = j (f x)) := by
  sorry

end OMA.S_mo_143809_c2
