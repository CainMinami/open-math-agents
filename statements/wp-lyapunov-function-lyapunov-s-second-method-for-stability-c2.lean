-- corrects: wp-lyapunov-function-lyapunov-s-second-method-for-stability
import Mathlib

/-!
# 非线性常微分方程的 Lyapunov 第二方法与逆定理

原题 https://lefttosolve.com/p/wp-lyapunov-function-lyapunov-s-second-method-for-stability

给出两类适用范围。对具有连续可逆演化的任意有限维时变方程，稳定性等价于存在
连续的广义 Lyapunov 函数。严格版本刻画等度渐近稳定性，收敛时间可依赖起始时刻，
在一个小初值球上一致。对其中的周期方程（包括自治方程），还证明它等价于通常的
局部渐近稳定性。若回溯到零时刻的映射为 C¹，两种判据均可用经典 C¹ 函数表达。

所有判据允许 V 依赖时间，包括自治方程。正定下界对时间一致，初值邻域可依赖时间。
严格判据在低能级要求定量衰减，防止仅有逐点负导数却无法推出收敛。经典判据用
时空全微分计算轨道导数，广义判据只要求沿解的比较不等式。
-/

namespace OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability_c2

open Filter Topology

abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- 从 s 起的正向解，在起点只要求右导数。 -/
def SolvesFrom (f : ℝ → State n → State n) (s : ℝ) (u : ℝ → State n) : Prop :=
  ∀ t, s ≤ t → HasDerivWithinAt u (f t (u t)) (Set.Ici s) t

/-- F t 从时刻零演化至 t，B (t,x) 为对应的零时刻初值。最后一项对所有正向解要求唯一性。
这些完备性和正则性条件均不含稳定性假设。 -/
structure Evolution (f : ℝ → State n → State n) (F : ℝ → State n → State n)
    (B : ℝ × State n → State n) : Prop where
  equilibrium : ∀ t, f t 0 = 0
  initial : ∀ x, F 0 x = x
  trajectory : ∀ x t, HasDerivAt (fun r => F r x) (f t (F t x)) t
  dependence : ∀ t, Continuous (F t)
  inverse_cont : Continuous B
  left_inv : ∀ t x, B (t, F t x) = x
  right_inv : ∀ t x, F t (B (t, x)) = x
  unique : ∀ s u, SolvesFrom f s u → ∀ t, s ≤ t → F t (B (s, u s)) = u t

def Stable (f : ℝ → State n → State n) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u, SolvesFrom f s u → ‖u s‖ < δ → ∀ t, s ≤ t → ‖u t‖ < ε

def AsymptoticallyStable (f : ℝ → State n → State n) : Prop :=
  Stable f ∧ ∀ s : ℝ, 0 ≤ s → ∃ r : ℝ, 0 < r ∧
    ∀ u, SolvesFrom f s u → ‖u s‖ < r → Tendsto u atTop (𝓝 0)

def EquiAsymptoticallyStable (f : ℝ → State n → State n) : Prop :=
  Stable f ∧ ∀ s : ℝ, 0 ≤ s → ∃ r : ℝ, 0 < r ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, s ≤ T ∧
      ∀ u, SolvesFrom f s u → ‖u s‖ ≤ r → ∀ t, T ≤ t → ‖u t‖ < ε

def PeriodicField (f : ℝ → State n → State n) : Prop :=
  ∃ P : ℝ, 0 < P ∧ Function.Periodic f P

/-- 一致正定性用每个远离原点的区域上的严格正下界表达。 -/
def PositiveEnergy (V : ℝ × State n → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → V (t, 0) = 0) ∧
  (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x, ε ≤ ‖x‖ → a ≤ V (t, x))

/-- 限制在非负半轴上时，这是 K 类比较函数。 -/
def Comparison (w : ℝ → ℝ) : Prop :=
  Continuous w ∧ StrictMono w ∧ w 0 = 0

/-- 连续的广义 Lyapunov 函数。严格情形下，非零轨道上严格递减。
在低能级上，每段轨道的能量降幅至少为时长乘以终点的比较函数值。 -/
def GeneralizedTest (f : ℝ → State n → State n) (strict : Bool) : Prop :=
  ∃ V : ℝ × State n → ℝ, PositiveEnergy V ∧
    (∀ p, 0 ≤ p.1 → ContinuousAt V p) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ w : ℝ → ℝ, Comparison w ∧
      ∀ s : ℝ, 0 ≤ s → ∀ u, SolvesFrom f s u → ∀ t, s ≤ t →
        V (t, u t) ≤ V (s, u s) ∧ (strict = true →
          (s < t → u s ≠ 0 → V (t, u t) < V (s, u s)) ∧
          (V (s, u s) < c → V (t, u t) + (t - s) * w (V (t, u t)) ≤ V (s, u s)))

/-- 经典 C¹ 判据。严格情形要求所有非零状态的轨道导数为负，
并在低能级上满足 V̇ ≤ -w(V)。 -/
def ClassicalTest (f : ℝ → State n → State n) (strict : Bool) : Prop :=
  ∃ V : ℝ × State n → ℝ, PositiveEnergy V ∧
    (∀ p, 0 ≤ p.1 → ContDiffAt ℝ 1 V p) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ w : ℝ → ℝ, Comparison w ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x,
        let d := fderiv ℝ V (t, x) (1, f t x)
        d ≤ 0 ∧ (strict = true →
          (x ≠ 0 → d < 0) ∧ (V (t, x) < c → d ≤ -w (V (t, x))))

theorem main :
    ∀ {n : ℕ} (f F : ℝ → State n → State n) (B : ℝ × State n → State n),
      Evolution f F B →
      (Stable f ↔ GeneralizedTest f false) ∧
      (EquiAsymptoticallyStable f ↔ GeneralizedTest f true) ∧
      (ContDiff ℝ 1 B →
        (Stable f ↔ ClassicalTest f false) ∧
        (EquiAsymptoticallyStable f ↔ ClassicalTest f true)) ∧
      (PeriodicField f →
        (AsymptoticallyStable f ↔ GeneralizedTest f true) ∧
        (ContDiff ℝ 1 B → (AsymptoticallyStable f ↔ ClassicalTest f true))) := by sorry

end OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability_c2
