-- corrects: mo-124612
import Mathlib

/-!
MathOverflow 124612, https://mathoverflow.net/questions/124612

以 ℕ 从零编号，在有界实序列的上确界范数空间中取 φ = id、bᵢ = 1，
唯一可能非零的系数为 aᵢ,ᵢ₊₁ = c。线性流本身就是变分流。
计算其最大增长指数以及所有实几何方向的 Lyapunov 指数。
混沌转变采用 Li–Yorke 判据，且混沌集内不同初态的轨道距离上极限为无穷。
-/

namespace OMA.S_mo_124612_c2

open Filter Topology
noncomputable section

abbrev X := BoundedContinuousFunction ℕ ℝ

def shift : X →L[ℝ] X :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨Nat.succ, continuous_of_discreteTopology⟩

def coeff (c : ℝ) (i j : ℕ) : ℝ := if j = i + 1 then c else 0

def opExp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) := NormedSpace.exp A

def flow (c t : ℝ) : X →L[ℝ] X :=
  Real.exp (-t) • opExp (t • (c • shift))

def scrambled (c : ℝ) : Prop :=
  ∃ f : ℝ → X, Function.Injective f ∧
    ∀ a b : ℝ, a ≠ b → ∀ ε M T : ℝ, 0 < ε →
      (∃ t ≥ T, dist (flow c t (f a)) (flow c t (f b)) < ε) ∧
      (∃ t ≥ T, M < dist (flow c t (f a)) (flow c t (f b)))

theorem main : ∀ c : ℝ, 0 ≤ c →
    flow c 0 = 1 ∧ (∀ s t : ℝ, flow c (s + t) = flow c s * flow c t) ∧
    (∀ (x : X) (t : ℝ) (i : ℕ),
      HasSum (fun j => if j = i then 0 else coeff c i j * flow c t x j)
        (c * flow c t x (i + 1)) ∧
      HasDerivAt (fun s => flow c s x i)
        (-flow c t x i + c * flow c t x (i + 1)) t) ∧
    (∀ t : ℝ, 0 ≤ t → ‖flow c t‖ = Real.exp ((c - 1) * t)) ∧
    Tendsto (fun t => Real.log ‖flow c t‖ / t) atTop (𝓝 (c - 1)) ∧
    (∀ r : ℝ, |r| ≤ 1 → ∃ v : X, (∀ i : ℕ, v i = r ^ i) ∧ ‖v‖ = 1 ∧
      Tendsto (fun t => Real.log ‖flow c t v‖ / t) atTop (𝓝 (c * r - 1))) ∧
    (scrambled c ↔ 1 < c) := by sorry

end
end OMA.S_mo_124612_c2
