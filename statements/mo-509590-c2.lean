-- corrects: mo-509590
import Mathlib

/-!
# 标量观测反馈下的非空可行核
https://mathoverflow.net/questions/509590

采用正向全局经典解的存在性定义，允许解不唯一。函数用全空间代表，
观测和交易流只要求在相应状态域上连续。反馈类 P 可任取。
先刻画每个四元组，再分别消去任意反馈和给定 Lipschitz 常数的反馈。
候选曲线只满足第一条动力学方程，第二条方程所需的发放量由曲线反推。
-/
namespace OMA.S_mo_509590_c2
open Set
open scoped NNReal

abbrev State (n : ℕ) := Fin n → ℝ

structure Data (n : ℕ) where
  KS : Set (State n)
  KM : Set ℝ
  closedS : IsClosed KS
  closedM : IsClosed KM
  box : KS ⊆ Icc 0 (fun _ => 2)
  pos : KM ⊆ Ici 0
  T : State n × ℝ → ℝ
  flow : ContinuousOn T ((Icc 0 (fun _ => 2)) ×ˢ Ici 0)
  ied : State n → ℝ
  obs : ContinuousOn ied (Icc 0 (fun _ => 2))
  lo : ℝ
  hi : ℝ

variable {n : ℕ} (D : Data n) (F : State n × ℝ → State n) (a b : ℝ)

def kernel (φ : ℝ → ℝ) : Set (State n × ℝ) :=
  {x | ∃ (S : ℝ → State n) (M : ℝ → ℝ), (S 0, M 0) = x ∧
    ∀ t ∈ Ici (0 : ℝ), S t ∈ D.KS ∧ M t ∈ D.KM ∧
      HasDerivWithinAt S (F (S t, M t)) (Ici 0) t ∧
      HasDerivWithinAt M (φ (D.ied (S t)) - a * M t - b * D.T (S t, M t)) (Ici 0) t}

structure Path where
  S : ℝ → State n
  M : ℝ → ℝ
  v : ℝ → ℝ
  stays : ∀ t ∈ Ici (0 : ℝ), S t ∈ D.KS ∧ M t ∈ D.KM
  first : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt S (F (S t, M t)) (Ici 0) t
  speed : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt M (v t) (Ici 0) t

def signal (p : Path D F) (t : ℝ) := D.ied (p.S t)
noncomputable def demand (p : Path D F) (t : ℝ) :=
  p.v t + a * p.M t + b * D.T (p.S t, p.M t)

theorem main : ∀ {n : ℕ} (D : Data n)
    (f : {G : State n × ℝ → State n // LocallyLipschitz G}) (A B : Icc D.lo D.hi),
    let F := f.val
    let a := A.val
    let b := B.val
    (∀ (P : Set (ℝ → ℝ)) (φ : ℝ → ℝ),
      (φ ∈ P ∧ (kernel D F a b φ).Nonempty) ↔
        ∃ p : Path D F, φ ∈ P ∧ ∀ t ∈ Ici (0 : ℝ),
          φ (signal D F p t) = demand D F a b p t) ∧
    ((∃ φ, (kernel D F a b φ).Nonempty) ↔
      ∃ p : Path D F, ∀ t ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ),
        signal D F p t = signal D F p u → demand D F a b p t = demand D F a b p u) ∧
    (∀ L : ℝ≥0, (∃ φ, LipschitzWith L φ ∧ (kernel D F a b φ).Nonempty) ↔
      ∃ p : Path D F, ∀ t ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ),
        dist (demand D F a b p t) (demand D F a b p u) ≤
          (L : ℝ) * dist (signal D F p t) (signal D F p u)) ∧
    (∀ (φ : ℝ → ℝ), ∀ s ∈ D.KS, ∀ m ∈ D.KM, F (s,m) = 0 →
      φ (D.ied s) = a * m + b * D.T (s,m) → (s,m) ∈ kernel D F a b φ) ∧
    (∀ i : Fin n, ∀ c : ℝ, 0 < c → (∀ s ∈ D.KS, ∀ m ∈ D.KM, c ≤ F (s,m) i) →
      ∀ φ, kernel D F a b φ = ∅) := by sorry

end OMA.S_mo_509590_c2
