-- corrects: mo-234932
import Mathlib

namespace OMA.S_mo_234932_c2

/-!
MathOverflow 234932, https://mathoverflow.net/questions/234932

用零起始下标表示复序列。第 j 项的权重是 j+1。下文直接用加权上确界
半范数的闭球描述 s 的 Fréchet 拓扑。这些半范数递增，故每次逼近
只需指定一个阶数和一个正误差。
-/

abbrev SeqSpace := ℕ → ℂ
noncomputable abbrev HilbertSeq := lp (fun _ : ℕ => ℂ) 2

def RapidBall (p : ℕ) (C : ℝ) (x : SeqSpace) : Prop :=
  ∀ j : ℕ, (j + 1 : ℝ) ^ p * ‖x j‖ ≤ C

def Rapid (x : SeqSpace) : Prop := ∀ p, ∃ C, RapidBall p C x

def Growth (p : ℕ) (C : ℝ) (x : SeqSpace) : Prop :=
  ∀ j : ℕ, ‖x j‖ ≤ C * (j + 1 : ℝ) ^ p

def Slow (x : SeqSpace) : Prop := ∃ p C, Growth p C x

/-- T 在 s′ 上线性，其在 s′ 以外的值无关紧要。 -/
def LinearOnDual (T : SeqSpace → SeqSpace) : Prop :=
  (∀ x y, Slow x → Slow y → T (x + y) = T x + T y) ∧
  (∀ (a : ℂ) x, Slow x → T (a • x) = a • T x)

/-- s 上的连续性用每个输出半范数的线性估计表示。 -/
def ContinuousOnRapid (T : SeqSpace → SeqSpace) : Prop :=
  ∀ p, ∃ (q : ℕ) (K : ℝ), 0 < K ∧ ∀ x, Rapid x → ∀ C : ℝ, 0 ≤ C →
    RapidBall q C x → RapidBall p (K * C) (T x)

/-- s′ 取强对偶拓扑，即各多项式增长 Banach 空间的局部凸归纳极限。
连续性等价于每一级的单位球映入某一级的有界集，因为强对偶的
有界集等度连续，因而具有统一的多项式界。 -/
def ContinuousOnDual (T : SeqSpace → SeqSpace) : Prop :=
  ∀ p, ∃ (q : ℕ) (K : ℝ), 0 < K ∧ ∀ x C, 0 ≤ C →
    Growth p C x → Growth q (K * C) (T x)

/-- 有界算子代数中的单位恰好是有连续线性逆的算子。 -/
def IsoOnHilbert (T : SeqSpace → SeqSpace) : Prop :=
  ∃ A : HilbertSeq →L[ℂ] HilbertSeq, IsUnit A ∧ ∀ x : HilbertSeq, T x = ⇑(A x)

noncomputable def e (j : ℕ) : SeqSpace := fun i => if i = j then 1 else 0

def InClosedSpan (v : ℕ → SeqSpace) (x : SeqSpace) : Prop :=
  Rapid x ∧ ∀ p, ∀ ε : ℝ, 0 < ε →
    ∃ z ∈ Submodule.span ℂ (Set.range v), RapidBall p ε (x - z)

def Expands (v : ℕ → SeqSpace) (x a : SeqSpace) : Prop :=
  ∀ p, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
    RapidBall p ε (x - ∑ j ∈ Finset.range m, a j • v j)

/-- 基本序列是其在 s 中的闭线性包的 Schauder 基。 -/
def Basic (v : ℕ → SeqSpace) : Prop :=
  (∀ j, Rapid (v j)) ∧ ∀ x, InClosedSpan v x → ∃! a, Expands v x a

theorem main : ∀ T : SeqSpace → SeqSpace, LinearOnDual T →
    ContinuousOnRapid T → ContinuousOnDual T → IsoOnHilbert T →
    Basic (fun j => T (e j)) := by sorry

end OMA.S_mo_234932_c2
