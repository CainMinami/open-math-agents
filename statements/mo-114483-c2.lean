-- corrects: mo-114483
import Mathlib

namespace OMA.S_mo_114483_c2

/-!
对原题中“只由所列方程的次数决定亏格”的否定回答。固定在复射影四维空间，
甚至把方程的个数和次数也固定。原题的 V(F₁,…,Fₘ) 没有要求极小生成系。

用非零齐次坐标代表射影点，允许重复代表。sections v n 是 n 次齐次多项式
限制到这些代表所得的函数空间，递推步骤是乘以任一坐标后取和。因此其维数
正是齐次坐标环的 Hilbert 函数。正斜率的一次 Hilbert 多项式给出维数一，
常数项为 1 − 算术亏格。齐次零因子判据保证不可约。
-/

noncomputable section

abbrev V := Fin 5 → ℂ

def coord {T : Type} (v : T → V) (i : Fin 5) : T → ℂ := fun t => v t i

def sections {T : Type} (v : T → V) : ℕ → Submodule ℂ (T → ℂ)
  | 0 => Submodule.span ℂ {1}
  | n + 1 => ⨆ i : Fin 5, (sections v n).map (LinearMap.mul ℂ (T → ℂ) (coord v i))

def IntegralCurve {T : Type} (v : T → V) : Prop :=
  ∀ n m : ℕ, ∀ f ∈ sections v n, ∀ h ∈ sections v m,
    f * h = 0 → f = 0 ∨ h = 0

def Genus {T : Type} (v : T → V) (g : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in Filter.atTop,
    Module.finrank ℂ (sections v n) + g = d * n + 1

/-- 射影四维空间中曲线的完全交条件。三个正次数的非零齐次式生成
整个齐次消失理想。逐次写出生成条件，次数超过 n 的生成元在该次没有贡献。 -/
def CompleteIntersection {T : Type} (v : T → V) : Prop :=
  ∃ (d : Fin 3 → ℕ) (F : Fin 3 → V → ℂ),
    (∀ i, 0 < d i ∧ F i ≠ 0 ∧ F i ∈ sections (id : V → V) (d i) ∧
      ∀ t, F i (v t) = 0) ∧
    ∀ n : ℕ, ∀ G ∈ sections (id : V → V) n, (∀ t, G (v t) = 0) →
      ∃ H : Fin 3 → V → ℂ,
        (∀ i, H i ∈ sections (id : V → V) (n - d i) ∧ (n < d i → H i = 0)) ∧
        ∑ i, H i * F i = G

abbrev System := Fin 6 → V → ℂ

/-- 二次型的极化就是一阶微分。射影切空间至多一维的判据是
仿射锥的切向量由两个分量唯一决定。对不可约曲线这正好保证每点光滑。 -/
def SmoothAt (Q : System) (p : V) : Prop :=
  ∃ i j : Fin 5, ∀ w : V, (∀ r, Q r (p + w) - Q r p - Q r w = 0) →
    w i = 0 → w j = 0 → w = 0

def Presentation {T : Type} (Q : System) (v : T → V) : Prop :=
  (∀ i, Q i ∈ sections (id : V → V) 2 ∧ Q i ≠ 0) ∧
  (∀ t, v t ≠ 0 ∧ (∀ i, Q i (v t) = 0) ∧ SmoothAt Q (v t)) ∧
  ∀ p : V, p ≠ 0 → (∀ i, Q i p = 0) → ∃ t, ∃ c : ℂ, p = c • v t

def Realized (g : ℕ) : Prop :=
  ∃ (Q : System) (T : Type) (v : T → V),
    Presentation Q v ∧ IntegralCurve v ∧ ¬ CompleteIntersection v ∧ Genus v g

theorem main : ∃ g h : ℕ, Realized g ∧ Realized h ∧ g ≠ h := by sorry

end

end OMA.S_mo_114483_c2
