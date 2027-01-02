-- corrects: mo-488218
import Mathlib

/-!
# 用小对象论证构造支配局部环的赋值环

原题 https://mathoverflow.net/questions/488218

在域 K 的子环组成的偏序范畴中分解 A → ⊤。对每个 x，按良序先尝试加入 x，
仅当这使 A 的极大理想生成单位理想时才改用 x⁻¹。所得生成箭头依赖于 A 和良序。
其定义域都是初对象，因此所有需要的胞腔都可一次推出，推出就是子环的上确界。
结论要求这个弱分解系统给出实际的支配分解。这里允许经典选择。
-/

namespace OMA.S_mo_488218_c2

open CategoryTheory IsLocalRing

variable {K : Type} [Field K]

/-- 在子环 B 上推出 ⊥ → cell x，即得到 B[x]。 -/
noncomputable def cell (x : K) : Subring K := Subring.closure {x}

/-- A 的极大理想在 B 中仍生成真理想。 -/
def Compatible (A : Subring K) [IsLocalRing A] (B : Subring K) : Prop :=
  ∃ h : A ≤ B, (maximalIdeal A).map (Subring.inclusion h) ≠ ⊤

/-- 处理 x 之前，所有已选胞腔与 A 的余积。 -/
noncomputable def stage (r : K → K → Prop) (A : Subring K) (d : K → K) (x : K) :
    Subring K := A ⊔ ⨆ y : {y // r y x}, cell (d y.val)

/-- 每步的选择由此前的子环和真理想检验确定。 -/
def Greedy (r : K → K → Prop) (A : Subring K) [IsLocalRing A] (d : K → K) : Prop :=
  ∀ x, let B := stage r A d x
       (Compatible A (B ⊔ cell x) ∧ d x = x) ∨
       (¬ Compatible A (B ⊔ cell x) ∧ d x = x⁻¹ ∧ Compatible A (B ⊔ cell x⁻¹))

/-- 选出的单生成子环给出的生成箭头。 -/
def generators (d : K → K) : MorphismProperty (Subring K) :=
  fun X Y _ => X = ⊥ ∧ ∃ x, Y = cell (d x)

theorem main :
    ∀ (K : Type) [Field K], ∃ r : K → K → Prop, IsWellOrder K r ∧
      ∀ (A : Subring K) [IsLocalRing A], ∃ d : K → K,
        Greedy r A d ∧
        MorphismProperty.IsWeakFactorizationSystem (generators d).rlp.llp (generators d).rlp ∧
        ∃ (V : ValuationSubring K) (h : A ≤ V.toSubring),
          (generators d).rlp.llp (homOfLE h) ∧
          (generators d).rlp (homOfLE (le_top : V.toSubring ≤ ⊤)) ∧
          IsLocalHom (Subring.inclusion h) := by
  sorry

end OMA.S_mo_488218_c2
