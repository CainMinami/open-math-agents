-- corrects: mo-141151
import Mathlib

/-!
# Infinite loop spaces （MathOverflow 141151，András Szűcs）

https://mathoverflow.net/questions/141151/infinite-loop-spaces

两个问题的答案都是否定的。反例取 A = B = ℝ/ℤ，基点为 0。
原帖用分类空间讨论左逆，因此先在同一个 QS¹ 模型上给出同伦意义的反例。
Ωf 的左逆 g 保基点，左逆同伦也固定常值环路。结论排除 f 的任何同伦左逆，
也排除与 g 自由同伦的 H-同态。H-同态须固定单位，且至同伦保持环路拼接。

为同时处理原帖等号的逐点读法，最后一项把 f 分解为 j 和保基点的同伦等价 e。
在这个目标空间模型 Y 上，Ωj 具有严格连续左逆，而 j 仍无同伦左逆。
证明中 Y 取 f 的映射柱，e 为柱投影，j 为底端包含。

对连通的带基点 CW 空间使用 Q = Ω^∞Σ^∞ 的标准带标号配置空间模型
C(ℝ^∞; A)，此处只需圆周。模型及其与 Q 的对应见
https://www.math.uni-bonn.de/people/grk1150/DISS/dissertation-wangjuan.pdf#page=9
以及 Cohen、May 和 Taylor 的 Splitting of some more spaces 第 3 节，
https://math.uchicago.edu/~may/PAPERS/27.pdf#page=8 。
这里直接以该配置空间定义 QS¹，未在 Lean 中重证模型比较定理。
位置的首坐标单列，其后仅前 d 项可以非零，即 ℝ^(1+d)。
对粒子数 n 与维数参数 d 取拓扑不交并，再按无序且删除零标号后的配置取商。
同一配置在不同维数的补零表示也在此商中识别。空配置为基点。
-/

namespace OMA.S_mo_141151_c2

noncomputable section

open scoped unitInterval

abbrev T := AddCircle (1 : ℝ)
abbrev Position := ℝ × (ℕ → ℝ)
abbrev Particle := Position × T

abbrev Chart (k : ℕ × ℕ) :=
  {c : Fin k.1 → Particle // Function.Injective (fun i => (c i).1) ∧
    ∀ i j, k.2 ≤ j → (c i).1.2 j = 0}

abbrev Presentations := Σ k : ℕ × ℕ, Chart k

open Classical in
def keep (p : Particle) : Multiset Particle := if p.2 = 0 then 0 else {p}

def visible (c : Presentations) : Multiset Particle :=
  ∑ i, keep (c.2.val i)

def sameConfig (c c' : Presentations) : Prop := visible c = visible c'

abbrev QCircle := Quot sameConfig

def base : QCircle :=
  Quot.mk _ ⟨(0, 0), ⟨Fin.elim0, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

abbrev L := Path base base

def omega {Y : Type} [TopologicalSpace Y] {y : Y} (f : C(QCircle, Y))
    (hf : f base = y) : C(L, Path y y) where
  toFun a := (a.map f.continuous).cast hf.symm hf.symm
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    exact f.continuous.comp (continuous_eval : Continuous fun z : L × I => z.1 z.2)

def IsHHomomorphism (h : C(L, L)) : Prop :=
  h (Path.refl base) = Path.refl base ∧
    (h.comp HSpace.hmul).HomotopicRel (HSpace.hmul.comp (h.prodMap h))
      {(Path.refl base, Path.refl base)}

def StrictCounterexample (f : C(QCircle, QCircle)) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y) (e : ContinuousMap.HomotopyEquiv Y QCircle)
    (j : C(QCircle, Y)) (hj : j base = y) (k : C(Path y y, L)),
    e y = base ∧ e.toFun.comp j = f ∧ k (Path.refl y) = Path.refl base ∧
    Function.LeftInverse k (omega j hj) ∧
    ¬ ∃ r : C(Y, QCircle), (r.comp j).Homotopic (ContinuousMap.id QCircle)

theorem main :
    ConnectedSpace T ∧
    ∃ (f : C(QCircle, QCircle)) (hf : f base = base) (g : C(L, L)),
      g (Path.refl base) = Path.refl base ∧
      (g.comp (omega f hf)).HomotopicRel (ContinuousMap.id L) {Path.refl base} ∧
      (¬ ∃ r : C(QCircle, QCircle), (r.comp f).Homotopic (ContinuousMap.id QCircle)) ∧
      (¬ ∃ h : C(L, L), IsHHomomorphism h ∧ g.Homotopic h) ∧
      StrictCounterexample f := by
  sorry

end

end OMA.S_mo_141151_c2
