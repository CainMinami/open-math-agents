-- corrects: mo-253421
import Mathlib

/-!
# 同时共轭的轨道商不一定是概形

来源 https://mathoverflow.net/questions/253421

取基环 ℝ。考虑 fppf 层商所必需的性质，即到任意概形的自然映射在代数闭域 ℂ
上以轨道为纤维。即使只要求这一性质，整个空间和下面的自由开子概形都没有
这样的映射。这给出一般基环上存在性问题的反例，且不排除合并不同轨道的
GIT 范畴商。

若 fppf 轨道层由概形 Y 表示，商映射在各实代数的谱上给出下述自然族 q。
两复点在层商中相等当且仅当它们 fppf 局部同轨。由于 Spec ℂ 上的任一
fppf 覆盖都有成员具有复点，局部同轨就意味着在 ℂ 上同轨。因此只要
排除这样的 q，就足以排除任何概形表示。

作为 fppf 群概形，SL₂/μ₂ 与 PGL₂ 同构。在域上 PGL₂ 的点由可逆矩阵模标量
给出。因此群概形作用在 ℂ 点上用 GL₂(ℂ) 计算，常值群作用用 GL₂(ℝ) 计算。
也单独包括抽象群 SL₂(ℝ)/{±1} 的约定。标量不改变共轭关系。

自由开集要求任意换基后公共中心化代数只有标量。等价地，从矩阵模标量到
两个矩阵的交换子映射处处秩为三。这是开条件，并保证射影群概形的稳定子平凡。
-/

namespace OMA.S_mo_253421_c2

open AlgebraicGeometry CategoryTheory Matrix

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Pair (R : Type) := Mat R × Mat R

def change {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Pair R) : Pair S :=
  (p.1.map f, p.2.map f)

def inDomain {R : Type} [CommRing R] (free : Bool) (p : Pair R) : Prop :=
  p.1.det = 1 ∧ p.2.det = 1 ∧
  (free = true → ∀ (S : Type) [CommRing S] (f : R →+* S) (g : Mat S),
    g * p.1.map f = p.1.map f * g → g * p.2.map f = p.2.map f * g →
    ∃ c : S, g = scalar (Fin 2) c)

inductive Action
  | projectiveScheme
  | realProjective
  | realSpecial

def sameOrbit (a : Action) (p q : Pair ℂ) : Prop :=
  ∃ g : Mat ℂ, g.det ≠ 0 ∧
    (a ≠ .projectiveScheme → ∃ h : Mat ℝ, g = h.map Complex.ofRealHom ∧
      (a = .realSpecial → h.det = 1)) ∧
    g * p.1 = q.1 * g ∧ g * p.2 = q.2 * g

/-- 用仿射测试概形描述轨道映射。允许目标为任意概形，无分离性或有限型限制。 -/
def hasOrbitMap (free : Bool) (a : Action) : Prop :=
  ∃ (Y : Scheme.{0}) (q : ∀ (R : Type) [CommRing R], (ℝ →+* R) →
      (p : Pair R) → inDomain free p → (Spec (CommRingCat.of R) ⟶ Y)),
    (∀ (R S : Type) [CommRing R] [CommRing S] (r : ℝ →+* R) (s : ℝ →+* S)
        (f : R →+* S), f.comp r = s →
        ∀ (p : Pair R) (hp : inDomain free p) (hp' : inDomain free (change f p)),
          Spec.map (CommRingCat.ofHom f) ≫ q R r p hp = q S s (change f p) hp') ∧
    (∀ (p p' : Pair ℂ) (hp : inDomain free p) (hp' : inDomain free p'),
      q ℂ Complex.ofRealHom p hp = q ℂ Complex.ofRealHom p' hp' ↔ sameOrbit a p p')

/-- 对两类作用，整个空间及自由开集均不存在能在复点上区分轨道的概形商。 -/
theorem main : ∀ (free : Bool) (a : Action), ¬ hasOrbitMap free a := by
  sorry

end OMA.S_mo_253421_c2
