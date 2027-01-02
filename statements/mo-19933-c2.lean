-- corrects: mo-19933
import Mathlib

/-!
任意阶有理系统的判据，包括有不规则奇点的情形。选定普通点的解析
Picard–Vessiot 实现。用穿孔芽嵌入容纳解的商在基点处可能出现的极点。
沿闭路的解析延拓由沿途局部相容的全纯函数芽给出。
-/
namespace OMA.S_mo_19933_c2
open Filter Topology MvPolynomial
noncomputable section

abbrev Idx (n : ℕ) := Fin n × Fin n
abbrev Aut (L : Type) [Field L] [Algebra ℂ L] := L ≃ₐ[ℂ] L

def ordinary {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℂ)) (w : ℂ) : Prop :=
  ∀ i j, Polynomial.eval w (A i j).denom ≠ 0

def continues {n : ℕ} {b : ℂ} (A : Matrix (Fin n) (Fin n) (RatFunc ℂ))
    (u v : Idx n → Germ (𝓝[≠] b) ℂ) : Prop :=
  ∃ (γ : Path b b) (F : unitInterval → Idx n → ℂ → ℂ),
    (∀ t, ordinary A (γ t)) ∧
    (∀ t k, AnalyticAt ℂ (F t k) (γ t)) ∧
    (∀ t, ∀ᶠ s in 𝓝 t, ∀ k, F s k =ᶠ[𝓝 (γ s)] F t k) ∧
    (∀ k, Germ.ofFun (F 0 k) = u k) ∧ (∀ k, Germ.ofFun (F 1 k) = v k)

/-- 无新常数，Y 为基本解矩阵。域生成条件直接写成 t 和 Y 各项的有理式。 -/
structure System (n : ℕ) (L : Type) [Field L] [Algebra ℂ L] where
  z : L
  D : Derivation ℂ L L
  dz : D z = 1
  constants : ∀ x, D x = 0 ↔ ∃ c : ℂ, algebraMap ℂ L c = x
  A : Matrix (Fin n) (Fin n) (RatFunc ℂ)
  Y : Matrix (Fin n) (Fin n) L
  B : Matrix (Fin n) (Fin n) L
  leftInv : B * Y = 1
  rightInv : Y * B = 1
  ode : Y.map D = A.map (RatFunc.eval (algebraMap ℂ L) z) * Y
  generated : ∀ x : L, ∃ p q : MvPolynomial (Option (Idx n)) ℂ,
    let e := eval₂Hom (algebraMap ℂ L) (fun k => k.elim z (fun ij => Y ij.1 ij.2))
    e q ≠ 0 ∧ x = e p / e q
  b : ℂ
  regular : ordinary A b
  germ : L →+* Germ (𝓝[≠] b) ℂ
  scalars : ∀ c : ℂ, germ (algebraMap ℂ L c) = Germ.const c
  coordinate : germ z = Germ.ofFun id
  localSolution : ∀ i j, ∃ f : ℂ → ℂ, AnalyticAt ℂ f b ∧
    germ (Y i j) = Germ.ofFun f ∧ germ (D (Y i j)) = Germ.ofFun (deriv f)

variable {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (S : System n L)

def galois (σ : Aut L) : Prop :=
  σ S.z = S.z ∧ ∀ x, σ (S.D x) = S.D (σ x)

/-- H 恰由沿普通点集内闭路延拓基本解所得的微分自同构组成。 -/
def isMonodromy (H : Subgroup (Aut L)) : Prop :=
  (∀ σ ∈ H, galois S σ) ∧
  ∀ v, continues S.A
    (fun k => S.germ (S.Y k.1 k.2)) v ↔
    ∃ σ ∈ H, ∀ k, v k = S.germ (σ (S.Y k.1 k.2))

/-- 标准表示 Y⁻¹ σ(Y)。对微分自同构，矩阵项为常数。
在扩域 L 上检验 Zariski 稠密性，允许多项式系数取自 L。 -/
def actionMatrix (σ : Aut L) (k : Idx n) : L :=
  (S.B * S.Y.map σ) k.1 k.2

def monodromyDense (H : Subgroup (Aut L)) : Prop :=
  ∀ p : MvPolynomial (Idx n) L,
    (∀ σ ∈ H, eval (actionMatrix S σ) p = 0) →
    ∀ σ, galois S σ → eval (actionMatrix S σ) p = 0

/-- 无需计算 Galois 群的一类充分条件。PV 域中每个单值元素均为有理函数。 -/
def singleValuedRational (H : Subgroup (Aut L)) : Prop :=
  ∀ x : L, (∀ σ ∈ H, σ x = x) → ∃ p q : Polynomial ℂ,
    Polynomial.aeval S.z q ≠ 0 ∧ x = Polynomial.aeval S.z p / Polynomial.aeval S.z q

/-- 任意阶系统的不动域判据及其有理性推论，不限制奇点的类型。 -/
theorem main : ∀ (n : ℕ) (L : Type) [Field L] [Algebra ℂ L] (S : System n L)
    (H : Subgroup (Aut L)), isMonodromy S H →
    (monodromyDense S H ↔ ∀ x : L, (∀ σ ∈ H, σ x = x) → ∀ σ, galois S σ → σ x = x) ∧
    (singleValuedRational S H → monodromyDense S H) := by sorry

end
end OMA.S_mo_19933_c2
