-- corrects: mo-34801
import Mathlib

namespace OMA.S_mo_34801_c2

noncomputable section

open NumberField

/-!
权一的比较只涉及稳定一般线性群的交换化和复点上的两项 Deligne 复形。
使用行列式线丛的过渡函数定义第一 Chern 类，采用正号指数映射。
所有嵌入分别计算，最后按 Mathlib 的无穷位重数合并共轭坐标。
-/

abbrev MatUnit (R : Type) [CommRing R] (n : ℕ) := GL (Fin n) R

section Stable
variable {R : Type} [CommRing R] {n : ℕ}

/-- 标准稳定化，把一个恒等块加在右下角。 -/
def stabilize (g : MatUnit R n) : MatUnit R (n + 1) :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin 1) (Fin 1) R))) (by
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
        exact (Matrix.GeneralLinearGroup.det g).isUnit)

abbrev Generators (R : Type) [CommRing R] := Σ n : ℕ, MatUnit R n

def symbol (g : MatUnit R n) : FreeAbelianGroup (Generators R) :=
  FreeAbelianGroup.of ⟨n, g⟩

/-- 在自由交换群中施加每一级的乘法关系和相邻两级的稳定化关系。 -/
def relations (R : Type) [CommRing R] : AddSubgroup (FreeAbelianGroup (Generators R)) :=
  AddSubgroup.closure {a |
    (∃ (n : ℕ) (g h : MatUnit R n), a = symbol (g * h) - (symbol g + symbol h)) ∨
    (∃ (n : ℕ) (g : MatUnit R n), a = symbol (stabilize g) - symbol g)}

/-- 经典代数 K₁ 的生成元与关系表示，即 (colim GLₙ(R))ᵃᵇ。 -/
abbrev KOne (R : Type) [CommRing R] :=
  FreeAbelianGroup (Generators R) ⧸ relations R

def ofGL (g : MatUnit R n) : KOne R := QuotientAddGroup.mk' (relations R) (symbol g)

end Stable

/-- 复点上的权一 Deligne 复形 A → ℂ，次数为 0 和 1。 -/
def period (A : Type) [CommRing A] (ι : A →+* ℂ) : A →+ ℂ where
  toFun a := ι a * (2 * Real.pi * Complex.I)
  map_zero' := by simp
  map_add' x y := by rw [map_add, add_mul]

def dZ := period ℤ (Int.castRingHom ℂ)
def dR := period ℝ Complex.ofRealHom

/-- 次数 2 的项为零，故每个 1-上链都是闭的，边界是周期映射的像。 -/
abbrev HZ := ℂ ⧸ dZ.range
abbrev HR := ℂ ⧸ dR.range

def qZ : ℂ →+ HZ := QuotientAddGroup.mk' dZ.range
def qR : ℂ →+ HR := QuotientAddGroup.mk' dR.range

/-- 离散群 G 的分类空间上，bar 复形与 ℤ(1) → ℂ 的总复形的 2-上循环。
两个分量分别在双次数 (1,1) 和 (2,0)，采用 δl = dZ b 的符号。 -/
structure DeligneTwo (G : Type) [Group G] where
  l : G → ℂ
  b : G → G → ℤ
  lift_boundary : ∀ g h, l g + l h - l (g * h) = dZ (b g h)
  closed : ∀ g h k, b g h + b (g * h) k = b h k + b g (h * k)

/-- 总复形的 1-上链中，常数复数分量的边界为零。 -/
def Cohomologous {G : Type} [Group G] (u v : DeligneTwo G) : Prop :=
  ∃ a : G → ℤ, (∀ g, u.l g - v.l g = dZ (a g)) ∧
    ∀ g h, u.b g h - v.b g h = a g + a h - a (g * h)

/-- 万有向量丛的行列式线丛在 bar 单形 [g] 上的过渡函数是 det g。
沿指数正合列提升该过渡函数，得到整系数第一 Chern 类的代表。 -/
def RepresentsCOne {n : ℕ} (u : DeligneTwo (MatUnit ℂ n)) : Prop :=
  ∀ g, Complex.exp (u.l g) = (Matrix.GeneralLinearGroup.det g : ℂ)

/-- 对每个嵌入先做矩阵的标量扩张，然后在 1-循环 [g] 上计算
万有第一 Chern 类，取值于复点的 H¹_D(pt,ℤ(1))。 -/
def IsFirstChern (F : Type) [Field F] [NumberField F]
    (c : (F →+* ℂ) → KOne (𝓞 F) →+ HZ) : Prop :=
  ∀ n : ℕ, ∃ u : DeligneTwo (MatUnit ℂ n), RepresentsCOne u ∧
    ∀ (σ : F →+* ℂ) (g : MatUnit (𝓞 F) n),
      c σ (ofGL g) = qZ (u.l (Matrix.GeneralLinearGroup.map
        (σ.comp (algebraMap (𝓞 F) F)) g))

/-- 构造万有类并证明其与提升选择无关。整系数类经系数变换即给出
Beilinson 映射。每个嵌入的坐标没有额外常数，按无穷位加权并删去
一个坐标后得到 Dirichlet 对数嵌入与稳定行列式的复合。 -/
theorem main :
    (∀ n : ℕ, ∃ u : DeligneTwo (MatUnit ℂ n), RepresentsCOne u ∧
      ∀ v, RepresentsCOne v → Cohomologous v u) ∧
    ∃ (E : HZ ≃+ Additive ℂˣ) (r : HZ →+ HR) (P : HR ≃+ ℝ),
      (∀ z : ℂ, ((E (qZ z)).toMul : ℂ) = Complex.exp z) ∧
      (∀ z : ℂ, r (qZ z) = qR z) ∧
      (∀ z : ℂ, P (qR z) = z.re) ∧
      ∀ (F : Type) [Field F] [NumberField F],
      ∃ (D : KOne (𝓞 F) →+ Additive (𝓞 F)ˣ)
        (c : (F →+* ℂ) → KOne (𝓞 F) →+ HZ),
        (∀ n (g : MatUnit (𝓞 F) n), (D (ofGL g)).toMul = Matrix.GeneralLinearGroup.det g) ∧
        Function.Surjective D ∧ IsFirstChern F c ∧ (∀ c', IsFirstChern F c' → c' = c) ∧
        (∀ (x : KOne (𝓞 F)) (σ : F →+* ℂ),
          ((E (c σ x)).toMul : ℂ) = σ ((D x).toMul : F) ∧
          P (r (c σ x)) = Real.log ‖σ ((D x).toMul : F)‖) ∧
        ∀ x : KOne (𝓞 F), NumberField.Units.logEmbedding F (D x) =
          fun w => (w.val.mult : ℝ) * P (r (c w.val.embedding x)) := by
  sorry

end
end OMA.S_mo_34801_c2
