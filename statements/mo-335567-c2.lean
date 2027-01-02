-- corrects: mo-335567
import Mathlib

/-!
# Arthur 高度对嵌套标准抛物子群的相容性

原题 https://mathoverflow.net/questions/335567 及回答 https://mathoverflow.net/a/338736

取忠实的有理表示，在共同分裂环面的权基中写出矩阵。余特征给出整数权，
相应的抛物子群为块上三角部分，标准 Levi 为块对角部分。
嵌套时可取细权为粗权的充分大正整数倍加上较细面的内点，
使粗权间的严格次序保持。允许同权空间有任意维数，群本身无须分裂。
这里只用到公共紧子群在最细旗标上的 Iwasawa 覆盖。
-/

namespace OMA.S_mo_335567_c2

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

abbrev GLmat (n : ℕ) (R : Type) [CommRing R] := (Matrix (Fin n) (Fin n) R)ˣ
abbrev Weight (n : ℕ) := Fin n → ℤ
abbrev Coord (n : ℕ) := Bool × Fin n × Fin n

variable {n : ℕ} {R : Type} [CommRing R]

def entries (x : GLmat n R) (s : Coord n) : R :=
  (if s.1 then x.val else (x⁻¹).val) s.2.1 s.2.2

def regular {F : Type} [Field F] [Algebra F R] (f : MvPolynomial (Coord n) F)
    (x : GLmat n R) : R :=
  MvPolynomial.eval (entries x) (MvPolynomial.map (algebraMap F R) f)

/-- 用矩阵和逆矩阵坐标中的同一组方程给出所有基变换的点。 -/
structure LinearGroup (F : Type) [Field F] (n : ℕ) where
  equations : Set (MvPolynomial (Coord n) F)
  points (S : Type) [CommRing S] [Algebra F S] : Subgroup (GLmat n S)
  mem (S : Type) [CommRing S] [Algebra F S] (x : GLmat n S) :
    x ∈ points S ↔ ∀ f ∈ equations, regular f x = 0

variable {F : Type} [Field F]

/-- 在代数闭包上用不可约性表述连通性。特征零时约化性等价于
没有非平凡的正规幺幂子群，因其 Zariski 闭包仍是幺幂的。 -/
def ConnectedReductive (G : LinearGroup F n) : Prop :=
  let B := G.points (AlgebraicClosure F)
  (∀ f g : MvPolynomial (Coord n) (AlgebraicClosure F),
    (∀ x ∈ B, regular f x * regular g x = 0) →
      (∀ x ∈ B, regular f x = 0) ∨ (∀ x ∈ B, regular g x = 0)) ∧
  (∀ U : Subgroup B, U.Normal → (∀ u ∈ U, IsNilpotent (u.val.val - 1)) → U = ⊥)

def torus (w : Weight n) (t : Rˣ) : GLmat n R :=
  Units.map (Matrix.diagonalRingHom (Fin n) R).toMonoidHom
    ⟨fun i => (t ^ (-w i)).val, fun i => (t ^ w i).val,
      by ext i; simp, by ext i; simp⟩

def Refines (v w : Weight n) : Prop := ∀ ⦃i j⦄, w i < w j → v i < v j

def upper (w : Weight n) : Subgroup (GLmat n R) where
  carrier := {x | x.val.BlockTriangular w ∧ (x⁻¹).val.BlockTriangular w}
  one_mem' := ⟨Matrix.blockTriangular_one, by rw [inv_one]; exact Matrix.blockTriangular_one⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨ha.1.mul hb.1, by rw [mul_inv_rev]; exact hb.2.mul ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

def parabolic (G : Subgroup (GLmat n R)) (w : Weight n) := G ⊓ upper w

def levi (G : Subgroup (GLmat n R)) (w : Weight n) :=
  parabolic G w ⊓ upper (-w)

def radical (G : Subgroup (GLmat n R)) (w : Weight n) (u : GLmat n R) : Prop :=
  u ∈ parabolic G w ∧ ∀ i j, w i = w j → u.val i j = (1 : Matrix (Fin n) (Fin n) R) i j

/-- 余特征在每个基域代数上都取值于 G。负号对应上三角约定。 -/
def Cocharacter (G : LinearGroup F n) (w : Weight n) : Prop :=
  ∀ (S : CommAlgCat.{0} F) (t : Sˣ), torus w t ∈ G.points S

def LeviInclusion (G : LinearGroup F n) (v w : Weight n) : Prop :=
  ∀ S : CommAlgCat.{0} F, levi (G.points S) v ≤ levi (G.points S) w

/-- 有理代数特征 M → 𝔾ₘ。在所有交换 F 代数上用同一对多项式给出
特征及其逆，故与基变换相容。按各环上的值识别特征。 -/
def characters (G : LinearGroup F n) (w : Weight n) :
    Subgroup (∀ S : CommAlgCat.{0} F, levi (G.points S) w →* Sˣ) where
  carrier := {c | ∃ f g : MvPolynomial (Coord n) F, ∀ S : CommAlgCat.{0} F,
    ∀ m : levi (G.points S) w, (c S m).val = regular f m.val ∧
      ((c S m)⁻¹).val = regular g m.val}
  one_mem' := by
    refine ⟨1, 1, fun S m => ?_⟩
    simp [regular]
  mul_mem' := by
    rintro a b ⟨f,g,ha⟩ ⟨f',g',hb⟩
    refine ⟨f * f', g' * g, fun S m => ?_⟩
    simp only [Pi.mul_apply, MonoidHom.mul_apply, mul_inv_rev, Units.val_mul,
      (ha S m).1, (ha S m).2, (hb S m).1, (hb S m).2, regular, map_mul, and_self]
  inv_mem' := by
    rintro a ⟨f,g,ha⟩
    refine ⟨g, f, fun S m => ?_⟩
    simp only [Pi.inv_apply, MonoidHom.inv_apply, inv_inv, (ha S m).1, (ha S m).2, and_self]

abbrev X (G : LinearGroup F n) (w : Weight n) := Additive ↥(characters G w)

abbrev Space (G : LinearGroup F n) (w : Weight n) := X G w →+ ℝ

variable {G : LinearGroup F n} {v w : Weight n}

/-- 限制有理特征，表述为逐环与包含映射复合。 -/
def restriction (h : LeviInclusion G v w) : X G w →+ X G v where
  toFun c := Additive.ofMul ⟨fun S => (c.toMul.val S).comp (Subgroup.inclusion (h S)), by
    obtain ⟨f,g,hc⟩ := c.toMul.property
    exact ⟨f,g,fun S m => hc S (Subgroup.inclusion (h S) m)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def projection (h : LeviInclusion G v w) (a : Space G v) : Space G w :=
  a.comp (restriction h)

variable [NumberField F]

abbrev pts (G : LinearGroup F n) := G.points 𝔸[F]

abbrev adelic (c : X G w) : levi (pts G) w →* (𝔸[F])ˣ :=
  c.toMul.val (CommAlgCat.of F 𝔸[F])

/-- 复数位的对数计两次，有限位使用剩余域大小归一化的范数。 -/
def logModule (u : (𝔸[F])ˣ) : ℝ :=
  (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ‖u.val.1 v‖) +
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.log ‖u.val.2 v‖

def Covers (G K : Subgroup (GLmat n 𝔸[F])) (w : Weight n) : Prop :=
  ∀ x : G, ∃ p : parabolic G w, ∃ k : K, x.val = p.val * k.val

def Iwasawa (G K : Subgroup (GLmat n 𝔸[F])) (w : Weight n) : Prop :=
  ∀ x : G, ∃ u, radical G w u ∧ ∃ m : levi G w, ∃ k : K, x.val = u * m.val * k.val

def IsHeight (K : Subgroup (GLmat n 𝔸[F])) (w : Weight n)
    (H : pts G → Space G w) : Prop :=
  ∀ (x : pts G) u, radical (pts G) w u → ∀ (m : levi (pts G) w) (k : K),
    x.val = u * m.val * k.val → ∀ c : X G w, H x c = logModule (adelic c m)

/-- 同时断言两个高度存在且唯一，并且在每一个阿黛尔点上与对偶投影相容。 -/
def Compatible (G : LinearGroup F n) (K : Subgroup (GLmat n 𝔸[F])) (v w : Weight n) : Prop :=
  (∀ S : CommAlgCat.{0} F, parabolic (G.points S) v ≤ parabolic (G.points S) w) ∧
  Iwasawa (pts G) K v ∧ Iwasawa (pts G) K w ∧
  (∃! H : pts G → Space G v, IsHeight K v H) ∧
  (∃! H : pts G → Space G w, IsHeight K w H) ∧
  ∃ h : LeviInclusion G v w, ∀ (H₁ : pts G → Space G v) (H : pts G → Space G w),
    IsHeight K v H₁ → IsHeight K w H → ∀ x, projection h (H₁ x) = H x

theorem main : ∀ {F : Type} [Field F] [NumberField F] {n : ℕ}
    (G : LinearGroup F n), ConnectedReductive G →
    ∀ (w₀ w₁ w : Weight n), Cocharacter G w₀ → Cocharacter G w₁ → Cocharacter G w →
    Refines w₀ w₁ → Refines w₁ w →
    ∀ K : Subgroup (GLmat n 𝔸[F]), K ≤ G.points 𝔸[F] → IsCompact (K : Set (GLmat n 𝔸[F])) →
    Covers (G.points 𝔸[F]) K w₀ → Compatible G K w₁ w := by sorry

end
end OMA.S_mo_335567_c2
