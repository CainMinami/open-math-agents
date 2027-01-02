-- corrects: mo-371607
import Mathlib

/-!
# Amitsur H¹ 与逆极限
https://mathoverflow.net/questions/371607

仿射群概形由可表的群值函子给出。对覆盖 Spec S → Spec R，
在所有 R-代数 T 的点上写 Čech 条件。二重交的 T 点是一对 R-代数同态 S → T，
三重交的 T 点是三个这样的同态。由 Yoneda 引理，自然性使余链等同于
二重交上的截面，即 G(S ⊗[R] S) 的元素。坐标环取余极限，对应群函子逐点取极限。
-/

namespace OMA.S_mo_371607_c2
open CategoryTheory

structure AffineGroup (R : Type) [CommRing R] where
  coord : CommAlgCat.{0} R
  pt : CommAlgCat.{0} R → GrpCat.{0}
  push : ∀ {A B : CommAlgCat.{0} R}, (A →ₐ[R] B) → (pt A →* pt B)
  rep : ∀ A : CommAlgCat.{0} R, (coord →ₐ[R] A) ≃ pt A
  natural : ∀ {A B : CommAlgCat.{0} R} (f : A →ₐ[R] B) (x : coord →ₐ[R] A),
    push f (rep A x) = rep B (f.comp x)

variable {R : Type} [CommRing R]

/-- 余滤图的态射在每个测试代数上都是群同态。 -/
structure Diagram (R : Type) [CommRing R] (I : Type) [SmallCategory I] where
  G : I → AffineGroup R
  res : ∀ {i j : I}, (i ⟶ j) → ∀ A, ((G i).pt A →* (G j).pt A)
  ident : ∀ i A x, res (𝟙 i) A x = x
  comp : ∀ {i j k : I} (u : i ⟶ j) (v : j ⟶ k) A x,
    res (u ≫ v) A x = res v A (res u A x)
  natural : ∀ {i j : I} (u : i ⟶ j) {A B : CommAlgCat.{0} R} (f : A →ₐ[R] B) x,
    res u B ((G i).push f x) = (G j).push f (res u A x)

variable (S : CommAlgCat.{0} R) (G : AffineGroup R)

def Z := {z : ∀ A : CommAlgCat.{0} R, (S →ₐ[R] A) → (S →ₐ[R] A) → G.pt A //
  (∀ (A B : CommAlgCat.{0} R) (h : A →ₐ[R] B) f g,
    G.push h (z A f g) = z B (h.comp f) (h.comp g)) ∧
  ∀ A f g h, z A f g * z A g h = z A f h}

variable {S G}

def Gauge (x y : Z S G) (b : G.pt S) : Prop :=
  ∀ A f g, y.val A f g = (G.push f b)⁻¹ * x.val A f g * G.push g b

def rel (S : CommAlgCat.{0} R) (G : AffineGroup R) : Setoid (Z S G) where
  r x y := ∃ b, Gauge x y b
  iseqv := by
    constructor
    · intro x; exact ⟨1, by intro A f g; simp⟩
    · rintro x y ⟨b, hb⟩
      refine ⟨b⁻¹, fun A f g => ?_⟩
      rw [hb A f g, map_inv, map_inv]; group
    · rintro x y z ⟨b, hb⟩ ⟨c, hc⟩
      refine ⟨b * c, fun A f g => ?_⟩
      rw [hc A f g, hb A f g, map_mul, map_mul]; group

abbrev H (S : CommAlgCat.{0} R) (G : AffineGroup R) := Quotient (rel S G)

variable {I : Type} [SmallCategory I] (D : Diagram R I) {i j : I}

def down (u : i ⟶ j) (x : Z S (D.G i)) : Z S (D.G j) :=
  ⟨fun A f g => D.res u A (x.val A f g), by
    constructor
    · intro A B h f g
      rw [← D.natural, x.property.1]
    · intro A f g h
      rw [← map_mul, x.property.2]⟩

def downH (u : i ⟶ j) : H S (D.G i) → H S (D.G j) :=
  Quotient.lift (fun x => Quotient.mk _ (down D u x)) (by
    rintro x y ⟨b, hb⟩
    apply Quotient.sound
    refine ⟨D.res u S b, fun A f g => ?_⟩
    simp only [down, hb A f g, map_mul, map_inv, D.natural])

variable (S)

/-- 极限按点计算，故极限群的余循环恰是相容的各层余循环。 -/
abbrev LimitZ := {x : ∀ i, Z S (D.G i) // ∀ i j (u : i ⟶ j), down D u (x i) = x j}

/-- 在极限群上取商，要求同一族相容的 S 点同时给出所有层的等价。 -/
def limitRel : Setoid (LimitZ S D) where
  r x y := ∃ b : ∀ i, (D.G i).pt S,
    (∀ i j (u : i ⟶ j), D.res u S (b i) = b j) ∧ ∀ i, Gauge (x.val i) (y.val i) (b i)
  iseqv := by
    constructor
    · intro x
      exact ⟨fun _ => 1, fun _ _ _ => map_one _, by intro i A f g; simp⟩
    · rintro x y ⟨b, e, h⟩
      refine ⟨fun i => (b i)⁻¹, ?_, fun i A f g => ?_⟩
      · intro i j u; rw [map_inv, e i j u]
      · rw [h i A f g, map_inv, map_inv]; group
    · rintro x y z ⟨b, e, h⟩ ⟨c, d, k⟩
      refine ⟨fun i => b i * c i, ?_, fun i A f g => ?_⟩
      · intro i j u; rw [map_mul, e i j u, d i j u]
      · rw [k i A f g, h i A f g, map_mul, map_mul]; group

abbrev LimitH := {q : ∀ i, H S (D.G i) // ∀ i j (u : i ⟶ j), downH D u (q i) = q j}

/-- 从 H¹(S/R, lim Gᵢ) 到 lim H¹(S/R, Gᵢ) 的自然比较映射。 -/
def comparison : Quotient (limitRel S D) → LimitH S D :=
  Quotient.lift (fun x => ⟨fun i => Quotient.mk _ (x.val i),
    fun i j u => congrArg (Quotient.mk _) (x.property i j u)⟩) (by
      rintro x y ⟨b, _, h⟩
      exact Subtype.ext (funext fun i => Quotient.sound ⟨b i, h i⟩))

/-- 即使每层都有限型，比较映射的单射性和满射性也各有反例。
若每层的 S 点集有限，则对任意小余滤指标范畴都有双射，无需假定过渡映射满射。 -/
theorem main :
    (∃ (R : Type) (_ : CommRing R) (S : CommAlgCat.{0} R),
      Module.FaithfullyFlat R S ∧
      ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (D : Diagram R I),
        (∀ i, Algebra.FiniteType R (D.G i).coord) ∧ ¬ Function.Injective (comparison S D)) ∧
    (∃ (R : Type) (_ : CommRing R) (S : CommAlgCat.{0} R),
      Module.FaithfullyFlat R S ∧
      ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (D : Diagram R I),
        (∀ i, Algebra.FiniteType R (D.G i).coord) ∧ ¬ Function.Surjective (comparison S D)) ∧
    (∀ {R : Type} [CommRing R] (S : CommAlgCat.{0} R) [Module.FaithfullyFlat R S]
      {I : Type} [SmallCategory I] [IsCofiltered I] (D : Diagram R I),
      (∀ i, Finite ((D.G i).pt S)) → Function.Bijective (comparison S D)) := by sorry

end OMA.S_mo_371607_c2
