-- corrects: mo-126697
import Mathlib

/-!
# 光滑仿射概形在 A/(p²) 上的提升
https://mathoverflow.net/questions/126697

用坐标环表述，允许任意 Noetherian 基环 A，特别包括完备 DVR。
令 R = A/(p²)，B 为 A/(p) 上的光滑代数。Algebra.Smooth 已包含有限呈示条件。
取 R 上有限变元多项式环到 B 的满射 P → B，核为 I。
在 Q = P/I³ 上找保持 B 的自同态 g，使其模 p 后通过 B 分解。
则 Spec(im(g²)) 给出所求的光滑平坦提升。唯一性指固定特殊纤维后
的同构类，没有指定唯一的同构。当 p 在 R 中非零时，通常的纤维积构造
缺少所需的基环映射。
-/

namespace OMA.S_mo_126697_c2

variable {R B D : Type} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing D] [Algebra R D]

/-- 指定特殊纤维的同构 D/pD ≃ B。 -/
def SpecialFiber (p : ℕ) (d : D →ₐ[R] B) : Prop :=
  Function.Surjective d ∧ ∀ x, d x = 0 ↔ ∃ y, x = (p : D) * y

/-- 对任意带相同特殊纤维的平坦提升均有兼容该纤维的同构。 -/
def IsLift (p : ℕ) (d : D →ₐ[R] B) : Prop :=
  Algebra.Smooth R D ∧ Module.Flat R D ∧ SpecialFiber p d ∧
  ∀ (C : Type) [CommRing C] [Algebra R C] [Module.Flat R C]
    (c : C →ₐ[R] B), SpecialFiber p c →
    ∃ e : D ≃ₐ[R] C, ∀ x, c (e x) = d x

def ConstructLift (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (p : ℕ) : Prop :=
  ∃ (n : ℕ) (f : MvPolynomial (Fin n) R →ₐ[R] B), Function.Surjective f ∧
    let J := RingHom.ker f.toRingHom ^ 3
    let Q := MvPolynomial (Fin n) R ⧸ J
    ∃ (π : Q →ₐ[R] B) (g : Q →ₐ[R] Q),
      π.comp (Ideal.Quotient.mkₐ R J) = f ∧
      (∀ x, π (g x) = π x) ∧
      (∀ x, π x = 0 → ∃ y, g x = (p : Q) * y) ∧
      IsLift p (π.comp (g.comp g).range.val)

theorem main : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (p : ℕ),
    let I : Ideal A := Ideal.span {(p : A)}
    let R := A ⧸ I ^ 2
    let k := A ⧸ I
    let ρ : R →+* k := Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0))
    ((p : R) ≠ 0 → ¬ Nonempty (k →+* R)) ∧
    ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B],
      letI : Algebra R B := ((algebraMap k B).comp ρ).toAlgebra
      ConstructLift R B p := by
  sorry

end OMA.S_mo_126697_c2
