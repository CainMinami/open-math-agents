-- corrects: mo-356324
import Mathlib

/-!
https://mathoverflow.net/questions/356324
在分裂 GL₁ 情形，Satake 变换为恒等，采用原帖的连通 L 群。
以恒等代数特征为格的生成元，H_T 在该生成元上的值为 ±ord。
对偶环面上的点 a 在整数 m 上的取值为 a^m。
局部因子按复数的全定义逆元求值，两边在极点使用同一约定。
-/
namespace OMA.S_mo_356324_c2

abbrev DualTorus := ℂˣ

def unramified {K : Type} [NormedField K] (χ : Kˣ →* ℂˣ) : Prop :=
  ∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = 1

def parameter {K : Type} [Field K] (χ : Kˣ →* ℂˣ)
    (H : Kˣ → ℤ) (a : DualTorus) : Prop :=
  ∀ x, a ^ H x = χ x

noncomputable def localL (q : ℕ) (s : ℂ) (r : DualTorus →* ℂˣ) (a : DualTorus) : ℂ :=
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ => (r a : ℂ))
  ((1 - ((q : ℂ) ^ (-s)) • A).det)⁻¹

def dualId : DualTorus →* ℂˣ where
  toFun a := a⁻¹
  map_one' := inv_one
  map_mul' a b := mul_inv a b

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (ord : Kˣ →* Multiplicative ℤ) (π : Kˣ)
    (_ : (ord π).toAdd = 1) (_ : ‖(π : K)‖ < 1)
    (_ : ∀ u : Kˣ, (ord u).toAdd = 0 ↔ ‖(u : K)‖ = 1)
    (q : ℕ) (_ : ‖(π : K)‖ ^ Module.finrank ℚ_[p] K = (q : ℝ)⁻¹)
    (χ : Kˣ →* ℂˣ) (_ : unramified χ),
    let minus := fun x => -(ord x).toAdd
    let plus := fun x => (ord x).toAdd
    (∀ a, parameter χ minus a ↔ a = (χ π)⁻¹) ∧
    (∀ a, parameter χ plus a ↔ a = χ π) ∧
    ∀ a b, parameter χ minus a → parameter χ plus b → ∀ s : ℂ,
      let standard := (1 - (q : ℂ) ^ (-s) * (χ π : ℂ))⁻¹
      localL q s (MonoidHom.id _) a =
        (1 - (q : ℂ) ^ (-s) * (χ π : ℂ)⁻¹)⁻¹ ∧
      localL q s (MonoidHom.id _) b = standard ∧
      localL q s dualId a = standard := by sorry

end OMA.S_mo_356324_c2
