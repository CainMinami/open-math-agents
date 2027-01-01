-- corrects: mo-238182
import Mathlib

/-!
If A is an algebra, Symⁿ(A) is an algebra. Where can I learn more about this algebra structure?, https://mathoverflow.net/questions/238182
Credit: @pankajarm
Partial answer to the second question (`n = 2`, `A` commutative). (a) For any commuting pair of algebra maps
`g, h : A → B` (equivalently a map `A ⊗ A → B`, restricted to `Sym² A`), `f(a) = g(a) h(a)` is a unital
multiplicative map satisfying the asker's conditions (1), (2), (3). (b) Conditions (1) and (2) alone do not
make `f` a quadratic form `v ↦ β(v,v)` with `β` bilinear (cf. Qiaochu Yuan's comment): over `k = ℚ[X]`,
`f(x,y) = x y' - y x'` satisfies both but is not of that form. Whether (1)-(3) characterize the maps out of
`Sym² A`, and the name and references asked for (Roby, Rydh arXiv:0803.0618 per darij grinberg), are not covered.
-/

namespace OMA.S_mo_238182_c2
open Polynomial

/-- `f(a) = g(a) h(a)`. -/
def prodMap {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (g h : A →ₐ[k] B) (a : A) : B := g a * h a

/-- The map `(x, y) ↦ x y' - y x'` on `ℚ[X]²`. -/
noncomputable def wronsk (v : Fin 2 → ℚ[X]) : ℚ[X] :=
  v 0 * derivative (v 1) - v 1 * derivative (v 0)

theorem main :
    (∀ (k A B : Type) [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (g h : A →ₐ[k] B),
      prodMap g h 1 = 1 ∧
      (∀ a b, prodMap g h (a * b) = prodMap g h a * prodMap g h b) ∧
      (∀ (c : k) a, prodMap g h (c • a) = c ^ 2 • prodMap g h a) ∧
      (∀ a₁ a₂ a₃, prodMap g h (a₁ + a₂ + a₃) - prodMap g h (a₁ + a₂) - prodMap g h (a₂ + a₃)
        - prodMap g h (a₁ + a₃) + prodMap g h a₁ + prodMap g h a₂ + prodMap g h a₃ = 0) ∧
      (∀ a₁ a₂, prodMap g h (a₁ ^ 2 + a₂ ^ 2) = (prodMap g h a₁ - prodMap g h a₂) ^ 2
        + (prodMap g h (a₁ + a₂) - prodMap g h a₁ - prodMap g h a₂) ^ 2)) ∧
    ((∀ (c : ℚ[X]) v, wronsk (c • v) = c ^ 2 * wronsk v) ∧
      (∀ v₁ v₂ v₃, wronsk (v₁ + v₂ + v₃) - wronsk (v₁ + v₂) - wronsk (v₂ + v₃) - wronsk (v₁ + v₃)
        + wronsk v₁ + wronsk v₂ + wronsk v₃ = 0) ∧
      ¬ ∃ β : LinearMap.BilinForm ℚ[X] (Fin 2 → ℚ[X]), ∀ v, wronsk v = β v v) := by
  sorry

end OMA.S_mo_238182_c2
