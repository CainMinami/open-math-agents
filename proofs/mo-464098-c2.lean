import OMAStatements.S_mo_464098_c2

open OMA.S_mo_464098_c2 Polynomial

namespace Counterexample

variable (k : Type) [Field k] [CharP k 2]

private theorem two_zero (R : Type) [CommRing R] [Algebra k R] : (2 : R) = 0 := by
  have h : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap k R) h

def action : GaAction k where
  act _ _ _ t P := (P.1, P.2.1 + P.1 * t, P.2.2 + (t + P.1 * t ^ 2))
  natural := by intros; simp [mapPoint]
  unital := by intros; simp
  assoc := by
    intro R _ _ s t P
    have h : (s + t)^2 = s^2 + t^2 := by rw [add_sq, two_zero k R]; ring
    rw [h]
    congr 1
    congr 1 <;> ring

theorem free : (action k).IsFree := by
  intro R _ _ P s t he
  have hy := congrArg (fun Q : Point R => Q.2.1) he
  have hz := congrArg (fun Q : Point R => Q.2.2) he
  change P.2.1 + P.1 * s = P.2.1 + P.1 * t at hy
  change P.2.2 + (s + P.1 * s^2) = P.2.2 + (t + P.1 * t^2) at hz
  linear_combination hz - (s + t) * hy

-- Over k(X) the parameter 1/X takes (X,0,0) to (X,1,0).
-- A translation coordinate would therefore express 1/X as a polynomial.
theorem obstruction : ¬ (action k).IsConjugateToTranslation := by
  rintro ⟨φ, hφ⟩
  let K := FractionRing (Polynomial k)
  let i := IsScalarTower.toAlgHom k (Polynomial k) K
  have hi : Function.Injective i := IsFractionRing.injective (Polynomial k) K
  let x := i X
  have hx : x ≠ 0 := by
    intro e
    exact X_ne_zero (hi (e.trans (map_zero i).symm))
  have hz : x⁻¹ + x * (x⁻¹)^2 = 0 := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hx, one_mul, ← two_mul, two_zero k K, zero_mul]
  have step : (action k).act K x⁻¹ (x, 0, 0) = (x, 1, 0) := by
    simp only [action, mul_inv_cancel₀ hx, hz, zero_add]
  have he := hφ K x⁻¹ (x, 0, 0)
  rw [step] at he
  let F := fun y : Polynomial k => (φ.app (Polynomial k) (X, y, 0)).1
  have nat (y : Polynomial k) : i (F y) = (φ.app K (x, i y, 0)).1 := by
    simpa [F, mapPoint, x] using congrArg Prod.fst (φ.natural i (X, y, 0))
  have hp : X * (F 1 - F 0) = 1 := by
    apply hi
    rw [map_mul, map_sub, nat, nat, map_one, map_zero, he]
    change x * (((φ.app K (x, 0, 0)).1 + x⁻¹) - (φ.app K (x, 0, 0)).1) = 1
    rw [add_sub_cancel_left, mul_inv_cancel₀ hx]
  simpa using congrArg (Polynomial.eval (0 : k)) hp

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464098_c2.main) := by
  intro h
  let k := AlgebraicClosure (ZMod 2)
  exact Counterexample.obstruction k
    (h k (by rw [ringChar.eq k 2]; decide) _ (Counterexample.free k))
