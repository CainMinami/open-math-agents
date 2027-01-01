import OMAStatements.S_mo_134653_c2
import Mathlib

namespace ShimuraLocal134653

open PowerSeries

theorem even_rec {R : Type} [CommRing R] (x : R) (u : ℕ → R)
    (h0 : u 0 = 1) (h1 : u 1 = x) (hr : ∀ k, u (k + 2) = x * u (k + 1) - u k) :
    u 2 = x ^ 2 - 1 ∧ ∀ k, u (2 * k + 4) = (x ^ 2 - 2) * u (2 * k + 2) - u (2 * k) := by
  refine ⟨by rw [hr 0, h0, h1]; ring, fun k => ?_⟩
  have e1 := hr (2 * k)
  have e2 := hr (2 * k + 1)
  have e3 := hr (2 * k + 2)
  have e4 : u (2 * k + 1 + 2) = u (2 * k + 3) := rfl
  have e5 : u (2 * k + 2 + 2) = u (2 * k + 4) := rfl
  have e6 : u (2 * k + 1 + 1) = u (2 * k + 2) := rfl
  have e7 : u (2 * k + 2 + 1) = u (2 * k + 3) := rfl
  rw [e4, e6] at e2
  rw [e5, e7] at e3
  rw [e3, e2]
  have : x * u (2 * k + 1) = u (2 * k + 2) + u (2 * k) := by rw [e1]; ring
  linear_combination -this

theorem key {R : Type} [CommRing R] (t : R) (c : ℕ → R)
    (h0 : c 0 = 1) (h1 : c 1 = t + 1) (hr : ∀ k, c (k + 2) = t * c (k + 1) - c k) :
    (1 - C t * X + X ^ 2) * PowerSeries.mk c = (1 + X : PowerSeries R) := by
  ext n
  rw [add_mul, sub_mul, one_mul, pow_two, mul_assoc, mul_assoc, map_add, map_sub]
  rcases n with _ | _ | n
  · simp [coeff_zero_X_mul, h0]
  · simp only [coeff_mk, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, h1, h0, map_add,
      coeff_one, coeff_X]
    simp
  · simp only [coeff_mk, coeff_C_mul, coeff_succ_X_mul, map_add, coeff_one, coeff_X, hr]
    simp

end ShimuraLocal134653

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_134653_c2.main := by
  intro R _ α β u hab h0 h1 hr
  obtain ⟨h2, hrec⟩ := ShimuraLocal134653.even_rec (α + β) u h0 h1 hr
  have hk := ShimuraLocal134653.key (α ^ 2 + β ^ 2) (fun k => u (2 * k)) (by simpa using h0)
    (by simp only [mul_one]; rw [h2]; linear_combination 2 * hab)
    (fun k => by
      have e : 2 * (k + 2) = 2 * k + 4 := by ring
      have e' : 2 * (k + 1) = 2 * k + 2 := by ring
      simp only [e, e', hrec k]
      linear_combination 2 * u (2 * k + 2) * hab)
  have hfac : (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) =
      (1 - C (α ^ 2 + β ^ 2) * X + X ^ 2 : PowerSeries R) := by
    have : C (α ^ 2) * C (β ^ 2) = (1 : PowerSeries R) := by
      rw [← map_mul, show α ^ 2 * β ^ 2 = (α * β) ^ 2 by ring, hab]; simp
    rw [map_add]
    linear_combination X ^ 2 * this
  calc (1 - C (α ^ 2) * X) * (1 - X) * (1 - C (β ^ 2) * X) * PowerSeries.mk (fun k => u (2 * k))
      = (1 - X) * ((1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) * PowerSeries.mk (fun k => u (2 * k))) := by ring
    _ = (1 - X) * (1 + X) := by rw [hfac, hk]
    _ = 1 - X ^ 2 := by ring
