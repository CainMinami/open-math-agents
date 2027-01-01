import OMAStatements.S_mo_424042_c2
import Mathlib

/-!
Proof: for `a = x, b = Ux, c = Vx` the identity
`‖a + b + c‖² + ‖a - b‖² + ‖a - c‖² + ‖b - c‖² = 3(‖a‖² + ‖b‖² + ‖c‖²)` gives
`‖(1 + U + V) x‖² = 9‖x‖² - D x`; then `3 - ‖s‖ = (9 - ‖s‖²)/(3 + ‖s‖)` lies between `D/6` and `D/3`.
-/

namespace W8MO424042

open OMA.S_mo_424042_c2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma ident (a b c : E) :
    ‖a + b + c‖ ^ 2 + ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 := @norm_add_sq ℂ E _ _ _ (a + b) c
  have h2 := @norm_add_sq ℂ E _ _ _ a b
  have h3 := @norm_sub_sq ℂ E _ _ _ a b
  have h4 := @norm_sub_sq ℂ E _ _ _ a c
  have h5 := @norm_sub_sq ℂ E _ _ _ b c
  rw [inner_add_left, map_add] at h1
  linarith

lemma key (U V : E →L[ℂ] E) (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖) (x : E) :
    ‖(1 + U + V) x‖ ^ 2 = 9 * ‖x‖ ^ 2 - D U V x := by
  have h := ident x (U x) (V x)
  rw [hU, hV] at h
  have e : (1 + U + V) x = x + U x + V x := by simp
  rw [e]
  unfold D
  linarith

end W8MO424042

open OMA.S_mo_424042_c2 W8MO424042 in
theorem OMA.solution : type_of% @OMA.S_mo_424042_c2.main := by
  intro E _ _ _ U V hU hV
  constructor
  · intro κ hκ
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hk9 : κ ≤ 9 := by
      have h1 := hκ x
      have h2 := key U V hU hV x
      have h3 := sq_nonneg ‖(1 + U + V) x‖
      have h4 : 0 < ‖x‖ ^ 2 := by positivity
      nlinarith
    have hb : ‖1 + U + V‖ ≤ 3 - κ / 6 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun y => ?_)
      have h1 := hκ y
      have h2 := key U V hU hV y
      have h3 : ‖(1 + U + V) y‖ ^ 2 ≤ ((3 - κ / 6) * ‖y‖) ^ 2 := by
        have : 0 ≤ κ ^ 2 / 36 * ‖y‖ ^ 2 := by positivity
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (by linarith) (norm_nonneg _)) two_ne_zero).1 h3
    linarith
  · intro x hx
    have h1 := key U V hU hV x
    rw [hx] at h1
    have h2 : ‖(1 + U + V) x‖ ≤ ‖1 + U + V‖ := by
      have := (1 + U + V).le_opNorm x
      rwa [hx, mul_one] at this
    have h3 := norm_nonneg ((1 + U + V) x)
    have hD : 0 ≤ D U V x := by unfold D; positivity
    have h4 : ‖(1 + U + V) x‖ ≤ 3 := by nlinarith [sq_nonneg (‖(1 + U + V) x‖ - 3)]
    nlinarith
