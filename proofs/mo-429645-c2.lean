import OMAStatements.S_mo_429645_c2
import Mathlib

namespace Poly429645

open OMA.S_mo_429645_c2

theorem eval_comm {X : Type} [CommGroup X] (a0 : X) (as : List X) (x : X) :
    polyEval a0 as x = a0 * as.prod * x ^ as.length := by
  induction as with
  | nil => simp [polyEval]
  | cons a as ih =>
    rw [polyEval, ih, List.prod_cons, List.length_cons, pow_succ]
    ac_rfl

end Poly429645

open Poly429645 in
theorem OMA.solution : type_of% @OMA.S_mo_429645_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ a0 as has
    have he : 0 < Monoid.exponent X := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    have hm : 1 ≤ as.length := List.length_pos_iff.mpr has
    set e := Monoid.exponent X
    set m := as.length
    refine ⟨a0 * as.prod, List.replicate ((m - 1) % e + 1) 1, ?_, ?_, ?_, ?_⟩
    · simp
    · simp only [List.length_replicate]
      have := Nat.mod_lt (m - 1) he
      omega
    · exact Nat.le_of_dvd Fintype.card_pos Group.exponent_dvd_card
    · intro x
      rw [eval_comm, eval_comm, List.prod_replicate, one_pow, mul_one, List.length_replicate]
      congr 1
      have hdiv : m = (m - 1) % e + 1 + e * ((m - 1) / e) := by
        have := Nat.mod_add_div (m - 1) e
        omega
      have hx : x ^ m = x ^ ((m - 1) % e + 1 + e * ((m - 1) / e)) := congrArg (x ^ ·) hdiv
      show x ^ m = _
      rw [hx, pow_add, pow_mul, Monoid.pow_exponent_eq_one, one_pow, mul_one]
  · intro X _ _ b0 bs hlen h
    have h1 := h 1
    rw [eval_comm, one_pow, mul_one] at h1
    have hx : ∀ x : X, x ^ bs.length = 1 := by
      intro x
      have := h x
      rw [eval_comm, h1, one_mul] at this
      exact this
    exact Nat.le_of_dvd hlen (Monoid.exponent_dvd_of_forall_pow_eq_one hx)
  · intro n x
    cases x with
    | r i =>
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r,
        DihedralGroup.one_def]
      congr 1
      ring
    | sr i =>
      simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
        DihedralGroup.one_def]
      congr 1
      ring
