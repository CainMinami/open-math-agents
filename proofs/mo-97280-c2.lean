import OMAStatements.S_mo_97280_c2
import Mathlib

open OMA.S_mo_97280_c2

namespace W3c97280

theorem f_odd (x : ℕ) (hx : Odd x) : f x 2 = some 0 := by
  unfold f
  rw [Nat.digits_def' (by norm_num) hx.pos, Nat.odd_iff.mp hx, List.findIdx?_cons]
  rfl

theorem f_two_mul (x : ℕ) (hx : 0 < x) : f (2 * x) 2 = (f x 2).map (· + 1) := by
  unfold f
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (by norm_num), List.findIdx?_cons]
  rfl

theorem f_pow_mul (i y : ℕ) (hy : Odd y) : f (2 ^ i * y) 2 = some i := by
  induction i with
  | zero => simpa using f_odd y hy
  | succ i ih =>
    rw [pow_succ, mul_comm (2 ^ i) 2, mul_assoc,
      f_two_mul _ (Nat.mul_pos (by positivity) hy.pos), ih]
    rfl

end W3c97280

theorem OMA.solution : type_of% @OMA.S_mo_97280_c2.main := by
  intro m hm
  refine ⟨by simpa using W3c97280.f_pow_mul m 1 odd_one, ?_⟩
  intro h hh hform
  rcases hform with rfl | ⟨i, rfl⟩
  · refine ⟨2 ^ m, Nat.one_le_two_pow, le_rfl, ?_⟩
    rw [Nat.sub_self]
    rfl
  · have hi : i < m - 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hh
    refine ⟨2 ^ i, Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (by omega), ?_⟩
    have hodd : Odd (2 ^ (m - i) - 1) :=
      Nat.Even.sub_odd Nat.one_le_two_pow
        ((Nat.even_pow).mpr ⟨even_two, by omega⟩) odd_one
    have heq : 2 ^ m - 2 ^ i = 2 ^ i * (2 ^ (m - i) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [heq, W3c97280.f_pow_mul i _ hodd]
    rfl
