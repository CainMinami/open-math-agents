import OMAStatements.S_mo_232308_c2

open Polynomial Finset OMA.S_mo_232308_c2

variable {p : ℕ} [Fact p.Prime]

private theorem moment_eval (P : Polynomial (ZMod p)) :
    moment P = ∑ u : (ZMod p)ˣ, P.eval (u : ZMod p) := by
  unfold moment
  conv_rhs => arg 2; ext u; rw [P.as_sum_range_C_mul_X_pow]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, FiniteField.sum_pow_units, ZMod.card]
  split <;> simp

private theorem recover (f : (ZMod p)ˣ → ℤ)
    (hf : ∀ u, f u = 0 ∨ f u = 1 ∨ f u = -1)
    (h2 : (2 : ZMod p) ≠ 0) :
    (∑ u, f u) =
    let s : ZMod p := ∑ u, (f u : ZMod p)^2
    let t : ZMod p := ∑ u, (f u : ZMod p)
    (((s + t) / 2).val : ℤ) - (((s - t) / 2).val : ℤ) := by
  have small (z : ℤ) : (univ.filter fun u => f u = z).card < p := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    rw [card_univ, Fintype.card_units, ZMod.card]
    exact Nat.sub_lt (Fact.out : p.Prime).pos (by decide)
  have count (z : ℤ) (hz : z = 1 ∨ z = -1) :
      ((∑ u, (f u : ZMod p)^2) + (z : ZMod p) * ∑ u, (f u : ZMod p)) / 2 =
      ((univ.filter fun u => f u = z).card : ZMod p) := by
    rw [div_eq_iff h2, mul_sum, ← sum_add_distrib, ← sum_boole, sum_mul]
    apply sum_congr rfl
    intro u _
    rcases hz with rfl | rfl <;> rcases hf u with h | h | h <;> rw [h] <;> norm_num
  have pos := count 1 (.inl rfl)
  have neg := count (-1) (.inr rfl)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, ← sub_eq_add_neg] at pos neg
  dsimp only
  rw [pos, neg, ZMod.val_natCast_of_lt (small 1), ZMod.val_natCast_of_lt (small (-1)),
    ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  rcases hf u with h | h | h <;> rw [h] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_232308_c2.main := by
  intro p inst hp a b c
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    have h := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    norm_num at h
    intro he
    simp [he] at h
  dsimp only
  simp only [moment_eval, eval_pow, eval_mul, eval_sub, eval_X, eval_ofNat,
    eval_add, eval_C, ← map_mul]
  apply recover _ _ h2 |>.trans
  · simp only [quadraticChar_eq_pow_of_char_ne_two' hc, ZMod.card]
  · intro u
    by_cases h : (u : ZMod p) * ((u : ZMod p) - 4) *
        (a * (u : ZMod p)^2 + b * (u : ZMod p) + c) = 0
    · left
      rw [h, quadraticChar_zero]
    · exact Or.inr (quadraticChar_dichotomy h)
