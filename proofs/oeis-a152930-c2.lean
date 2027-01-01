import OMAStatements.S_oeis_a152930_c2

open OMA.S_oeis_a152930_c2 PowerSeries

private theorem finC (n : ℕ) (l : Bool) : Finite (Covers n l) := by
  induction n generalizing l with
  | zero => rw [Covers]; infer_instance
  | succ n ih =>
    rw [Covers]
    have := ih false
    have := ih true
    infer_instance

private noncomputable def count (n : ℕ) (l : Bool) : ℤ := Nat.card (Covers n l)

private theorem step (n : ℕ) (l : Bool) :
    count (n+1) l = ((block l false).card : ℤ) * count n false +
      ((block l true).card : ℤ) * count n true := by
  have := finC n false
  have := finC n true
  unfold count
  rw [Covers, Nat.card_sum, Nat.card_prod, Nat.card_prod]
  simp

private theorem leftStep (n : ℕ) :
    count (n+1) false = 8 * count n false + 15 * count n true := by
  rw [step, show (block false false).card = 8 by decide,
    show (block false true).card = 15 by decide]
  norm_num

private theorem rightStep (n : ℕ) :
    count (n+1) true = 9 * count n false + 17 * count n true := by
  rw [step, show (block true false).card = 9 by decide,
    show (block true true).card = 17 by decide]
  norm_num

private theorem recA (n : ℕ) : a (n+3) = 25 * a (n+2) - a (n+1) := by
  change count (n+2) false = 25 * count (n+1) false - count n false
  rw [leftStep (n+1), leftStep n, rightStep n]
  ring

private theorem initA : a 1 = 7 ∧ a 2 = 176 := by
  change count 0 false = 7 ∧ count 1 false = 176
  rw [leftStep 0]
  unfold count
  rw [Covers, Covers]
  simp [show (lastSquare false).card = 7 by decide,
    show (lastSquare true).card = 8 by decide]

theorem OMA.solution : type_of% @OMA.S_oeis_a152930_c2.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 3 k]
    exact recA k
  · rw [mul_add, mul_sub, mul_one, ← mul_assoc, mul_add X, mul_comm X (7 : PowerSeries ℤ),
        ← sq X]
    have h (m : ℕ) : coeff m (PowerSeries.mk a * 25) = a m * 25 := by
      rw [← map_ofNat (C (R := ℤ)) 25, coeff_mul_C, coeff_mk]
    rw [← map_ofNat (C (R := ℤ)) 7]
    ext n
    match n with
    | 0 => simp [a]
    | 1 => rw [sq, ← mul_assoc (PowerSeries.mk a) X X]; norm_num [coeff_X_pow, h, initA.1, show a 0 = 0 by rfl]
           rw [← map_ofNat (C (R := ℤ)) 7, constantCoeff_C]
    | n+2 =>
      rw [map_add, map_sub, coeff_mk, coeff_succ_mul_X, h, coeff_mul_X_pow,
        coeff_mk, map_add, coeff_succ_mul_X, coeff_X_pow, coeff_C]
      cases n with
      | zero => norm_num [initA.1, initA.2, show a 0 = 0 by rfl]
      | succ k => simp [recA k] <;> ring
