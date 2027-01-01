import OMAStatements.S_oeis_a114698_c2
open OMA.S_oeis_a114698_c2 Matrix PowerSeries

namespace TraceCalc
variable {n : ℕ}

def d (i : Fin n) : ℚ := if i.val + 1 < n then 2 else 1

def B (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    d i * (if i = j then 1 else 0) -
    (if h : 0 < i.val then (if (⟨i.val - 1, by omega⟩ : Fin n) = j then 1 else 0) else 0) -
    (if h : i.val + 1 < n then (if (⟨i.val + 1, h⟩ : Fin n) = j then 1 else 0) else 0)

lemma row (C : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    (B n * C) i j = d i * C i j -
      (if h : 0 < i.val then C ⟨i.val - 1, by omega⟩ j else 0) -
      (if h : i.val + 1 < n then C ⟨i.val + 1, h⟩ j else 0) := by
  by_cases hp : 0 < i.val <;> by_cases hs : i.val + 1 < n <;>
    simp [Matrix.mul_apply, B, hp, hs, sub_mul, Finset.sum_sub_distrib,
      ite_mul, mul_ite]

lemma left (n : ℕ) : B n * M n = 1 := by
  ext i j
  rw [row, Matrix.one_apply]
  simp only [M, Matrix.of_apply, d, Fin.ext_iff, min_def]
  split_ifs <;> rw [sub_sub, sub_eq_iff_eq_add] <;> norm_cast <;> omega

lemma entry (i j : Fin n) : B n i j =
    if i.val = j.val then d i else
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  simp only [B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | omega | ring

lemma sq (i : Fin n) : (B n * B n) i i =
    d i ^ 2 + (if 0 < i.val then 1 else 0) + (if i.val + 1 < n then 1 else 0) := by
  rw [row]
  simp only [entry, if_true, or_true]
  split_ifs <;> first | omega | ring

lemma near (i j : Fin n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (B n * B n) i j = -(d i + d j) := by
  rw [row]
  simp only [entry, d]
  split_ifs <;> first | omega | norm_num

lemma cube (k : ℕ) (i : Fin (k + 2)) :
    (B (k + 2) ^ 3) i i = 20 -
      (if (0 : Fin (k+2)) = i then 6 else 0) -
      (if (⟨k, by omega⟩ : Fin (k+2)) = i then 1 else 0) -
      (if Fin.last (k+1) = i then 15 else 0) := by
  rw [pow_succ', pow_two, row, sq]
  split_ifs
  all_goals
    repeat' first | omega | rw [near]
  all_goals
    simp only [d, Fin.ext_iff, Fin.val_zero, Fin.val_last, or_true] at *
  all_goals first | omega | (split_ifs <;> first | omega | norm_num)

lemma formula (k : ℕ) : a (k+1) = 20 * ((k+1 : ℕ) : ℚ) - 2 := by
  unfold a
  rw [Matrix.inv_eq_left_inv (left (k+2)), Matrix.trace]
  simp [Matrix.diag_apply, cube, Finset.sum_sub_distrib]
  ring

lemma initial : a 0 = 1 := by
  unfold a
  rw [Matrix.inv_eq_left_inv (left 1), Matrix.trace, pow_succ', pow_two]
  simp [Matrix.diag_apply, Matrix.mul_apply, B, d]

lemma gf : PowerSeries.mk a * (1 - X) ^ 2 = 1 + 16 * X + 3 * X ^ 2 := by
  let f := PowerSeries.mk a
  have shift (p : PowerSeries ℚ) (m : ℕ) :
      coeff m (p * X) = if 1 ≤ m then coeff (m - 1) p else 0 := by
    simpa using coeff_mul_X_pow' p 1 m
  rw [show f * (1 - X) ^ 2 = f - (f * X + f * X) + f * X ^ 2 by ring,
      show (16 : PowerSeries ℚ) = PowerSeries.C 16 by simp only [map_ofNat],
      show (3 : PowerSeries ℚ) = PowerSeries.C 3 by simp only [map_ofNat]]
  ext m
  simp only [map_add, map_sub, shift, coeff_mul_X_pow', coeff_one, coeff_C, f, coeff_mk]
  match m with
  | 0 | 1 | 2 => norm_num [initial, formula]
  | k + 3 =>
    simp [formula, show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega]
    ring

end TraceCalc

open TraceCalc

theorem OMA.solution : type_of% @OMA.S_oeis_a114698_c2.main := by
  refine ⟨initial, ?_, ?_, gf, ?_⟩
  · norm_num [formula]
  · rintro (_ | k) hk
    · omega
    · exact formula k
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    cases k with
    | zero => norm_num [formula, initial]
    | succ k =>
      simp [formula]
      ring
