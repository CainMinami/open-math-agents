import OMAStatements.S_oeis_a302184
import Mathlib

open OMA.S_oeis_a302184 Finset

def W (f : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, x, y => f x y
  | n + 1, x, y => 2 * W f n x y + W f n (x + 1) y + W f n (x - 1) y + W f n x (y + 1) + W f n x (y - 1)

abbrev w := W fun x y => if x = 0 ∧ y = 0 then 1 else 0

theorem S : ∀ n x y, w n (-x) y = w n x y ∧ w n y x = w n x y
  | 0, x, y => by simp [W, and_comm]
  | n + 1, x, y => by
    simp only [W]
    grind [S n x y, S n (x + 1) y, S n (x - 1) y, S n x (y + 1), S n x (y - 1)]

theorem R : ∀ (n : ℕ) x y, (n + 1) * (w n (x - 1) y - w n (x + 1) y) = x * w (n + 1) x y
  | 0, x, y => by
    simp [W]
    grind
  | n + 1, x, y => by
    have a := R n x y
    have b := R n (x + 1) y
    have c := R n (x - 1) y
    have d := R n x (y + 1)
    have e := R n x (y - 1)
    have u n x y : w (n + 1) x y = 2 * w n x y + w n (x + 1) y + w n (x - 1) y + w n x (y + 1) + w n x (y - 1) := rfl
    have f := u n (x - 1) y
    have g := u n (x + 1) y
    simp only [add_sub_cancel_right, sub_add_cancel] at *
    push_cast
    linear_combination 2 * a + b + c + d + e + (n + 1) * (f - g) - x * u (n + 1) x y

theorem Z : ∀ n x y, -1 ≤ x → #{z : Fin n → Fin 6 | (∀ t ≤ n, 0 ≤ x + (pt z t).1) ∧ x + (pt z n).1 = 0 ∧ y + (pt z n).2.1 = 0} = w n x y - w n (x + 2) y
  | 0, x, y, h => by
    simp [pt, W]
    grind
  | n + 1, x, y, h => by
    obtain rfl | h := h.eq_or_lt
    · rw [filter_false_of_mem fun z _ g => by simpa [pt] using g.1 0 (by simp), (S _ 1 y).1]
      simp
    have k (s) (z : Fin n → Fin 6) (t) : pt (Matrix.vecCons s z) (t + 1) = step s + pt z t := by
      simp [pt, Fin.sum_univ_succ]
    have l (s) (z : Fin n → Fin 6) : (∀ t ≤ n + 1, 0 ≤ x + (pt (Matrix.vecCons s z) t).1) ↔ ∀ t ≤ n, 0 ≤ x + (step s).1 + (pt z t).1 := by
      refine ⟨fun g t i => by simpa [k, add_assoc] using g (t + 1) (by lia), fun g t i => ?_⟩
      obtain _ | t := t
      · simp [pt]
        lia
      · simpa [k, add_assoc] using g t (by lia)
    rw [card_filter, ← (Fin.consEquiv fun _ => Fin 6).sum_comp, Fintype.sum_prod_type]
    trans ∑ s, (w n (x + (step s).1) (y + (step s).2.1) - w n (x + (step s).1 + 2) (y + (step s).2.1))
    · push_cast
      refine sum_congr rfl fun s _ => ?_
      rw [← Z n _ _ (by fin_cases s <;> simp [step] <;> lia), card_filter]
      push_cast
      refine sum_congr rfl fun z _ => if_congr ?_ rfl rfl
      change (∀ t ≤ n + 1, 0 ≤ x + (pt (Matrix.vecCons s z) t).1) ∧ x + (pt (Matrix.vecCons s z) (n + 1)).1 = 0 ∧ y + (pt (Matrix.vecCons s z) (n + 1)).2.1 = 0 ↔ _
      rw [l, k]
      simp [add_assoc]
    · simp [Fin.sum_univ_succ, step, W]
      ring_nf

theorem V (n : ℕ) : (w (n + 1) 0 0 : ℚ) = 2 * w n 0 0 + 4 * w n 1 0 ∧ (w (n + 1) 1 0 : ℚ) = 2 * (n + 1) * (w n 0 0 + w n 1 0 + w n 1 1) / (n + 2) ∧ (w (n + 1) 1 1 : ℚ) = 2 * (n + 1) * (2 * w n 1 0 + w n 1 1) / (n + 3) := by
  have a := R n 1 0
  have b := R n 1 1
  have i := (S n 1 0).1
  have j := (S n 1 1).1
  have k := (S n (-1) 0).2
  have l := (S n (-1) 1).2
  have m := (S n 1 0).2
  have o := (S n 1 2).2
  have c : w (n + 1) 0 0 = 2 * w n 0 0 + 4 * w n 1 0 := by
    simp [W]
    linarith
  have d : w (n + 1) 1 0 = 2 * w n 1 0 + w n 2 0 + w n 0 0 + 2 * w n 1 1 := by
    simp [W]
    linarith
  have e : w (n + 1) 1 1 = 2 * w n 1 1 + 2 * w n 2 1 + 2 * w n 1 0 := by
    simp [W]
    linarith
  simp [m] at a b
  refine ⟨mod_cast c, (eq_div_iff (by positivity)).2 ?_, (eq_div_iff (by positivity)).2 ?_⟩
  · norm_cast
    push_cast
    linear_combination (n + 1) * d - a
  · norm_cast
    push_cast
    linear_combination (n + 1) * e - 2 * b

theorem OMA.solution : type_of% @OMA.S_oeis_a302184.main := by
  intro n h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have A n : (a n : ℚ) = w (n + 1) 1 0 / (n + 1) := by
    have r := R n 1 0
    have c := Z n 0 0 (by simp)
    simp at r c
    rw [eq_div_iff (by positivity)]
    norm_cast
    rw [a]
    push_cast
    rw [c]
    linarith
  qify
  simp only [Nat.add_sub_cancel, show n + 3 - 1 = n + 2 by rfl, show n + 3 - 2 = n + 1 by rfl, A, V]
  push_cast
  field_simp
  ring
