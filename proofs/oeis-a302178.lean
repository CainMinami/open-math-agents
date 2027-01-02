import OMAStatements.S_oeis_a302178
import Mathlib

open OMA.S_oeis_a302178 Finset

def W (f : ℤ → ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, x, y, z => f x y z
  | n + 1, x, y, z => W f n (x + 1) y z + W f n (x - 1) y z + W f n x (y + 1) z + W f n x (y - 1) z + W f n x y (z + 1) + W f n x y (z - 1)

abbrev w := W fun x y z => if x = 0 ∧ y = 0 ∧ z = 0 then 1 else 0

theorem S : ∀ n x y z, w n (-x) y z = w n x y z ∧ w n y x z = w n x y z ∧ w n x z y = w n x y z
  | 0, x, y, z => by simp [W]; grind
  | n + 1, x, y, z => by
    simp only [W]
    grind [S n (x + 1) y z, S n (x - 1) y z, S n x (y + 1) z, S n x (y - 1) z, S n x y (z + 1), S n x y (z - 1)]

theorem R : ∀ (n : ℕ) x y z, (n + 1) * (w n (x - 1) y z - w n (x + 1) y z) = x * w (n + 1) x y z
  | 0, x, y, z => by
    simp [W]
    grind
  | n + 1, x, y, z => by
    have a := R n (x + 1) y z
    have b := R n (x - 1) y z
    have u n x y z : w (n + 1) x y z = w n (x + 1) y z + w n (x - 1) y z + w n x (y + 1) z + w n x (y - 1) z + w n x y (z + 1) + w n x y (z - 1) := rfl
    have f := u n (x - 1) y z
    have g := u n (x + 1) y z
    simp only [add_sub_cancel_right, sub_add_cancel] at *
    push_cast
    linear_combination a + b + R n x (y + 1) z + R n x (y - 1) z + R n x y (z + 1) + R n x y (z - 1) + (n + 1) * (f - g) - x * u (n + 1) x y z

theorem V (n : ℕ) : (w (n + 1) 0 0 0 : ℚ) = 6 * w n 1 0 0 ∧ (w (n + 1) 1 0 0 : ℚ) = (n + 1) * (2 * w n 0 0 0 + 4 * w n 1 1 0) / (n + 2) ∧ (w (n + 1) 1 1 0 : ℚ) = (n + 1) * (4 * w n 1 0 0 + 2 * w n 1 1 1) / (n + 3) ∧ (w (n + 1) 1 1 1 : ℚ) = 6 * (n + 1) * w n 1 1 0 / (n + 4) := by
  have i x y z := (S n x y z).1
  have j x y z : w n x (-y) z = w n x y z := by rw [← (S n x (-y) z).2.1, i, (S n x y z).2.1]
  have k x y z : w n x y (-z) = w n x y z := by rw [← (S n x y (-z)).2.2, j, (S n x y z).2.2]
  have u x y z : w (n + 1) x y z = w n (x + 1) y z + w n (x - 1) y z + w n x (y + 1) z + w n x (y - 1) z + w n x y (z + 1) + w n x y (z - 1) := rfl
  have a := R n 1 0 0
  have b := R n 1 1 0
  have c := R n 1 1 1
  have d := u 0 0 0
  have e := u 1 0 0
  have f := u 1 1 0
  have g := u 1 1 1
  simp [i, j, k, (S n 1 0 0).2.1, (S n 0 1 0).2.2, (S n 1 1 0).2.2, (S n 1 0 1).2.1, (S n 2 1 0).2.1, (S n 2 1 1).2.1, (S n 1 2 1).2.2] at a b c d e f g
  refine ⟨?_, (eq_div_iff (by positivity)).2 ?_, (eq_div_iff (by positivity)).2 ?_, (eq_div_iff (by positivity)).2 ?_⟩ <;> norm_cast <;> push_cast
  · linear_combination d
  · linear_combination (n + 1) * e - a
  · linear_combination (n + 1) * f - 2 * b
  · linear_combination (n + 1) * g - 3 * c

theorem Z : ∀ n x y c, -1 ≤ x → -1 ≤ y → #{z : Fin n → Fin 6 | (∀ t ≤ n, 0 ≤ x + (pt z t).1 ∧ 0 ≤ y + (pt z t).2.1) ∧ x + (pt z n).1 = 0 ∧ y + (pt z n).2.1 = 0 ∧ c + (pt z n).2.2 = 0} = w n x y c - w n (x + 2) y c - w n x (y + 2) c + w n (x + 2) (y + 2) c
  | 0, x, y, c, hx, hy => by
    simp [pt, W]
    grind
  | n + 1, x, y, c, hx, hy => by
    obtain rfl | hx := hx.eq_or_lt
    · rw [filter_false_of_mem fun z _ g => by simpa [pt] using g.1 0 (by simp)]
      simp
      grind [S (n + 1) 1 y c, S (n + 1) 1 (y + 2) c]
    obtain rfl | hy := hy.eq_or_lt
    · rw [filter_false_of_mem fun z _ g => by simpa [pt] using g.1 0 (by simp)]
      simp
      grind [S (n + 1) 1 x c, S (n + 1) (-1) x c, S (n + 1) 1 (x + 2) c, S (n + 1) (-1) (x + 2) c]
    have k (s) (z : Fin n → Fin 6) (t) : pt (Matrix.vecCons s z) (t + 1) = step s + pt z t := by
      simp [pt, Fin.sum_univ_succ]
    have l (s) (z : Fin n → Fin 6) : (∀ t ≤ n + 1, 0 ≤ x + (pt (Matrix.vecCons s z) t).1 ∧ 0 ≤ y + (pt (Matrix.vecCons s z) t).2.1) ↔ ∀ t ≤ n, 0 ≤ x + (step s).1 + (pt z t).1 ∧ 0 ≤ y + (step s).2.1 + (pt z t).2.1 := by
      refine ⟨fun g t i => by simpa [k, add_assoc] using g (t + 1) (by lia), fun g t i => ?_⟩
      obtain _ | t := t
      · simp [pt]
        lia
      · simpa [k, add_assoc] using g t (by lia)
    rw [card_filter, ← (Fin.consEquiv fun _ => Fin 6).sum_comp, Fintype.sum_prod_type]
    trans ∑ s, (w n (x + (step s).1) (y + (step s).2.1) (c + (step s).2.2) - w n ((x + (step s).1) + 2) (y + (step s).2.1) (c + (step s).2.2) - w n (x + (step s).1) ((y + (step s).2.1) + 2) (c + (step s).2.2) + w n ((x + (step s).1) + 2) ((y + (step s).2.1) + 2) (c + (step s).2.2))
    · push_cast
      refine sum_congr rfl fun s _ => ?_
      rw [← Z n _ _ _ (by fin_cases s <;> simp [step] <;> lia) (by fin_cases s <;> simp [step] <;> lia), card_filter]
      push_cast
      refine sum_congr rfl fun z _ => if_congr ?_ rfl rfl
      change (∀ t ≤ n + 1, 0 ≤ x + (pt (Matrix.vecCons s z) t).1 ∧ 0 ≤ y + (pt (Matrix.vecCons s z) t).2.1) ∧ x + (pt (Matrix.vecCons s z) (n + 1)).1 = 0 ∧ y + (pt (Matrix.vecCons s z) (n + 1)).2.1 = 0 ∧ c + (pt (Matrix.vecCons s z) (n + 1)).2.2 = 0 ↔ _
      rw [l, k]
      simp [add_assoc]
    · simp [Fin.sum_univ_succ, step, W]
      ring_nf

theorem OMA.solution : type_of% @OMA.S_oeis_a302178.main := by
  intro n h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have A n : (a n : ℚ) = w (2 * n + 2) 1 1 0 / ((2 * n + 1) * (2 * n + 2)) := by
    have c := Z (2 * n) 0 0 0 (by simp) (by simp)
    have p := R (2 * n) 1 0 0
    have q := R (2 * n) 1 2 0
    have r := R (2 * n + 1) 1 1 0
    simp [(S (2 * n + 1) 1 0 0).2.1, (S (2 * n + 1) 1 2 0).2.1] at *
    rw [eq_div_iff (by positivity)]
    norm_cast
    rw [a]
    simp only [Prod.ext_iff]
    push_cast
    simp
    rw [c]
    linear_combination r + (2 * n + 2) * (p - q)
  qify
  simp only [show n + 3 - 1 = n + 2 by rfl, show n + 3 - 2 = n + 1 by rfl, show n + 3 - 3 = n + 0 by rfl, show 2 * (n + 3) + 2 = 2 * n + 7 + 1 by ring, show 2 * (n + 2) + 2 = 2 * n + 5 + 1 by ring, show 2 * (n + 1) + 2 = 2 * n + 3 + 1 by ring, A, V]
  push_cast
  field_simp
  ring
