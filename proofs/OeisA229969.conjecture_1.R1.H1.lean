import OMAReductions.R_OeisA229969_conjecture_1_R1
import Mathlib

def t (F B : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => Nat.blt 0 k && Nat.blt k.succ ((B + 1) ^ 2) &&
    Nat.beq (Nat.gcd k.succ (bif Nat.blt k B then k.factorial else F)) 1

theorem tp (B m : ℕ) (h : t B.factorial B m = true) : m.Prime := by
  cases m with
  | zero => exact absurd h (by simp [t])
  | succ k =>
    simp only [t, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.succ_eq_add_one] at h
    obtain ⟨⟨h1, h2⟩, g⟩ := h
    have := Nat.sqrt_lt'.2 h2
    have := Nat.sqrt_lt_self (show 1 < k + 1 by omega)
    refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun d d2 hd hdv => ?_⟩
    have e : ∃ j, d ≤ j ∧ Nat.gcd (k + 1) j.factorial = 1 := by
      cases q : Nat.blt k B <;> rw [q] at g
      · exact ⟨B, by omega, g⟩
      · exact ⟨k, by omega, g⟩
    obtain ⟨j, hj, g⟩ := e
    have := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) hj)
    rw [g, Nat.dvd_one] at this
    omega

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_1_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 79, fo (fun F => (List.range' (6 + 38 * b) 38).all (fo fun n =>
      (List.range 493).any fun i => Nat.ble (1 + i) (n / 3) && t F 1577 (2 * (1 + i) - 1) && (List.range 493).any fun j => Nat.ble (1 + i + j) ((n - (1 + i)) / 2) && t F 1577 (2 * (1 + i + j) - 1) && t F 1577 (2 * (n - (1 + i) - (1 + i + j)) - 1) && t F 1577 (2 * (1 + i) * (1 + i + j) - 1) && t F 1577 (2 * (1 + i) * (n - (1 + i) - (1 + i + j)) - 1) && t F 1577 (2 * (1 + i + j) * (n - (1 + i) - (1 + i + j)) - 1))) (Nat.factorial 1577) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((n - 6) / 38) (by omega))) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, List.mem_range] at T
  obtain ⟨i, -, ⟨⟨c2, c5⟩, ⟨j, -, ⟨⟨⟨⟨⟨c4, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩⟩⟩⟩ := T
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1 + i, Finset.mem_Icc.2 ⟨by omega, c2⟩, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1 + i + j, Finset.mem_Icc.2 ⟨by omega, c4⟩, Nat.one_pos.trans_le (if_pos (And.intro (tp _ _ c5) (And.intro (tp _ _ c6) (And.intro (tp _ _ c7) (And.intro (tp _ _ c8) (And.intro (tp _ _ c9) (tp _ _ c10))))))).ge⟩⟩
