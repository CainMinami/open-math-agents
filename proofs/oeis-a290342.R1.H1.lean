import OMAReductions.R_oeis_a290342_R1
import Mathlib

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

def s1 (n r : ℕ) : ℕ := (r + n / r) / 2

def sr (n : ℕ) : ℕ := s1 n (s1 n (s1 n (s1 n (s1 n (s1 n (s1 n 15))))))

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a290342_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 1, (List.range' (3 + 198 * b) 198).all (fo fun n =>
      (List.range 19).any fun i => Nat.ble (2 * (1 + i) ^ 2) n && (List.range 19).any fun j => Nat.ble (2 * (1 + i) ^ 2 + (1 + j) * (1 + j + 1) / 2) n && Nat.beq ((sr (n - (2 * (1 + i) ^ 2 + (1 + j) * (1 + j + 1) / 2))) ^ 2 + 2 * (1 + i) ^ 2 + (1 + j) * (1 + j + 1) / 2) n) = true := by
    intro b hb
    interval_cases b
    decide +kernel
  have T := List.all_eq_true.1 (T ((n - 3) / 198) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  obtain ⟨i, -, ⟨-, ⟨j, -, ⟨-, c3⟩⟩⟩⟩ := T
  exact ⟨sr (n - (2 * (1 + i) ^ 2 + (1 + j) * (1 + j + 1) / 2)), 1 + i, 1 + j, by omega, by omega, c3⟩
