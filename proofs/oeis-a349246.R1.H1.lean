import OMAReductions.R_oeis_a349246_R1
import Mathlib
/-! Step H1 of reduction oeis-a349246.R1: every n <= 200 is w^8 + x^4 + 2y^4 + 4z^4 + t(t+1).
A table gives (w, x, y, z, t) for each n = 0..200, checked in the kernel. -/

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a349246_R1.H1 := fun n g1 => by
  have T : ∀ b < 2, (List.range' (0 + 101 * b) 101).all (fo fun n =>
      (List.range 14).any fun w => Nat.ble (w ^ 8) n && (List.range 14).any fun x => Nat.ble (w ^ 8 + x ^ 4) n && (List.range 14).any fun y => Nat.ble (w ^ 8 + x ^ 4 + 2 * y ^ 4) n && (List.range 14).any fun z => Nat.ble (w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4) n && (List.range 14).any fun t => Nat.beq (w ^ 8 + x ^ 4 + 2 * y ^ 4 + 4 * z ^ 4 + t * (t + 1)) n) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 0) / 101) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  obtain ⟨w, -, ⟨-, ⟨x, -, ⟨-, ⟨y, -, ⟨-, ⟨z, -, ⟨-, ⟨t, -, c1⟩⟩⟩⟩⟩⟩⟩⟩⟩ := T
  exact ⟨w, x, y, z, t, c1⟩
