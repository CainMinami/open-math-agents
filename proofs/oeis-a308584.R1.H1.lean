import OMAReductions.R_oeis_a308584_R1
import Mathlib
/-! Step H1 of reduction oeis-a308584.R1: every 1 <= n <= 200 is a(a+1)/2 + b(b+1)/2 + 5^c*8^d.
A table of witnesses (a, b, c, d) for n = 1, ..., 200 is checked in the kernel. -/

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a308584_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 100, (List.range' (1 + 2 * b) 2).all (fo fun n =>
      (List.range 20).any fun a => Nat.ble (a * (a + 1) / 2) n && (List.range 20).any fun b => Nat.ble (a * (a + 1) / 2 + b * (b + 1) / 2) n && (List.range 20).any fun c => (List.range 20).any fun d => Nat.beq (a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c * 8 ^ d) n) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 1) / 2) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  obtain ⟨a, -, ⟨-, ⟨b, -, ⟨-, ⟨c, -, ⟨d, -, c1⟩⟩⟩⟩⟩⟩ := T
  exact ⟨a, b, c, d, c1⟩
