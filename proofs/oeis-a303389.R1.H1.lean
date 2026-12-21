import OMAReductions.R_oeis_a303389_R1

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a303389_R1.H1 := fun n g1 g2 => by
  have T : ∀ b < 20, (List.range' (2 + 10 * b) 10).all (fo fun n =>
      (List.range 20).any fun a => Nat.ble (a * (a + 1) / 2) n && (List.range 20).any fun b => Nat.ble (a * (a + 1) / 2 + b * (b + 1) / 2) n && (List.range 20).any fun c => Nat.ble (a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c) n && (List.range 20).any fun d => Nat.beq (a * (a + 1) / 2 + b * (b + 1) / 2 + 5 ^ c + 5 ^ d) n) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 2) / 10) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.mem_range] at T
  obtain ⟨a, -, ⟨-, ⟨b, -, ⟨-, ⟨c, -, ⟨-, ⟨d, -, c1⟩⟩⟩⟩⟩⟩⟩ := T
  exact ⟨a, b, c, d, c1⟩
