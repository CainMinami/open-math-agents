import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

def t (B m : ℕ) : Bool :=
  decide (1 < m) && decide (m < (B + 1) ^ 2) && Nat.gcd m (min (m - 1) B).factorial == 1

theorem tp (B m : ℕ) (h : t B m = true) : m.Prime := by
  simp only [t, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, g⟩ := h
  exact Nat.prime_def_le_sqrt.2 ⟨h1, fun d d2 hd hdv => by
    have := Nat.sqrt_lt'.2 h2
    have := Nat.sqrt_lt_self h1
    have := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) (by omega : d ≤ min (m - 1) B))
    rw [g, Nat.dvd_one] at this
    omega⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H3 := fun n h1 h2 h => by
  have T : ∀ b < 8, (List.range' (12001 + 500 * b) 500).all (fun n =>
      n % 2 == 0 || (List.range 511).any fun d =>
        decide (2 * d < n) && t 127 (n - d) && t 127 (2 * d + 1) &&
          ((List.range 14).any (fun j => d == 2 ^ j) || decide (3 ≤ d - 1) && t 127 (d - 1))) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 12001) / 500) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at T
  rcases T with T | ⟨d, -, ⟨⟨h3, h4⟩, h5⟩, h6⟩
  · exact absurd (Nat.odd_iff.1 h) (by omega)
  · exact ⟨d, h3, tp _ _ h4, tp _ _ h5,
      h6.imp (fun ⟨j, _, e⟩ => ⟨j, e⟩) fun ⟨a, b⟩ => ⟨a, tp _ _ b⟩⟩
