import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H2_R1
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
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1.H3 := fun n h1 h2 h => by
  have T : ∀ b < 40, (List.range' (12001 + 100 * b) 100).all (fun n =>
      n % 2 == 0 || t 127 (n - 2) || (List.range 510).any fun r =>
        t 127 r && decide (2 < r) && decide (2 * r < n) && t 127 (n - (r + 1)) && t 127 (2 * (r + 1) + 1)) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 12001) / 100) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at T
  rcases T with (T | T) | ⟨r, -, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩
  · exact absurd (Nat.even_iff.2 T) h
  · exact Or.inl (tp _ _ T)
  · exact Or.inr ⟨r, tp _ _ h3, h4, h5, tp _ _ h6, tp _ _ h7⟩
