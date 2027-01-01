import OMAReductions.R_mo_332255_R1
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
theorem OMA.solution : OMA.R_mo_332255_R1.H1 := fun p hp h1 h2 => by
  have T : ∀ b < 30, (List.range' (6 + 500 * b) 500).all (fun p =>
      (List.range' 2 121).any (fun d => p % d == 0 && decide (d < p)) ||
        (List.range 50).any fun m => decide (m ^ 2 < p) && t 123 ((m ^ 2) ^ (p - 2) % p) &&
          (m ^ 2) ^ (p - 2) % p * m ^ 2 % p == 1) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((p - 6) / 500) (by omega)) p
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range, List.mem_range'_1] at T
  rcases T with ⟨d, ⟨h3, -⟩, h4, h5⟩ | ⟨m, -, ⟨h3, h4⟩, h5⟩
  · have := (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h4)
    omega
  · exact ⟨_, m, tp _ _ h4, Nat.mod_lt _ (by omega), h3,
      h5.trans (Nat.mod_eq_of_lt (by omega : 1 < p)).symm⟩
