import OMAReductions.R_oeis_a090967_R1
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
theorem OMA.solution : OMA.R_oeis_a090967_R1.H1 := fun n h1 h2 => by
  have T : ∀ b < 100, (List.range' (2 + 100 * b) 100).all (fun n =>
      (List.range 200).any fun p => t 141 p && t 141 (2 * n - p)) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 (T ((n - 2) / 100) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [List.any_eq_true, Bool.and_eq_true] at T
  obtain ⟨p, -, hp, hq⟩ := T
  have := (tp _ _ hq).pos
  exact ⟨p, 2 * n - p, tp _ _ hp, tp _ _ hq, by omega⟩
