import OMAReductions.R_oeis_a234200_R1_H2_R1_H2_R1

/-!
Proof written by Claude Code (Claude Opus) agents.

Kernel-checked witness table: for each `303 < n ≤ 606` the table gives `k` with
`k * σ(n - k) ± 1` both prime. Primality is checked by trial division (`ip`), proved equal to
`Nat.Prime` below `240 ^ 2`; all values `k * σ(n - k) + 1` are at most `55441`.
-/

namespace OMA.A234200Window

open ArithmeticFunction

/-- Trial division by every `m < 240`; correct below `240 ^ 2 = 57600`. -/
def ip (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 240).all (fun m => decide (m < 2) || decide (q < m * m) || q % m != 0)

theorem ip_iff {q : ℕ} (hq : q < 57600) : ip q = true ↔ q.Prime := by
  unfold ip
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  simp only [List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hsq : m * m ≤ q := Nat.le_sqrt.mp hms
    have h240 : m < 240 := by nlinarith
    rcases h m h240 with (h1 | h1) | h1
    · omega
    · exact absurd hsq (Nat.not_le.mpr h1)
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun m _ => ?_⟩
    by_cases a : m < 2
    · exact Or.inl (Or.inl a)
    by_cases b : q < m * m
    · exact Or.inl (Or.inr b)
    refine Or.inr (fun hmod => ?_)
    rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h | h
    · omega
    · subst h
      nlinarith [hp.two_le]

/-- Witnesses: entry `i` is a valid `k` for `n = 304 + i`. -/
def WL : List ℕ := [
  7, 12, 13, 6, 11, 4, 9, 13, 1, 5, 20, 54, 4, 6, 3, 7, 5, 9, 1, 11, 2, 12, 31, 6,
  3, 11, 3, 18, 3, 3, 32, 13, 3, 20, 6, 12, 12, 7, 10, 3, 3, 1, 2, 1, 1, 5, 4, 19,
  2, 6, 30, 3, 1, 6, 13, 2, 14, 3, 2, 10, 2, 5, 10, 5, 2, 7, 2, 2, 1, 17, 5, 3,
  7, 6, 1, 17, 5, 12, 15, 5, 2, 1, 3, 2, 40, 5, 7, 11, 1, 17, 5, 6, 7, 1, 13, 1,
  12, 7, 6, 5, 15, 4, 2, 2, 16, 6, 14, 10, 3, 3, 57, 7, 2, 1, 13, 15, 1, 7, 2, 6,
  11, 1, 2, 8, 5, 3, 3, 3, 1, 4, 4, 12, 3, 6, 10, 3, 20, 9, 3, 2, 7, 3, 21, 7,
  1, 9, 4, 5, 5, 19, 19, 8, 24, 33, 6, 4, 4, 7, 1, 1, 13, 22, 5, 3, 34, 5, 9, 3,
  5, 3, 18, 26, 12, 4, 15, 5, 12, 14, 10, 10, 2, 5, 7, 1, 73, 10, 9, 3, 6, 5, 29, 3,
  3, 2, 4, 2, 12, 1, 7, 8, 19, 3, 2, 14, 30, 3, 7, 2, 2, 30, 5, 55, 4, 18, 3, 2,
  5, 7, 1, 48, 2, 4, 6, 5, 40, 1, 4, 9, 10, 15, 3, 3, 17, 1, 30, 1, 2, 5, 2, 5,
  13, 44, 1, 2, 2, 21, 2, 13, 1, 8, 17, 7, 2, 15, 27, 8, 10, 1, 5, 27, 3, 9, 2, 5,
  16, 25, 1, 5, 7, 10, 15, 3, 13, 2, 21, 7, 11, 21, 37, 6, 20, 3, 1, 1, 20, 7, 4, 3,
  19, 6, 11, 4, 10, 1, 3, 9, 1, 13, 6, 6, 2, 3, 6]

/-- The witness for `n`. -/
def W (n : ℕ) : ℕ := WL.getD (n - 304) 0

theorem chk : ∀ n < 607, 303 < n →
    (decide (0 < W n) && decide (W n < n) &&
      decide (W n * sigma 1 (n - W n) + 1 < 57600) &&
      ip (W n * sigma 1 (n - W n) - 1) && ip (W n * sigma 1 (n - W n) + 1)) = true := by
  decide +kernel

end OMA.A234200Window

open OMA.A234200Window in
theorem OMA.solution : OMA.R_oeis_a234200_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  have h := chk n (by omega) hlo
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨W n, h0, h1, (ip_iff (by omega)).1 h3, (ip_iff h2).1 h4⟩

