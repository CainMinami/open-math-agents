import OMAReductions.R_oeis_a168219_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- One witness m = 2992 > 2991 works for every n in the block: 1 + 10 * 2992 ^ 3 = 267845754881 is prime,
-- certified by kernel trial division up to its square root 517538.

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allN f k && f k

theorem allN_spec (f : ℕ → Bool) (n : ℕ) (h : allN f n = true) (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · exact ih h.1 h'
    · rw [h']; exact h.2

/-- Three-level loop over `t < 10000 * K` (each level at most 100 deep). -/
def allN3 (f : ℕ → Bool) (K : ℕ) : Bool :=
  allN (fun b => allN (fun c => allN (fun i => f (b * 10000 + c * 100 + i)) 100) 100) K

theorem allN3_spec (f : ℕ → Bool) (K : ℕ) (h : allN3 f K = true) (t : ℕ) (ht : t < 10000 * K) :
    f t = true := by
  have h1 := allN_spec _ _ h (t / 10000) (by omega)
  have h2 := allN_spec _ _ h1 (t % 10000 / 100) (by omega)
  have h3 := allN_spec _ _ h2 (t % 100) (by omega)
  have ht' : t / 10000 * 10000 + t % 10000 / 100 * 100 + t % 100 = t := by omega
  simp only [ht'] at h3
  exact h3

theorem prime_of_td (n s K : ℕ) (hn : 2 ≤ n) (hs : n < (s + 1) * (s + 1)) (hK : s ≤ 10000 * K)
    (h : allN3 (fun d => n % (d + 2) != 0) K = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hn, fun m hm hms hdvd => ?_⟩
  have hsq : Nat.sqrt n ≤ s := Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hs)
  have := allN3_spec _ _ h (m - 2) (by omega)
  simp only [bne_iff_ne, ne_eq] at this
  rw [show m - 2 + 2 = m by omega] at this
  exact this (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a168219_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn _
  refine ⟨2992, by omega, ?_⟩
  show (1 + 10 * 2992 ^ 3).Prime
  exact prime_of_td _ 517538 52 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
