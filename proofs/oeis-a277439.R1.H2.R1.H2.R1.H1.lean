import OMAReductions.R_oeis_a277439_R1_H2_R1_H2_R1

/-! For every `n` in `3..12` one of the three hypotheses fails, so the leaf holds vacuously:
the prime-factor bound fails at `n = 3, 5, 7, 8, 9, 11`, no split `k * p` exists at the twin
centres `n = 4, 6, 12`, and the `(m, K, q)` witness cannot exist at `n = 10`. -/

private lemma no_split {N k p : ℕ} (hN : N.Prime) (hk : 1 < k) (hp : p.Prime)
    (e : N = k * p) : False := by
  rw [e, Nat.prime_mul_iff] at hN
  rcases hN with ⟨_, h⟩ | ⟨_, h⟩
  · exact hp.ne_one h
  · omega

theorem OMA.solution : OMA.R_oeis_a277439_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h1 h2 h3
  interval_cases n
  · exact absurd (h1 4 2 (by norm_num) (by norm_num) Nat.prime_two (by norm_num)) (by norm_num)
  · obtain ⟨k, p, hk, hp, hor, _⟩ := h2
    rcases hor with e | e
    · exact (no_split (N := 3) (by norm_num) hk hp (by omega)).elim
    · exact (no_split (N := 5) (by norm_num) hk hp (by omega)).elim
  · exact absurd (h1 6 3 (by norm_num) (by norm_num) Nat.prime_three (by norm_num)) (by norm_num)
  · obtain ⟨k, p, hk, hp, hor, _⟩ := h2
    rcases hor with e | e
    · exact (no_split (N := 5) (by norm_num) hk hp (by omega)).elim
    · exact (no_split (N := 7) (by norm_num) hk hp (by omega)).elim
  · exact absurd (h1 6 3 (by norm_num) (by norm_num) Nat.prime_three (by norm_num)) (by norm_num)
  · exact absurd (h1 9 3 (by norm_num) (by norm_num) Nat.prime_three (by norm_num)) (by norm_num)
  · exact absurd (h1 10 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · obtain ⟨m, K, q, hm, _, hK, hq3, hqK, hqm, _⟩ :=
      h3 3 3 (by norm_num) Nat.prime_three (by norm_num) (by norm_num)
    have hm' : m = 11 := by omega
    subst hm'
    have hq : q ≤ 11 := Nat.le_of_dvd (by norm_num) hqm
    interval_cases q <;> omega
  · exact absurd (h1 10 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · obtain ⟨k, p, hk, hp, hor, _⟩ := h2
    rcases hor with e | e
    · exact (no_split (N := 11) (by norm_num) hk hp (by omega)).elim
    · exact (no_split (N := 13) (by norm_num) hk hp (by omega)).elim
