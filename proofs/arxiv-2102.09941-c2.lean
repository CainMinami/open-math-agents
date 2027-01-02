import OMAStatements.S_arxiv_2102_09941_c2

open OMA.S_arxiv_2102_09941_c2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09941_c2.main := by
  have oddOne : Odd (1 : ℕ) := ⟨0, rfl⟩
  have oddThree : Odd (3 : ℕ) := ⟨1, rfl⟩
  have first (n : ℕ) (h : OddDiv n) : n ∣ divisorSum n :=
    h 1 (by decide) oddOne
  have third (n : ℕ) (h : OddDiv n) : n ∣ divisorSum^[3] n :=
    h 3 (by decide) oddThree
  refine ⟨⟨by decide, fun h => (by decide : ¬ 6 ∣ divisorSum^[3] 6) (third 6 h)⟩, ?_, ?_⟩
  · intro p a hp ha
    have step (b : ℕ) : (∑ i ∈ Finset.range (b + 1), p ^ i) % p = 1 := by
      induction b with
      | zero => simp [Nat.mod_eq_of_lt hp.one_lt]
      | succ b ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_succ]
        simp [Nat.mul_mod, Nat.mod_eq_of_lt hp.one_lt]
    have hsum : divisorSum (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
      unfold divisorSum
      rw [Nat.divisors_prime_pow hp]
      rw [Finset.sum_map]
      rfl
    have nd : ¬ p ^ a ∣ divisorSum (p ^ a) := by
      intro h
      have hm : divisorSum (p ^ a) % p = 0 :=
        Nat.mod_eq_zero_of_dvd ((dvd_pow_self p (by omega : a ≠ 0)).trans h)
      rw [hsum, step] at hm
      contradiction
    exact ⟨nd, fun h => nd (first _ h)⟩
  · have checked (n : Fin 130) :
        ¬ (n : ℕ) ∣ divisorSum n ∨ ¬ (n : ℕ) ∣ divisorSum^[3] n ∨ (n : ℕ) < 2 := by
      revert n
      decide
    intro n hlo hhi h
    rcases checked ⟨n, hhi⟩ with h₁ | h₃ | hsmall
    · exact h₁ (first n h)
    · exact h₃ (third n h)
    · exact (Nat.not_lt_of_ge hlo) hsmall
