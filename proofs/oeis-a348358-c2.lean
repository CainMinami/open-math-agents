import OMAStatements.S_oeis_a348358_c2

namespace OMA.S_oeis_a348358_c2

/-- 取最低位的整块，保留它的原始长度，因而包括可能的前导零。 -/
private theorem split_low {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (h : IsConcatOfSmallerPrimes b p) :
    ∃ q k r : ℕ, q.Prime ∧ 1 ≤ k ∧ 2 ≤ r ∧ q < b ^ k ∧ p = q + b ^ k * r := by
  obtain ⟨L, hd, hall⟩ := h
  cases L with
  | nil =>
    have hz := Nat.ofDigits_digits b p
    rw [← hd] at hz
    exact (hp.ne_zero hz.symm).elim
  | cons B T =>
    obtain ⟨hne, hq, hlt⟩ := hall B (by simp)
    rw [List.flatten_cons] at hd
    have he : p = Nat.ofDigits b B + b ^ B.length * Nat.ofDigits b T.flatten := by
      rw [← Nat.ofDigits_append, hd, Nat.ofDigits_digits]
    refine ⟨Nat.ofDigits b B, B.length, Nat.ofDigits b T.flatten, hq,
      List.length_pos_iff.mpr hne, ?_, ?_, he⟩
    · cases T with
      | nil =>
        simp only [List.flatten_nil, Nat.ofDigits_nil, mul_zero, add_zero] at he
        exact (hlt.ne he.symm).elim
      | cons C U =>
        have hc := (hall C (by simp)).2.1.two_le
        rw [List.flatten_cons, Nat.ofDigits_append]
        exact hc.trans (Nat.le_add_right _ _)
    · apply Nat.ofDigits_lt_base_pow_length hb
      intro x hx
      apply Nat.digits_lt_base hb (m := p)
      rw [← hd]
      exact List.mem_append_left _ hx

private theorem threshold {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (h : IsConcatOfSmallerPrimes b p) : 7 < p := by
  obtain ⟨q, k, r, hq, _, hr, hsmall, he⟩ := split_low hp hb h
  have := hq.two_le
  have := Nat.mul_le_mul_left (b ^ k) hr
  omega

/-- 当 3b > p 时，移去最低块后只能剩下 2，且最低块恰有一位。 -/
private theorem upper_shape {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (h : IsConcatOfSmallerPrimes b p) (hu : p < 3 * b) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ 3 * q < p ∧ (p - q) / 2 = b := by
  obtain ⟨q, k, r, hq, hk, hr, hsmall, he⟩ := split_low hp hb h
  have hpow : b ≤ b ^ k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) hk
  have hr2 : r = 2 := by
    by_contra hn
    have := Nat.mul_le_mul hpow (show 3 ≤ r by omega)
    omega
  subst r
  have hk1 : k = 1 := by
    by_contra hn
    have hsq := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ k by omega)
    rw [pow_two] at hsq
    have := Nat.mul_le_mul_left b hb
    omega
  subst k
  rw [pow_one] at he hsmall
  have := hq.two_le
  have ho := hp.eq_two_or_odd
  exact ⟨q, hq, by omega, by omega, by omega⟩

private theorem upper_bijection (p : ℕ) (hp : p.Prime) :
    Set.BijOn (fun q : ℕ => (p - q) / 2)
      {q : ℕ | q.Prime ∧ 2 < q ∧ 3 * q < p}
      {b : ℕ | 2 ≤ b ∧ IsConcatOfSmallerPrimes b p ∧ p < 3 * b} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q ⟨hq, hq2, hqp⟩
    have hop := hp.eq_two_or_odd
    have hoq := hq.eq_two_or_odd
    let b := (p - q) / 2
    have hqb : q < b := by dsimp [b]; omega
    have h2b : 2 < b := by omega
    have he : p = q + b * 2 := by dsimp [b]; omega
    change 2 ≤ b ∧ IsConcatOfSmallerPrimes b p ∧ p < 3 * b
    refine ⟨by omega, ⟨[[q], [2]], ?_, ?_⟩, by omega⟩
    · rw [he, Nat.digits_add b (by omega) q 2 hqb (Or.inr (by decide)),
        Nat.digits_of_lt b 2 (by decide) h2b]
      rfl
    · intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · simpa only [Nat.ofDigits_singleton] using
          (show [q] ≠ [] ∧ q.Prime ∧ q < p from ⟨by simp, hq, by omega⟩)
      · simpa only [Nat.ofDigits_singleton] using
          (show [2] ≠ [] ∧ Nat.Prime 2 ∧ 2 < p from ⟨by simp, Nat.prime_two, by omega⟩)
  · rintro q ⟨hq, hq2, hqp⟩ r ⟨hr, hr2, hrp⟩ he
    have hoq := hq.eq_two_or_odd
    have hor := hr.eq_two_or_odd
    dsimp at he
    omega
  · rintro b ⟨hb, h, hu⟩
    obtain ⟨q, hq, hq2, hqp, he⟩ := upper_shape hp hb h hu
    exact ⟨q, ⟨hq, hq2, hqp⟩, he⟩

private theorem many_primes (k : ℕ) :
    ∃ (N : ℕ) (Q : Finset ℕ), Q.card = k ∧ ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ 3 * q < N := by
  induction k with
  | zero => exact ⟨0, ∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨N, Q, hc, hs⟩ := ih
    obtain ⟨r, hN, hr⟩ := Nat.exists_infinite_primes (N + 3)
    have hn : r ∉ Q := by
      intro hm
      have := (hs r hm).2.2
      omega
    refine ⟨3 * r + 1, insert r Q, by rw [Finset.card_insert_of_notMem hn, hc], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact ⟨hr, by omega, by omega⟩
    · obtain ⟨hp, h2, hlt⟩ := hs q hm
      exact ⟨hp, h2, by omega⟩

end OMA.S_oeis_a348358_c2

open OMA.S_oeis_a348358_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a348358_c2.main := by
  refine ⟨?_, upper_bijection, ?_⟩
  · intro p hp
    constructor
    · intro h
      have hn : p ≠ 9 := by
        intro he
        subst p
        exact (by decide : ¬ Nat.Prime 9) hp
      have ho := hp.eq_two_or_odd
      have hm := (upper_bijection p hp).mapsTo
        (show 3 ∈ {q : ℕ | q.Prime ∧ 2 < q ∧ 3 * q < p} from
          ⟨Nat.prime_three, by decide, by omega⟩)
      exact ⟨_, hm.1, hm.2.1⟩
    · rintro ⟨b, hb, h⟩
      exact threshold hp hb h
  · intro k
    obtain ⟨N, Q, hc, hs⟩ := many_primes k
    refine ⟨N, ?_⟩
    intro p hN hp
    have H := upper_bijection p hp
    have hsub : ↑Q ⊆ {q : ℕ | q.Prime ∧ 2 < q ∧ 3 * q < p} := by
      intro q hq
      obtain ⟨h, h2, hlt⟩ := hs q hq
      exact ⟨h, h2, hlt.trans_le hN⟩
    refine ⟨Q.image (fun q => (p - q) / 2), ?_, ?_⟩
    · exact (Finset.card_image_of_injOn (H.injOn.mono hsub)).trans hc
    · intro b hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      have hm := H.mapsTo (hsub hq)
      exact ⟨hm.1, hm.2.1⟩
