import OMAStatements.S_oeis_a157931_c2

open OMA.S_oeis_a157931_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a157931_c2.main := by
  have oddCase (n : ℕ) (hn : Odd n) : IsSumTwoPrimes n ↔ (n - 2).Prime := by
    constructor
    · rintro ⟨p, q, hp, hq, rfl⟩
      rcases hp.eq_two_or_odd with rfl | op
      · simpa using hq
      rcases hq.eq_two_or_odd with rfl | oq
      · simpa using hp
      exact absurd ((Nat.odd_iff.mpr op).add_odd (Nat.odd_iff.mpr oq)) (Nat.not_even_iff_odd.mpr hn)
    · intro h
      have := h.two_le
      exact ⟨n - 2, 2, h, Nat.prime_two, by omega⟩
  refine ⟨oddCase, fun n => ?_⟩
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨hm, ?_⟩
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl he
    have h := (oddCase n ho).mp hs
    have := h.two_le
    exact Or.inr ⟨n - 2, h, by omega⟩
  · rintro ⟨hm, h⟩
    refine ⟨?_, hm⟩
    rcases h with he | ⟨p, hp, rfl⟩
    · obtain ⟨p, q, hp, hq, rfl⟩ := hm
      rcases hp.eq_two_or_odd with rfl | op
      · exact ⟨q, q, hq, hq, (two_mul q).symm⟩
      rcases hq.eq_two_or_odd with rfl | oq
      · exact ⟨p, p, hp, hp, (mul_two p).symm⟩
      exact absurd he (Nat.not_even_iff_odd.mpr ((Nat.odd_iff.mpr op).mul (Nat.odd_iff.mpr oq)))
    · exact ⟨p, 2, hp, Nat.prime_two, rfl⟩
