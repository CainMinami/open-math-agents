import OMAStatements.S_oeis_a327910_c2

open OMA.S_oeis_a327910_c2

private theorem correspondence (n : ℕ) :
    Set.BijOn (decode n) (positions n) (partitions n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨hle, h⟩ := hk
    unfold b at h
    simp only [partitions, Set.mem_ofPred_eq, decode]
    refine ⟨?_, ?_, ⟨k, rfl⟩, ⟨n - k, rfl⟩, by omega⟩ <;>
      split_ifs at h <;> first | assumption | omega
  · intro i _ j _ e
    have h : 2 * i + 1 = 2 * j + 1 := congrArg Prod.fst e
    omega
  · rintro ⟨p, q⟩ hpq
    simp only [partitions, Set.mem_ofPred_eq] at hpq
    obtain ⟨hp, hq, ⟨i, rfl⟩, ⟨j, rfl⟩, hs⟩ := hpq
    have hj : n - i = j := by omega
    exact ⟨i, ⟨by omega, by simp [b, hj, hp, hq]⟩, by simp [decode, hj]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a327910_c2.main := by
  refine ⟨correspondence, ?_, ?_⟩
  · rintro rows m hm ⟨t, ht⟩
    by_cases h : m = 4
    · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
    obtain ⟨k, hk⟩ := rows (t - 1) (by omega)
    obtain ⟨hp, hq, _, _, hs⟩ := (correspondence (t - 1)).mapsTo hk
    exact ⟨_, _, hp, hq, hs.trans (by omega)⟩
  · intro gold n hn
    obtain ⟨p, q, hp, hq, hs⟩ := gold (2 * n + 2) (by omega) ⟨n + 1, by omega⟩
    have oddBoth : Odd p ∧ Odd q := by
      rcases hp.eq_two_or_odd with h | hi <;>
        rcases hq.eq_two_or_odd with g | hj <;> try omega
      exact ⟨⟨p / 2, by omega⟩, ⟨q / 2, by omega⟩⟩
    have h : (p, q) ∈ partitions n := ⟨hp, hq, oddBoth.1, oddBoth.2, hs⟩
    obtain ⟨k, hk, _⟩ := (correspondence n).surjOn h
    exact ⟨k, hk⟩
