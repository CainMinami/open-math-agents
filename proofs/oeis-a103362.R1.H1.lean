import OMAReductions.R_oeis_a103362_R1

open OMA.S_oeis_a103362

private lemma nfr2 : ¬ IsFullReptendPrime 2 := by
  rintro ⟨_, hcop, _⟩; revert hcop; decide

private lemma nfr3 : ¬ IsFullReptendPrime 3 := by
  rintro ⟨_, _, hord⟩
  have h1 : (10 : ZMod 3) = 1 := by decide
  rw [h1, orderOf_one] at hord
  omega

private lemma nfr5 : ¬ IsFullReptendPrime 5 := by
  rintro ⟨_, hcop, _⟩; revert hcop; decide

private lemma fr7 : IsFullReptendPrime 7 := by
  refine ⟨by norm_num, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (by decide) (fun q hqp hqd => ?_)
  have hle : q ≤ 6 := Nat.le_of_dvd (by omega) hqd
  have hge := hqp.two_le
  have hc : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · norm_num at hqp
  · norm_num at hqd
  · norm_num at hqp

theorem OMA.solution : OMA.R_oeis_a103362_R1.H1 := by
  have hfrc : fullReptendCount 10 = 1 := by
    classical
    unfold fullReptendCount
    have hset : (Finset.range 10).filter IsFullReptendPrime = {7} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt, hfr⟩
        have hp := hfr.1
        have hge2 := hp.two_le
        have hc : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hfr nfr2
        · exact absurd hfr nfr3
        · norm_num at hp
        · exact absurd hfr nfr5
        · norm_num at hp
        · rfl
        · norm_num at hp
        · norm_num at hp
      · rintro rfl; exact ⟨by omega, fr7⟩
    rw [hset, Finset.card_singleton]
  have hpcl : primeCountLt 10 = 4 := by
    classical
    unfold primeCountLt
    have hset : (Finset.range 10).filter Nat.Prime = {2, 3, 5, 7} := by decide
    rw [hset]; decide
  exact ⟨⟨nfr2, nfr3, nfr5, fr7⟩, ⟨hfrc, hpcl⟩, fun h2 => (Filter.tendsto_add_atTop_iff_nat 2).mp h2⟩
