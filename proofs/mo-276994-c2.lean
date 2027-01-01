import OMAStatements.S_mo_276994_c2

open Finset

private theorem bounds (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    2 ^ s.card ≤ ∏ p ∈ s, p ∧
    s.card * (s.card + 1) + 2 * s.card ≤ 2 * (∑ p ∈ s, p) ∧
    (∑ p ∈ s, p) + 1 ≤ (∏ p ∈ s, p) + s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert p s hmax ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, 2 ≤ q := fun q hq => hs q (mem_insert_of_mem hq)
    have hnot : p ∉ s := fun h => lt_irrefl p (hmax p h)
    have hc := card_le_card (show s ⊆ Ico 2 p from
      fun q hq => mem_Ico.mpr ⟨ht q hq, hmax q hq⟩)
    rw [Nat.card_Ico] at hc
    obtain ⟨ha, hb, hd⟩ := ih ht
    rw [card_insert_of_notMem hnot, sum_insert hnot, prod_insert hnot, pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul hp ha
    · have : s.card + 2 ≤ p := by omega
      nlinarith
    · have hpos : 1 ≤ ∏ q ∈ s, q := le_trans (by positivity : 0 < (2 : ℕ) ^ s.card) ha
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (1 : ℤ) ≤ p by omega)) (sub_nonneg.mpr (show (1 : ℤ) ≤ (∏ q ∈ s, q : ℕ) by omega))]

theorem OMA.solution : type_of% @OMA.S_mo_276994_c2.main := by
  intro n hn
  obtain ⟨ha, hb, hc⟩ := bounds n.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hd := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  dsimp
  exact ⟨ha.trans hd, by omega, by omega⟩
