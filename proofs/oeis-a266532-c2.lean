import OMAStatements.S_oeis_a266532_c2

namespace OMA.S_oeis_a266532_c2

private theorem odd_card (i : ℕ) :
    (supportBits (2*i+1)).card = (supportBits i).card + 1 := by
  rw [supportBits, dif_neg (by omega)]
  have hd : (2*i+1)/2 = i := by omega
  have hm : (2*i+1)%2 = 1 := by omega
  simp [hd, hm, Finset.card_insert_of_notMem]

private theorem pairs (n : ℕ) :
    a267700 n = ∑ i ∈ Finset.range (n+1), (2 ^ (supportBits i).card - 1 : ℕ) := by
  unfold a267700
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]

private theorem totals (n : ℕ) :
    a159912 (n+1) = 2 * a267700 n + (n+1) ∧
    a160720 (n+1) = 1 + 4 * a267700 n := by
  induction n with
  | zero =>
    have hz : supportBits 0 = ∅ := by rw [supportBits, dif_pos rfl]
    simp [a159912, pairs, odd_card, hz, a160720]
  | succ n ih =>
    have step : a267700 (n+1) = a267700 n + (2 ^ (supportBits (n+1)).card - 1) := by
      rw [pairs, pairs, Finset.sum_range_succ]
    have inc : a159912 (n+1+1) = a159912 (n+1) +
        (2 ^ ((supportBits (n+1)).card + 1) - 1) := by
      unfold a159912
      rw [Finset.sum_range_succ, odd_card]
    rw [inc, pow_succ, a160720, step]
    have hp : 0 < (2 : ℕ) ^ (supportBits (n+1)).card := by positivity
    omega

end OMA.S_oeis_a266532_c2

open OMA.S_oeis_a266532_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266532_c2.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have h := totals n
    rw [a266532, Nat.add_sub_cancel]
    omega
