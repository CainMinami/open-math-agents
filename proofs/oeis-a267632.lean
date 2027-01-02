import OMAStatements.S_oeis_a267632

-- Problem: A267632: Triangle T(n, k) read by rows: the k-th column of the n-th row lists the number of ways to select k distinct numbers (k >= 1) from [1..n] so that their sum is divisible by n.
-- Upstream: formal-conjectures statements/oeis-a267632.lean:0 (declaration OMA.S_oeis_a267632.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: view the k-subsets of [1, n] as k-subsets of ZMod n and let N(k, c) count those with sum c.
-- Complement gives N(n - k, 0) = N(k, G) with G the sum of all of ZMod n, and translation by t gives
-- N(k, c) = N(k, c + k*t). Since -G = G, either G = 0 or n is even (so n = 2^(m+1)) and G = n/2;
-- then write k = 2^a*b with b odd, a <= m, and take t = 2^(m-a), so that k*t = G in ZMod n.

namespace P1A267632

open Finset OMA.S_oeis_a267632

/-- N n k c: the number of k-subsets of ZMod n with sum c. -/
def N (n k : ℕ) [NeZero n] (c : ZMod n) : ℕ :=
  ((univ.powersetCard k).filter fun S => ∑ x ∈ S, x = c).card

theorem T_eq_N (n k : ℕ) [NeZero n] : T n k = N n k 0 := by
  let f : ZMod n ↪ ℕ := ⟨fun z => (z - 1).val + 1, fun a b h => by
    simpa [(ZMod.val_injective n).eq_iff] using h⟩
  have hf : univ.map f = Icc 1 n := eq_of_subset_of_card_le
    (fun x hx => by
      obtain ⟨z, -, rfl⟩ := mem_map.1 hx
      exact mem_Icc.2 ⟨Nat.succ_pos _, ZMod.val_lt _⟩) (by simp)
  have hc (z) : (f z : ZMod n) = z := by
    show (((z - 1).val + 1 : ℕ) : ZMod n) = z
    simp
  unfold T N
  rw [← hf, powersetCard_map, filter_map, card_map]
  exact congr_arg card (filter_congr fun S _ => by simp [← ZMod.natCast_eq_zero_iff, hc])

theorem N_rot (n k : ℕ) [NeZero n] (c t : ZMod n) : N n k c = N n k (c + k * t) :=
  card_equiv (Equiv.addRight t).finsetCongr fun S => by
    simp +contextual [sum_add_distrib]

end P1A267632

open Finset OMA.S_oeis_a267632 P1A267632 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267632.main := by
  intro n _ hcase k _ _
  have : NeZero n := ⟨by omega⟩
  have compl : N n (n - k) 0 = N n k (∑ x, x) :=
    card_equiv (compl_involutive.toPerm _) fun S => by
      have := card_le_univ S
      simp [card_compl, eq_sub_of_add_eq (sum_compl_add_sum S fun x => x)] at this ⊢
      exact fun _ => by omega
  rw [T_eq_N, T_eq_N, compl]
  have hG : -∑ x : ZMod n, x = ∑ x, x := by
    rw [← sum_neg_distrib]
    exact Equiv.sum_comp (Equiv.neg _) id
  obtain h | h := (ZMod.neg_eq_self_iff _).1 hG
  · rw [h]
  rcases hcase with ⟨c, _⟩ | ⟨_ | m, rfl⟩
  iterate 2 omega
  obtain ⟨a, b, ⟨d, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have ha : a ≤ m := Nat.lt_succ_iff.1 <| (Nat.pow_lt_pow_iff_right one_lt_two).1 <|
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * d + 1)).trans_lt (by omega)
  rw [N_rot _ _ 0 (2 ^ (m - a) : ℕ), zero_add,
    ← ZMod.natCast_zmod_val (∑ x : ZMod (2 ^ (m + 1)), x),
    Nat.eq_of_mul_eq_mul_left two_pos (h.trans (pow_succ' 2 m)), ← Nat.cast_mul]
  congr 1
  rw [ZMod.natCast_eq_natCast_iff, mul_right_comm, mul_comm (2 ^ a), pow_sub_mul_pow 2 ha, mul_add_one,
    ← mul_assoc, ← pow_succ]
  exact Nat.mul_add_mod ..
