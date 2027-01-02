import OMAStatements.S_oeis_a371737

/-!
Proof of A371737 Conjecture (1): for n >= 1, a(n) = 0 iff n is in A327782.

Both `a n > 0` and `¬ InA327782 n` are equivalent to `n = s * k` for some `s, k`
with `2 <= k` and `2 * k <= s + 1`.
-/

section
open Finset OMA.S_oeis_a371737

/-- The blocks `{s}, {1, s-1}, ..., {k-1, s-k+1}` witness both properties. -/
private lemma witness {s k : ℕ} (hk : 2 ≤ k) (hs : 2 * k ≤ s + 1) :
    (∃ y ∈ strictPartitions (s * k), Quanimous y) ∧ ¬ InA327782 (s * k) := by
  let f : ℕ → Finset ℕ := fun i => ({i, s - i} : Finset ℕ).erase 0
  have hmem : ∀ i x, x ∈ f i ↔ x ≠ 0 ∧ (x = i ∨ x = s - i) := by simp [f]
  have hdisj : (range k : Set ℕ).PairwiseDisjoint f := fun i hi j hj h =>
    disjoint_left.2 fun x hx hx' => by
      simp only [coe_range, Set.mem_Iio, hmem] at hi hj hx hx'
      omega
  have hsum : ∀ i ∈ range k, ∑ x ∈ f i, x = s := fun i hi => by
    rw [mem_range] at hi
    simp only [f]
    rw [sum_erase, sum_pair] <;> omega
  have hle : ∀ x ∈ (range k).biUnion f, 0 < x ∧ x ≤ s := fun x hx => by
    obtain ⟨i, hi, h⟩ := mem_biUnion.1 hx
    rw [hmem] at h
    rw [mem_range] at hi
    omega
  have hne : ∀ i ∈ range k, (f i).Nonempty := fun i hi => by
    refine ⟨s - i, (hmem _ _).2 ?_⟩
    rw [mem_range] at hi
    omega
  have hinj : Set.InjOn f (range k) := fun i hi j hj h => by_contra fun hij => by
    have : Disjoint (f i) (f j) := hdisj hi hj hij
    rw [h, disjoint_self] at this
    exact (hne j hj).ne_empty this
  have hy : ∑ x ∈ (range k).biUnion f, x = s * k := by
    rw [sum_biUnion hdisj, sum_const_nat hsum, card_range, mul_comm]
  have h1 : 1 ∈ (range k).biUnion f :=
    mem_biUnion.2 ⟨1, mem_range.2 hk, (hmem _ _).2 (by omega)⟩
  have h0 : s ∈ (range k).biUnion f :=
    mem_biUnion.2 ⟨0, mem_range.2 (by omega), (hmem _ _).2 (by omega)⟩
  have hsub : (range k).biUnion f ⊆ Icc 1 (s * k) := fun x hx =>
    mem_Icc.2 ⟨(hle x hx).1, (hle x hx).2.trans (Nat.le_mul_of_pos_right s (by omega))⟩
  refine ⟨⟨_, mem_filter.2 ⟨mem_powerset.2 hsub, hy⟩, (range k).image f, ?_,
      forall_mem_image.2 hne, ?_, image_biUnion, s, forall_mem_image.2 hsum⟩,
    fun h => h.2 ⟨_, one_lt_card.2 ⟨1, h1, s, h0, by omega⟩, fun x hx => (hle x hx).1, hy,
      s, h0, fun x hx => (hle x hx).2, dvd_mul_right ..⟩⟩
  · rwa [card_image_of_injOn hinj, card_range]
  · simp only [forall_mem_image]
    exact fun i hi j hj h => hdisj hi hj (ne_of_apply_ne f h)

theorem OMA.solution : type_of% @OMA.S_oeis_a371737.main := by
  intro n hn
  simp only [a, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h => by_contra fun hA => ?_, fun hA y hy ⟨B, hB, hne, hd, hu, s, hs⟩ => ?_⟩
  · obtain ⟨T, h2, hpos, hsum, L, hL, hmax, k, rfl⟩ := not_not.1 (mt (And.intro hn) hA)
    have hL0 := hpos L hL
    obtain ⟨x, hx, hxL⟩ := exists_mem_ne h2 L
    have hlt : L < L * k :=
      hsum ▸ single_lt_sum (f := id) hxL hL hx (hpos x hx) fun _ _ _ => Nat.zero_le _
    have hk : L * (2 * k) ≤ L * (L + 1) := by
      have h3 := sum_range_id_mul_two (L + 1)
      have h4 := sum_le_sum_of_subset (f := id) (show T ⊆ range (L + 1) from
        fun x hx => mem_range.2 (Nat.lt_succ_of_le (hmax x hx)))
      rw [Nat.add_sub_cancel] at h3
      simp only [id] at hsum h4
      linarith
    obtain ⟨y, hy, hq⟩ := (witness (Nat.lt_of_mul_lt_mul_left (a := L) (by rwa [mul_one]))
      (Nat.le_of_mul_le_mul_left hk hL0)).1
    exact h hy hq
  · obtain ⟨hy, rfl⟩ := mem_filter.1 hy
    have h2 : ∑ b ∈ B, 2 ≤ ∑ b ∈ B, (#b + if {s} = b then 1 else 0) := sum_le_sum fun b hb => by
      have := (hne b hb).card_pos
      split_ifs with h
      · omega
      · by_contra
        obtain ⟨x, rfl⟩ := card_eq_one.1 (show #b = 1 by omega)
        exact h (by simp [← hs _ hb])
    have hys : y ⊆ Ioc 0 s := fun x hx => by
      refine mem_Ioc.2 ⟨(mem_Icc.1 (mem_powerset.1 hy hx)).1, ?_⟩
      rw [← hu] at hx
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
      exact (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxb).trans_eq (hs b hb)
    have hc : #y = ∑ b ∈ B, #b := hu ▸ card_biUnion hd
    rw [sum_add_distrib, sum_ite_eq, ← hc, sum_const, smul_eq_mul] at h2
    have := card_le_card hys
    rw [Nat.card_Ioc] at this
    have hn' : y.sum id = s * #B := by
      rw [← hu]
      exact (sum_biUnion hd).trans ((sum_const_nat hs).trans (mul_comm ..))
    exact (witness hB (by split_ifs at h2 <;> omega)).2 (hn' ▸ hA)

end
