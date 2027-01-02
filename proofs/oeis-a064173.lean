import OMAStatements.S_oeis_a064173
namespace OMA.P_oeis_a064173

open OMA.S_oeis_a064173

/-- Number of partitions of `n` with rank `> r`. -/
private def rankGt (r n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card + r < maxPart p)).card

private lemma mem_max {n a : ℕ} (p : Nat.Partition n) (h : a < maxPart p) : maxPart p ∈ p.parts := by
  have h0 : p.parts ≠ 0 := fun e => by simp [maxPart, e] at h
  obtain ⟨y, hy, hm⟩ := Multiset.exists_max_image id h0
  rwa [show maxPart p = y from le_antisymm (Multiset.sup_le.2 hm) (Multiset.le_sup hy)]

/-- Dyson's 1944 forward map. -/
private def fwd {r n : ℕ} (p : Nat.Partition n) (h : p.parts.card + r < maxPart p) :
    Nat.Partition (n - r - 2) where
  parts := (p.parts.erase (maxPart p)).map (· + 1) +
    Multiset.replicate (maxPart p - r - 1 - p.parts.card) 1
  parts_pos hx := by
    simp [Multiset.mem_replicate] at hx
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
  parts_sum := by
    have h1 := Multiset.sum_erase (mem_max p h)
    have h2 := Multiset.card_erase_add_one (mem_max p h)
    rw [p.parts_sum] at h1
    simp [Multiset.sum_map_add]
    omega

/-- Dyson's 1944 inverse map. -/
private def bwd {r n : ℕ} (hr : r + 2 ≤ n) (q : Nat.Partition (n - r - 2)) : Nat.Partition n where
  parts := (q.parts.card + r + 2) ::ₘ (q.parts.filter (1 < ·)).map (· - 1)
  parts_pos hx := by
    simp at hx
    rcases hx with rfl | ⟨_, _, rfl⟩ <;> omega
  parts_sum := by
    have hgen : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) →
        ((s.filter (1 < ·)).map (· - 1)).sum + s.card = s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        intro h
        rw [Multiset.forall_mem_cons] at h
        have := ih h.2
        by_cases ha : 1 < a <;> simp [ha] <;> omega
    have := hgen q.parts fun _ => q.parts_pos
    rw [q.parts_sum] at this
    simp
    omega

private lemma fwd_card {r n : ℕ} (p : Nat.Partition n) (h : p.parts.card + r < maxPart p) :
    (fwd p h).parts.card = maxPart p - r - 2 := by
  have := Multiset.card_erase_add_one (mem_max p h)
  simp [fwd]
  omega

private lemma fwd_max {r n : ℕ} (p : Nat.Partition n) (h : p.parts.card + r < maxPart p) :
    maxPart (fwd p h) ≤ (fwd p h).parts.card + r + 3 := by
  rw [fwd_card]
  refine Multiset.sup_le.2 fun x hx => ?_
  simp [fwd, Multiset.mem_replicate] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
  · have : y ≤ maxPart p := Multiset.le_sup (Multiset.mem_of_mem_erase hy)
    omega
  · omega

private lemma bwd_max {r n : ℕ} (hr : r + 2 ≤ n) (q : Nat.Partition (n - r - 2))
    (hle : maxPart q ≤ q.parts.card + r + 3) : maxPart (bwd hr q) = q.parts.card + r + 2 := by
  refine le_antisymm (Multiset.sup_le.2 fun x hx => ?_) (Multiset.le_sup (Multiset.mem_cons_self _ _))
  simp [bwd] at hx
  rcases hx with rfl | ⟨y, ⟨hy, _⟩, rfl⟩
  · rfl
  · have : y ≤ maxPart q := Multiset.le_sup hy
    omega

private lemma bwd_rank {r n : ℕ} (hr : r + 2 ≤ n) (q : Nat.Partition (n - r - 2))
    (hle : maxPart q ≤ q.parts.card + r + 3) : (bwd hr q).parts.card + r < maxPart (bwd hr q) := by
  rw [bwd_max hr q hle]
  have := Multiset.card_le_card (Multiset.filter_le (1 < ·) q.parts)
  simp [bwd]
  omega

private lemma bwd_fwd {r n : ℕ} (hr : r + 2 ≤ n) (p : Nat.Partition n)
    (h : p.parts.card + r < maxPart p) : bwd hr (fwd p h) = p := by
  apply Nat.Partition.ext
  have h1 : ((p.parts.erase (maxPart p)).map (· + 1)).filter (1 < ·) =
      (p.parts.erase (maxPart p)).map (· + 1) :=
    Multiset.filter_eq_self.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      have := p.parts_pos (Multiset.mem_of_mem_erase hy)
      omega
  have h2 : (Multiset.replicate (maxPart p - r - 1 - p.parts.card) 1).filter (1 < ·) = 0 := by
    simp [Multiset.filter_eq_nil, Multiset.mem_replicate]
  have := Multiset.card_erase_add_one (mem_max p h)
  have h3 : maxPart p - r - 2 + r + 2 = maxPart p := by omega
  simp only [bwd, fwd_card]
  simp [fwd, h1, h2, h3, Multiset.cons_erase (mem_max p h)]

private lemma fwd_bwd {r n : ℕ} (hr : r + 2 ≤ n) (q : Nat.Partition (n - r - 2))
    (hle : maxPart q ≤ q.parts.card + r + 3) : fwd (bwd hr q) (bwd_rank hr q hle) = q := by
  apply Nat.Partition.ext
  have h1 : ((q.parts.filter (1 < ·)).map (· - 1)).map (· + 1) = q.parts.filter (1 < ·) := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx =>
      Nat.sub_add_cancel (Multiset.mem_filter.1 hx).2.le).trans (Multiset.map_id' _)
  have h3 := congrArg Multiset.card (Multiset.filter_add_not (1 < ·) q.parts)
  rw [Multiset.card_add] at h3
  have h2 : q.parts.filter (fun x => ¬ 1 < x) =
      Multiset.replicate (q.parts.card - (q.parts.filter (1 < ·)).card) 1 :=
    Multiset.eq_replicate.2 ⟨by omega, fun x hx => by
      have := Multiset.mem_filter.1 hx
      have := q.parts_pos this.1
      omega⟩
  refine Eq.trans ?_ (Multiset.filter_add_not (1 < ·) q.parts)
  rw [h2]
  simp [fwd, bwd_max hr q hle]
  simp [bwd, h1]
  congr 1
  omega

private lemma recurrence (r n : ℕ) (hr : r + 2 ≤ n) :
    rankGt r n + rankGt (r + 3) (n - r - 2) = Fintype.card (Nat.Partition (n - r - 2)) := by
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
    (fun q : Nat.Partition (n - r - 2) => maxPart q ≤ q.parts.card + r + 3)]
  simp only [not_le]
  congr 1
  exact Finset.card_bij' (fun p hp => fwd p (by simpa using hp)) (fun q _ => bwd hr q)
    (fun p _ => (Finset.mem_filter_univ _).2 (fwd_max p _))
    (fun q hq => by simpa using bwd_rank hr q (by simpa using hq))
    (fun p _ => bwd_fwd hr p _)
    (fun q hq => fwd_bwd hr q (by simpa using hq))

private def E (r j : ℕ) : ℕ := (j + 1) * (3 * j + 4 + 2 * r) / 2

private lemma le_E (r j : ℕ) : j + r + 2 ≤ E r j :=
  (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)

private lemma signed (n : ℕ) : ∀ r N, n ≤ N → (rankGt r n : ℚ) = ∑ j ∈ Finset.range N,
    if E r j ≤ n then (-1) ^ j * (Fintype.card (Nat.Partition (n - E r j)) : ℚ) else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r N hN
    by_cases h : r + 2 ≤ n
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have h0 : E r 0 = r + 2 := by unfold E; omega
      have hs : ∀ j, E r (j + 1) = E (r + 3) j + (r + 2) := fun j => by
        unfold E; rw [← Nat.add_mul_div_left _ _ two_pos]; ring_nf
      have hr : (rankGt r n : ℚ) + rankGt (r + 3) (n - r - 2) =
          Fintype.card (Nat.Partition (n - r - 2)) := mod_cast recurrence r n h
      rw [Finset.sum_range_succ', h0, if_pos h, pow_zero, one_mul, ← Nat.sub_sub, ← hr,
        ih (n - r - 2) (by omega) (r + 3) M (by omega), add_left_comm, ← Finset.sum_add_distrib,
        Finset.sum_eq_zero, add_zero]
      intro j _
      rw [hs, pow_succ, show n - (E (r + 3) j + (r + 2)) = n - r - 2 - E (r + 3) j by omega]
      split_ifs <;> first | omega | ring
    · rw [Finset.sum_eq_zero fun j _ => if_neg (by have := le_E r j; omega), Nat.cast_eq_zero]
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => ?_)
      have := (Multiset.le_sum_of_mem (mem_max p hp)).trans_eq p.parts_sum
      have := Multiset.card_pos_iff_exists_mem.2 ⟨_, mem_max p hp⟩
      omega

end OMA.P_oeis_a064173

theorem OMA.solution : type_of% @OMA.S_oeis_a064173.main := by
  ext n
  rw [PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_mul]
  simp only [OMA.S_oeis_a064173.partitionGF, OMA.S_oeis_a064173.pentPosSeries, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (OMA.P_oeis_a064173.signed n 0 n le_rfl).trans ?_
  have h : ∀ t ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.Icc 1 t, if k * (3 * k + 1) / 2 = t then (-1 : ℚ) ^ k * (-1) else 0) =
        ∑ j ∈ Finset.range n, if OMA.P_oeis_a064173.E 0 j = t then (-1) ^ j else 0 := by
    intro t ht
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Finset.mem_range_succ_iff.1 ht))
      fun j _ hj => if_neg ?_)
    · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (1 + j) * (3 * (1 + j) + 1) / 2 = OMA.P_oeis_a064173.E 0 j by
        unfold OMA.P_oeis_a064173.E; ring_nf, pow_add]
      ring_nf
    · have := OMA.P_oeis_a064173.le_E 0 j
      simp at hj
      omega
  conv_rhs => rw [Finset.sum_congr rfl fun t ht => by rw [h t ht, Finset.sum_mul], Finset.sum_comm]
  simp
