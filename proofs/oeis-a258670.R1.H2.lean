import OMAReductions.R_oeis_a258670_R1

-- Step oeis-a258670.R1.H2: hypothesis H2 of reduction oeis-a258670.R1
-- Credit: @chenran818
-- Proof adapted from the merged public proof proofs/oeis-a258670.lean (general_asymp).

namespace OMA.S_oeis_a258670

lemma one_part (m : ℕ) : partitionsAtMost 1 m = 1 := by
  refine Fintype.card_eq_one_iff.2 ⟨⟨⟨.replicate m 1, fun h => ?_, by simp⟩,
    fun _ h => (Multiset.eq_of_mem_replicate h).le⟩,
    fun ⟨p, hp⟩ => Subtype.ext <| Nat.Partition.ext ?_⟩
  · simp [Multiset.eq_of_mem_replicate h]
  · have h1 := Multiset.eq_replicate_card.2 fun x hx => le_antisymm (hp x hx) (p.parts_pos hx)
    have h2 := p.parts_sum
    rw [h1] at h2
    simp at h2
    rwa [h2] at h1

lemma rec_lt (n m : ℕ) (h : m < n+1) : partitionsAtMost (n+1) m = partitionsAtMost n m :=
  Fintype.card_congr <| Equiv.subtypeEquivRight fun p => forall₂_congr fun _ hx => by
    have := p.le_of_mem_parts hx
    omega

lemma rec_ge (n m : ℕ) (h : n+1 ≤ m) :
    partitionsAtMost (n+1) m = partitionsAtMost n m + partitionsAtMost (n+1) (m-(n+1)) := by
  unfold partitionsAtMost
  rw [Fintype.card_congr ((Nat.Partition.partitionWithPartEquiv n.succ_pos h).symm.subtypeEquiv
      (q := fun p => ∀ x ∈ p.1.parts, x ≤ n+1) fun _ => by simp),
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Nat.Partition m => n+1 ∈ p.parts) fun p => ∀ x ∈ p.parts, x ≤ n+1),
    ← Fintype.card_subtype_or_disjoint]
  · refine Fintype.card_congr (Equiv.subtypeEquivRight fun p => ⟨fun hp => ?_, ?_⟩)
    · by_cases ha : n+1 ∈ p.parts
      · exact .inr ⟨ha, hp⟩
      · exact .inl fun x hx => Nat.le_of_lt_succ ((hp x hx).lt_of_ne fun e => ha (e ▸ hx))
    · rintro (h | h)
      exacts [fun x hx => (h x hx).trans n.le_succ, h.2]
  · exact fun r h1 h2 p hp => by
      have := h1 p hp _ (h2 p hp).1
      omega

open scoped Nat in
lemma bounds (n m : ℕ) :
    (m : ℝ) ^ n ≤ (n+1)! * n ! * partitionsAtMost (n+1) m ∧
    ((n+1)! * n ! * partitionsAtMost (n+1) m : ℝ) ≤ (m + (n+1)^2) ^ n := by
  induction n generalizing m with
  | zero => simp [one_part]
  | succ n ih =>
    induction m using Nat.strong_induction_on with | _ m ihm => ?_
    have hF : ((n+1+1)! * (n+1)! : ℝ) = (n+2)*(n+1) * ((n+1)! * n !) := by
      simp only [Nat.factorial_succ]
      push_cast
      ring
    have key := pow_add_mul_le_add_pow (a := (m:ℝ) + (n+1)*(n+2)) (b := n+2)
      (by positivity) (by positivity) (n+1)
    rw [hF]
    obtain ⟨h1, h2⟩ := ih m
    have h3 := mul_le_mul_of_nonneg_left (h2.trans <| pow_le_pow_left₀ (by positivity)
      (show (m:ℝ) + (n+1)^2 ≤ m + (n+1)*(n+2) by nlinarith) n) (show (0:ℝ) ≤ (n+2)*(n+1) by positivity)
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (n+2)*(n+1) by positivity)
    simp at key ⊢
    rcases lt_or_ge m (n+2) with h | h
    · rw [rec_lt _ _ h]
      constructor
      · have : (m:ℝ) ≤ n+2 := by exact_mod_cast h.le
        rw [mul_assoc]
        refine le_trans ?_ h4
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      · rw [show (m:ℝ) + (n+1)*(n+2) + (n+2) = m + (n+1+1)^2 by ring] at key
        linarith [pow_nonneg (show (0:ℝ) ≤ m + (n+1)*(n+2) by positivity) (n+1)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [rec_ge _ _ h, Nat.add_sub_cancel]
      obtain ⟨l1, l2⟩ := ihm k (by omega)
      rw [hF] at l1 l2
      have bern := pow_add_mul_le_add_pow (a := (k:ℝ)+(n+2)) (b := -(n+2))
        (by positivity) (by nlinarith) (n+1)
      rw [add_neg_cancel_right] at bern
      simp at bern l1 l2 h3 h4 key ⊢
      rw [show (k:ℝ) + (n+1+1)^2 = k+(n+2) + (n+1)*(n+2) by ring] at l2
      rw [show (k:ℝ) + (n+2) + (n+1)*(n+2) + (n+2) = k+(n+2) + (n+1+1)^2 by ring] at key
      constructor
      · linarith
      · linarith

end OMA.S_oeis_a258670

theorem OMA.solution : OMA.R_oeis_a258670_R1.H2 := by
  rintro f ⟨c, hc, N, hN⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp
      (tendsto_const_div_atTop_nhds_zero_nat c⁻¹)) ?_ ?_ <;>
    filter_upwards [Filter.eventually_ge_atTop (N+1)] with n hn <;>
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩ <;>
    have h := hN (k+1) (by omega) <;>
    have hf : (0:ℝ) < f (k+1) := lt_of_lt_of_le (by positivity) h <;>
    simp only [Nat.add_sub_cancel, Function.comp]
  · rw [one_le_div (by positivity), div_le_iff₀' (by positivity)]
    exact (OMA.S_oeis_a258670.bounds k _).1
  · rw [div_div_eq_mul_div, div_le_iff₀ (by positivity), mul_comm]
    refine (OMA.S_oeis_a258670.bounds k _).2.trans ?_
    have h1 : (f (k+1) : ℝ) + (k+1)^2 ≤ f (k+1) * Real.exp ((k+1)^2 / f (k+1)) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (((k:ℝ)+1)^2 / f (k+1))) hf.le
      rwa [mul_add, mul_div_cancel₀ _ hf.ne', mul_one, add_comm] at this
    refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ hf, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      inv_mul_eq_div, le_div_iff₀ hc]
    push_cast at h ⊢
    nlinarith [mul_pos hc (show (0:ℝ) < (k+1)^3 by positivity)]
