import OMAStatements.S_oeis_a238016

section
open OMA.S_oeis_a238016 Finset Filter Real
open scoped Nat

lemma pm_one (m : ℕ) : partitionsAtMost 1 m = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨⟨.replicate m 1, fun hx => ?_, by simp⟩, fun x hx => ?_⟩, fun ⟨p, hp⟩ => ?_⟩
  · rw [Multiset.eq_of_mem_replicate hx]; exact one_pos
  · exact (Multiset.eq_of_mem_replicate hx).le
  · have h : p.parts = .replicate p.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun x hx => le_antisymm (hp x hx) (p.parts_pos hx)
    have h' := p.parts_sum
    rw [h, Multiset.sum_replicate, smul_eq_mul, mul_one] at h'
    rw [h'] at h
    exact Subtype.ext (Nat.Partition.ext h)

lemma pm_rec {n m : ℕ} (h : n + 1 ≤ m) : partitionsAtMost (n + 1) m =
    partitionsAtMost n m + partitionsAtMost (n + 1) (m - (n + 1)) := by
  let e := Nat.Partition.partitionWithPartEquiv (Nat.le_add_left 1 n) h
  simp only [partitionsAtMost, Fintype.card_subtype]
  rw [← card_filter_add_card_filter_not fun p : m.Partition => n + 1 ∉ p.parts]
  simp only [filter_filter, not_not]
  congr 1
  · exact congrArg card (filter_congr fun p _ => by grind)
  · exact card_bij' (fun p hp => e ⟨p, (mem_filter.1 hp).2.2⟩) (fun q _ => (e.symm q).1)
      (fun p hp => by
        simpa [e] using fun x hx => (mem_filter.1 hp).2.1 x (Multiset.mem_of_mem_erase hx))
      (fun q hq => by simpa [e] using (mem_filter.1 hq).2)
      (fun p _ => by simp) (fun q _ => by simp)

lemma bd (k m : ℕ) : m ^ k ≤ partitionsAtMost (k + 1) m * ((k + 1)! * k !) ∧
    partitionsAtMost (k + 1) m * ((k + 1)! * k !) ≤ (m + (k + 1) ^ 2) ^ k := by
  induction k generalizing m with
  | zero => simp [pm_one]
  | succ k ih =>
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k + 2 ∧ m = r + (k + 2) * q :=
      ⟨_, _, Nat.mod_lt m (by omega), (Nat.mod_add_div _ _).symm⟩
    have hP : partitionsAtMost (k + 2) (r + (k + 2) * q) =
        ∑ i ∈ range (q + 1), partitionsAtMost (k + 1) (r + (k + 2) * i) := by
      clear ih
      induction q with
      | zero =>
        simpa [partitionsAtMost] using Fintype.card_congr (Equiv.subtypeEquivRight fun p =>
          forall₂_congr fun x hx => by have := p.le_of_mem_parts hx; omega)
      | succ q ih =>
        rw [pm_rec (by nlinarith), sum_range_succ, add_comm, ← ih, mul_add_one, ← add_assoc,
          Nat.add_sub_cancel]
    have hS : partitionsAtMost (k + 2) (r + (k + 2) * q) * ((k + 2)! * (k + 1)!) =
        ∑ i ∈ range (q + 1), (k + 1) * (k + 2) *
          (partitionsAtMost (k + 1) (r + (k + 2) * i) * ((k + 1)! * k !)) := by
      rw [hP, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.factorial_succ]; ring
    have hlo : ∀ t, (r + (k + 2) * t) ^ (k + 1) ≤
        ∑ i ∈ range (t + 1), (k + 1) * (k + 2) * (r + (k + 2) * i) ^ k := by
      intro t
      induction t with
      | zero =>
        simp only [mul_zero, add_zero, zero_add, sum_range_one, pow_succ' r]
        gcongr; nlinarith
      | succ t iht =>
        have h := pow_add_mul_le_add_pow (a := (r + (k + 2) * (t + 1) : ℤ)) (b := -(k + 2))
          (by positivity) (by nlinarith) (k + 1)
        rw [show (r + (k + 2) * (t + 1) : ℤ) + -(k + 2) = r + (k + 2) * t by ring,
          Nat.add_sub_cancel] at h
        rw [sum_range_succ]
        zify at iht ⊢
        push_cast at h
        linarith
    have hup : ∀ t, ∑ i ∈ range t, (k + 1) * (k + 2) * (r + (k + 2) * i + (k + 1) ^ 2) ^ k ≤
        (r + (k + 2) * t + (k + 1) ^ 2) ^ (k + 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        have h := pow_add_mul_le_add_pow (a := r + (k + 2) * t + (k + 1) ^ 2) (b := k + 2)
          (Nat.zero_le _) (Nat.zero_le _) (k + 1)
        rw [sum_range_succ, mul_add_one, ← add_assoc, add_right_comm _ (k + 2)]
        rw [Nat.cast_id, Nat.add_sub_cancel] at h
        linarith
    rw [hS]
    constructor
    · refine (hlo q).trans ?_
      gcongr; exact (ih _).1
    · calc _ ≤ ∑ i ∈ range (q + 1), (k + 1) * (k + 2) * (r + (k + 2) * i + (k + 1) ^ 2) ^ k := by
            gcongr; exact (ih _).2
        _ ≤ _ := hup _
        _ ≤ _ := Nat.pow_le_pow_left (by nlinarith) _

theorem OMA.solution : type_of% @OMA.S_oeis_a238016.main :=
  fun f ⟨c, hc, N, hN⟩ => by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hu := (tendsto_const_div_atTop_nhds_zero_nat c⁻¹).rexp.comp (tendsto_add_atTop_nat 1)
  rw [exp_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop N] with k hk
    have hf := hN (k + 1) (by omega)
    have h0 : (0 : ℝ) < f (k + 1) := lt_of_lt_of_le (by positivity) hf
    rw [Nat.add_sub_cancel, div_div_eq_mul_div]
    push_cast at hf
  · rw [one_le_div (by positivity)]
    exact_mod_cast (bd k (f (k + 1))).1
  · rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ((f (k + 1) : ℝ) + (k + 1) ^ 2) ^ k := by exact_mod_cast (bd k (f (k + 1))).2
      _ = ((k + 1) ^ 2 / (f (k + 1) : ℝ) + 1) ^ k * (f (k + 1) : ℝ) ^ k := by
        rw [← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ h0.ne', add_comm]
      _ ≤ _ := by
        gcongr
        refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
        rw [← exp_nat_mul]
        refine exp_le_exp.mpr ?_
        push_cast
        rw [mul_div, div_le_div_iff₀ h0 (by positivity), inv_mul_eq_div, le_div_iff₀ hc]
        linarith [show (0 : ℝ) ≤ c * (k + 1) ^ 3 by positivity]

end
