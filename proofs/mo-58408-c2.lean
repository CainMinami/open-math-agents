import OMAStatements.S_mo_58408_c2

open Filter Asymptotics OMA.S_mo_58408_c2

/- 固定前 r 项后，剩余的一项由余额 m 决定。允许多余候选以取得上界。 -/
private def candidates (n : ℕ) : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, m => {{m}}
  | r + 1, m => n.primesLE.biUnion fun q =>
      (candidates n r (m - q)).image (Multiset.cons q)

private theorem covers (n r : ℕ) (s : Multiset ℕ) (hc : s.card = r + 1)
    (hp : ∀ q ∈ s, q ∈ n.primesLE) : s ∈ candidates n r s.sum := by
  induction r generalizing s with
  | zero =>
    obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp hc
    simp [candidates]
  | succ r ih =>
    induction s using Multiset.induction_on with
    | empty => simp at hc
    | cons q t _ =>
      rw [candidates, Multiset.sum_cons, Finset.mem_biUnion]
      refine ⟨q, hp q (by simp), Finset.mem_image.mpr ⟨t, ?_, rfl⟩⟩
      rw [Nat.add_sub_cancel_left]
      exact ih t (by simpa using hc) (fun a ha => hp a (by simp [ha]))

private theorem size_bound (n r m : ℕ) :
    (candidates n r m).card ≤ n.primeCounting ^ r := by
  induction r generalizing m with
  | zero => simp [candidates]
  | succ r ih =>
    rw [candidates]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _q ∈ n.primesLE, n.primeCounting ^ r :=
        Finset.sum_le_sum fun q _ => Finset.card_image_le.trans (ih (m - q))
      _ = _ := by simp [Nat.primesLE_card_eq_primeCounting, pow_succ']

private theorem count_bound (n r : ℕ) : p n (r + 1) ≤ n.primeCounting ^ r := by
  unfold p
  rw [← Finset.card_image_of_injective _ (show Function.Injective
    (Nat.Partition.parts (n := n)) from fun _ _ h => Nat.Partition.ext h)]
  refine le_trans (Finset.card_le_card ?_) (size_bound n r n)
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hc, hp⟩ := (Finset.mem_filter.mp ha).2
  have h := covers n r a.parts hc fun q hq =>
    Nat.mem_primesLE.mpr ⟨Nat.Partition.le_of_mem_parts hq, (hp q hq).1⟩
  rwa [a.parts_sum] at h

theorem OMA.solution : type_of% @OMA.S_mo_58408_c2.main := by
  rintro (_ | r) hk
  · omega
  simp only [Nat.add_sub_cancel]
  apply IsBigO.of_bound ((Real.log 4 + 1) ^ r)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)] with n hn
  rw [Nat.floor_natCast, mul_div_assoc] at hn
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow]
  have hb : (p n (r + 1) : ℝ) ≤ (n.primeCounting : ℝ) ^ r := by
    exact_mod_cast count_bound n r
  refine hb.trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))) _
