import OMAStatements.S_oeis_a270916_c2

open OMA.S_oeis_a270916_c2

private lemma subQ {x : ℝ} (h : Irrational x) (q : ℚ) :
    Irrational (x - (q : ℝ)) := by
  rintro ⟨p, hp⟩
  apply h.ne_rat (p + q)
  rw [Rat.cast_add, hp]
  ring

private lemma first : a 1 = 1 := by
  have ht : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  let A := {m : ℕ | 0 < m ∧ S 0 + r 1 / m < 1}
  have h : 1 ∈ A := by
    refine ⟨by decide, ?_⟩
    simpa [S, r] using (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) ht)
  change sInf A = 1
  exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem (show A.Nonempty from ⟨1,h⟩)).1

private lemma scale (k m : ℕ) :
    Real.sqrt 2 * (1 - (S (k+1) + r (k+2) / m)) =
    Real.sqrt 2 * (1 - S (k+1)) - w (k+1) / m := by
  have ht : 0 < Real.sqrt 2 := by positivity
  have hr : Real.sqrt 2 * r (k+2) = w (k+1) := by
    unfold r w
    push_cast
    field_simp
    ring
  rw [← hr, mul_div_assoc]
  ring

private lemma step (k : ℕ) (hp : 0 < f k) (hi : Irrational (f k))
    (hs : Real.sqrt 2 * (1 - S (k+1)) = f k) :
    a (k+2) = b (k+1) ∧ 0 < f (k+1) ∧ Irrational (f (k+1)) := by
  let d := b (k+1)
  have hw : 0 < w (k+1) := by unfold w; positivity
  have hd : 0 < d := Nat.ceil_pos.mpr (div_pos hw hp)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : w (k+1) / f k ≤ (d : ℝ) := Nat.le_ceil _
  have hv : w (k+1) / d ≤ f k := by
    rw [div_le_iff₀ hd', mul_comm]
    exact (div_le_iff₀ hp).mp hu
  have hi' : Irrational (f k - w (k+1) / d) := by
    simpa [w] using subQ hi (1 / (((k+1 : ℕ) : ℚ) + 1) / d)
  have hp' : 0 < f k - w (k+1) / d := by
    exact lt_of_le_of_ne (sub_nonneg.mpr hv) (by simpa using (hi'.ne_rat 0).symm)
  refine ⟨?_, hp', hi'⟩
  let A := {m : ℕ | 0 < m ∧ S (k+1) + r (k+2) / m < 1}
  have ht : 0 < Real.sqrt 2 := by positivity
  have iffA (m : ℕ) : S (k+1) + r (k+2) / m < 1 ↔ 0 < f k - w (k+1) / m := by
    rw [← hs, ← scale, mul_pos_iff_of_pos_left ht, sub_pos]
  have h : d ∈ A := ⟨hd, (iffA d).mpr hp'⟩
  change sInf A = d
  refine le_antisymm (Nat.sInf_le h) (Nat.ceil_le.mpr ?_)
  have hm : sInf A ∈ A := Nat.sInf_mem ⟨d,h⟩
  have hm' : (0 : ℝ) < sInf A := Nat.cast_pos.mpr hm.1
  rw [Nat.add_sub_cancel, div_le_iff₀ hp, mul_comm]
  exact (div_le_iff₀ hm').mp (sub_pos.mp ((iffA _).mp hm.2)).le

theorem OMA.solution : type_of% @OMA.S_oeis_a270916_c2.main := by
  refine ⟨first, ?_⟩
  have inv (k : ℕ) : 0 < f k ∧ Irrational (f k) ∧
      Real.sqrt 2 * (1 - S (k+1)) = f k := by
    induction k with
    | zero =>
      have h : pick (S 0) 1 = 1 := first
      refine ⟨?_, ?_, ?_⟩
      · rw [f]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      · simpa [f] using subQ irrational_sqrt_two 1
      · rw [S, h, S, f]
        have ht : 0 < Real.sqrt 2 := by positivity
        norm_num [r]
        field_simp
    | succ k ih =>
      obtain ⟨he, hp, hi⟩ := step k ih.1 ih.2.1 ih.2.2
      refine ⟨hp, hi, ?_⟩
      change pick (S (k+1)) (k+2) = b (k+1) at he
      rw [S, he, scale, ih.2.2]
      rfl
  intro k
  obtain ⟨hp, hi, hs⟩ := inv k
  exact ⟨hp, hi, hs, (step k hp hi hs).1⟩
