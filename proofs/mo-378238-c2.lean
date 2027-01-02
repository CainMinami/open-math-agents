import OMAStatements.S_mo_378238_c2
open OMA.S_mo_378238_c2

private theorem ratio (k a n : ℕ) (hk : 0 < k) (ha : 0 < a) :
    L k a n = weight k a n * b k a n ∧ 0 < weight k a n ∧ 0 < b k a n := by
  let m := a * (n + 1)
  have hm : 0 < m := by unfold m; positivity
  have hle : m ≤ k * m := Nat.le_mul_of_pos_left m hk
  have h : ((k * m).choose m : ℚ) * (↑(k * m) + 1) =
      ((k * m + 1).choose m : ℚ) * (↑(k * m) + 1 - (m : ℚ)) := by
    have hh := congrArg Nat.cast (Nat.choose_mul_succ_eq (k * m) m) (α := ℕ) (β := ℚ)
    push_cast [Nat.cast_sub (show m ≤ k * m + 1 by omega)] at hh
    simpa only [Nat.cast_mul] using hh
  have hw : weight k a n = (↑(k * m) + 1 - (m : ℚ)) / ↑(k * m) := by
    simp [weight, m]
  rw [hw]
  change ((k * m).choose m : ℚ) / ↑(k * m) = _ * (((k * m + 1).choose m : ℚ) /
    (↑(k * m) + 1)) ∧ _ ∧ 0 < ((k * m + 1).choose m : ℚ) / (↑(k * m) + 1)
  refine ⟨?_, div_pos (sub_pos.mpr ?_) (by positivity), ?_⟩
  · field_simp
    linarith
  · exact_mod_cast Nat.lt_succ_of_le hle
  · have := Nat.choose_pos (show m ≤ k * m + 1 by omega)
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_378238_c2.main := by
  intro k a hk ha
  let g := logCoeff (b k a)
  have formula (n : ℕ) : L k a n = weight k a n * (g n +
      (∑ i : Fin n, ((i.val : ℚ) + 1) * g i.val * b k a (n - 1 - i.val)) /
        (n + 1 : ℚ)) := by
    unfold g
    rw [(ratio k a n hk ha).1, logCoeff, sub_add_cancel]
  refine ⟨formula, ?_, ?_⟩
  · funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [formula, fromLog]
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      rw [← ih (n - 1 - i.val) (by omega)]
      obtain ⟨he, hw, _⟩ := ratio k a (n - 1 - i.val) hk ha
      rw [he, mul_div_cancel_left₀ _ hw.ne']
  · intro ha'
    obtain ⟨he, _, hb⟩ := ratio k a 0 hk ha
    rw [he, logCoeff]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, sub_zero]
    apply mul_lt_of_lt_one_left hb
    simp only [weight, Nat.cast_zero, zero_add, mul_one]
    apply (div_lt_one (by positivity)).mpr
    have haQ : (1 : ℚ) < a := by exact_mod_cast ha'
    linarith
