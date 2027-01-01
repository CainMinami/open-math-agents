import OMAStatements.S_mo_426733_c2

open OMA.S_mo_426733_c2

private theorem gap_iff {m a : ℕ} (hm : 0 < m) :
    IsPartner m a ↔ a ∈ halfGaps m := by
  unfold halfGaps
  simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, ha, h, he⟩
    have hlt : a < h := by
      by_contra! hn
      nlinarith [Nat.mul_le_mul hn hn]
    have hf : m ^ 2 = (h - a) * (h + a) := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
      exact Nat.eq_sub_of_add_eq (by nlinarith)
    have hd : m ^ 2 / (h - a) = h + a := by
      rw [hf, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨h - a, ⟨⟨⟨h + a, hf⟩, by positivity⟩, ?_⟩, ?_⟩ <;> rw [hd] <;> omega
  · rintro ⟨d, ⟨⟨hd, _⟩, hlt, hpar⟩, rfl⟩
    have he := Nat.mul_div_cancel' hd
    generalize m ^ 2 / d = e at *
    refine ⟨hm, by omega, (e - d) / 2 + d, ?_⟩
    have h : e = 2 * ((e - d) / 2) + d := by omega
    nlinarith [congrArg (fun x : ℕ => d * x) h]

theorem OMA.solution : type_of% @OMA.S_mo_426733_c2.main := by
  intro m hm
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, he, hab, _, hg⟩
    have hd : b ^ 2 / a = c := by rw [← he, Nat.mul_div_cancel_left _ ha.2.1]
    refine ⟨a, (gap_iff hm).mp ha, b, (gap_iff hm).mp hb, hab, ⟨c, he.symm⟩, ?_⟩
    rw [hd]
    exact ⟨(gap_iff hm).mp hc, hg⟩
  · rintro ⟨a, ha, b, hb, hab, hd, hc, hg⟩
    have he := Nat.mul_div_cancel' hd
    refine ⟨a, b, b ^ 2 / a, (gap_iff hm).mpr ha, (gap_iff hm).mpr hb,
      (gap_iff hm).mpr hc, he, hab, ?_, hg⟩
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left a hn]
