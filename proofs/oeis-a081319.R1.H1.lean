import OMAReductions.R_oeis_a081319_R1

open OMA.S_oeis_a081319

private lemma sqfree5 : Squarefree (5 : ℕ) := (by norm_num : (5 : ℕ).Prime).squarefree

private lemma not_sqfree4 : ¬ Squarefree (4 : ℕ) := by
  intro h
  have hu := h 2 ⟨1, rfl⟩
  exact absurd (Nat.isUnit_iff.mp hu) (by omega)

private lemma cn_vals :
    classNumber 1 = 1 ∧ classNumber 2 = 1 ∧ classNumber 3 = 1 ∧ classNumber 5 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold classNumber fundDisc
    have hf : (((Finset.Icc (1 : ℤ) 4) ×ˢ ((Finset.Icc (-4 : ℤ) 4) ×ˢ (Finset.Icc (1 : ℤ) 4))).filter
        (fun ⟨a, b, c⟩ => b ^ 2 - 4 * a * c = -4 ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b))) =
        {(1, (0, 1))} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba1, hba2, hac, _⟩
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
        have ha_eq1 : a = 1 := by nlinarith
        subst ha_eq1
        have hbc : b = 0 ∨ b = 1 := by omega
        rcases hbc with rfl | rfl <;> omega
      · rintro ⟨rfl, rfl, rfl⟩; norm_num
    norm_num
    exact congrArg Finset.card hf
  · unfold classNumber fundDisc
    have hf : (((Finset.Icc (1 : ℤ) 8) ×ˢ ((Finset.Icc (-8 : ℤ) 8) ×ˢ (Finset.Icc (1 : ℤ) 8))).filter
        (fun ⟨a, b, c⟩ => b ^ 2 - 4 * a * c = -8 ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b))) =
        {(1, (0, 2))} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba1, hba2, hac, _⟩
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
        have ha_eq1 : a = 1 := by nlinarith
        subst ha_eq1
        have hbc : b = 0 ∨ b = 1 := by omega
        rcases hbc with rfl | rfl <;> omega
      · rintro ⟨rfl, rfl, rfl⟩; norm_num
    norm_num
    exact congrArg Finset.card hf
  · unfold classNumber fundDisc
    have hf : (((Finset.Icc (1 : ℤ) 3) ×ˢ ((Finset.Icc (-3 : ℤ) 3) ×ˢ (Finset.Icc (1 : ℤ) 3))).filter
        (fun ⟨a, b, c⟩ => b ^ 2 - 4 * a * c = -3 ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b))) =
        {(1, (1, 1))} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba1, hba2, hac, _⟩
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
        have ha_eq1 : a = 1 := by nlinarith
        subst ha_eq1
        have hbc : b = 0 ∨ b = 1 := by omega
        rcases hbc with rfl | rfl <;> omega
      · rintro ⟨rfl, rfl, rfl⟩; norm_num
    norm_num
    exact congrArg Finset.card hf
  · unfold classNumber fundDisc
    have hf : (((Finset.Icc (1 : ℤ) 20) ×ˢ ((Finset.Icc (-20 : ℤ) 20) ×ˢ (Finset.Icc (1 : ℤ) 20))).filter
        (fun ⟨a, b, c⟩ => b ^ 2 - 4 * a * c = -20 ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b))) =
        {(1, (0, 5)), (2, (2, 3))} := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba1, hba2, hac, _⟩
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
        have ha_le2 : a ≤ 2 := by nlinarith
        have hac12 : a = 1 ∨ a = 2 := by omega
        rcases hac12 with rfl | rfl
        · have hbc : b = 0 ∨ b = 1 := by omega
          rcases hbc with rfl | rfl <;> omega
        · have hbc : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
          rcases hbc with rfl | rfl | rfl | rfl <;> omega
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
    norm_num
    rw [hf]
    decide

private lemma a2_eq : a 2 = 5 := by
  obtain ⟨c1, c2, c3, c5⟩ := cn_vals
  have h5 : (5 : ℕ) ∈ {k : ℕ | 0 < k ∧ Squarefree k ∧ classNumber k = 2} :=
    ⟨by omega, sqfree5, c5⟩
  unfold a
  apply le_antisymm (Nat.sInf_le h5)
  refine le_csInf ⟨5, h5⟩ (fun k ⟨hk0, hsq, hck⟩ => ?_)
  by_contra hlt
  have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · exact not_sqfree4 hsq

theorem OMA.solution : OMA.R_oeis_a081319_R1.H1 := by
  refine ⟨a2_eq, ?_⟩
  rw [a2_eq]
