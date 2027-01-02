import OMAStatements.S_mo_512868_c2

open OMA.S_mo_512868_c2

namespace OMA.P_mo_512868_c2

lemma bettiHook_zero (a : ℕ) : bettiHook a 0 = 1 := by
  unfold bettiHook
  have h : (Finset.range (a + 1) ×ˢ Finset.range 2).filter
      (fun p => p.2 ≤ p.1 ∧ p.1 + p.2 = 0) = {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [h, Finset.card_singleton]

lemma bettiHook_one (a : ℕ) (ha : 1 ≤ a) : bettiHook a 1 = 1 := by
  unfold bettiHook
  have h : (Finset.range (a + 1) ×ˢ Finset.range 2).filter
      (fun p => p.2 ≤ p.1 ∧ p.1 + p.2 = 1) = {(1, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [h, Finset.card_singleton]

lemma bettiHook_top (a : ℕ) (ha : 1 ≤ a) : bettiHook a (a + 1) = 1 := by
  unfold bettiHook
  have h : (Finset.range (a + 1) ×ˢ Finset.range 2).filter
      (fun p => p.2 ≤ p.1 ∧ p.1 + p.2 = a + 1) = {(a, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [h, Finset.card_singleton]

lemma bettiHook_mid (a d : ℕ) (hd2 : 2 ≤ d) (hda : d ≤ a) : bettiHook a d = 2 := by
  unfold bettiHook
  have h : (Finset.range (a + 1) ×ˢ Finset.range 2).filter
      (fun p => p.2 ≤ p.1 ∧ p.1 + p.2 = d) = {(d, 0), (d - 1, 1)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [h, Finset.card_pair]
  intro heq
  have := congrArg Prod.snd heq
  omega

lemma bettiHook_above (a d : ℕ) (hd : a + 1 < d) : bettiHook a d = 0 := by
  unfold bettiHook
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ hmem
  simp only [Finset.mem_product, Finset.mem_range] at hmem
  omega

end OMA.P_mo_512868_c2

theorem OMA.solution : type_of% @OMA.S_mo_512868_c2.main := by
  intro a ha
  have h0 := OMA.P_mo_512868_c2.bettiHook_zero a
  have h1 := OMA.P_mo_512868_c2.bettiHook_one a (by omega)
  have htop := OMA.P_mo_512868_c2.bettiHook_top a (by omega)
  have hmid := OMA.P_mo_512868_c2.bettiHook_mid a
  have habove := OMA.P_mo_512868_c2.bettiHook_above a
  have ha_val : bettiHook a a = 2 := hmid a ha le_rfl
  refine ⟨⟨h0, h1, htop, hmid, habove⟩, by rw [h1, ha_val]; omega, ?_⟩
  intro c
  constructor
  · intro hpd
    have h := hpd 1 (by omega)
    dsimp only at h
    have hsub : a + 1 - 1 = a := by omega
    rw [hsub, h1, ha_val] at h
    have hne : a ≠ 1 := by omega
    simp only [↓reduceIte, hne, add_zero] at h
    omega
  · rintro rfl d hd
    dsimp only
    by_cases hd0 : d = 0
    · subst hd0; simp [h0, htop]; omega
    · by_cases hd1 : d = 1
      · subst hd1; simp [h1, ha_val, show a + 1 - 1 = a by omega, show a ≠ 1 by omega]
      · by_cases hda : d = a + 1
        · subst hda; simp [h0, htop]; omega
        · by_cases hda' : d = a
          · rw [hda']; simp [h1, ha_val, show a + 1 - a = 1 by omega, show a ≠ 1 by omega]
          · have hd_mid : 2 ≤ d ∧ d ≤ a := by omega
            have hd_comp : 2 ≤ a + 1 - d ∧ a + 1 - d ≤ a := by omega
            rw [hmid d hd_mid.1 hd_mid.2, hmid (a + 1 - d) hd_comp.1 hd_comp.2]
            simp [hd1, show a + 1 - d ≠ 1 by omega]
