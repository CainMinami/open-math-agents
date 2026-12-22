import OMAReductions.R_oeis_a335641_R1

open OMA.S_oeis_a335641

private lemma rep_finite (n : ℕ) : {t : ℕ × ℤ | P n t.1 t.2}.Finite := by
  let B : ℤ := 2 * (n : ℤ) + 3
  refine (((Finset.Icc 0 (2 * n + 3)) ×ˢ (Finset.Icc (-B) B)).finite_toSet).subset ?_
  rintro ⟨p, x⟩ hpx
  rcases hpx with ⟨hp, heq⟩
  dsimp only at hp heq
  have hge_neg2 : (-2 : ℤ) ≤ x * (9 * x + 7) := by
    by_cases hx0 : 0 ≤ x
    · nlinarith
    · by_cases hx1 : x = -1
      · subst hx1; norm_num
      · have hle2 : x ≤ -2 := by omega
        nlinarith
  have hp_le : p ≤ 2 * n + 3 := by omega
  have hx_lo : -B ≤ x := by nlinarith
  have hx_hi : x ≤ B := by nlinarith
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨Nat.zero_le p, hp_le⟩, ⟨hx_lo, hx_hi⟩⟩

private lemma a_ge_two_of_pair {n : ℕ} {t₁ t₂ : ℕ × ℤ}
    (h₁ : P n t₁.1 t₁.2) (h₂ : P n t₂.1 t₂.2) (hne : t₁ ≠ t₂) : 2 ≤ a n := by
  unfold a
  have hsub : (({t₁, t₂} : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) ⊆ {t : ℕ × ℤ | P n t.1 t.2} := by
    intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact h₁
    · exact h₂
  calc 2 = (({t₁, t₂} : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_pair hne]
    _ ≤ {t : ℕ × ℤ | P n t.1 t.2}.ncard := Set.ncard_le_ncard hsub (rep_finite n)

theorem OMA.solution : OMA.R_oeis_a335641_R1.H1 := by
  refine ⟨rep_finite, fun n hn1 hn3 => ?_⟩
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · refine ⟨?_, fun _ => by decide⟩
    unfold a
    exact (Set.ncard_pos (rep_finite 1)).mpr ⟨(3, 0), by norm_num, by norm_num⟩
  · have hge2 : 2 ≤ a 2 :=
      a_ge_two_of_pair (t₁ := (5, 0)) (t₂ := (3, -1))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by decide)
    exact ⟨by omega, fun h1 => by omega⟩
  · have hge2 : 2 ≤ a 3 :=
      a_ge_two_of_pair (t₁ := (7, 0)) (t₂ := (5, -1))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by decide)
    exact ⟨by omega, fun h1 => by omega⟩
