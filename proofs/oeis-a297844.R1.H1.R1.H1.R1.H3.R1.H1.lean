import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1_H3_R1

private def V (k : ℕ) := 125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41

private lemma residue (p r : ℕ) (he : 33*(1+p^5) = r^5) : p%5=4 := by
  have cert : ∀ a b : Fin 25,
      33*(1+a.val^5)%25 = b.val^5%25 → a.val%5=4 := by decide +kernel
  have hmod : 33*(1+(p%25)^5)%25=(r%25)^5%25 := by
    have e : 33*(1+(p%25)^5) ≡ r^5 [MOD 25] := by
      rw [← he]
      exact ((Nat.mod_modEq p 25).pow 5 |>.add_left 1).mul_left 33
    exact e.trans ((Nat.mod_modEq r 25).pow 5).symm
  have ht := cert ⟨p%25,by omega⟩ ⟨r%25,by omega⟩ hmod
  change p%25%5=4 at ht
  omega

private lemma small_coprime (k : ℕ) : (75:ℕ).Coprime (V k) := by
  have cert : ∀ t : Fin 75, (75:ℕ).Coprime (V t.val) := by decide +kernel
  have h : V (k%75) ≡ V k [MOD 75] := by
    have hk := Nat.mod_modEq k 75
    unfold V
    exact (((((hk.pow 4).mul_left 125).add ((hk.pow 3).mul_left 375)).add
      ((hk.pow 2).mul_left 425)).add (hk.mul_left 215)).add_right 41
  have hc : (75:ℕ).Coprime (V (k%75)) := cert ⟨k%75,by omega⟩
  rw [Nat.Coprime,Nat.gcd_comm] at hc ⊢
  exact h.gcd_eq.symm.trans hc

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro p r he
  have hr := residue p r he
  obtain ⟨k,rfl⟩ : ∃ k, p = 5*k+4 := ⟨p/5,by omega⟩
  change ∃ i : ℕ, 5*k+4 = 5*i+4 ∧ (75*(i+1)).Coprime (V i) ∧ 825*(i+1)*V i = r^5
  refine ⟨k,rfl,Nat.coprime_mul_iff_left.mpr ⟨small_coprime k,?_⟩,?_⟩
  · have h : V k = 1+(k+1)*(125*k^3+250*k^2+175*k+40) := by unfold V; ring
    rw [h,Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  · rw [← he]
    unfold V
    ring
