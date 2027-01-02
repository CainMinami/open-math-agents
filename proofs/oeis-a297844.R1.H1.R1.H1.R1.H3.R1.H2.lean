import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1_H3_R1

private def V (k : ℕ) := 125*k^4 + 375*k^3 + 425*k^2 + 215*k + 41

private lemma split_fifth (x y z : ℕ) (hc : x.Coprime y) (he : x*y = z^5) :
    (∃ a : ℕ, x = a^5) ∧ (∃ b : ℕ, y = b^5) := by
  have h₁ : IsUnit (gcd x y) := Nat.isUnit_iff.mpr hc
  have h₂ : IsUnit (gcd y x) := Nat.isUnit_iff.mpr hc.symm
  exact ⟨exists_eq_pow_of_mul_eq_pow h₁ he,
    exists_eq_pow_of_mul_eq_pow h₂ ((mul_comm y x).trans he)⟩

private lemma incompatible (k a b : ℕ) (ha : 75*(k+1) = a^5)
    (hb : 11*V k = b^5) : False := by
  have test : ∀ i : Fin 31,
      (∀ j : Fin 31, 75*(i.val+1)%31 ≠ j.val^5%31) ∨
      (∀ j : Fin 31, 11*V i.val%31 ≠ j.val^5%31) := by decide +kernel
  have hk := Nat.mod_modEq k 31
  rcases test ⟨k%31,by omega⟩ with h|h
  · apply h ⟨a%31,by omega⟩
    have hs := (hk.add_right 1).mul_left 75
    rw [ha] at hs
    exact hs.trans ((Nat.mod_modEq a 31).pow 5).symm
  · apply h ⟨b%31,by omega⟩
    have hv : V (k%31) ≡ V k [MOD 31] := by
      unfold V
      exact (((((hk.pow 4).mul_left 125).add ((hk.pow 3).mul_left 375)).add
        ((hk.pow 2).mul_left 425)).add (hk.mul_left 215)).add_right 41
    have hs := hv.mul_left 11
    rw [hb] at hs
    exact hs.trans ((Nat.mod_modEq b 31).pow 5).symm

private lemma allocation (k a : ℕ) (ha : 825*(k+1) = a^5) :
    ∃ t : ℕ, 5*(k+1) = 165^4*t^5 := by
  have div (p : ℕ) (hp : p.Prime) (hd : p ∣ 825) : p ∣ a :=
    hp.dvd_of_dvd_pow (show p ∣ a^5 by rw [← ha]; exact dvd_mul_of_dvd_left hd _)
  have h₃ := div 3 (by decide) (by decide)
  have h₅ := div 5 (by decide) (by decide)
  have h₁₁ := div 11 (by decide) (by decide)
  obtain ⟨t,rfl⟩ : 165 ∣ a := by omega
  refine ⟨t,?_⟩
  rw [mul_pow] at ha
  linarith only [ha]

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro k r hc he
  change (75*(k+1)).Coprime (V k) at hc
  change 825*(k+1)*V k = r^5 at he
  change ∃ t b : ℕ, 5*(k+1) = 165^4*t^5 ∧ V k = b^5
  have h₁₁ : Nat.Prime 11 := by decide
  by_cases h : 11 ∣ V k
  · have hh : (75*(k+1)).Coprime 11 := hc.of_dvd_right h
    have e : 75*(k+1)*(11*V k) = r^5 := by rw [← he]; ring
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := split_fifth _ _ _ (Nat.coprime_mul_iff_right.mpr ⟨hh,hc⟩) e
    exact (incompatible k a b ha hb).elim
  · have hh : (11:ℕ).Coprime (V k) := h₁₁.coprime_iff_not_dvd.mpr h
    have hfull : (825*(k+1)).Coprime (V k) := by
      rw [show 825*(k+1) = 11*(75*(k+1)) by ring]
      exact Nat.coprime_mul_iff_left.mpr ⟨hh,hc⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := split_fifth _ _ _ hfull he
    obtain ⟨t,ht⟩ := allocation k a ha
    exact ⟨t,b,ht,hb⟩
