import OMAReductions.R_oeis_a248597_c2_R1

-- Among 0,1,2 at most one point can annul a primitive linear form
-- modulo an odd prime. The first pair works even at 2.
private lemma separated {p a b : ℕ} (hp : p.Prime) (hab : a.Coprime b) :
    (¬ (p ∣ b ∧ p ∣ a+b)) ∧ (2 < p →
      (¬ (p ∣ b ∧ p ∣ a*2+b)) ∧ (¬ (p ∣ a+b ∧ p ∣ a*2+b))) := by
  have bad (ha : p ∣ a) (hb : p ∣ b) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt ha hb hab
  have first : ¬ (p ∣ b ∧ p ∣ a+b) := fun ⟨hb,h⟩ =>
    bad ((Nat.dvd_add_iff_left hb).mpr h) hb
  refine ⟨first, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨hb, h₂⟩
    exact bad ((hp.dvd_mul.mp ((Nat.dvd_add_iff_left hb).mpr h₂)).resolve_right
      (fun he => (Nat.le_of_dvd (by decide : 0 < 2) he).not_gt h)) hb
  · rintro ⟨h₁,h₂⟩
    rw [show a*2+b = a+(a+b) by omega] at h₂
    have ha := (Nat.dvd_add_iff_left h₁).mpr h₂
    exact bad ha ((Nat.dvd_add_iff_right ha).mpr h₁)

theorem OMA.solution : OMA.R_oeis_a248597_c2_R1.H3 := by
  intro r a b d hr hr2 h hrd he p hp
  obtain ⟨hab,had⟩ := Nat.coprime_mul_iff_right.mp h
  have h₁ := separated hp hab
  have h₂ := separated hp (Nat.coprime_mul_iff_left.mpr ⟨had,hrd⟩)
  by_contra! hf
  have h0 := hp.dvd_mul.mp (hf 0)
  have h1 := hp.dvd_mul.mp (hf 1)
  simp only [mul_zero, zero_add, mul_one] at h0 h1
  rcases hp.two_le.eq_or_lt with htwo | hodd
  · subst p
    have hr' : ¬ 2 ∣ r := (Nat.coprime_primes Nat.prime_two hr).mpr hr2.ne
      |> Nat.prime_two.coprime_iff_not_dvd.mp
    have par : 2 ∣ d ↔ 2 ∣ b := by
      obtain ⟨k,hk⟩ := he
      rw [← show 2 ∣ b*r ↔ 2 ∣ b by simp [Nat.prime_two.dvd_mul, hr']]
      omega
    have hb := h0.elim id par.mp
    exact h1.elim (fun h => h₁.1 ⟨hb,h⟩) (fun h => h₂.1 ⟨par.mpr hb,h⟩)
  · have h2 := hp.dvd_mul.mp (hf 2)
    have h₃ := h₁.2 hodd
    have h₄ := h₂.2 hodd
    rcases h0 with hb | hd
    · have h' := h1.resolve_left (fun h => h₁.1 ⟨hb,h⟩)
      exact h2.elim (fun h => h₃.1 ⟨hb,h⟩) (fun h => h₄.2 ⟨h',h⟩)
    · have h' := h1.resolve_right (fun h => h₂.1 ⟨hd,h⟩)
      exact h2.elim (fun h => h₃.2 ⟨h',h⟩) (fun h => h₄.1 ⟨hd,h⟩)

