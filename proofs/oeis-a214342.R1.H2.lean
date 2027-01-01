import OMAReductions.R_oeis_a214342_R1

theorem OMA.solution : OMA.R_oeis_a214342_R1.H2 := by
  intro p S hp sc sb sp q hq
  let : Fact q.Prime := ⟨hq⟩
  by_cases low : q ≤ 37
  · refine ⟨p % q,Nat.mod_lt _ hq.pos,?_⟩
    intro u hu h
    have hdiv : q ∣ u.1*p+u.2 := by
      rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h
    have hl : p ≤ u.1*p := Nat.le_mul_of_pos_left _ (by have := (sb u hu).1; omega)
    have eq := ((Nat.dvd_prime (sp u hu)).mp hdiv).resolve_left hq.ne_one
    omega
  let root := fun u : ℕ × ℕ => -(u.2 : ZMod q) / (u.1 : ZMod q)
  obtain ⟨z,hz⟩ : ∃ z : ZMod q, z ∉ S.image root := by
    by_contra! h
    have small := (Finset.card_le_card (show Finset.univ ⊆ S.image root from fun z _ => h z)).trans
      Finset.card_image_le
    rw [Finset.card_univ,ZMod.card,sc] at small
    omega
  refine ⟨z.val,z.val_lt,?_⟩
  intro u hu hdiv
  have hz0 : ((u.1*z.val+u.2 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at hz0
  have hu0 : (u.1 : ZMod q) ≠ 0 := by
    obtain ⟨e,_,he⟩ := (sb u hu).2
    rw [he, Nat.cast_pow]
    apply pow_ne_zero
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => low ((Nat.le_of_dvd (by decide : 0 < 10) hd).trans (by decide))
  apply hz
  refine Finset.mem_image.mpr ⟨u,hu,?_⟩
  apply (div_eq_iff hu0).mpr
  linear_combination -hz0

