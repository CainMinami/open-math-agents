import OMAReductions.R_oeis_a326825_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a326825_R2_H1_R1.H2 := by
  rintro C ⟨hc2,hwin⟩ z hz d r hd hr a b h0 hs
  have hC : C (a 0) := by
    rw [h0]
    suffices ∀ k : ℕ, C (2^k*z) from this r
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [pow_succ',mul_assoc,hc2]; exact ih
  have chain (k : ℕ) (hk : k ≤ d) :
      C (a k) ∧ (0 < k → 0 < a k ∧ 2^k*a k < a 0) := by
    induction k with
    | zero => exact ⟨hC,by omega⟩
    | succ k ih =>
      obtain ⟨hc,hb⟩ := ih (by omega)
      obtain ⟨h1,h2,h3,h4⟩ := hs k hk
      have hw := hwin _ _ h1 h2 h3
      rw [h4]
      refine ⟨hw.2.2.mp hc,fun _ => ⟨hw.1,?_⟩⟩
      rw [pow_succ,mul_assoc]
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw.2.1 (by positivity))
      by_cases he : k = 0
      · simp [he]
      · exact (hb (by omega)).2.le
  obtain ⟨hc,hb⟩ := chain d le_rfl
  have hlt := (hb hd).2
  rw [h0] at hlt
  refine ⟨a d,(hb hd).1,?_,hc⟩
  by_contra! h
  exact hlt.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) h)

