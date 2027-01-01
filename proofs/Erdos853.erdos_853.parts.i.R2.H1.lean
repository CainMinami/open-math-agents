import OMAReductions.R_Erdos853_erdos_853_parts_i_R2
-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R2.H1 := by
  intro k _
  let d := 2 * k
  let F := Nat.factorial d
  let a := F * F
  let b (j : ℕ) := F * (F / j) + 1
  let I := Finset.Ioo 0 d
  let M := ∏ j ∈ I, b j
  have hF : 0 < F := Nat.factorial_pos d
  have hM : 0 < M :=
    Finset.prod_pos (s := I) (f := b) (fun j _ => Nat.succ_pos (F * (F / j)))
  have fac (j : ℕ) (hj : j ∈ I) : j ∣ F := by
    obtain ⟨hpos, hlt⟩ := Finset.mem_Ioo.mp hj
    exact Nat.dvd_factorial hpos (Nat.le_of_lt hlt)
  -- The factor indexed by j divides the corresponding interior shift.
  have hit (j : ℕ) (hj : j ∈ I) : b j ∣ a + j := by
    have he : j * b j = a + j := by
      change j * (F * (F / j) + 1) = F * F + j
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm j F, Nat.mul_div_cancel' (fac j hj)]
    rw [← he]
    exact Nat.dvd_mul_left (b j) j
  -- A common divisor with an endpoint divides the distance to it, hence F.
  have endpoint (x : ℕ) (hx : x = a ∨ x = a + d) : Nat.Coprime x M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    apply Nat.coprime_of_dvd'
    intro g _ hg hgb
    have hgj : g ∣ a + j := Nat.dvd_trans hgb (hit j hj)
    have hgF : g ∣ F := by
      rcases hx with h | h
      · rw [h] at hg
        exact Nat.dvd_trans ((Nat.dvd_add_iff_right hg).mpr hgj) (fac j hj)
      · rw [h] at hg
        have hdiff := Nat.dvd_sub hg hgj
        rw [Nat.add_sub_add_left] at hdiff
        have hlt : j < d := (Finset.mem_Ioo.mp hj).2
        exact Nat.dvd_trans hdiff (Nat.dvd_factorial (Nat.sub_pos_of_lt hlt) (Nat.sub_le d j))
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hgF (F / j))).mpr hgb
  refine ⟨M, a, hM, endpoint a (.inl rfl), endpoint (a + d) (.inr rfl), ?_⟩
  intro j hj hlt
  have hI : j ∈ I := Finset.mem_Ioo.mpr ⟨hj, hlt⟩
  have hq : 0 < F / j := Nat.div_pos (Nat.le_of_dvd hF (fac j hI)) hj
  have hb : 1 < b j := Nat.succ_lt_succ (Nat.mul_pos hF hq)
  have hdvd : b j ∣ Nat.gcd (a + j) M :=
    Nat.dvd_gcd (hit j hI) (Finset.dvd_prod_of_mem b hI)
  exact Nat.lt_of_lt_of_le hb (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (a + j) hM) hdvd)
