import OMAReductions.R_oeis_a347827_R1

open OMA.S_oeis_a347827

private lemma set_P_finite (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  set B : ℕ := 16 * n + 1
  set S : Finset ℕ := Finset.range B
  refine ((S ×ˢ (S ×ˢ (S ×ˢ S))).finite_toSet).subset (fun ⟨w, x, y, z⟩ hP => ?_)
  rcases (show P n w x y z from hP) with ⟨_, hdvd, hsum⟩
  have hw_le : w ≤ n := by
    have : w ≤ w ^ 4 := Nat.le_self_pow (by omega) w
    omega
  have hx_le : x ≤ n := by
    have : x ≤ x ^ 4 := Nat.le_self_pow (by omega) x
    omega
  have hquot : (y ^ 2 + 23 * z ^ 2) / 16 ≤ n := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq_le : q ≤ n := by rw [hq, Nat.mul_div_cancel_left _ (by omega)] at hquot; exact hquot
  have hyz_le : y ^ 2 + 23 * z ^ 2 ≤ 16 * n := by rw [hq]; omega
  have hy2 : y ≤ y ^ 2 := Nat.le_self_pow (by omega) y
  have hz2 : z ≤ z ^ 2 := Nat.le_self_pow (by omega) z
  have hy_lt : y < B := by omega
  have hz_lt : z < B := by omega
  simp only [S, B, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
  exact ⟨by omega, by omega, hy_lt, hz_lt⟩

private lemma a_pos_of {n w x y z : ℕ} (h : P n w x y z) : 0 < a n :=
  Set.Nonempty.ncard_pos (set_P_finite n) ⟨(w, x, y, z), h⟩

theorem OMA.solution : OMA.R_oeis_a347827_R1.H1 := by
  refine ⟨fun x => ?_, fun k x => ?_, fun n hn11 => ?_⟩
  · exact a_pos_of (w := 0) (x := x) (y := 0) (z := 0) ⟨Or.inl rfl, ⟨0, by norm_num⟩, by simp⟩
  · refine a_pos_of (w := 2 ^ k) (x := x) (y := 0) (z := 0) ⟨Or.inr ⟨k, rfl⟩, ⟨0, by norm_num⟩, ?_⟩
    have hp : (2 ^ k) ^ 4 = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
    simp [hp]
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a_pos_of (w := 0) (x := 0) (y := 0) (z := 0) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 4) (z := 0) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 3) (z := 1) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 5) (z := 1) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 8) (z := 0) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 1) (y := 8) (z := 0) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 2) (z := 2) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 1) (y := 2) (z := 2) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 6) (z := 2) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 0) (y := 11) (z := 1) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 0) (x := 1) (y := 11) (z := 1) ⟨Or.inl rfl, by norm_num, by norm_num⟩
    · exact a_pos_of (w := 1) (x := 1) (y := 11) (z := 1) ⟨Or.inr ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
