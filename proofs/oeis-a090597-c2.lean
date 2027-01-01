import OMAStatements.S_oeis_a090597_c2

open OMA.S_oeis_a090597_c2

private theorem oddJ (m : ℕ) : J (m+1) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [J]
    omega

private theorem powerJ (m : ℕ) : J (m+1) + J m = 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [J, pow_succ, ← ih]
    ring

private theorem L3 (m : ℕ) :
    2 * links (2*m+3) = J (2*m) + J m := by
  unfold links
  rw [if_neg (show (2*m+3)%2 ≠ 0 by omega),
    show 2*m+3-3 = 2*m by omega, show 2*m/2 = m by omega]
  cases m with
  | zero => decide
  | succ m =>
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    have := oddJ (2*m+1)
    have := oddJ m
    omega

private theorem L4 (m : ℕ) :
    2 * links (2*m+4) = J (2*m+1) + J (m+2) := by
  unfold links
  rw [if_pos (show (2*m+4)%2 = 0 by omega),
    show 2*m+4-3 = 2*m+1 by omega, show (2*m+4)/2 = m+2 by omega]
  have := oddJ (2*m)
  have ho : J (m+2) % 2 = 1 := oddJ (m+1)
  omega

private theorem splitIndex (n : ℕ) : ∃ m, n = 2*m ∨ n = 2*m+1 := by
  exact ⟨n/2, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a090597_c2.main := by
  constructor
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨m, rfl | rfl⟩ := splitIndex n
    · rw [show 4+2*m = 2*m+4 by omega]
      unfold knots total d
      rw [show 2*m+4-1 = 2*m+3 by omega,
        show 2*m+3-3 = 2*m by omega, show (2*m+3-2)/2 = m by omega,
        if_pos (show (2*m+4)%2 = 0 by omega), show (2*m+4-4)/2 = m by omega]
      have := L3 m
      have h := L4 m
      rw [J.eq_3 m] at h
      have := powerJ (2*m)
      have := powerJ m
      omega
    · rw [show 4+(2*m+1) = 2*m+5 by omega]
      unfold knots total d
      rw [show 2*m+5-1 = 2*m+4 by omega,
        show 2*m+4-3 = 2*m+1 by omega, show (2*m+4-2)/2 = m+1 by omega,
        if_neg (show (2*m+5)%2 ≠ 0 by omega)]
      have h := L3 (m+1)
      rw [show 2*(m+1)+3 = 2*m+5 by omega, show 2*(m+1) = 2*m+2 by omega] at h
      have := L4 m
      have hp : J (2*m+2) + J (2*m+1) = 2^(2*m+1) := powerJ (2*m+1)
      have hq : J (m+2) + J (m+1) = 2^(m+1) := powerJ (m+1)
      omega
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨m, rfl | rfl⟩ := splitIndex n
    · rw [show 10+2*m = 2*m+10 by omega,
        show 2*m+10-1 = 2*m+9 by omega,
        show 2*m+10-2 = 2*m+8 by omega,
        show 2*m+10-3 = 2*m+7 by omega,
        show 2*m+10-4 = 2*m+6 by omega,
        show 2*m+10-5 = 2*m+5 by omega,
        show 2*m+10-6 = 2*m+4 by omega,
        show 2*m+10-7 = 2*m+3 by omega]
      have h3 := L3 (m+0)
      rw [show 2*(m+0)+3 = 2*m+3 by omega, show 2*(m+0) = 2*m+0 by omega] at h3
      have h4 := L4 (m+0)
      rw [show 2*(m+0)+4 = 2*m+4 by omega, show 2*(m+0) = 2*m+0 by omega] at h4
      have h5 := L3 (m+1)
      rw [show 2*(m+1)+3 = 2*m+5 by omega, show 2*(m+1) = 2*m+2 by omega] at h5
      have h6 := L4 (m+1)
      rw [show 2*(m+1)+4 = 2*m+6 by omega, show 2*(m+1) = 2*m+2 by omega] at h6
      have h7 := L3 (m+2)
      rw [show 2*(m+2)+3 = 2*m+7 by omega, show 2*(m+2) = 2*m+4 by omega] at h7
      have h8 := L4 (m+2)
      rw [show 2*(m+2)+4 = 2*m+8 by omega, show 2*(m+2) = 2*m+4 by omega] at h8
      have h9 := L3 (m+3)
      rw [show 2*(m+3)+3 = 2*m+9 by omega, show 2*(m+3) = 2*m+6 by omega] at h9
      have h10 := L4 (m+3)
      rw [show 2*(m+3)+4 = 2*m+10 by omega, show 2*(m+3) = 2*m+6 by omega] at h10
      simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h3 h4 h5 h6 h7 h8 h9 h10
      have e1_2 : J (m+2) = J (m+1) + 2 * J m := J.eq_3 _
      have e1_3 : J (m+3) = J (m+2) + 2 * J (m+1) := J.eq_3 _
      have e1_4 : J (m+4) = J (m+3) + 2 * J (m+2) := J.eq_3 _
      have e1_5 : J (m+5) = J (m+4) + 2 * J (m+3) := J.eq_3 _
      have e1_6 : J (m+6) = J (m+5) + 2 * J (m+4) := J.eq_3 _
      have e1_7 : J (m+7) = J (m+6) + 2 * J (m+5) := J.eq_3 _
      have e1_8 : J (m+8) = J (m+7) + 2 * J (m+6) := J.eq_3 _
      have e3_2 : J (2*m+2) = J (2*m+1) + 2 * J (2*m) := J.eq_3 _
      have e3_3 : J (2*m+3) = J (2*m+2) + 2 * J (2*m+1) := J.eq_3 _
      have e3_4 : J (2*m+4) = J (2*m+3) + 2 * J (2*m+2) := J.eq_3 _
      have e3_5 : J (2*m+5) = J (2*m+4) + 2 * J (2*m+3) := J.eq_3 _
      have e3_6 : J (2*m+6) = J (2*m+5) + 2 * J (2*m+4) := J.eq_3 _
      have e3_7 : J (2*m+7) = J (2*m+6) + 2 * J (2*m+5) := J.eq_3 _
      have e3_8 : J (2*m+8) = J (2*m+7) + 2 * J (2*m+6) := J.eq_3 _
      linarith only [h3,h4,h5,h6,h7,h8,h9,h10,e1_2,e1_3,e1_4,e1_5,e3_2,e3_3,e3_4,e3_5,e3_6,e3_7]
    · rw [show 10+(2*m+1) = 2*m+11 by omega,
        show 2*m+11-1 = 2*m+10 by omega,
        show 2*m+11-2 = 2*m+9 by omega,
        show 2*m+11-3 = 2*m+8 by omega,
        show 2*m+11-4 = 2*m+7 by omega,
        show 2*m+11-5 = 2*m+6 by omega,
        show 2*m+11-6 = 2*m+5 by omega,
        show 2*m+11-7 = 2*m+4 by omega]
      have h4 := L4 (m+0)
      rw [show 2*(m+0)+4 = 2*m+4 by omega, show 2*(m+0) = 2*m+0 by omega] at h4
      have h5 := L3 (m+1)
      rw [show 2*(m+1)+3 = 2*m+5 by omega, show 2*(m+1) = 2*m+2 by omega] at h5
      have h6 := L4 (m+1)
      rw [show 2*(m+1)+4 = 2*m+6 by omega, show 2*(m+1) = 2*m+2 by omega] at h6
      have h7 := L3 (m+2)
      rw [show 2*(m+2)+3 = 2*m+7 by omega, show 2*(m+2) = 2*m+4 by omega] at h7
      have h8 := L4 (m+2)
      rw [show 2*(m+2)+4 = 2*m+8 by omega, show 2*(m+2) = 2*m+4 by omega] at h8
      have h9 := L3 (m+3)
      rw [show 2*(m+3)+3 = 2*m+9 by omega, show 2*(m+3) = 2*m+6 by omega] at h9
      have h10 := L4 (m+3)
      rw [show 2*(m+3)+4 = 2*m+10 by omega, show 2*(m+3) = 2*m+6 by omega] at h10
      have h11 := L3 (m+4)
      rw [show 2*(m+4)+3 = 2*m+11 by omega, show 2*(m+4) = 2*m+8 by omega] at h11
      simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h4 h5 h6 h7 h8 h9 h10 h11
      have e1_2 : J (m+2) = J (m+1) + 2 * J m := J.eq_3 _
      have e1_3 : J (m+3) = J (m+2) + 2 * J (m+1) := J.eq_3 _
      have e1_4 : J (m+4) = J (m+3) + 2 * J (m+2) := J.eq_3 _
      have e1_5 : J (m+5) = J (m+4) + 2 * J (m+3) := J.eq_3 _
      have e1_6 : J (m+6) = J (m+5) + 2 * J (m+4) := J.eq_3 _
      have e1_7 : J (m+7) = J (m+6) + 2 * J (m+5) := J.eq_3 _
      have e1_8 : J (m+8) = J (m+7) + 2 * J (m+6) := J.eq_3 _
      have e3_2 : J (2*m+2) = J (2*m+1) + 2 * J (2*m) := J.eq_3 _
      have e3_3 : J (2*m+3) = J (2*m+2) + 2 * J (2*m+1) := J.eq_3 _
      have e3_4 : J (2*m+4) = J (2*m+3) + 2 * J (2*m+2) := J.eq_3 _
      have e3_5 : J (2*m+5) = J (2*m+4) + 2 * J (2*m+3) := J.eq_3 _
      have e3_6 : J (2*m+6) = J (2*m+5) + 2 * J (2*m+4) := J.eq_3 _
      have e3_7 : J (2*m+7) = J (2*m+6) + 2 * J (2*m+5) := J.eq_3 _
      have e3_8 : J (2*m+8) = J (2*m+7) + 2 * J (2*m+6) := J.eq_3 _
      linarith only [h4,h5,h6,h7,h8,h9,h10,h11,e1_2,e1_3,e1_4,e1_5,e3_2,e3_3,e3_4,e3_5,e3_6,e3_7,e3_8]
