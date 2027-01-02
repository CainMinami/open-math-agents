import OMAReductions.R_oeis_a260411_R1_H1_R1

/-!
`a ^ 2 + 2 b ^ 2 = 8 m + 1` forces `a = 2 c + 1` and `b = 2 d`, and then
`d ^ 2 + c (c + 1) / 2 = m`. Both `d` and `c` are positive: otherwise `8 m + 1` or `m`
would be a square, but it is `≡ 2 (mod 5)` and no square is.
-/

theorem OMA.solution : OMA.R_oeis_a260411_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a260411_R1_H1_R1.H3
  intro m a b hm hab
  have key : ∀ x : ℕ, x ^ 2 % 5 ≠ 2 := by
    intro x
    rw [Nat.pow_mod]
    have h := Nat.mod_lt x (by norm_num : 5 > 0)
    generalize x % 5 = r at h ⊢
    interval_cases r <;> decide
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
  · have : 2 * (2 * c ^ 2 + b ^ 2) = 8 * m + 1 := by rw [← hab]; ring
    omega
  obtain ⟨d, rfl | rfl⟩ := Nat.even_or_odd' b
  swap
  · have : 4 * (c ^ 2 + c + 2 * d ^ 2 + 2 * d) + 3 = 8 * m + 1 := by rw [← hab]; ring
    omega
  have h : 4 * (c ^ 2 + c + 2 * d ^ 2) + 1 = 8 * m + 1 := by rw [← hab]; ring
  have hcc : c * (c + 1) = 2 * (c * (c + 1) / 2) :=
    (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self c)).symm
  have hc2 : c * (c + 1) = c ^ 2 + c := by ring
  refine ⟨d, c, ?_, ?_, ?_⟩
  · by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have h2 : (2 * c + 1) ^ 2 = 8 * m + 1 := by rw [← hab]; ring
    have := key (2 * c + 1)
    omega
  · by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    have := key d
    omega
  · omega
