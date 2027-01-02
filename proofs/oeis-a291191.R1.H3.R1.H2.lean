import OMAReductions.R_oeis_a291191_R1_H3_R1

/-!
Write `a = u + 2p` and `b = v + 2q`; then `x = u + p`, `y = p`, `z = v + q`, `w = q` work:
`2 (x² + y² + z² + w²) = a² + u² + b² + v² = 2n`.
-/

theorem OMA.solution : OMA.R_oeis_a291191_R1_H3_R1.H2 := by
  unfold OMA.R_oeis_a291191_R1_H3_R1.H2
  intro n a b r u v h1 hr hu hv hua hvb
  obtain ⟨p, rfl⟩ : ∃ p, a = u + 2 * p := ⟨(a - u) / 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, b = v + 2 * q := ⟨(b - v) / 2, by omega⟩
  refine ⟨u + p, p, v + q, q, ?_, by ring, by ring⟩
  have h : 2 * n = 2 * ((u + p) ^ 2 + p ^ 2 + (v + q) ^ 2 + q ^ 2) := by rw [h1, hr]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h
