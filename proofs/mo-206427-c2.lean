import OMAStatements.S_mo_206427_c2

open OMA.S_mo_206427_c2

private theorem close_residue {k p a v : ℕ} (hp : 0 < p) (hu : p ≤ 2 * (k + 1))
    (h : |(a : ℝ) / p * v - (round ((a : ℝ) / p * v) : ℝ)| < 1 / ((k : ℝ) + 1)) :
    (a : ZMod p) * v = 0 ∨ (a : ZMod p) * v = 1 ∨ (a : ZMod p) * v = -1 := by
  let n : ℤ := round ((a : ℝ) / p * v)
  let z : ℤ := (a : ℤ) * v - p * n
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hu' : (p : ℝ) ≤ 2 * ((k : ℝ) + 1) := by exact_mod_cast hu
  have hz : |(z : ℝ)| < 2 := by
    have he : (z : ℝ) = (p : ℝ) * ((a : ℝ) / p * v - n) := by
      dsimp [z]
      push_cast
      field_simp
      <;> ring
    rw [he, abs_mul, abs_of_pos hp']
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left h hp') ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    exact hu'
  have hi : |z| < 2 := by exact_mod_cast hz
  have he : (z : ZMod p) = (a : ZMod p) * v := by
    simp [z]
  rw [← he]
  rw [abs_lt] at hi
  rcases show z = 0 ∨ z = 1 ∨ z = -1 by omega with h0 | h1 | hn
  · simp [h0]
  · simp [h1]
  · simp [hn]

private theorem necessary {k : ℕ} {V : Finset ℕ} (h : ¬ Lonely k V) : Covers k V := by
  intro p hp _ hu
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : ∃ v ∈ V, p ∣ v
  · exact Or.inl hd
  right
  intro b hb
  let a := (b⁻¹).val
  have ha : a < p := ZMod.val_lt _
  have ht : (a : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by positivity, (div_le_one (by exact_mod_cast hp.pos : (0 : ℝ) < p)).2
      (by exact_mod_cast ha.le)⟩
  unfold Lonely at h
  push Not at h
  obtain ⟨v, hv, hbad⟩ := h _ ht
  have hab : b * (a : ZMod p) = 1 := by
    simpa [a] using mul_inv_cancel₀ hb
  have he : b * ((a : ZMod p) * v) = v := by rw [← mul_assoc, hab, one_mul]
  refine ⟨v, hv, ?_⟩
  rcases close_residue hp.pos hu hbad with hz | ho | hn
  · rw [hz, mul_zero] at he
    exact (hd ⟨v, hv, (ZMod.natCast_eq_zero_iff v p).mp he.symm⟩).elim
  · rw [ho, mul_one] at he
    exact Or.inl he.symm
  · rw [hn, mul_neg, mul_one] at he
    exact Or.inr he.symm

theorem OMA.solution : type_of% @OMA.S_mo_206427_c2.main := by
  intro k _ P
  constructor
  · intro h V hV hP
    by_contra hn
    exact hn (h V hV hP (necessary hn))
  · exact fun h V hV hP _ => h V hV hP
