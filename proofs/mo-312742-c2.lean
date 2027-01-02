import OMAStatements.S_mo_312742_c2

theorem OMA.solution : type_of% @OMA.S_mo_312742_c2.main := by
  intro m hm r s f g hrs hr hs hsum htr
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
    show 2 * (k + 2) - 2 = 2 * k + 2 by omega] at hr hs hsum htr ⊢
  set t : ℤ := (2 : ℤ) ^ k
  have ht : 0 < t := by positivity
  have hpow1 : (2 : ℤ) ^ (k + 1) = 2 * t := by simp [t, pow_succ]; ring
  have hpow2 : (2 : ℤ) ^ (k + 2) = 4 * t := by simp [t, pow_succ]; ring
  have hpow3 : (2 : ℤ) ^ (2 * k + 2) = 4 * t ^ 2 := by
    rw [pow_add, mul_comm 2 k, pow_mul]; simp [t]; ring
  simp only [hpow1, hpow2, hpow3] at hr hs hsum htr ⊢
  have hrfac : (r - (t - 1)) * (r + (2 * t + 1)) = 0 := by linear_combination hr
  have hsfac : (s - (t - 1)) * (s + (2 * t + 1)) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hrfac with hr1 | hr2 <;>
    rcases mul_eq_zero.mp hsfac with hs1 | hs2
  · linarith
  · have hreq : r = t - 1 := by linarith
    have hseq : s = -(2 * t + 1) := by linarith
    rw [hreq, hseq] at htr
    have h3tf : t * (3 * f - 4 * (4 * t ^ 2 - 1)) = 0 := by
      linear_combination htr + (2 * t + 1) * hsum
    have hf : 3 * f = 4 * (4 * t ^ 2 - 1) := by
      have := (mul_eq_zero.mp h3tf).resolve_left ht.ne'
      linarith
    have hg : 3 * g = (2 * t - 2) * (4 * t + 1) := by
      linear_combination 3 * hsum - hf
    exact ⟨hreq, hseq, hf, hg⟩
  · linarith
  · linarith
