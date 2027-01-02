import OMAReductions.R_oeis_a329565_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a329565_R1_H2_R1.H1 := by
  intro B b hb
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (2 * B + 4)
  let s := (Finset.range (B + 1)).erase b
  let d := fun x : ℕ => x + (q - b)
  let M := ∏ x ∈ s, d x
  have hM : M ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    dsimp [d]
    omega
  have hc : q.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
    have hlt := Finset.mem_range.mp hx'
    apply hprime.coprime_iff_not_dvd.mpr
    rintro ⟨k, hk⟩
    dsimp [d] at hk
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    have := Nat.mul_le_mul_left q hk2
    omega
  obtain ⟨p, hp, pp, he⟩ := Nat.forall_exists_prime_gt_and_modEq (q + B) hM hc
  refine ⟨p - b, by omega, ?_⟩
  intro x hx
  constructor
  · intro px
    by_contra hn
    have hxs : x ∈ s := Finset.mem_erase.mpr ⟨hn, Finset.mem_range.mpr (by omega)⟩
    have hd : d x ∣ M := Finset.dvd_prod_of_mem d hxs
    have hdiv : d x ∣ x + (p - b) := by
      have h := hd.trans he.symm.dvd'
      rw [show x + (p - b) = d x + (p - q) by dsimp [d]; omega]
      exact dvd_add (dvd_refl _) h
    rcases px.eq_one_or_self_of_dvd _ hdiv with h | h <;> dsimp [d] at h <;> omega
  · intro h
    rw [show x + (p - b) = p by omega]
    exact pp
