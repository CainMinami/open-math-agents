import OMAReductions.R_oeis_a338472_R1_H2_R2_H2_R1_H2_R1

/-!
A prime divisor bound for the finite interval of A338472.
-/
-- Credit: @qwe75983 with OpenAI Codex

/-- Every prime factor of a composite candidate gives a cubic lower bound.
In this range that would force a squarefree divisor of 210. -/
private theorem interval_prime (n : ℕ) (lo : 210 < n) (hi : n ≤ 1220)
    (test : ∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n / q - 1) ∧ q ∣ (n / q - 1)) :
    n.Prime := by
  by_contra composite
  have proper (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : 1 < n / q := by
    have eq := Nat.mul_div_cancel' hd
    by_contra! h
    rcases Nat.eq_zero_or_pos (n / q) with hz|hz
    · rw [hz, mul_zero] at eq
      omega
    rw [show n / q = 1 by omega, mul_one] at eq
    exact composite (eq ▸ hq)
  have sf : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hh
    have hd : q ∣ n := dvd_trans (dvd_mul_right q q) hh
    have div := (Nat.dvd_div_iff_mul_dvd hd).mpr hh
    have sub := (test q hq hd).2
    have := proper q hq hd
    have one := Nat.dvd_sub div sub
    rw [show n / q - (n / q - 1) = 1 by omega] at one
    exact hq.not_dvd_one one
  have small : n.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) := by
    intro q hm
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have lt : q < 11 := by
      by_contra! large
      obtain ⟨h₁,h₂⟩ := test q hq hd
      have cp : Nat.Coprime q (q-1) :=
        (Nat.coprime_self_sub_right (by omega : 1 ≤ q)).mpr (Nat.coprime_one_right _)
      have := proper q hq hd
      have le := Nat.le_of_dvd (by omega : 0 < n/q-1) (cp.mul_dvd_of_dvd_of_dvd h₂ h₁)
      have lb : 11 * 10 ≤ q * (q-1) := Nat.mul_le_mul large (by omega)
      have h : 11 * 111 ≤ q * (n/q) := Nat.mul_le_mul large (by omega)
      rw [Nat.mul_div_cancel' hd] at h
      omega
    have := hq.two_le
    interval_cases q <;> first | decide | norm_num at hq
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) small
  rw [Nat.prod_primeFactors_of_squarefree sf] at h
  have d : n ∣ 210 := by norm_num at h; exact h
  exact (not_le.mpr lo) (Nat.le_of_dvd (by decide) d)

theorem OMA.solution : OMA.R_oeis_a338472_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi _ test
  exact interval_prime n (by omega) (by omega) test
