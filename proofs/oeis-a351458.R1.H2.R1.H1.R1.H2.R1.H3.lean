import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset

private lemma complementarySq {u : ℕ} (bad : u%3 = 2) : 3 ∣ sigma 1 u := by
  have d : 3 ∣ ∑ x ∈ u.divisors, (x + u/x) := by
    apply Finset.dvd_sum
    intro x hx
    have eq := congrArg (fun n : ℕ => n%3) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1)
    change x*(u/x)%3 = u%3 at eq
    rw [Nat.mul_mod, bad] at eq
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have a : x%3 < 3 := Nat.mod_lt _ (by decide)
    have b : (u/x)%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (x%3) <;> interval_cases ((u/x)%3) <;> norm_num at *
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors u (fun x => x), ← two_mul] at d
  rw [sigma_one_apply]
  exact (Nat.prime_three.dvd_mul.mp d).resolve_left (by decide)

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h hh hr core no p hp
  obtain ⟨pr,dv,hn⟩ := Nat.mem_primeFactors.mp hp
  let e := h.factorization p
  have lo : 1 ≤ e := (pr.dvd_iff_one_le_factorization hn).mp dv
  have ne : e ≠ 2 := core p hp
  have forbid : ¬ 3 ∣ sigma 1 (p^e) := by
    intro hd
    apply no
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hh.ne']
    exact hd.trans (dvd_prod_of_mem (fun q => sigma 1 (q^h.factorization q)) hp)
  have nz : p%3 ≠ 0 := by
    intro eq
    have := (Nat.dvd_iff_mod_eq_zero.mpr eq).trans dv
    omega
  by_cases r : p%3=1
  · refine Or.inl ⟨r,?_⟩
    have c : (∑ i ∈ range (e+1), p^i) ≡ ∑ _i ∈ range (e+1), 1 [MOD 3] := by
      apply Nat.ModEq.sum
      intro x _
      simpa using (show p ≡ 1 [MOD 3] from r).pow x
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at c
    rw [sigma_one_apply_prime_pow pr,Nat.dvd_iff_mod_eq_zero] at forbid
    unfold Nat.ModEq at c
    change e%3 ≠ 2
    omega
  · have r' : p%3=2 := by omega
    have ev : e%2=0 := by
      by_contra bad
      apply forbid
      apply complementarySq
      have sq : p^2%3=1 := by rw [Nat.pow_mod,r']
      rw [show e=2*(e/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,sq,r']
      simp
    exact Or.inr ⟨r',Nat.even_iff.mpr ev,show 4 ≤ e by omega⟩
