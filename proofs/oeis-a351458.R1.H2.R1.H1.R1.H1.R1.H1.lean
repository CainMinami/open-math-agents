import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction Finset

private lemma complementary {u : ℕ} (bad : u%3 = 2) : 3 ∣ sigma 1 u := by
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

private lemma power3 {p e : ℕ} (hp : p.Prime) (h3 : 3 ∣ sigma 1 (p^e))
    (res : p^e%3=1) : p%3 = 1 ∧ e%3=2 := by
  rw [sigma_one_apply_prime_pow hp] at h3
  have ge := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le, pow_succ] at ge
  have a := dvd_mul_of_dvd_left h3 (p-1)
  rw [Nat.dvd_iff_mod_eq_zero] at a
  have b := congrArg (fun x : ℕ => x%3) ge
  rw [Nat.add_mod,a,Nat.mul_mod (p^e),res] at b
  have r : p%3=1 := by simp at b; omega
  have c : (∑ i ∈ range (e+1), p^i) ≡ ∑ _i ∈ range (e+1), 1 [MOD 3] := by
    apply Nat.ModEq.sum
    intro x _
    simpa using (show p ≡ 1 [MOD 3] from r).pow x
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at c
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  unfold Nat.ModEq at c
  exact ⟨r,by omega⟩

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h hh hr core hd hn
  have ex : ∃ p ∈ h.primeFactors, 3 ∣ sigma 1 (p^h.factorization p) := by
    by_contra! no
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hh.ne'] at hd
    exact (Nat.prime_three.coprime_iff_not_dvd.mp
      (Nat.coprime_prod_right_iff.mpr (fun p hp => Nat.prime_three.coprime_iff_not_dvd.mpr
        (no p hp)))) hd
  obtain ⟨p,hp,hdp⟩ := ex
  have pr := Nat.prime_of_mem_primeFactors hp
  let e := h.factorization p
  let u := h/p^e
  have dv : p^e ∣ h := (pr.pow_dvd_iff_le_factorization hh.ne').mpr le_rfl
  have eq : h = p^e*u := (Nat.mul_div_cancel' dv).symm
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hh dv) (pow_pos pr.pos _)
  have cp : p.Coprime u := by
    rw [pr.coprime_iff_not_dvd, pr.dvd_iff_one_le_factorization hu.ne']
    unfold u
    rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.factorization_pow,
      Finsupp.smul_apply,pr.factorization]
    simp [e]
  have good : ¬ 3 ∣ sigma 1 u := by
    intro bad
    apply hn
    rw [eq,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left e)]
    exact Nat.mul_dvd_mul hdp bad
  have res : p^e%3=1 := by
    have r : h%3=1 := by omega
    rw [eq,Nat.mul_mod] at r
    have m : u%3 ≠ 2 := fun v => good (complementary v)
    have lt : u%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (u%3) <;> simp_all only [mul_zero,mul_one,Nat.mod_mod] <;> omega
  obtain ⟨rp,re⟩ := power3 pr hdp res
  have ne : e ≠ 2 := core p hp
  exact ⟨p,e/3,u,pr,rp,by omega,hu,cp,by rw [show 3*(e/3)+2=e by omega]; exact eq,good⟩
