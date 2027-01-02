import OMAReductions.R_oeis_a101045_R1

open OMA.S_oeis_a101045

theorem OMA.solution : OMA.R_oeis_a101045_R1.H1 := by
  intro x B
  let D := 2 * (x.factorial)
  have hD : 0 < D := by unfold D; exact Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (D+1)
  have hc : p.Coprime D := hpp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hD h).not_gt hp)
  obtain ⟨q,hq,hqp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq
    (p+2*B) hD.ne' hc
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show p ≤ q by omega)).mp hm.symm
  let m := x.factorial*t
  have he : p + 2*m = q := by
    rw [show 2*m = D*t by unfold m D; ring,← ht]
    omega
  have mb : B < m := by omega
  refine ⟨m,mb,?_⟩
  have ne : {r : ℕ | r.Prime ∧ (r+2*m).Prime}.Nonempty := ⟨p,hpp,he.symm ▸ hqp⟩
  have hh : (lp m).Prime ∧ (lp m + 2*m).Prime := Nat.sInf_mem ne
  by_contra! e
  have hd : lp m ∣ x.factorial := Nat.dvd_factorial hh.1.pos e
  have hdiv : lp m ∣ lp m + 2*m :=
    dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd t) _)
  have := (Nat.prime_dvd_prime_iff_eq hh.1 hh.2).mp hdiv
  omega

