import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n p hn hnp hodd hp hp5 hcop hmin hndvd
  have := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have : n.minFac ≠ 2 := fun e => hodd.not_two_dvd_nat (e ▸ Nat.minFac_dvd n)
  have m3 : 3 ≤ n.minFac := by omega
  have := hp.eq_one_or_self_of_dvd 2
  have := hp.eq_one_or_self_of_dvd 3
  have := Nat.mod_lt n hp.pos
  have k (r : ZMod p) (e : (n : ZMod p) = r) (f : r ^ 2 = 1) : False :=
    hndvd ((ZMod.natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_sub (by nlinarith), Nat.cast_pow, e, f]; simp))
  have : n % p ≠ 1 := fun h => k 1 (by rw [← ZMod.natCast_mod, h]; simp) (by simp)
  have : n % p ≠ p - 1 := fun h => k (-1) (by rw [← ZMod.natCast_mod, h, Nat.cast_sub hp.one_le]; simp) (by simp)
  have : n % p ≠ 0 := fun h => hp.ne_one (hcop.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨q, k, hq, hk, hd, hx⟩ := h n p (by nlinarith) hnp hodd m3 hp (by omega) (by omega) (by omega) hmin
  exact ⟨_, hq.isPrimePow.pow (by omega), hd, hx⟩
