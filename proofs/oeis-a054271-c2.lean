import OMAStatements.S_oeis_a054271_c2

open OMA.S_oeis_a054271_c2

private theorem excluded (k n : ℕ) : ¬ OccursAt n (6 * k + 4) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  set p := Nat.nth Nat.Prime n
  change p.Prime at hp
  change ¬ ∃ q : ℕ, q.Prime ∧ q < p^2 ∧
    (∀ r : ℕ, r.Prime → r < p^2 → r ≤ q) ∧ p^2 - q = 6*k+4
  rintro ⟨q,hq,hlt,hmax,he⟩
  have h2 := hq.two_le
  have h5 := hmax 5 (by decide) (by omega)
  have h7 := hmax 7 (by decide) (by omega)
  have hn : p % 3 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h)
    rw [← e] at he
    norm_num at he
    omega
  have hs : p^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> rw [h] <;> decide
  have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp
    (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private theorem missing (n : ℕ) : ¬ OccursAt n 144 := by
  rintro ⟨q,hq,hlt,_,he⟩
  set p := Nat.nth Nat.Prime n
  have h2 := hq.two_le
  have hb : 13 ≤ p := by
    by_contra! h
    have : p^2 ≤ 12^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hb
  rw [ha] at he
  have eq : q = (a+1)*(a+25) := by
    have id : (13+a)^2 = (a+1)*(a+25)+144 := by ring
    omega
  rw [eq] at hq
  have e := (Nat.dvd_prime hq).mp (dvd_mul_left (a+25) (a+1))
  rcases e with h | h
  · omega
  · have : a = 0 := by nlinarith
    subst a
    exact (by decide : ¬ Nat.Prime ((0+1)*(0+25))) hq

theorem OMA.solution : type_of% @OMA.S_oeis_a054271_c2.main := by
  refine ⟨excluded, missing, fun h => ?_⟩
  obtain ⟨n,hn⟩ := (h 144 (by decide) (by decide) (by decide)).nonempty
  exact missing n hn
