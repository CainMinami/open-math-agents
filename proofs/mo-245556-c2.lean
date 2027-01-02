import OMAStatements.S_mo_245556_c2

open OMA.S_mo_245556_c2

private theorem bound (a : ℤ) (n q k : ℕ) (h : solves a n) (hq : q.Prime)
    (hd : q ^ (k + 1) ∣ n) : (q : ℤ) ^ k ∣ a := by
  have hn : q ^ k ∣ n := dvd_trans (pow_dvd_pow q (by omega : k ≤ k + 1)) hd
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow_succ hq] at ht
  have ht' : q ^ k ∣ n.totient := dvd_trans (dvd_mul_right _ _) ht
  have H : (q : ℤ) ^ k ∣ (n.totient : ℤ) := by exact_mod_cast ht'
  have N : (q : ℤ) ^ k ∣ (n : ℤ) := by exact_mod_cast hn
  simpa only [mul_sub, mul_one, sub_sub_cancel] using
    dvd_sub (dvd_mul_of_dvd_right N a) (H.trans h.2.2)

private theorem powers (a : ℤ) (q k : ℕ) (hq : q.Prime) (hk : 0 < k) :
    solves a (q ^ (k + 1)) ↔ (q : ℤ) ^ k ∣ a := by
  refine ⟨fun h => bound a _ q k h hq dvd_rfl, fun h => ?_⟩
  refine ⟨one_lt_pow₀ hq.one_lt (by omega), ?_, ?_⟩
  · rw [pow_succ]
    exact Nat.not_prime_mul (ne_of_gt (one_lt_pow₀ hq.one_lt hk.ne')) hq.ne_one
  · rw [Nat.totient_prime_pow_succ hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    exact mul_dvd_mul h (sub_one_dvd_pow_sub_one _ _)

theorem OMA.solution : type_of% @OMA.S_mo_245556_c2.main := by
  refine ⟨bound, powers, ?_, ?_⟩
  · intro a ha
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ha
    refine ⟨_, (powers a q 1 hq (by decide)).2 ?_⟩
    rw [pow_one, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact hd
  · intro p hp
    refine ⟨(powers p p 1 hp (by decide)).2 (by simp), ?_⟩
    intro q k hq hk h
    have hd : q ^ k ∣ p := by exact_mod_cast (powers p q k hq hk).1 h
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((dvd_pow_self q hk.ne').trans hd)
    subst q
    refine ⟨rfl, ?_⟩
    by_contra he
    have h2 := (pow_dvd_pow p (by omega : 2 ≤ k)).trans hd
    have := Nat.le_of_dvd hp.pos h2
    nlinarith [hp.one_lt]
