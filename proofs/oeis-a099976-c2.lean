import OMAStatements.S_oeis_a099976_c2

open OMA.S_oeis_a099976_c2

private theorem cancelTwos (k : ℕ) :
    oddPart (Nat.centralBinom k) = a001790 k := by
  let m := Nat.centralBinom k
  have hm : 0 < m := Nat.centralBinom_pos k
  have hd : 2 ^ m.factorization 2 ∣ m :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
  have hpow : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; rfl
  have hle : 2 ^ m.factorization 2 ≤ 2 ^ (2 * k) := by
    rw [← hpow]
    exact (Nat.le_of_dvd hm hd).trans (Nat.centralBinom_le_four_pow k)
  have hg : Nat.gcd m (4 ^ k) = 2 ^ m.factorization 2 := by
    rw [hpow]
    apply Nat.dvd_antisymm
    · obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (Nat.gcd_dvd_right m (2 ^ (2 * k)))
      have hi' : 2 ^ i ∣ m := hi ▸ Nat.gcd_dvd_left m (2 ^ (2 * k))
      rw [hi]
      exact pow_dvd_pow 2 ((Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hi')
    · exact Nat.dvd_gcd hd (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle))
  exact congrArg (fun d => m / d) hg.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a099976_c2.main := by
  intro n
  unfold a a063079
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 4 * n + 2 = 2 * (2 * n + 1) by omega]
  exact cancelTwos (2 * n + 1)
