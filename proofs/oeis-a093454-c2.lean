import OMAStatements.S_oeis_a093454_c2

/- 二次幂估计与分类参考 thatnealpatel 的公开证明
https://github.com/thatnealpatel/proofs/blob/main/Proofs/NumberComplexity/A093454Refutation.lean
-/
open OMA.S_oeis_a093454_c2

private theorem small_lcm_order (s : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hs : ∀ x ∈ s, 0 < x ∧ x < 2 ^ k) :
    s.lcm id ≠ 0 ∧ (s.lcm id).factorization 2 < k := by
  induction s using Finset.induction_on with
  | empty => simpa using hk
  | insert x t h ih =>
    obtain ⟨hx, hlt⟩ := hs x (Finset.mem_insert_self x t)
    obtain ⟨ht, hb⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    have ha : x.factorization 2 < k := by
      by_contra! he
      exact hlt.not_ge (Nat.le_of_dvd hx
        ((Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mpr he))
    rw [Finset.lcm_insert]
    change Nat.lcm x (t.lcm id) ≠ 0 ∧ (Nat.lcm x (t.lcm id)).factorization 2 < k
    refine ⟨Nat.lcm_ne_zero hx.ne' ht, ?_⟩
    rw [Nat.factorization_lcm hx.ne' ht, Finsupp.sup_apply]
    exact max_lt ha hb

private theorem estimate (m : ℕ) (hm : 7 ≤ m) :
    (2 * m + 1) * (m + 1) < 2 ^ m ∧ 2 ^ m ∣ (2 * m).factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    constructor
    · nlinarith [ih.1]
    · rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ, mul_comm (2 ^ m)]
      exact mul_dvd_mul ⟨m + 1, by omega⟩ (dvd_mul_of_dvd_right ih.2 _)

theorem OMA.solution : type_of% @OMA.S_oeis_a093454_c2.main := by
  intro n hn
  by_cases h : n < 14
  · interval_cases n <;> decide
  let m := n / 2
  have hm : 7 ≤ m := by omega
  obtain ⟨hb, hd⟩ := estimate m hm
  have hu : n * (n + 1) ≤ (2 * m + 1) * (2 * m + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨hz, hl⟩ := small_lcm_order (block n) m (by omega) (by
    intro x hx
    obtain ⟨ha, hc⟩ := Finset.mem_Icc.mp hx
    have : n * (n + 1) < 2 * 2 ^ m := by nlinarith
    omega)
  apply iff_of_false
  · intro d
    exact hl.not_ge ((Nat.prime_two.pow_dvd_iff_le_factorization hz).mp
      (hd.trans ((Nat.factorial_dvd_factorial (by omega)).trans d)))
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
