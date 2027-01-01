import OMAStatements.S_mo_210144_c2

open OMA.S_mo_210144_c2 Finset Filter Real

private theorem bounds (L : ℕ) (h : 2 ≤ L) :
    Nat.primeCounting (L + 1) ≤ P L ∧
    P L ≤ 2 ^ Nat.primeCounting L * L ^ Nat.sqrt L := by
  have hn : L ≠ 0 := by omega
  unfold P
  constructor
  · rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn (fun p => p - 1)
    · intro p hp
      obtain ⟨hu, hp'⟩ := Nat.mem_primesLE.mp hp
      have := hp'.two_le
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, Nat.lcmUpto_ne_zero L⟩, ?_⟩
      · exact dvd_lcm (f := id) (show p - 1 ∈ Icc 1 L from mem_Icc.mpr (by omega))
      · simpa [Nat.sub_add_cancel hp'.one_le] using hp'
    · intro p hp q hq he
      have := Nat.two_le_of_mem_primesLE hp
      have hq' := Nat.two_le_of_mem_primesLE hq
      dsimp at he
      omega
  · refine (card_filter_le _ _).trans ?_
    rw [Nat.card_divisors (Nat.lcmUpto_ne_zero L), Nat.primeFactors_lcmUpto]
    calc
      _ ≤ ∏ p ∈ Nat.primesLE L, 2 * (if p ≤ Nat.sqrt L then L else 1) := by
        apply prod_le_prod' 
        intro p hp
        rw [Nat.factorization_lcmUpto L (Nat.prime_of_mem_primesLE hp)]
        split
        · have := Nat.log_lt_self p hn
          omega
        · next ht =>
          have := Nat.log_lt_of_lt_pow hn (lt_of_not_ge (mt Nat.le_sqrt'.mpr ht))
          omega
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_const, Nat.primesLE_card_eq_primeCounting,
          ← prod_filter, prod_const]
        have hs : ((Nat.primesLE L).filter fun p => p ≤ Nat.sqrt L) ⊆ Icc 1 (Nat.sqrt L) := by
          intro p hp
          exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le,
            (mem_filter.mp hp).2⟩
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (by simpa using card_le_card hs))

theorem OMA.solution : type_of% @OMA.S_mo_210144_c2.main := by
  refine ⟨bounds, ?_⟩
  have hπ := Chebyshev.eventually_primeCounting_le (ε := 0.01) (by norm_num)
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (s := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 0.01 by norm_num)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hπ,
    tendsto_natCast_atTop_atTop.eventually hs] with L h hp he
  have hx : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hl := log_pos hx
  have hx0 : 0 < (L : ℝ) := by linarith
  rw [Nat.floor_natCast] at hp
  change ‖log (L : ℝ) ^ (2 : ℝ)‖ ≤ 0.01 * ‖(L : ℝ) ^ (1 / 2 : ℝ)‖ at he
  rw [← sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at he
  have hr : (L.sqrt : ℝ) ≤ √(L : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' L
  have hb : log 4 + 0.01 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hp' : (Nat.primeCounting L : ℝ) * log L ≤ 1.4 * L :=
    ((le_div_iff₀ hl).mp hp).trans (mul_le_mul_of_nonneg_right hb hx0.le)
  have ha : (Nat.primeCounting L : ℝ) * log 2 * log L ≤ 0.98 * L := by
    calc
      _ = (Nat.primeCounting L : ℝ) * log L * log 2 := by ring
      _ ≤ 1.4 * L * 0.7 := by
        gcongr
        linarith [Real.log_two_lt_d9]
      _ = _ := by ring
  have hc : (L.sqrt : ℝ) * log L ^ 2 ≤ 0.01 * L := by
    calc
      _ ≤ √(L : ℝ) * (0.01 * √(L : ℝ)) := by gcongr
      _ = _ := by rw [← mul_assoc, mul_comm _ (0.01 : ℝ), mul_assoc, mul_self_sqrt hx0.le]
  refine le_trans (b := (2 : ℝ) ^ Nat.primeCounting L * (L : ℝ) ^ L.sqrt)
    (by exact_mod_cast (bounds L h).2) ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, le_div_iff₀ hl]
  linarith only [ha, hc]
