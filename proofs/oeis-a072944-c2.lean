import OMAStatements.S_oeis_a072944_c2

open Filter Topology OMA.S_oeis_a072944_c2

private theorem phi_bound (b : ℕ) : ∀ a : ℕ, (b*a).totient ≤ b*a.totient := by
  induction b using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro a
    by_cases h : p ∣ a
    · have g := Nat.totient_gcd_mul_totient_mul p a
      rw [Nat.gcd_eq_left h, mul_assoc] at g
      have e := Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hp.pos) g
      exact (e.trans (mul_comm _ _)).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul b c hb hc =>
    intro a
    rw [mul_assoc, mul_assoc]
    exact (hb _).trans (Nat.mul_le_mul_left _ (hc a))

private def start (k : ℕ) := 2 * 3^(k+3)

private theorem persist (k i j : ℕ) (h : i+j = k+3) :
    2 * 3^j ∣ orbit (start k) i := by
  induction i generalizing j with
  | zero =>
    rw [zero_add] at h
    subst j
    exact dvd_refl _
  | succ i ih =>
    have d := ih (j+1) (by omega)
    have e : 3^(j+1) ∣ orbit (start k) i := dvd_trans (dvd_mul_left _ _) d
    have t := Nat.totient_dvd_of_dvd e
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), mul_comm] at t
    rw [orbit]
    apply Nat.dvd_sub _ t
    apply dvd_mul_of_dvd_right
    rw [pow_succ, ← mul_assoc] at d
    exact dvd_trans (dvd_mul_right _ _) d

private theorem growth (k i : ℕ) (hi : i ≤ k+2) :
    5 * orbit (start k) i ≤ 3 * orbit (start k) (i+1) := by
  have d : 6 ∣ orbit (start k) i := by
    have h := persist k i (k+2-i+1) (by omega)
    rw [pow_succ', ← mul_assoc] at h
    exact dvd_trans (dvd_mul_right _ _) h
  rw [orbit]
  obtain ⟨b, hb⟩ := d
  rw [hb, mul_comm 6 b]
  have t := phi_bound b 6
  rw [show Nat.totient 6 = 2 by decide] at t
  omega

private theorem delay (k : ℕ) (hs : ∃ M, Stable (start k) M) :
    k ≤ recordN (start k) := by
  have h : Stable (start k) (N (start k)) :=
    Nat.sInf_mem (s := {M | Stable (start k) M}) hs
  have lower : 2 ≤ start k := by
    unfold start
    have : 0 < (3:ℕ)^(k+3) := by positivity
    omega
  refine le_trans ?_ (Finset.le_sup (f := N) (Finset.mem_Icc.mpr ⟨lower, le_rfl⟩))
  by_contra! bad
  have eq := h.2 (k+4) (by omega)
  rw [show k+4-1 = k+3 by omega, Nat.add_sub_cancel] at eq
  have pos : ∀ i, 0 < orbit (start k) i := by
    intro i
    induction i with
    | zero => exact lt_of_lt_of_le (by decide : 0 < 2) lower
    | succ i ih => rw [orbit]; have := Nat.totient_le (orbit (start k) i); omega
  have a := growth k k (by omega)
  have b := growth k (k+1) (by omega)
  have c := growth k (k+2) (by omega)
  change 5 * orbit (start k) (k+1) ≤ 3 * orbit (start k) (k+2) at b
  change 5 * orbit (start k) (k+2) ≤ 3 * orbit (start k) (k+3) at c
  have := pos k
  omega

private theorem logb (k : ℕ) : Real.log (start k) ≤ 1 + ((k : ℝ)+3)*2 := by
    unfold start
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith [mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ (k:ℝ)+3 by positivity)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072944_c2.main) := by
  rintro ⟨hs, C, lo, hi, lim⟩
  obtain ⟨B, hB⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 6/5)))
  let k := B + 100
  have large : k < start k := by
    unfold start
    have h : k+3 < 2^(k+3) := Nat.lt_two_pow_self
    have t : (2:ℕ)^(k+3) ≤ 3^(k+3) := Nat.pow_le_pow_left (by decide) _
    omega
  have hk : 100 ≤ k := by unfold k; omega
  have hx : 2 ≤ start k := by omega
  have low : (k : ℝ) ≤ recordN (start k) := by exact_mod_cast delay k (hs _ hx)
  have lp : 0 < Real.log (start k) := Real.log_pos (by exact_mod_cast (show 1 < start k by omega))
  have cp : 0 < C := by linarith
  have up := (div_lt_iff₀ (mul_pos cp lp)).mp (hB (start k) (by unfold k at *; omega))
  have kr : (100:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [low, up, kr, logb k, mul_lt_mul_of_pos_right hi lp]
