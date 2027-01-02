import OMAStatements.S_oeis_a160464_c2

namespace OMA.S_oeis_a160464_c2

/- 先求缩放 Catalan 部分和，再精确计算它的分母。 -/
private def tail (n : ℕ) : ℚ :=
  (Nat.centralBinom n : ℚ) / 2 ^ (2*n-3)

private theorem tail_step (n : ℕ) (hn : 2 ≤ n) :
    2 * (n + 1 : ℚ) * tail (n+1) = (2 * n + 1) * tail n := by
  have h : ((n : ℚ) + 1) * Nat.centralBinom (n + 1) =
      2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold tail
  rw [show 2*(n+1)-3 = (2*n-3)+2 by omega, pow_add]
  field_simp
  linarith

private theorem partial_eq (n : ℕ) (hn : 2 ≤ n) :
    partialSum (n-1) = 4 - tail n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [partialSum, tail, show Nat.centralBinom 1 = 2 by decide,
      show Nat.centralBinom 2 = 6 by decide]
  | succ n hn ih =>
    have step : partialSum (n+1-1) = partialSum (n-1) +
        (Nat.centralBinom n : ℚ) / (n+1) / 4 ^ (n-1) := by
      unfold partialSum
      rw [show n+1-1 = n-1+1 by omega, Finset.sum_range_succ,
        show n-1+1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    have hpow : (4 : ℚ) ^ (n-1) = 2 ^ (2*n-3) * 2 := by
      rw [show (4 : ℚ) = 2^2 by norm_num, ← pow_mul,
        show 2*(n-1) = 2*n-3+1 by omega, pow_succ]
    rw [step, ih, hpow, show (Nat.centralBinom n : ℚ) / (n+1) / (2^(2*n-3)*2) =
      tail n / (2*(n+1)) by unfold tail; field_simp]
    have h := tail_step n hn
    field_simp
    linarith

private theorem val_step (n : ℕ) :
    padicValNat 2 (n+1) + padicValNat 2 (Nat.centralBinom (n+1)) =
      1 + padicValNat 2 (Nat.centralBinom n) := by
  have h := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ n)
  rw [padicValNat.mul (by omega) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by positivity) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide) (by omega), padicValNat.self (by decide),
    padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*n+1 by omega), add_zero] at h
  exact h

private theorem val_bound (n : ℕ) (hn : 2 ≤ n) :
    padicValNat 2 (Nat.centralBinom n) ≤ 2*n-3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : ¬ 2 ^ 2 ∣ Nat.centralBinom 2 := by decide
    rw [Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.centralBinom_ne_zero _)] at h
    omega
  | succ n hn ih =>
    have := val_step n
    omega

private theorem dyadic_den (a e : ℕ) (ha : a ≠ 0) (he : padicValNat 2 a ≤ e) :
    ((a : ℚ) / 2 ^ e).den = 2 ^ (e - padicValNat 2 a) := by
  have hg : Nat.gcd (2^e) a = 2 ^ padicValNat 2 a := by
    apply Nat.dvd_antisymm
    · obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2^e) a)
      have hd := Nat.gcd_dvd_right (2^e) a
      rw [hk, Nat.pow_dvd_iff_le_padicValNat (by decide) ha] at hd
      rw [hk]
      exact Nat.pow_dvd_pow _ hd
    · exact Nat.dvd_gcd (Nat.pow_dvd_pow _ he) pow_padicValNat_dvd
  have hr : (a : ℚ) / 2 ^ e = mkRat (a : ℤ) (2^e) := by
    rw [Rat.mkRat_eq_divInt, Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hr, Rat.den_mkRat, if_neg (by positivity), Int.natAbs_natCast, hg]
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← pow_add, Nat.sub_add_cancel he]

private theorem den_formula (n : ℕ) (hn : 2 ≤ n) :
    (partialSum (n-1)).den = 2 ^ (2*n-3 - padicValNat 2 (Nat.centralBinom n)) := by
  rw [partial_eq n hn, Rat.ofNat_sub_den]
  exact dyadic_den _ _ (Nat.centralBinom_ne_zero _) (val_bound n hn)

private theorem den_step (n : ℕ) (hn : 2 ≤ n) :
    ((partialSum (n+1-1)).den : ℚ) =
    2 * 2 ^ padicValNat 2 (n+1) * (partialSum (n-1)).den := by
  rw [den_formula _ (by omega), den_formula _ hn]
  have := val_step n
  have := val_bound n hn
  rw [show 2*(n+1)-3 - padicValNat 2 (Nat.centralBinom (n+1)) =
      (1 + padicValNat 2 (n+1)) + (2*n-3 - padicValNat 2 (Nat.centralBinom n)) by omega]
  push_cast
  rw [pow_add, pow_add, pow_one]

/- 偶数行和奇数行的 SF 分别与上面的分母增长率相乘。 -/
private theorem even_factor (k : ℕ) (hk : 2 ≤ k) :
    SF (2*k) * (2 * 2 ^ padicValNat 2 (2*k)) = (2 * (k : ℚ) - 1)^2 - 1 := by
  have hc : (if (k-2) % 2 = 0 then (2 : ℚ) else 1) * A160467 k =
      2 ^ padicValNat 2 k := by
    unfold A160467
    split
    · have hv : 1 ≤ padicValNat 2 k :=
        (Nat.pow_dvd_iff_le_padicValNat (by decide) (by omega : k ≠ 0)).mp (by
          rw [pow_one]
          omega)
      rw [← pow_succ', Nat.sub_add_cancel hv]
    · rw [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ k by omega)]
      norm_num
  rw [SF, if_pos (by omega), show 2*k/2 = k by omega, A045896, div_div, hc,
    padicValNat.mul (by decide) (by omega : k ≠ 0), padicValNat.self (by decide)]
  rw [Nat.cast_sub hk, pow_add, pow_one]
  push_cast
  field_simp
  ring

private theorem odd_factor (k : ℕ) (hk : 1 ≤ k) :
    SF (2*k+1) * (2 * 2 ^ padicValNat 2 (2*k+1)) =
      jump (2*k) * ((2 * (k : ℚ))^2 - 1) := by
  rw [SF, if_neg (by omega), show (2*k+1)/2 = k by omega, A000466, A043529,
    Nat.sub_add_cancel hk, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*k+1 by omega),
    jump, Nat.mul_comm 2 k, Nat.log_mul_base (by decide) (by omega), pow_succ 2 (Nat.log 2 k)]
  simp only [Nat.mul_right_cancel_iff (by decide : 0 < 2)]
  split <;> ring

private theorem sf_step (n : ℕ) (hn : 2 ≤ n) :
    SF (n+1) * (2 * 2 ^ padicValNat 2 (n+1)) = jump n * ((n : ℚ)^2 - 1) := by
  by_cases he : (n+1) % 2 = 0
  · have hj : jump n = 1 := by
      apply if_neg
      intro h
      have hlog := Nat.log_pos (by decide : 1 < 2) hn
      have hd : 2 ∣ n := h ▸ dvd_pow_self 2 (by omega : Nat.log 2 n ≠ 0)
      omega
    let k := (n+1)/2
    have hn' : n+1 = 2*k := by unfold k; omega
    have hnq : (n : ℚ) = 2*(k : ℚ)-1 := by
      have h : (n : ℚ)+1 = 2*k := by exact_mod_cast hn'
      linarith
    rw [hj, one_mul, hn', hnq]
    exact even_factor k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    push_cast
    exact odd_factor k (by omega)

private def scale (n : ℕ) : ℚ := (partialSum (n-1)).den * FF n

private theorem scale_step (n : ℕ) (hn : 2 ≤ n) :
    scale (n+1) = jump n * ((n : ℚ)^2 - 1) * scale n := by
  unfold scale
  rw [den_step n hn, FF, if_neg (by omega), ← sf_step n hn]
  ring

/- 从原三角形的首列缩放公式推出行和递推。 -/
private theorem log_step (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℚ) ^ (Nat.log 2 n + 1) =
      jump n * 2 ^ (Nat.log 2 (n-1) + 1) := by
  have hi : Nat.log 2 (n-1) = Nat.log 2 n ↔ 2 ^ Nat.log 2 n ≠ n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      Nat.log_eq_log_succ_iff (by decide : 1 < 2) (by omega : n-1 ≠ 0)
  unfold jump
  split
  · rename_i he
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-1)
    have hle : n ≤ 2 ^ (Nat.log 2 (n-1) + 1) := by omega
    have hu := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_pow (by decide)] at hu
    have hl := Nat.log_mono_right (b := 2) (Nat.sub_le n 1)
    have hne : Nat.log 2 (n-1) ≠ Nat.log 2 n := fun h => hi.mp h he
    rw [pow_succ' 2 (Nat.log 2 n), show Nat.log 2 n = Nat.log 2 (n-1)+1 by omega]
  · rename_i he
    rw [hi.mpr he, one_mul]

private theorem p_step (n : ℕ) (hn : 2 ≤ n) :
    p (n+1) = jump n * n * (2*n+1) / 2 * p n := by
  have hf : Nat.factorial (2*(n+1)-1) =
      (2*n+1) * (2*n * Nat.factorial (2*n-1)) := by
    rw [show 2*(n+1)-1 = 2*n+1 by omega, Nat.factorial_succ]
    have h := Nat.factorial_succ (2*n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at h
    rw [h]
  have hp : (4 : ℚ)^n = 4^(n-1) * 4 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold p
  rw [hf, Nat.add_sub_cancel, log_step n hn, hp]
  push_cast
  ring

private theorem first_step (n : ℕ) (hn : 2 ≤ n) :
    eta (n+1) 0 = jump n * ((n : ℚ)^2 * eta n 0 - p n / 2) := by
  have h0 : eta n 0 = p n * c n := by
    cases n with
    | zero => omega
    | succ m => rw [eta]
  rw [eta, h0, p_step n hn, c, if_neg (by omega)]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  field_simp

private theorem beyond (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : n ≤ j+1) :
    eta n j = 0 := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    cases j <;> simp [eta, c]
  | succ n hn ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [eta, ih j (by omega), ih (j+1) (by omega)]
      ring

private def row (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n-1), eta n j

private theorem row_step (n : ℕ) (hn : 2 ≤ n) :
    row (n+1) = jump n * (((n : ℚ)^2 - 1) * row n - p n / 2) := by
  have hshift : (∑ j ∈ Finset.range (n-1), eta n (j+1)) + eta n 0 = row n := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, beyond n (by omega) (n-1) (by omega),
      add_zero]
    rfl
  unfold row at *
  rw [show n+1-1 = n-1+1 by omega, Finset.sum_range_succ', first_step n hn]
  simp only [eta, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linear_combination jump n * (n : ℚ)^2 * hshift

/- 同步归纳。第一式控制首列递推引入的非齐次项。 -/
private theorem identities (n : ℕ) (hn : 2 ≤ n) :
    p n = ((n : ℚ)-1) * tail n * scale n ∧
    row n = -(4 - tail n) * scale n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hd : (partialSum (2-1)).den = 1 := by
      rw [partial_eq 2 le_rfl]
      norm_num [tail, show Nat.centralBinom 2 = 6 by decide]
    unfold scale
    rw [hd]
    norm_num [p, tail, row, eta, c, FF, show Nat.centralBinom 2 = 6 by decide,
      Nat.factorial]
  | succ n hn ih =>
    have h := tail_step n hn
    constructor
    · rw [p_step n hn, ih.1, scale_step n hn]
      push_cast
      linear_combination -jump n * n * ((n : ℚ)-1) * scale n / 2 * h
    · rw [row_step n hn, ih.2, ih.1, scale_step n hn]
      linear_combination -jump n * ((n : ℚ)-1) * scale n / 2 * h

end OMA.S_oeis_a160464_c2

open OMA.S_oeis_a160464_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a160464_c2.main := by
  intro n hn
  change row n = _
  rw [(identities n hn).2, ← partial_eq n hn, A119951, ← Rat.mul_den_eq_num]
  unfold scale
  ring
