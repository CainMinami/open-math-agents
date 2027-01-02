import OMAReductions.R_oeis_a392283_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! No terms of A392283 between 766 and 2472 inclusive.
Remove a least prime factor at each recursion. The multiplier is p if
another copy survives, and p-1 otherwise. The size bound ensures fuel.
Credit: @sashaMSU. Statement by @gblacher2. -/

namespace TotientGap

private def phi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := n.minFac
    let q := n / p
    (if q % p = 0 then p else p-1) * phi k q

private theorem correct (k n : ℕ) (hn : 0 < n) (hb : n < 2^k) :
    phi k n = n.totient := by
  induction k generalizing n with
  | zero => simp at hb; omega
  | succ k ih =>
    rw [phi]
    split
    · subst n; simp
    next h =>
      let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime h
      have e : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq : 0 < q := Nat.pos_of_mul_pos_left (e.symm ▸ hn : 0 < p * q)
      have hsmall : q < 2^k := by
        rw [pow_succ] at hb
        have := Nat.mul_le_mul_right q hp.two_le
        omega
      change (if q % p = 0 then p else p-1) * phi k q = _
      rw [ih q hq hsmall]
      split
      · next hd => exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hd)).symm.trans (congrArg Nat.totient e)
      · next hd => exact (Nat.totient_mul_of_prime_of_not_dvd hp (mt Nat.mod_eq_zero_of_dvd hd)).symm.trans (congrArg Nat.totient e)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem check : ∀ i : Fin 1707, (i.val + 766 + 3) % phi 12 (i.val + 766) ≠ 0 := by
  decide +kernel

theorem gap (n : ℕ) (lo : 766 ≤ n) (hi : n ≤ 2472) : ¬ n.totient ∣ n + 3 := by
  have h := check ⟨n-766, by omega⟩
  change (n-766+766+3) % phi 12 (n-766+766) ≠ 0 at h
  rw [Nat.sub_add_cancel lo, correct 12 n (by omega) (by norm_num; omega)] at h
  exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

end TotientGap

theorem OMA.solution : OMA.R_oeis_a392283_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ _ _ hd
  exact (TotientGap.gap m (by omega) hi hd).elim
