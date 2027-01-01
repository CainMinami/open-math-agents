import OMAReductions.R_mo_417511_R2_H2_R1_H2_R1_H2_R1

/-! Every odd composite from 303 to 603 has a smaller prime with at
least as large a totient. No square or divisibility exceptions needed.
Credit: @sashaMSU. Totient computation adapted from my #428228.
Source: https://mathoverflow.net/questions/417511 -/
namespace EarlierPrime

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


-- Four bits per odd input, recording half the distance to the witness.
private def earlier (i : ℕ) :=
  let bits := 0x1132132154321321132132154321321987654321165432132121432121432165432121121432132121321154321154321432121432132121321321432132121154321321765432121121765
  303 + 2*i - 2*((bits >>> (4*i)) % 16)

private theorem prime {p : ℕ} (h : 32 < p ∧ p ≤ 1024 ∧ p.Coprime (32).factorial) : p.Prime := by
  obtain ⟨hl,hu,c⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
  have le : m ≤ 32 := by nlinarith [Nat.le_sqrt.mp hs]
  have one := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) le)
  rw [c.gcd_eq_one] at one
  exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one one)

set_option maxRecDepth 4096 in
private theorem table : ∀ i : Fin 151, let n := 303+2*i.val
    let m := earlier i.val
    (32 < n ∧ n ≤ 1024 ∧ n.Coprime (32).factorial) ∨
    (32 < m ∧ m ≤ 1024 ∧ m.Coprime (32).factorial) ∧ m < n ∧ phi 10 n ≤ m-1 := by
  decide +kernel

theorem solve (n : ℕ) (lo : 302 < n) (hi : n ≤ 604) (odd : Odd n) (hc : ¬ n.Prime) :
    ∃ m : ℕ, m.Prime ∧ m < n ∧ n.totient ≤ m.totient := by
  rw [Nat.odd_iff] at odd
  let i : Fin 151 := ⟨(n-303)/2,by omega⟩
  have h := table i
  dsimp only at h
  rw [show 303 + 2 * i.val = n by dsimp [i]; omega] at h
  obtain ⟨cp,lt,le⟩ := h.resolve_left (fun hn => hc (prime hn))
  have hp := prime cp
  rw [correct 10 n (by omega) (by norm_num; omega), ← Nat.totient_prime hp] at le
  exact ⟨_,hp,lt,le⟩
end EarlierPrime

theorem OMA.solution : OMA.R_mo_417511_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd hc _ _ _
  obtain ⟨m,hp,lt,le⟩ := EarlierPrime.solve n lo hi odd hc
  exact ⟨m,hp.pos,lt,le⟩
