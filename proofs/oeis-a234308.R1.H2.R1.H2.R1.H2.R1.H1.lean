import OMAReductions.R_oeis_a234308_R1_H2_R1_H2_R1_H2_R1

/-! Two independent totient constructions for each n from 336 to 670.
Each twenty-bit entry contains a pair of ten-bit witnesses, k then j.
Both pairs of surrounding primes are checked by the kernel.
Credit: @luciusacarr for the statement. The totient evaluator is adapted
from my A392283 proof, https://github.com/lefttosolve2/open-math-agents/pull/428228. -/

namespace TotientTwins

private def data : ℕ := 0x200e0780d0180200a990040100c040c80200802004010b4111180300816004010781602c0203005048060280f00812004010100200c04014040500e07803008460040101c0403c300082d004010640a9b2780c004038220080300801004010401c024020083c00401008030040100803004019a80a0881a008130040100401048160080500401030030380300838004010081b00401024070140f01c1408c0404402168040780600805004010f0040303c0d80a018421200f008150040105036014050502a0180f018070100a00c1500c0a0500604c0300830004010241a03c0601c0e07802008210040100811004010080400401004010c00401c0b0501e0080300401118030300703c0b028030080b00401008140040100c060100a00e1e078120581a0b8060b00d0240a1380401c02048030081d004010500300804004011180600803004010240c1200601c1f0340502408030020081d0040104030020060183a0300700805004010080600401038030083600401048020600e07812050040380f0501f0340300807004010240603c0300803004011081f0604c02c150403c03c1e031f008c0402806009f000801004010040101405020230380408805014070082300401078050600301c0c050230080300401004010400303c0300803008010040109002008230040100804004010344201c060683107005008060040100808004020100f00c280181d008040040100c06078060341e118021301e0600e0a80206003008100040109c0402c150902a0400300807004010300405006028140780d020020600c00804004010040102407028190080f0040101c0703c050140903006040040280200809004020582200818004010080500401028030080e00401034280280a01406020140601302996014020200a01c06030070140f02848040020081400401128020080500401054130a803060121f8025e80300805004010081000401004010401701804138300100300c040081400401068180100f00c0a1183c06402008280040100809004010100700c021080e2a0060402d008140040102c020e006108030081c004010c806030030780f028050300202002008060040101403018050d0320115800c060080600401240060280403c020200403002018070281e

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


-- Two fixed cutoffs replace trial division for the larger witnesses.
private def cert (p : ℕ) : Prop :=
  (p ≤ 32 ∧ p.Prime) ∨ (32 < p ∧ p ≤ 32^2 ∧ p.Coprime (32).factorial) ∨
    (1000 < p ∧ p ≤ 1000^2 ∧ p.Coprime (1000).factorial)

private theorem sound {p : ℕ} (h : cert p) : p.Prime := by
  have aux (b : ℕ) (hb : 1 < b) (lo : b < p) (hi : p ≤ b^2) (c : p.Coprime b.factorial) : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
    have le : m ≤ b := by nlinarith [Nat.le_sqrt.mp hs]
    have one := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) le)
    rw [c.gcd_eq_one] at one
    exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one one)
  rcases h with h | h | h
  · exact h.2
  · exact aux 32 (by decide) h.1 h.2.1 h.2.2
  · exact aux 1000 (by decide) h.1 h.2.1 h.2.2

private def valid (n k j : ℕ) : Prop :=
  0 < k ∧ k < n ∧ 0 < j ∧ j < n ∧
  cert (phi 20 (k^2) * phi 20 (n-k) - 1) ∧
  cert (phi 20 (k^2) * phi 20 (n-k) + 1) ∧
  cert ((phi 20 j)^2 * phi 20 (n-j) - 1) ∧
  cert ((phi 20 j)^2 * phi 20 (n-j) + 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem check : ∀ i : Fin 335,
    valid (i.val+336) ((data >>> (20*i.val)) % 1024)
      ((data >>> (20*i.val+10)) % 1024) := by
  unfold valid cert
  decide +kernel

theorem solve : OMA.R_oeis_a234308_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  let i : Fin 335 := ⟨n-336,by omega⟩
  let k := (data >>> (20*i.val)) % 1024
  let j := (data >>> (20*i.val+10)) % 1024
  have h : valid n k j := by
    have e := check i
    rwa [show i.val+336 = n by dsimp [i]; omega] at e
  unfold valid at h
  obtain ⟨a,b,c,d,h⟩ := h
  have hk : k^2 < 2^20 := by
    have t : k^2 ≤ 670^2 := Nat.pow_le_pow_left (by omega) _
    exact t.trans_lt (by decide)
  rw [correct 20 (k^2) (pow_pos a 2) hk, correct 20 (n-k) (by omega) (by norm_num; omega),
    correct 20 j c (by norm_num; omega), correct 20 (n-j) (by omega) (by norm_num; omega)] at h
  exact ⟨⟨k,a,b,sound h.1,sound h.2.1⟩,⟨j,c,d,sound h.2.2.1,sound h.2.2.2⟩⟩

end TotientTwins

theorem OMA.solution : OMA.R_oeis_a234308_R1_H2_R1_H2_R1_H2_R1.H1 := TotientTwins.solve
