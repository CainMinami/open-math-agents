import OMAReductions.R_oeis_a215702_c2_R1_H1_R1
import Mathlib

namespace GenFermatSieve

lemma progression {b q : ℕ} (hp : q.Prime) (hq : q ≠ 2)
    (dvd : q ∣ 1 + b^4096) : 8192 ∣ q-1 := by
  have : Fact q.Prime := ⟨hp⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at z
  have n : (b : ZMod q)^4096 ≠ 1 := by
    intro e
    rw [e,one_add_one_eq_two] at z
    exact hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)))
  have s : (b : ZMod q)^4096 = -1 := eq_neg_of_add_eq_zero_right z
  have u : (b : ZMod q)^8192 = 1 := by
    rw [show 8192 = 4096*2 by decide,pow_mul,s,neg_sq,one_pow]
  have h : (b : ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 8192 ≠ 0)] at u
    exact zero_ne_one u
  have ord : orderOf (b : ZMod q) = 8192 :=
    orderOf_eq_prime_pow (p:=2) (n:=12) n u
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one h

lemma exact_test {b k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (hd : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+b^(k*2) → 8192 ∣ q-1) :
    Nat.Prime (1+b^(k*2)) ↔ Even b ∧
      ∀ q ∈ (b^k).primesLE, 8192 ∣ q-1 → ¬ q ∣ 1+b^(k*2) := by
  have pos : 0 < b^k := pow_pos (by omega) _
  have sq : b^(k*2) = (b^k)^2 := pow_mul b k 2
  have big : 1 < b^(k*2) := by
    exact lt_of_eq_of_lt (pow_zero b).symm (Nat.pow_lt_pow_right hb (by omega))
  constructor
  · intro pr
    constructor
    · rcases Nat.even_or_odd b with he|ho
      · exact he
      have := pr.even_iff.mp (odd_one.add_odd (ho.pow (n:=k*2)))
      omega
    · intro q mem _ dv
      obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp mem
      have e := (Nat.prime_dvd_prime_iff_eq hp pr).mp dv
      have lt : b^k < b^(k*2) := Nat.pow_lt_pow_right hb (by omega)
      omega
  · rintro ⟨he,clear⟩
    by_contra np
    let q := (1+b^(k*2)).minFac
    have hp : Nat.Prime q := Nat.minFac_prime (by omega)
    have dv : q ∣ 1+b^(k*2) := Nat.minFac_dvd _
    have nq : q ≠ 2 := by
      intro e
      have odd : Odd (1 + b^(k*2)) := odd_one.add_even (he.pow_of_ne_zero (by omega))
      rw [e] at dv
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
    have le : q ≤ b^k := by
      have tt : q^2 ≤ 1+b^(k*2) := Nat.minFac_sq_le_self (by omega) np
      by_contra! l
      have := (Nat.pow_le_pow_left l 2).trans tt
      rw [sq] at this
      generalize b^k = a at this pos
      nlinarith
    exact clear q (Nat.mem_primesLE.mpr ⟨le,hp⟩) (hd q hp nq dv) dv

end GenFermatSieve

theorem OMA.solution : OMA.R_oeis_a215702_c2_R1_H1_R1.H1 := by
  intro b hb
  rw [show 4096 = 2048 * 2 by decide]
  apply GenFermatSieve.exact_test hb (by decide)
  intro q hp hq dv
  apply GenFermatSieve.progression (b:=b) hp hq
  rw [show 4096 = 2048 * 2 by decide]
  exact dv
