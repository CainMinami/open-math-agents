import OMAReductions.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1

-- Step OeisA219791.conjecture_2.R1.H2.R1.H1.R1.H1
-- Credit: @CosmicCrusader23
-- A cube-root survivor of the form y^2 + 1 is either prime or a product of two distinct primes.

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1.H1 := by
  intro k m j hk hm hj
  dsimp only
  set b := 4 * j * (m - j)
  set x := b ^ (2 ^ k) + 1
  intro hlt
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjm : j ≤ m / 2 := (Finset.mem_Icc.mp hj).2
  have hb_pos : 1 ≤ b := by
    have : 1 ≤ m - j := by omega
    unfold b
    nlinarith
  set y := b ^ (2 ^ (k - 1))
  have hy_pos : 1 ≤ y := Nat.one_le_pow _ _ hb_pos
  have hx_eq : x = y ^ 2 + 1 := by
    unfold x y
    rw [← pow_mul]
    have hexp : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hexp]
  have hx2 : 2 ≤ x := by nlinarith
  by_cases hxp : x.Prime
  · simp [hxp, ArithmeticFunction.moebius_apply_prime hxp]
  · simp only [hxp, ite_false]
    set p := x.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpx : p ∣ x := Nat.minFac_dvd x
    set q := x / p
    have hpq : p * q = x := Nat.mul_div_cancel' hpx
    have hq_ne0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpq
      omega
    have hq_ne1 : q ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hpq
      exact hxp (hpq ▸ hp)
    have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne0
    have hq_prime : q.Prime := by
      by_contra hqn
      have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self hq_pos hqn
      have hqmp : q.minFac.Prime := Nat.minFac_prime hq_ne1
      have hqmd : q.minFac ∣ x := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [mul_comm, hpq]⟩
      have hple : p ≤ q.minFac := Nat.minFac_le_of_dvd hqmp.two_le hqmd
      have hp2 : p ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left hple 2) hsq
      have hp3 : p ^ 3 ≤ x := by
        calc
          p ^ 3 = p * p ^ 2 := by ring
          _ ≤ p * q := Nat.mul_le_mul_left p hp2
          _ = x := hpq
      exact lt_irrefl _ (lt_of_lt_of_le hlt hp3)
    have hp_ne_q : p ≠ q := by
      intro heq
      have hsq : y ^ 2 + 1 = p ^ 2 := by
        rw [← hx_eq, ← hpq, heq, sq]
      by_cases hpy : p ≤ y
      · have : p ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hpy 2
        omega
      · have : (y + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        nlinarith
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq_prime).mpr hp_ne_q
    rw [← hpq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq_prime]
    norm_num
