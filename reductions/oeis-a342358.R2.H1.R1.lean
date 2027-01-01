import OMAReductions.R_oeis_a342358_R2
import Mathlib

/-!
For odd r, the two-part of the divisor count divides the divisor sum.
Thus any integral harmonic mean K of r is odd. In the single-prime
extension case, cancelling the divisor sum gives 2K = (P+1)h with h
odd, forcing P to be 1 modulo 4.
-/

-- Source: https://oeis.org/A342358 (Bernard Schott)
-- Credit: Sudharsan Rajendiran (statement), @huynd2210 (reduction #406854)

namespace OMA.R_oeis_a342358_R2_H1_R1

open ArithmeticFunction Finset OMA.S_oeis_a342358
open scoped sigma Nat

-- Halving an even length factors off an even geometric multiplier.
private theorem geom {p : ℕ} (hp : Odd p) (e : ℕ) (he : 0 < e) :
    ∃ d : ℕ, Odd d ∧ e ∣ (∑ i ∈ range e, p^i) * d := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h : Odd e
    · exact ⟨e, h, dvd_mul_left _ _⟩
    rw [Nat.odd_iff] at h
    let k := e / 2
    have split : e = k + k := by dsimp [k]; omega
    obtain ⟨d, hd, hdiv⟩ := ih k (by omega) (by omega)
    have even : 2 ∣ 1 + p^k := by
      obtain ⟨a, ha⟩ := (hp.pow : Odd (p^k))
      omega
    have add : (∑ i ∈ range e, p^i) = (1 + p^k) * ∑ i ∈ range k, p^i := by
      rw [split, sum_range_add, add_mul, one_mul, Finset.mul_sum]
      simp only [pow_add]
    refine ⟨d, hd, ?_⟩
    rw [add, mul_assoc, show e = 2*k by omega]
    exact Nat.mul_dvd_mul even hdiv

private theorem scale {r : ℕ} (hr : 0 < r) (ho : Odd r) :
    ∃ d : ℕ, Odd d ∧ tau r ∣ OMA.S_oeis_a342358.sigma r * d := by
  have eq : OMA.S_oeis_a342358.sigma r = σ 1 r := by rw [sigma_one_apply]; rfl
  unfold tau
  rw [Nat.card_divisors hr.ne', eq, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hr.ne']
  simp only [mul_one]
  suffices aux : ∀ S : Finset ℕ, S ⊆ r.primeFactors → ∃ d : ℕ, Odd d ∧
      (∏ p ∈ S, (r.factorization p + 1)) ∣
        (∏ p ∈ S, ∑ i ∈ range (r.factorization p + 1), p^i) * d from
    aux _ (by exact fun _ h => h)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by decide, by simp⟩
  | @insert p S h ih =>
    intro hs
    have hp := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hs (mem_insert_self p S)))
    obtain ⟨a, ha, da⟩ := geom hp (r.factorization p + 1) (by omega)
    obtain ⟨b, hb, db⟩ := ih (fun q hq => hs (mem_insert_of_mem hq))
    refine ⟨a*b, ha.mul hb, ?_⟩
    rw [prod_insert h, prod_insert h, mul_mul_mul_comm]
    exact Nat.mul_dvd_mul da db

private theorem odd_mean {r K : ℕ} (hr : 0 < r) (ho : Odd r)
    (eq : r * tau r = OMA.S_oeis_a342358.sigma r * K) : Odd K := by
  obtain ⟨d, hd, z, hz⟩ := scale hr ho
  have ht : 0 < tau r := by
    have ht' : tau r = σ 0 r := by rw [sigma_zero_apply]; rfl
    rw [ht']
    exact sigma_pos _ _ hr.ne'
  apply (ho.mul hd).of_dvd_nat
  refine ⟨z, Nat.eq_of_mul_eq_mul_left ht ?_⟩
  calc
    tau r * (r*d) = r * tau r * d := by ring
    _ = OMA.S_oeis_a342358.sigma r * d * K := by rw [eq]; ring
    _ = tau r * (K*z) := by rw [hz]; ring

def H1 : Prop :=
  ∀ r : ℕ, 0 < r → Odd r → ∀ K : ℕ, Odd K → r * tau r = OMA.S_oeis_a342358.sigma r * K →
    ∀ B : ℕ, OMA.S_oeis_a342358.sigma r < B*r.totient →
    B*r.totient < OMA.S_oeis_a342358.sigma r + 2*r.totient →
    let P := (2*(B*r.totient)-1)/(B*r.totient-OMA.S_oeis_a342358.sigma r)
    P.Prime → B < P → P < 2*tau r → P % 8 = 1 →
    (∀ q ∈ r.primeFactors, q < P ∧ r.factorization q + 1 < P) →
    ∀ h : ℕ, h ∣ r → 2*K = (P+1)*h →
    OMA.S_oeis_a342358.sigma r * (P+1) ≠ B*r.totient*(P-1)

def H2 : Prop :=
  ∀ r : ℕ, 0 < r → Odd r → ∀ K : ℕ, Odd K → r * tau r = OMA.S_oeis_a342358.sigma r * K →
    ∀ B : ℕ, OMA.S_oeis_a342358.sigma r < B*r.totient →
    B*r.totient < OMA.S_oeis_a342358.sigma r + 2*r.totient →
    let P := (2*(B*r.totient)-1)/(B*r.totient-OMA.S_oeis_a342358.sigma r)
    P.Prime → B < P → P < 2*tau r → P % 8 = 5 →
    (∀ q ∈ r.primeFactors, q < P ∧ r.factorization q + 1 < P) →
    ∀ h : ℕ, h ∣ r → 2*K = (P+1)*h →
    OMA.S_oeis_a342358.sigma r * (P+1) ≠ B*r.totient*(P-1)

theorem main : H1 → H2 → OMA.R_oeis_a342358_R2.H1 := by
  intro one five r hr ho hmean B lo hi P pp bp lt top h hdiv he
  obtain ⟨K, hK⟩ := hmean
  have hk := odd_mean hr ho hK
  have pos : 0 < OMA.S_oeis_a342358.sigma r := by
    have eq : OMA.S_oeis_a342358.sigma r = σ 1 r := by rw [sigma_one_apply]; rfl
    rw [eq]
    exact sigma_pos _ _ hr.ne'
  have small : 2*K = (P+1)*h := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [hK] at he
    calc
      _ = 2 * (OMA.S_oeis_a342358.sigma r * K) := by ring
      _ = _ := by rw [he, mul_assoc]
  have classes : P % 8 = 1 ∨ P % 8 = 5 := by
    have even : 2 ∣ P+1 := by
      by_contra hn
      have a : Odd (P+1) := Nat.odd_iff.mpr (by omega)
      obtain ⟨i, hi⟩ := a.mul (ho.of_dvd_nat hdiv)
      omega
    obtain ⟨j, hj⟩ := even
    have div : j ∣ K := by
      refine ⟨h, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
      rw [small, hj, mul_assoc]
    obtain ⟨i, hi⟩ := hk.of_dvd_nat div
    have split := Nat.mod_add_div i 2
    omega
  rcases classes with h1 | h5
  · exact one r hr ho K hk hK B lo hi pp bp lt h1 top h hdiv small
  · exact five r hr ho K hk hK B lo hi pp bp lt h5 top h hdiv small

end OMA.R_oeis_a342358_R2_H1_R1
