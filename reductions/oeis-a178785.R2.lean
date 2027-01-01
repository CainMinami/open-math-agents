import OMAStatements.S_oeis_a178785
import Mathlib

/-!
The digit condition at two leaves exactly two choices of exponent.
For every odd prime the ordinary divisor condition suffices. After
summing, an alleged solution must balance the prime powers contributed
by the geometric sums on a finite set of odd primes containing 17 and 241.
-/

open OMA.S_oeis_a178785 Finset
namespace OMA.R_oeis_a178785_R2

def H1 : Prop :=
  ∀ L : ℕ, Odd L → (∀ p : ℕ, L.factorization p ≤ 11) → kPerfect 11 (2^12 * L) →
    4097 * (∑ d ∈ L.divisors, d) = 8192 * L

def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 17 ∈ S → 241 ∈ S →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ 1 ≤ e p ∧ e p ≤ 11) →
    let G := fun p => ∑ i ∈ range (e p + 1), p^i
    (∏ p ∈ S, G p) < 2 * ∏ p ∈ S, p^(e p) →
    (∑ p ∈ S, (G p).factorization 2) = 13 →
    ∃ q ∈ S, (4097 : ℕ).factorization q + ∑ p ∈ S, (G p).factorization q < e q

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178785.main := by
  rintro h₁ h₂ ⟨L,ho,he,hp⟩
  have hl : L ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
  have h := h₁ L ho he hp
  have div : 4097 ∣ L := by
    have hc : Nat.Coprime 4097 8192 := by decide
    exact hc.dvd_of_dvd_mul_left ⟨_, h.symm⟩
  have h17 : 17 ∈ L.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 17 ∣ 4097).trans div, hl⟩
  have h241 : 241 ∈ L.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (by decide : 241 ∣ 4097).trans div, hl⟩
  have hodd : ¬2 ∣ L := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho)
  have hall (p : ℕ) (hmem : p ∈ L.primeFactors) :
      p.Prime ∧ 2 < p ∧ 1 ≤ L.factorization p ∧ L.factorization p ≤ 11 := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
    exact ⟨hpr, lt_of_le_of_ne hpr.two_le (by rintro rfl; exact hodd hd),
      (hpr.dvd_iff_one_le_factorization hl).mp hd, he p⟩
  let G := fun p : ℕ => ∑ i ∈ range (L.factorization p + 1), p^i
  have hg (p : ℕ) (hm : p ∈ L.primeFactors) : G p ≠ 0 := by
    apply ne_of_gt
    apply Finset.sum_pos
    · exact fun i _ => pow_pos (hall p hm).1.pos i
    · exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have hs : (∑ d ∈ L.divisors, d) = ∏ p ∈ L.primeFactors, G p := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hl]
    simp [G]
  rw [hs] at h
  have bal (q : ℕ) :
      (4097 : ℕ).factorization q + ∑ p ∈ L.primeFactors, (G p).factorization q =
      (8192 : ℕ).factorization q + L.factorization q := by
    have hq := congrArg (fun x : ℕ => x.factorization q) h
    rw [Nat.factorization_mul (by decide) (Finset.prod_ne_zero_iff.mpr hg),
      Nat.factorization_mul (by decide) hl, Nat.factorization_prod hg,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply] at hq
    exact hq
  have htwo := bal 2
  rw [show (4097 : ℕ).factorization 2 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
    show (8192 : ℕ).factorization 2 = 13 from Nat.factorization_pow_self (n := 13) Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hodd, zero_add, add_zero] at htwo
  have upper : (∏ p ∈ L.primeFactors, G p) < 2 * L := by omega
  obtain ⟨q,_,hq⟩ := h₂ L.primeFactors L.factorization h17 h241 hall
    (by rw [← Nat.prod_primeFactors_pow_factorization hl]; exact upper) htwo
  exact hq.not_ge ((Nat.le_add_left _ _).trans (bal q).ge)

end OMA.R_oeis_a178785_R2
