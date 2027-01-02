import OMAReductions.R_oeis_a236025_R1_H3_R1_H2_R1
import Mathlib

/-!
Remove a full prime power above the base of the perfect power.
The cofactor has at most half as many divisors and its size is
strictly bounded by a lower power of the same base.
-/

namespace Cof236
open ArithmeticFunction Finset

theorem extract (n Y a q : ℕ) (hn : 1 < n)
    (hc : n.divisors.card = 2*a) (hs : sigma 1 n = Y^a)
    (hq : q.Prime) (hd : q ∣ n) (ht : Y < q) :
    ∃ j c : ℕ, 0 < j ∧ j < a ∧ 1 < c ∧ c < Y^(a-j) ∧
      ¬ q ∣ c ∧ n = q^j*c ∧ c.divisors.card ≤ a ∧
      (j+1)*c.divisors.card = 2*a ∧ (∑ i ∈ range (j+1), q^i)*sigma 1 c = Y^a := by
  obtain ⟨j,c,hnq,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have hj : 0 < j := by
    by_contra! h
    simp [show j = 0 by omega] at he
    exact hnq (he ▸ hd)
  have hc0 : 0 < c := by
    by_contra! h
    simp [show c = 0 by omega] at he
    omega
  have hcop : (q^j).Coprime c := (hq.coprime_iff_not_dvd.mpr hnq).pow_left j
  have hv := (OMA.R_oeis_a236025_R1_H3_R1.Gap.sigma_bounds hn).1
  rw [hs] at hv
  have hja : j < a := by
    by_contra! h
    have hpow : Y^a ≤ q^j :=
      (Nat.pow_le_pow_left ht.le a).trans (Nat.pow_le_pow_right hq.pos h)
    have hqn : q^j ≤ n := by rw [he]; exact Nat.le_mul_of_pos_right _ hc0
    omega
  have hcl : c < Y^(a-j) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Y^j))
    rw [← pow_add, Nat.add_sub_of_le hja.le]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right c (Nat.pow_le_pow_left ht.le j))
      (by omega)
  rw [he,hcop.card_divisors_mul,Nat.divisors_prime_pow hq,card_map,card_range] at hc
  have hc1 : 1 < c := by
    by_contra! h
    have h1 : c = 1 := by omega
    rw [h1, (Nat.divisors_card_eq_one_iff 1).mpr rfl, mul_one] at hc
    omega
  have hle : c.divisors.card ≤ a := by
    have := Nat.mul_le_mul_right c.divisors.card (show 2 ≤ j+1 by omega)
    omega
  rw [he,isMultiplicative_sigma.map_mul_of_coprime hcop,sigma_one_apply_prime_pow hq] at hs
  exact ⟨j,c,hj,hja,hc1,hcl,hnq,he,hle,hc,hs⟩

end Cof236

theorem OMA.solution : OMA.R_oeis_a236025_R1_H3_R1_H2_R1.H2 := by
  exact Cof236.extract