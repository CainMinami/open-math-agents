import OMAReductions.R_oeis_a135470_R1_H1_R1
import Mathlib

-- OEIS A135470, nonsquare case of @sunidhiashtekar's reduction.
namespace OMA.R_oeis_a135470_R1_H1_R1_H2_R1

open OMA.S_oeis_a135470 ArithmeticFunction Finset

-- The two contributions differ from 2n by -2(d-1)(e-1).
private lemma pair {n d e : ℕ} (od : Odd n) (he : d * e = n) :
    (2 * (d : ZMod 8) - 1 - n) + (2 * (e : ZMod 8) - 1 - n) = 0 := by
  subst n
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Nat.odd_mul.mp od
  rw [ha, hb]
  push_cast
  calc
    _ = -(8 : ZMod 8) * a * b := by ring
    _ = 0 := by rw [show (8 : ZMod 8) = 0 by decide]; ring

private lemma restriction {n q : ℕ} (od : Odd n) (ns : ¬ IsSquare n)
    (eq : 2 * sigma 1 n = n * q + n.divisors.card) :
    q % 2 = 0 ∧ q % 8 = n.divisors.card % 8 := by
  have prod (d : ℕ) (hd : d ∈ n.divisors) : d * (n / d) = n :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have mem (d : ℕ) (hd : d ∈ n.divisors) : n / d ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨⟨d, by rw [mul_comm, prod d hd]⟩, Nat.ne_zero_of_mem_divisors hd⟩
  have inv (d : ℕ) (hd : d ∈ n.divisors) : n / (n / d) = d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (mem d hd))
    rw [prod _ (mem d hd), mul_comm, prod d hd]
  have free (d : ℕ) (hd : d ∈ n.divisors) : n / d ≠ d := by
    intro h
    exact ns ⟨d, by simpa only [h] using (prod d hd).symm⟩
  have even : (∑ _d ∈ n.divisors, (1 : ZMod 2)) = 0 := by
    exact sum_involution (fun d _ => n / d) (fun _ _ => by decide)
      (fun d hd _ => free d hd) mem (fun d hd => inv d hd)
  have card : n.divisors.card % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ 2).mp
    simpa only [sum_const, nsmul_eq_mul, mul_one] using even
  have paired : (∑ d ∈ n.divisors, (2 * (d : ZMod 8) - 1 - n)) = 0 := by
    exact sum_involution (fun d _ => n / d) (fun d hd => pair od (prod d hd))
      (fun d hd _ => free d hd) mem (fun d hd => inv d hd)
  rw [sigma_one_apply] at eq
  have castEq := congrArg (fun x : ℕ => (x : ZMod 8)) eq
  push_cast at castEq
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at paired
  rw [castEq, add_sub_cancel_right, sub_eq_zero, mul_comm (n.divisors.card : ZMod 8)] at paired
  have cop : Nat.Coprime 8 n := by
    exact (show Nat.Coprime (2^3) n from od.coprime_two_left.pow_left 3)
  have congr : q % 8 = n.divisors.card % 8 := by
    apply Nat.ModEq.cancel_left_of_coprime cop
    apply (ZMod.natCast_eq_natCast_iff _ _ 8).mp
    push_cast
    exact paired
  exact ⟨by omega, congr⟩

/-- The two possible quotients below eight, with their required divisor counts. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → 3 ≤ n.primeFactors.card →
  ∀ q : ℕ, (q = 4 ∨ q = 6) → n.divisors.card % 8 = q →
    2 * sigma 1 n ≠ n * q + n.divisors.card

/-- All other quotients require a divisor sum strictly greater than four times n. -/
def H2 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → 3 ≤ n.primeFactors.card →
  4 * n < sigma 1 n → ∀ q : ℕ, 8 ≤ q → q % 8 = n.divisors.card % 8 →
    2 * sigma 1 n ≠ n * q + n.divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a135470_R1_H1_R1.H2 := by
  intro small large n od ns pf h
  have hpos := h.1
  have ab := OMA.R_oeis_a135470_R1.abundance h
  obtain ⟨q, hq⟩ := h.2.2
  have eq : 2 * sigma 1 n = n * q + n.divisors.card := by omega
  obtain ⟨par, rem⟩ := restriction od ns eq
  have lb : 3 ≤ q := by
    by_contra! hlt
    have := Nat.mul_le_mul_left n (show q ≤ 2 by omega)
    omega
  by_cases big : 8 ≤ q
  · have := Nat.mul_le_mul_left n big
    have hc := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0))
    exact large n od ns pf (by omega) q big rem eq
  · exact small n od ns pf q (by omega) (by omega) eq

end OMA.R_oeis_a135470_R1_H1_R1_H2_R1
