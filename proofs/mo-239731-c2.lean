import OMAStatements.S_mo_239731_c2
import Mathlib

namespace W3hForms
open OMA.S_mo_239731_c2 ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

lemma memR {N : ℕ} (a b c : ℤ) :
    (a, b, c) ∈ R N ↔ 0 < a ∧ a < c ∧ |2 * b| ≤ a ∧ a * c - b ^ 2 = N := by
  simp only [R, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, -, -⟩, h2, h3, h4⟩
    exact ⟨by omega, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hb := abs_le.mp h3
    have hb2 : 4 * b ^ 2 ≤ a ^ 2 := by nlinarith
    have hac : a ^ 2 < a * c := by nlinarith
    have hN : 3 * a ^ 2 < 4 * N := by nlinarith
    have ha : a ≤ N := by nlinarith
    have hbN : -(N : ℤ) ≤ b ∧ b ≤ N := by constructor <;> nlinarith
    have hc : c ≤ N + N ^ 2 := by nlinarith
    exact ⟨⟨⟨by omega, ha⟩, hbN, by omega, hc⟩, h2, h3, h4⟩

lemma bound {N : ℕ} (f : ℤ × ℤ × ℤ) (hf : f ∈ R N) : 3 * f.1 ^ 2 < 4 * N := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3, h4⟩ := (memR a b c).mp hf
  have hb := abs_le.mp h3
  nlinarith

lemma moeb (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma count (N : ℕ) (hN : 0 < N) :
    (hstar N : ℤ) = ∑ d ∈ N.divisors,
      μ d * (((R N).filter fun f => Prim f ∧ (d : ℤ) ∣ f.2.1 ∧ (d : ℤ) ∣ f.2.2).card : ℤ) := by
  set T := (R N).filter Prim
  have e1 : hstar N = (T.filter fun f => Int.gcd f.2.1 f.2.2 = 1).card := by
    unfold hstar T
    rw [filter_filter]
  have e2 : ∀ d : ℕ, ((R N).filter fun f => Prim f ∧ (d : ℤ) ∣ f.2.1 ∧ (d : ℤ) ∣ f.2.2) =
      T.filter fun f => d ∣ Int.gcd f.2.1 f.2.2 := by
    intro d
    unfold T
    rw [filter_filter]
    congr 1
    ext f
    have : ((d : ℤ) ∣ f.2.1 ∧ (d : ℤ) ∣ f.2.2) ↔ d ∣ Int.gcd f.2.1 f.2.2 := by
      exact ⟨fun h => Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h.1 h.2), fun h =>
        ⟨(Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_left ..),
          (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_right ..)⟩⟩
    simp only [this]
  simp_rw [e2, e1, card_filter]
  push_cast
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨a, b, c⟩ := f
  obtain ⟨h1, h2, h3, h4⟩ := (memR a b c).mp (mem_filter.mp hf).1
  have hg0 : Int.gcd b c ≠ 0 := by
    intro h
    rw [Int.gcd_eq_zero_iff] at h
    omega
  have hgN : Int.gcd b c ∣ N := by
    have h5 : (Int.gcd b c : ℤ) ∣ (N : ℤ) := by
      rw [← h4]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)
        (dvd_pow (Int.gcd_dvd_left ..) two_ne_zero)
    exact_mod_cast h5
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hN.ne' hgN, moeb]

end W3hForms

open W3hForms in
theorem OMA.solution : type_of% @OMA.S_mo_239731_c2.main := by
  intro N hN
  exact ⟨memR, bound, count N hN⟩
