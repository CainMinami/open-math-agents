import OMAStatements.S_mo_423682_c2
import Mathlib

namespace W7_423682

open ArithmeticFunction OMA.S_mo_423682_c2

theorem lam_one (D : ℕ) (hD : 2 ≤ D) : lam D 1 = 1 := by
  have hlog : Real.log (D : ℝ) ≠ 0 := by
    have : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
    exact (Real.log_pos this).ne'
  simp only [lam, show 1 ≤ D by omega, if_true, moebius_apply_one, Int.cast_one, one_mul,
    Nat.cast_one, div_one]
  field_simp

theorem rough (D n : ℕ) (hD : 2 ≤ D) (hn : 1 ≤ n) (h : ∀ p ∈ n.primeFactors, D < p) :
    Θ D n = 1 := by
  unfold Θ
  rw [Finset.sum_eq_single 1]
  · exact lam_one D hD
  · intro d hd hd1
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    simp only [lam]
    split_ifs with hdD
    · exfalso
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have := h p (Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hdn, by omega⟩)
      have := Nat.le_of_dvd hd0 hpd
      omega
    · rfl
  · intro h1
    exact absurd (Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩) h1

end W7_423682

open ArithmeticFunction OMA.S_mo_423682_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_423682_c2.main := by
  intro N D hD
  have hlog : Real.log (D : ℝ) ≠ 0 := by
    have : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
    exact (Real.log_pos this).ne'
  refine ⟨?_, fun p hp hpD => ?_, fun n hn h => W7_423682.rough D n hD hn h, ?_⟩
  · simp only [Θ, Nat.divisors_one, Finset.sum_singleton]
    exact W7_423682.lam_one D hD
  · unfold Θ
    rw [hp.divisors, Finset.sum_pair (Ne.symm hp.one_lt.ne'), W7_423682.lam_one D hD]
    simp only [lam, hpD, if_true, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    rw [Real.log_div hD0 hp0]
    field_simp
    ring
  · unfold S1
    calc (((Finset.Icc 1 N).filter fun n => ∀ p ∈ n.primeFactors, D < p).card : ℝ)
        = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, D < p), |Θ D n| := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          rw [W7_423682.rough D n hD hn.1.1 hn.2, abs_one]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, |Θ D n| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)
