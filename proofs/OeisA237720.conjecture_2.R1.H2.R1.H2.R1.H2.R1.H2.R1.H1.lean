import OMAReductions.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Inject proper prime powers into the primes up to the square root. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace OMA.P_237720_mass

lemma separate {m n y : ℕ} (hm : IsPrimePow m) (hn : IsPrimePow n)
    (hl : y < 2*m) (hu : n ≤ y) (he : m.minFac = n.minFac) : n ≤ m := by
  have hm' := hm.minFac_pow_factorization_eq
  have hn' := hn.minFac_pow_factorization_eq
  rw [← he] at hn'
  have h2 := (Nat.minFac_prime hm.ne_one).two_le
  by_cases h : n.factorization m.minFac ≤ m.factorization m.minFac
  · have hb := Nat.pow_le_pow_right (show 0 < m.minFac by omega) h
    rwa [hm',hn'] at hb
  · have hb := Nat.pow_le_pow_right (show 0 < m.minFac by omega)
      (show m.factorization m.minFac + 1 ≤ n.factorization m.minFac by omega)
    rw [pow_succ,hm',hn'] at hb
    have := Nat.mul_le_mul_left m h2
    omega


lemma mass (s : Finset ℕ) (y : ℕ)
    (h : ∀ n ∈ s, y < 2*n ∧ n ≤ y ∧ ¬ n.Prime) :
    (∑ n ∈ s, Λ n) ≤ Real.log 4 * Real.sqrt y := by
  let t := s.filter IsPrimePow
  have inj : Set.InjOn Nat.minFac ↑t := by
    intro m hm n hn he
    obtain ⟨hm,hpm⟩ := mem_filter.mp hm
    obtain ⟨hn,hpn⟩ := mem_filter.mp hn
    exact le_antisymm (separate hpn hpm (h n hn).1 (h m hm).2.1 he.symm)
      (separate hpm hpn (h m hm).1 (h n hn).2.1 he)
  have sub : t.image Nat.minFac ⊆ (Icc 0 y.sqrt).filter Nat.Prime := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨hn,hnp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu,hc⟩ := h n hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_sqrt.mpr ?_⟩,
      Nat.minFac_prime hnp.ne_one⟩
    simpa only [pow_two] using hs.trans hu
  calc
    _ = ∑ p ∈ t.image Nat.minFac, Real.log p := by
      rw [sum_image inj]
      simp only [t,sum_filter,vonMangoldt_apply]
    _ ≤ Chebyshev.theta y.sqrt := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg sub ?_
      intro p hp _
      have h1 := (mem_filter.mp hp).2.one_le
      exact Real.log_nonneg (by exact_mod_cast h1)
    _ ≤ Real.log 4 * y.sqrt := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast Nat.sqrt_le' y

end OMA.P_237720_mass

theorem OMA.solution : OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.P_237720_mass.mass

