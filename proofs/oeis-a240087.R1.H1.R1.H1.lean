import OMAReductions.R_oeis_a240087_R1_H1_R1

/-! Bound each exceptional projection by the sum of Λ on nonprime integers. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace OMA.P_oeis_a240087_corr

lemma loss {N : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hN : 1 ≤ N)
    (hi : Function.Injective f) (hr : ∀ i ∈ s, f i ∈ Ioc 0 N) :
    (∑ i ∈ s, if (f i).Prime then (0 : ℝ) else Λ (f i)) ≤
      2 * Real.sqrt N * Real.log N := by
  have hh := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hh
  refine le_trans ?_ hh
  let t := s.filter (fun i => ¬(f i).Prime)
  have sub : t.image f ⊆ (Ioc 0 N).filter (fun n => ¬ n.Prime) := by
    intro x hx
    obtain ⟨i,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hp⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hr _ hs,hp⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (by intros; exact vonMangoldt_nonneg))
  rw [sum_image hi.injOn]
  simp only [t, sum_filter, ite_not]
  exact le_rfl

lemma bound {N : ℕ} {s : Finset ℕ} {f g : ℕ → ℕ} (hN : 1 ≤ N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (rf : ∀ i ∈ s, f i ∈ Ioc 0 N) (rg : ∀ i ∈ s, g i ∈ Ioc 0 N)
    (h : ∀ i ∈ s, ¬ ((f i).Prime ∧ (g i).Prime)) :
    (∑ i ∈ s, Λ (f i) * Λ (g i)) ≤ 4 * Real.sqrt N * (Real.log N)^2 := by
  have hL := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have one (n : ℕ) (hn : n ∈ Ioc 0 N) : Λ n ≤ Real.log N := by
    obtain ⟨h0,hu⟩ := mem_Ioc.mp hn
    exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hu))
  calc
    _ ≤ ∑ i ∈ s, ((if (f i).Prime then 0 else Λ (f i)) +
          (if (g i).Prime then 0 else Λ (g i))) * Real.log N := by
      apply sum_le_sum
      intro i hi
      by_cases hp : (f i).Prime
      · have hn := fun hh => h i hi ⟨hp,hh⟩
        rw [if_pos hp, if_neg hn,zero_add,mul_comm]
        exact mul_le_mul_of_nonneg_left (one _ (rf i hi)) vonMangoldt_nonneg
      · rw [if_neg hp]
        refine le_trans (mul_le_mul_of_nonneg_left (one _ (rg i hi)) vonMangoldt_nonneg) ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (by split <;> first | exact le_rfl | exact vonMangoldt_nonneg)) hL
    _ ≤ (2 * Real.sqrt N * Real.log N + 2 * Real.sqrt N * Real.log N) * Real.log N := by
      rw [← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add (loss hN hf rf) (loss hN hg rg)) hL
    _ = _ := by ring

end OMA.P_oeis_a240087_corr

theorem OMA.solution : OMA.R_oeis_a240087_R1_H1_R1.H1 := by
  intro N s f g
  exact OMA.P_oeis_a240087_corr.bound

