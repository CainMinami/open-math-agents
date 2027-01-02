import OMAStatements.S_arxiv_1904_09907_c2
import Mathlib

namespace OMA.P_arxiv_1904_09907_c2

open OMA.S_arxiv_1904_09907_c2

lemma no_fix (U : Ultrafilter ℕ) (k : ℕ) (hk : 1 ≤ k) : shiftBy k U ≠ U := by
  intro h
  have key : ∀ X : Set ℕ, X ∈ U → (fun n => n + k) ⁻¹' X ∈ U := by
    intro X hX
    rw [← h] at hX
    exact hX
  have hcov : ∃ i : ℕ, i < 3 ∧ {n : ℕ | (n / k) % 3 = i} ∈ U := by
    by_contra hne
    push_neg at hne
    have h0 := hne 0 (by norm_num)
    have h1 := hne 1 (by norm_num)
    have h2 := hne 2 (by norm_num)
    rw [← Ultrafilter.compl_mem_iff_notMem] at h0 h1 h2
    have hall := U.inter_mem (U.inter_mem h0 h1) h2
    have hemp : ({n : ℕ | (n / k) % 3 = 0}ᶜ ∩ {n : ℕ | (n / k) % 3 = 1}ᶜ) ∩
        {n : ℕ | (n / k) % 3 = 2}ᶜ = ∅ := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      omega
    rw [hemp] at hall
    exact U.empty_notMem hall
  obtain ⟨i, hi, hA⟩ := hcov
  have hB := key _ hA
  have hboth := U.inter_mem hA hB
  have hemp : {n : ℕ | (n / k) % 3 = i} ∩ ((fun n => n + k) ⁻¹' {n : ℕ | (n / k) % 3 = i}) = ∅ := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hn
    have hdiv : (n + k) / k = n / k + 1 := by
      rw [Nat.add_div_right n (by omega)]
    rw [hdiv]
    omega
  rw [hemp] at hboth
  exact U.empty_notMem hboth

end OMA.P_arxiv_1904_09907_c2

open OMA.S_arxiv_1904_09907_c2 OMA.P_arxiv_1904_09907_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_09907_c2.main := by
  intro U hU
  have hU' : (U : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hU
  have hev : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := hU' (Filter.eventually_ge_atTop 1)
  refine ⟨?_, ?_, ?_, ?_, fun k hk => no_fix U k hk⟩
  · unfold IsRemainder shiftBy
    rw [Ultrafilter.coe_map, Nat.cofinite_eq_atTop]
    exact (Filter.tendsto_add_atTop_nat 1).comp hU'
  · unfold IsRemainder unshift
    rw [Ultrafilter.coe_map, Nat.cofinite_eq_atTop]
    exact (Filter.tendsto_sub_atTop_nat 1).comp hU'
  · unfold unshift shiftBy
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_map]
    have : ((fun n : ℕ => n - 1) ∘ fun n => n + 1) = id := by
      funext n; simp
    rw [this, Filter.map_id]
  · unfold unshift shiftBy
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_map]
    have hEq : ((fun n : ℕ => n + 1) ∘ fun n => n - 1) =ᶠ[(U : Filter ℕ)] id := by
      filter_upwards [hev] with n hn
      simp only [Function.comp_apply, id]
      omega
    rw [Filter.map_congr hEq, Filter.map_id]
