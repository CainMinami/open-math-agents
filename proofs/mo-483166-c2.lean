import OMAStatements.S_mo_483166_c2
import Mathlib

namespace MO483166

open Filter

noncomputable def ind (U : Ultrafilter ℕ) (A : Set ℕ) : ℝ := by
  classical exact if A ∈ U then 1 else 0

lemma ind_nonneg (U : Ultrafilter ℕ) (A : Set ℕ) : 0 ≤ ind U A := by
  unfold ind; split_ifs <;> norm_num

lemma ind_union (U : Ultrafilter ℕ) (A B : Set ℕ) (h : Disjoint A B) :
    ind U (A ∪ B) = ind U A + ind U B := by
  classical
  have hn : ¬ (A ∈ U ∧ B ∈ U) := by
    rintro ⟨ha, hb⟩
    have := U.toFilter.inter_mem ha hb
    rw [Set.disjoint_iff_inter_eq_empty.mp h] at this
    exact U.empty_notMem this
  unfold ind
  by_cases ha : A ∈ U <;> by_cases hb : B ∈ U <;> simp_all [Ultrafilter.union_mem_iff]

lemma ind_univ (U : Ultrafilter ℕ) : ind U Set.univ = 1 := by
  have : (Set.univ : Set ℕ) ∈ U := (U : Filter ℕ).univ_mem
  unfold ind; simp [this]

lemma ind_finite (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (A : Set ℕ)
    (hA : A.Finite) : ind U A = 0 := by
  unfold ind
  have : A ∉ U := fun h => by
    have h2 : Aᶜ ∈ (U : Filter ℕ) := hU hA.compl_mem_cofinite
    have := U.toFilter.inter_mem h h2
    rw [Set.inter_compl_self] at this
    exact U.empty_notMem this
  simp [this]

lemma sum_evens :
    ∑' n : ℕ, {m : ℕ | Even m}.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1) = 1 / 6 := by
  set f : ℕ → ℝ := fun n => {m : ℕ | Even m}.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)
  have h0 : HasSum (fun k => f (2 * k)) 0 := by
    have : (fun k => f (2 * k)) = fun _ => 0 := by
      funext k
      simp only [f]
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    rw [this]; exact hasSum_zero
  have h1 : HasSum (fun k => f (2 * k + 1)) (1 / 6) := by
    have : (fun k => f (2 * k + 1)) = fun k => (1 / 8 : ℝ) * (1 / 4) ^ k := by
      funext k
      simp only [f]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; exact ⟨k + 1, by ring⟩)]
      rw [show 2 * k + 1 + 1 + 1 = 2 * k + 3 by ring, pow_add, pow_mul]
      norm_num; ring
    rw [this]
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 8)
    rw [show (1 / 6 : ℝ) = 1 / 8 * (1 - 1 / 4)⁻¹ by norm_num]; exact this
  have := h0.even_add_odd h1
  rw [zero_add] at this
  exact this.tsum_eq

end MO483166

open Filter MO483166 in
theorem OMA.solution : type_of% @OMA.S_mo_483166_c2.main := by
  classical
  have hE : ({m : ℕ | Even m}).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
      (fun a b h => by simpa using h) (fun n => ⟨n, by ring⟩)
  have hO : ({m : ℕ | Odd m}).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
      (fun a b h => by simpa using h) (fun n => ⟨n, rfl⟩)
  have := hE.cofinite_inf_principal_neBot
  have := hO.cofinite_inf_principal_neBot
  set U := Ultrafilter.of (cofinite ⊓ 𝓟 {m : ℕ | Even m})
  set V := Ultrafilter.of (cofinite ⊓ 𝓟 {m : ℕ | Odd m})
  have hU : (U : Filter ℕ) ≤ cofinite := (Ultrafilter.of_le _).trans inf_le_left
  have hV : (V : Filter ℕ) ≤ cofinite := (Ultrafilter.of_le _).trans inf_le_left
  have hUe : {m : ℕ | Even m} ∈ U :=
    Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have hVo : {m : ℕ | Odd m} ∈ V :=
    Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have hVe : {m : ℕ | Even m} ∉ V := by
    intro h
    have := V.toFilter.inter_mem h hVo
    have he : {m : ℕ | Even m} ∩ {m : ℕ | Odd m} = ∅ := by
      ext m; simp [Nat.not_odd_iff_even]
    rw [he] at this
    exact V.empty_notMem this
  refine ⟨fun A => 2 / 3 * ind U A + 1 / 3 * ind V A, ⟨?_, ?_, ?_, ?_⟩, {m : ℕ | Even m}, ?_⟩
  · intro A
    have := ind_nonneg U A; have := ind_nonneg V A; positivity
  · intro A B h
    simp only [ind_union U A B h, ind_union V A B h]; ring
  · simp only [ind_univ]; norm_num
  · intro A hA
    simp only [ind_finite U hU A hA, ind_finite V hV A hA]; norm_num
  · unfold OMA.S_mo_483166_c2.mu
    rw [sum_evens]
    simp only [ind, hUe, hVe, if_true, if_false]
    norm_num
