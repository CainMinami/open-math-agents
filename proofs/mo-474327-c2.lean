import OMAStatements.S_mo_474327_c2
import Mathlib

namespace P474327
open OMA.S_mo_474327_c2 Filter Topology

lemma factor_rat (p : ℕ) : ∃ q : ℚ, (q : ℝ) = factor p := by
  unfold factor
  split_ifs
  · exact ⟨(p : ℚ) / (p - 1), by push_cast; rfl⟩
  · exact ⟨(p : ℚ) / (p + 1), by push_cast; rfl⟩
  · exact ⟨1, by simp⟩

lemma partial_rat (N : ℕ) : ∃ q : ℚ, (q : ℝ) = partialProduct N := by
  classical
  choose f hf using factor_rat
  refine ⟨((LucasLehmer.s 0 : ℚ) * LucasLehmer.s 2) / (mersenne 3 * mersenne 5) *
    ∏ p ∈ (Finset.range (N + 1)).filter (· ∈ exponents), f p, ?_⟩
  unfold partialProduct
  push_cast
  congr 1
  exact Finset.prod_congr (by ext; simp) (fun p _ => hf p)

lemma factor_round (p : ℕ) (h3 : 3 ≤ p) (ho : Odd p) :
    factor p = (p / 4 : ℝ) / round (p / 4 : ℝ) := by
  have hcases : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, rfl⟩ := ho; omega
  rcases hcases with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    have hk : (k : ℝ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    have hr : round (((4 * k + 1 : ℕ) : ℝ) / 4) = k := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hr, factor, if_pos h]
    push_cast
    field_simp
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hr : round (((4 * k + 3 : ℕ) : ℝ) / 4) = k + 1 := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hr, factor, if_neg (by omega), if_pos h]
    push_cast
    have h4 : (4 * (k:ℝ) + 3 + 1) ≠ 0 := by positivity
    field_simp
    ring

lemma finite_case (hf : exponents.Finite) : ∃ q : ℚ, Tendsto partialProduct atTop (𝓝 (q : ℝ)) := by
  classical
  obtain ⟨M, hM⟩ := hf.bddAbove
  obtain ⟨q, hq⟩ := partial_rat M
  refine ⟨q, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [hq, partialProduct, partialProduct]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨_, h2⟩; exact ⟨Nat.lt_succ_of_le (hM h2), h2⟩

end P474327

open P474327 in
theorem OMA.solution : type_of% @OMA.S_mo_474327_c2.main := by
  refine ⟨factor_round, ?_, finite_case, ?_⟩
  · intro N h
    obtain ⟨q, hq⟩ := partial_rat N
    exact irrational_pi ⟨q, hq.trans h⟩
  · intro h hfin
    obtain ⟨q, hq⟩ := finite_case hfin
    exact irrational_pi ⟨q, tendsto_nhds_unique hq h⟩
