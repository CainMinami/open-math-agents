import OMAStatements.S_arxiv_1911_12041_c2
import Mathlib

namespace W_wd00_c

open OMA.S_arxiv_1911_12041_c2

theorem pC (x : ℝ) : projC x ∈ C ∧ ∀ c ∈ C, |x - projC x| ≤ |x - c| := by
  unfold projC C
  split_ifs with h
  · refine ⟨Or.inl (min_le_right _ _), ?_⟩
    rintro c (hc | hc)
    · rcases le_total x 0 with h0 | h0
      · rw [min_eq_left h0]; simp
      · rw [min_eq_right h0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    · rcases le_total x 0 with h0 | h0
      · rw [min_eq_left h0]; simp
      · rw [min_eq_right h0, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
  · push_neg at h
    refine ⟨Or.inr (le_max_right _ _), ?_⟩
    rintro c (hc | hc)
    · rcases le_total x 5 with h0 | h0
      · rw [max_eq_right h0, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left h0]; simp
    · rcases le_total x 5 with h0 | h0
      · rw [max_eq_right h0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h0]; simp

theorem pQ (y : ℝ) : projQ y ∈ Q ∧ ∀ q ∈ Q, |y - projQ y| ≤ |y - q| := by
  unfold projQ Q
  refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
  rintro q ⟨hq1, hq2⟩
  rcases le_total y 1 with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total y 6 with h6 | h6
    · rw [min_eq_left h6, max_eq_right h1]; simp
    · rw [min_eq_right h6, max_eq_right (by norm_num), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

theorem sol : {x | x ∈ C ∧ x ∈ Q} = Set.Icc (5 : ℝ) 6 := by
  ext x
  simp only [C, Q, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h | h, h1, h2⟩
    · linarith
    · exact ⟨h, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, by linarith, h2⟩

theorem step_neg (γ : ℝ) (hg : 0 < γ) (hg1 : γ ≤ 1) (x : ℝ) (hx : x ≤ 0) : cq γ x ≤ 0 := by
  unfold cq projC projQ
  have hq : max 1 (min x 6) = 1 := by
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  rw [hq]
  have : x - γ * (x - 1) ≤ 5 / 2 := by nlinarith
  rw [if_pos this]
  exact min_le_right _ _

theorem step_zero (γ : ℝ) (hg : 0 < γ) (hg2 : γ < 2) : cq γ 0 = 0 := by
  unfold cq projC projQ
  have hq : max 1 (min (0 : ℝ) 6) = 1 := by norm_num
  rw [hq]
  have : (0 : ℝ) - γ * (0 - 1) ≤ 5 / 2 := by linarith
  rw [if_pos this]
  rw [min_eq_right (by linarith)]

end W_wd00_c

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041_c2.main := by
  refine ⟨W_wd00_c.pC, W_wd00_c.pQ, W_wd00_c.sol, ?_, ?_⟩
  · intro γ hg hg1 x₀ hx k
    have hk : (OMA.S_arxiv_1911_12041_c2.cq γ)^[k] x₀ ≤ 0 := by
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact W_wd00_c.step_neg γ hg hg1 _ ih
    refine ⟨hk, fun s hs => ?_⟩
    rw [abs_of_nonpos (by linarith [hs.1])]
    linarith [hs.1]
  · intro γ hg hg2 k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact W_wd00_c.step_zero γ hg hg2
