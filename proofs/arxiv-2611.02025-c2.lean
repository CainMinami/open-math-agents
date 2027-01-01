import OMAStatements.S_arxiv_2611_02025_c2
import Mathlib

namespace Lane3KA.Arxiv261102025

lemma half_sqrt_two (a : ℝ) : a / Real.sqrt 2 + a / Real.sqrt 2 = Real.sqrt 2 * a := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [h2]
  ring

lemma sq_half (a : ℝ) : (a / Real.sqrt 2) ^ 2 = a ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- For nonnegative `w` with `∑ w ^ 2 = c ^ 2`: `c ≤ ∑ w`. -/
lemma l2_le_l1 {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ℝ)
    (hq : ∑ i, w i ^ 2 = c ^ 2) : c ≤ ∑ i, w i := by
  have h1 : ∑ i, w i ^ 2 ≤ (∑ i, w i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hw i)
  have hS : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  nlinarith

/-- Equality case: if moreover `∑ w = c > 0`, exactly one entry is nonzero and it equals `c`. -/
lemma l2_eq_l1 {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ℝ) (hc : 0 < c)
    (hq : ∑ i, w i ^ 2 = c ^ 2) (hs : ∑ i, w i = c) :
    ∃ j, w j = c ∧ ∀ i, i ≠ j → w i = 0 := by
  have hle : ∀ i, w i ≤ c := by
    intro i
    rw [← hs]
    exact Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ i)
  have hterm : ∀ i, 0 ≤ w i * (c - w i) := fun i => mul_nonneg (hw i) (by linarith [hle i])
  have hsum : ∑ i, w i * (c - w i) = 0 := by
    have : ∑ i, w i * (c - w i) = c * ∑ i, w i - ∑ i, w i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, hs, hq]
    ring
  have hzero : ∀ i, w i * (c - w i) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm k)).mp hsum i (Finset.mem_univ i)
  have hvals : ∀ i, w i = 0 ∨ w i = c := by
    intro i
    rcases mul_eq_zero.mp (hzero i) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hex : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, w i = 0 := Finset.sum_eq_zero (fun i _ => hcon i)
    linarith
  obtain ⟨j, hj⟩ := hex
  have hjc : w j = c := (hvals j).resolve_left hj
  refine ⟨j, hjc, ?_⟩
  intro i hij
  rcases hvals i with h | h
  · exact h
  · exfalso
    have hpair : w i + w j ≤ ∑ k, w k := by
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({i, j} : Finset (Fin m))) (t := Finset.univ) (f := w)
        (Finset.subset_univ _) (fun k _ _ => hw k)
      rwa [Finset.sum_pair hij] at this
    linarith

end Lane3KA.Arxiv261102025

open Lane3KA.Arxiv261102025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025_c2.main := by
  intro ε hε
  simp only
  intro m z hz h0 hq
  set a := Real.sqrt (ε - 2) with ha
  have hapos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hcpos : 0 < a / Real.sqrt 2 := by positivity
  set w : Fin m → ℝ := fun i => z i.succ with hwdef
  have hw : ∀ i, 0 ≤ w i := fun i => hz _
  have hsum : ∑ i, z i = z 0 + ∑ i, w i := Fin.sum_univ_succ z
  have hsq : ∑ i, z i ^ 2 = z 0 ^ 2 + ∑ i, w i ^ 2 := Fin.sum_univ_succ (fun i => z i ^ 2)
  have hqw : ∑ i, w i ^ 2 = (a / Real.sqrt 2) ^ 2 := by
    have h1 := sq_half a
    rw [hsq, h0, h1] at hq
    rw [h1]
    linarith
  have hlow := l2_le_l1 w hw (a / Real.sqrt 2) hqw
  have hhalf := half_sqrt_two a
  refine ⟨by rw [hsum, h0]; linarith, ?_⟩
  constructor
  · intro heq
    have hsw : ∑ i, w i = a / Real.sqrt 2 := by
      rw [hsum, h0] at heq
      linarith
    obtain ⟨j, hj, hrest⟩ := l2_eq_l1 w hw (a / Real.sqrt 2) hcpos hqw hsw
    refine ⟨j.succ, Fin.succ_ne_zero j, hj, ?_⟩
    intro i hi0 hij
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact hrest k (fun h => hij (by rw [h]))
  · rintro ⟨j, hj0, hj, hrest⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    have hsw : ∑ i, w i = a / Real.sqrt 2 := by
      rw [Finset.sum_eq_single k]
      · exact hj
      · intro b _ hb
        exact hrest b.succ (Fin.succ_ne_zero b) (fun h => hb (Fin.succ_injective _ h))
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [hsum, h0, hsw]
    exact hhalf
