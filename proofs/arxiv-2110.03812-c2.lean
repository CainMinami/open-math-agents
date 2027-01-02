import OMAStatements.S_arxiv_2110_03812_c2
import Mathlib

open OMA.S_arxiv_2110_03812_c2

namespace OMA.P_arxiv_2110_03812_c2

private def D4 : Digraph 4
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 2, 3 | 3, 0 => true
  | _, _ => false

private def E4 : Digraph 4 := fun i j => D4 j i

private def targetSpec : Set ℝ :=
  {lam | lam = 0 ∨ lam = 1 ∨ (0 < lam ∧ lam ^ 3 = lam + 1) ∨
    (0 < lam ∧ lam ^ 4 = lam ^ 2 + lam + 1)}

private lemma sc_D4 : StronglyConnected D4 := by
  have h01 : Relation.ReflTransGen (fun a b => D4 a b = true) 0 1 := .single (by decide)
  have h12 : Relation.ReflTransGen (fun a b => D4 a b = true) 1 2 := .single (by decide)
  have h23 : Relation.ReflTransGen (fun a b => D4 a b = true) 2 3 := .single (by decide)
  have h30 : Relation.ReflTransGen (fun a b => D4 a b = true) 3 0 := .single (by decide)
  have hto0 : ∀ u : Fin 4, Relation.ReflTransGen (fun a b => D4 a b = true) u 0 := by
    intro u; fin_cases u
    · exact .refl
    · exact h12.trans (h23.trans h30)
    · exact h23.trans h30
    · exact h30
  have hfrom0 : ∀ v : Fin 4, Relation.ReflTransGen (fun a b => D4 a b = true) 0 v := by
    intro v; fin_cases v
    · exact .refl
    · exact h01
    · exact h01.trans h12
    · exact h01.trans (h12.trans h23)
  intro u v
  exact (hto0 u).trans (hfrom0 v)

private lemma sc_E4 : StronglyConnected E4 := by
  have h03 : Relation.ReflTransGen (fun a b => E4 a b = true) 0 3 := .single (by decide)
  have h32 : Relation.ReflTransGen (fun a b => E4 a b = true) 3 2 := .single (by decide)
  have h21 : Relation.ReflTransGen (fun a b => E4 a b = true) 2 1 := .single (by decide)
  have h10 : Relation.ReflTransGen (fun a b => E4 a b = true) 1 0 := .single (by decide)
  have hto0 : ∀ u : Fin 4, Relation.ReflTransGen (fun a b => E4 a b = true) u 0 := by
    intro u; fin_cases u
    · exact .refl
    · exact h10
    · exact h21.trans h10
    · exact h32.trans (h21.trans h10)
  have hfrom0 : ∀ v : Fin 4, Relation.ReflTransGen (fun a b => E4 a b = true) 0 v := by
    intro v; fin_cases v
    · exact .refl
    · exact h03.trans (h32.trans h21)
    · exact h03.trans h32
    · exact h03
  intro u v
  exact (hto0 u).trans (hfrom0 v)

private lemma rsD0 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack D4 lam x 0 = x 1 + x 2 + x 3 - lam * x 0 := by
  simp [rowSlack, Fin.sum_univ_four, D4]

private lemma rsD1 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack D4 lam x 1 = x 2 - lam * x 1 := by
  simp [rowSlack, Fin.sum_univ_four, D4]

private lemma rsD2 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack D4 lam x 2 = x 3 - lam * x 2 := by
  simp [rowSlack, Fin.sum_univ_four, D4]

private lemma rsD3 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack D4 lam x 3 = x 0 - lam * x 3 := by
  simp [rowSlack, Fin.sum_univ_four, D4]

private lemma rsE0 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack E4 lam x 0 = x 3 - lam * x 0 := by
  simp [rowSlack, Fin.sum_univ_four, E4, D4]

private lemma rsE1 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack E4 lam x 1 = x 0 - lam * x 1 := by
  simp [rowSlack, Fin.sum_univ_four, E4, D4]

private lemma rsE2 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack E4 lam x 2 = x 0 + x 1 - lam * x 2 := by
  simp [rowSlack, Fin.sum_univ_four, E4, D4]

private lemma rsE3 (lam : ℝ) (x : Fin 4 → ℝ) :
    rowSlack E4 lam x 3 = x 0 + x 2 - lam * x 3 := by
  simp [rowSlack, Fin.sum_univ_four, E4, D4]

private lemma spec_D4_le : spectrum D4 ⊆ targetSpec := by
  intro lam
  rintro ⟨x, hx, hnn, hrs, ho⟩
  have r0 := hrs 0; have r1 := hrs 1; have r2 := hrs 2; have r3 := hrs 3
  rw [Fin.sum_univ_four, rsD0, rsD1, rsD2, rsD3] at ho
  rw [rsD0] at r0; rw [rsD1] at r1; rw [rsD2] at r2; rw [rsD3] at r3
  have hnn0 := hnn 0; have hnn1 := hnn 1; have hnn2 := hnn 2; have hnn3 := hnn 3
  have e0 : x 0 * (x 1 + x 2 + x 3 - lam * x 0) = 0 := by nlinarith
  have e1 : x 1 * (x 2 - lam * x 1) = 0 := by nlinarith
  have e2 : x 2 * (x 3 - lam * x 2) = 0 := by nlinarith
  have e3 : x 3 * (x 0 - lam * x 3) = 0 := by nlinarith
  have hlam_nn : 0 ≤ lam := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < x 0 ∨ 0 < x 1 ∨ 0 < x 2 ∨ 0 < x 3 := by
      by_contra hall
      push Not at hall
      apply hx; ext i; fin_cases i <;> simp <;> linarith
    rcases hpos with h | h | h | h
    · have : 0 < x 0 * (x 1 + x 2 + x 3 - lam * x 0) := mul_pos h (by nlinarith)
      linarith
    · have : 0 < x 1 * (x 2 - lam * x 1) := mul_pos h (by nlinarith)
      linarith
    · have : 0 < x 2 * (x 3 - lam * x 2) := mul_pos h (by nlinarith)
      linarith
    · have : 0 < x 3 * (x 0 - lam * x 3) := mul_pos h (by nlinarith)
      linarith
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam
  · exact Or.inl rfl
  · have hx0 : 0 < x 0 := by
      by_contra h0
      have hx0' : x 0 = 0 := by linarith
      have hx3' : x 3 = 0 := by nlinarith
      have hx2' : x 2 = 0 := by nlinarith
      have hx1' : x 1 = 0 := by nlinarith
      exact hx (by ext i; fin_cases i <;> assumption)
    have eq0 : x 1 + x 2 + x 3 = lam * x 0 := by nlinarith
    have hx3 : 0 < x 3 := by
      by_contra h3
      have hx3' : x 3 = 0 := by linarith
      have hx2' : x 2 = 0 := by nlinarith
      have hx1' : x 1 = 0 := by nlinarith
      nlinarith
    have eq3 : x 0 = lam * x 3 := by nlinarith
    rcases eq_or_lt_of_le hnn2 with hx2 | hx2
    · have hx1' : x 1 = 0 := by nlinarith
      have hlam1 : lam = 1 := by nlinarith
      exact Or.inr (Or.inl hlam1)
    · have eq2 : x 3 = lam * x 2 := by nlinarith
      rcases eq_or_lt_of_le hnn1 with hx1 | hx1
      · right; right; left
        refine ⟨hlam, ?_⟩
        rw [← hx1, eq3, eq2] at eq0
        have hmul : (lam ^ 3 - lam - 1) * x 2 = 0 := by linear_combination -eq0
        have hsub : lam ^ 3 - lam - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hx2.ne'
        linarith
      · have eq1 : x 2 = lam * x 1 := by nlinarith
        right; right; right
        refine ⟨hlam, ?_⟩
        rw [eq3, eq2, eq1] at eq0
        have hmul : (lam ^ 4 - lam ^ 2 - lam - 1) * x 1 = 0 := by linear_combination -eq0
        have hsub : lam ^ 4 - lam ^ 2 - lam - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hx1.ne'
        linarith

private lemma le_spec_D4 : targetSpec ⊆ spectrum D4 := by
  intro lam
  rintro (rfl | rfl | ⟨hlam, hcub⟩ | ⟨hlam, hq⟩)
  · refine ⟨![0, 1, 0, 0], fun h => by simpa using congrFun h 1,
      fun i => by fin_cases i <;> norm_num,
      fun i => by fin_cases i <;> simp [rsD0, rsD1, rsD2, rsD3],
      by rw [Fin.sum_univ_four, rsD0, rsD1, rsD2, rsD3]; simp⟩
  · refine ⟨![1, 0, 0, 1], fun h => by simpa using congrFun h 0,
      fun i => by fin_cases i <;> norm_num,
      fun i => by fin_cases i <;> simp [rsD0, rsD1, rsD2, rsD3],
      by rw [Fin.sum_univ_four, rsD0, rsD1, rsD2, rsD3]; simp⟩
  · refine ⟨![lam ^ 2, 0, 1, lam], fun h => by simpa using congrFun h 2,
      fun i => by fin_cases i <;> dsimp <;> positivity,
      fun i => by fin_cases i <;> simp [rsD0, rsD1, rsD2, rsD3] <;> linarith,
      by rw [Fin.sum_univ_four, rsD0, rsD1, rsD2, rsD3]; simp; linear_combination -lam ^ 2 * hcub⟩
  · refine ⟨![lam ^ 3, 1, lam, lam ^ 2], fun h => by simpa using congrFun h 1,
      fun i => by fin_cases i <;> dsimp <;> positivity,
      fun i => by fin_cases i <;> simp [rsD0, rsD1, rsD2, rsD3] <;> linarith,
      by rw [Fin.sum_univ_four, rsD0, rsD1, rsD2, rsD3]; simp; linear_combination -lam ^ 3 * hq⟩

private lemma spec_D4 : spectrum D4 = targetSpec :=
  Set.Subset.antisymm spec_D4_le le_spec_D4

private lemma spec_E4 : spectrum E4 = targetSpec := by
  ext lam
  constructor
  · rintro ⟨x, hx, hnn, hrs, ho⟩
    have r0 := hrs 0; have r1 := hrs 1; have r2 := hrs 2; have r3 := hrs 3
    rw [Fin.sum_univ_four, rsE0, rsE1, rsE2, rsE3] at ho
    rw [rsE0] at r0; rw [rsE1] at r1; rw [rsE2] at r2; rw [rsE3] at r3
    have hnn0 := hnn 0; have hnn1 := hnn 1; have hnn2 := hnn 2; have hnn3 := hnn 3
    have e0 : x 0 * (x 3 - lam * x 0) = 0 := by nlinarith
    have e1 : x 1 * (x 0 - lam * x 1) = 0 := by nlinarith
    have e2 : x 2 * (x 0 + x 1 - lam * x 2) = 0 := by nlinarith
    have e3 : x 3 * (x 0 + x 2 - lam * x 3) = 0 := by nlinarith
    have hlam_nn : 0 ≤ lam := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < x 0 ∨ 0 < x 1 ∨ 0 < x 2 ∨ 0 < x 3 := by
        by_contra hall
        push Not at hall
        apply hx; ext i; fin_cases i <;> simp <;> linarith
      rcases hpos with h | h | h | h
      · have : 0 < x 0 * (x 3 - lam * x 0) := mul_pos h (by nlinarith)
        linarith
      · have : 0 < x 1 * (x 0 - lam * x 1) := mul_pos h (by nlinarith)
        linarith
      · have : 0 < x 2 * (x 0 + x 1 - lam * x 2) := mul_pos h (by nlinarith)
        linarith
      · have : 0 < x 3 * (x 0 + x 2 - lam * x 3) := mul_pos h (by nlinarith)
        linarith
    rcases eq_or_lt_of_le hlam_nn with rfl | hlam
    · exact Or.inl rfl
    · have hx0 : 0 < x 0 := by
        by_contra h0
        have hx0' : x 0 = 0 := by linarith
        have hx1' : x 1 = 0 := by nlinarith
        have hx2' : x 2 = 0 := by nlinarith
        have hx3' : x 3 = 0 := by nlinarith
        exact hx (by ext i; fin_cases i <;> assumption)
      have eq0 : x 3 = lam * x 0 := by nlinarith
      have hx3 : 0 < x 3 := by rw [eq0]; positivity
      have eq3 : x 0 + x 2 = lam * x 3 := by nlinarith
      rcases eq_or_lt_of_le hnn2 with hx2 | hx2
      · have hlam1 : lam = 1 := by nlinarith
        exact Or.inr (Or.inl hlam1)
      · have eq2 : x 0 + x 1 = lam * x 2 := by nlinarith
        rcases eq_or_lt_of_le hnn1 with hx1 | hx1
        · right; right; left
          refine ⟨hlam, ?_⟩
          have hmul : (lam ^ 3 - lam - 1) * x 2 = 0 := by
            rw [← hx1, add_zero] at eq2
            rw [eq0, eq2] at eq3
            linear_combination -eq3
          have hsub : lam ^ 3 - lam - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hx2.ne'
          linarith
        · have eq1 : x 0 = lam * x 1 := by nlinarith
          right; right; right
          refine ⟨hlam, ?_⟩
          have hmul : (lam ^ 4 - lam ^ 2 - lam - 1) * x 1 = 0 := by
            linear_combination -lam * eq3 - lam ^ 2 * eq0 - eq2 - (lam ^ 3 - lam - 1) * eq1
          have hsub : lam ^ 4 - lam ^ 2 - lam - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hx1.ne'
          linarith
  · rintro (rfl | rfl | ⟨hlam, hcub⟩ | ⟨hlam, hq⟩)
    · refine ⟨![0, 1, 0, 0], fun h => by simpa using congrFun h 1,
        fun i => by fin_cases i <;> norm_num,
        fun i => by fin_cases i <;> simp [rsE0, rsE1, rsE2, rsE3],
        by rw [Fin.sum_univ_four, rsE0, rsE1, rsE2, rsE3]; simp⟩
    · refine ⟨![1, 0, 0, 1], fun h => by simpa using congrFun h 0,
        fun i => by fin_cases i <;> norm_num,
        fun i => by fin_cases i <;> simp [rsE0, rsE1, rsE2, rsE3],
        by rw [Fin.sum_univ_four, rsE0, rsE1, rsE2, rsE3]; simp⟩
    · refine ⟨![lam, 0, 1, lam ^ 2], fun h => by simpa using congrFun h 2,
        fun i => by fin_cases i <;> dsimp <;> positivity,
        fun i => by fin_cases i <;> simp [rsE0, rsE1, rsE2, rsE3] <;> linarith,
        by rw [Fin.sum_univ_four, rsE0, rsE1, rsE2, rsE3]; simp; linear_combination -lam ^ 2 * hcub⟩
    · refine ⟨![lam ^ 2, lam, lam + 1, lam ^ 3], fun h => by
          have := congrFun h 1; simp at this; linarith,
        fun i => by fin_cases i <;> dsimp <;> positivity,
        fun i => by fin_cases i <;> simp [rsE0, rsE1, rsE2, rsE3] <;> linarith,
        by rw [Fin.sum_univ_four, rsE0, rsE1, rsE2, rsE3]; simp; linear_combination -lam ^ 3 * hq⟩

private lemma not_iso_D4_E4 :
    ¬ ∃ e : Equiv.Perm (Fin 4), ∀ i j, D4 i j = E4 (e i) (e j) := by
  rintro ⟨e, he⟩
  have h1 : (∑ j : Fin 4, if D4 0 j then (1 : ℕ) else 0) =
      ∑ j : Fin 4, if E4 (e 0) j then (1 : ℕ) else 0 := by
    calc (∑ j : Fin 4, if D4 0 j then (1 : ℕ) else 0)
        = ∑ j : Fin 4, if E4 (e 0) (e j) then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [he 0 j]
      _ = ∑ j : Fin 4, if E4 (e 0) j then (1 : ℕ) else 0 :=
            Equiv.sum_comp e (fun j => if E4 (e 0) j then (1 : ℕ) else 0)
  have hD : (∑ j : Fin 4, if D4 0 j then (1 : ℕ) else 0) = 3 := by decide
  have hE : ∀ v : Fin 4, (∑ j : Fin 4, if E4 v j then (1 : ℕ) else 0) ≤ 2 := by decide
  have := hE (e 0)
  omega

end OMA.P_arxiv_2110_03812_c2

open OMA.P_arxiv_2110_03812_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_03812_c2.main := by
  refine ⟨4, D4, E4, by decide, by decide, sc_D4, sc_E4, not_iso_D4_E4, ?_⟩
  rw [spec_D4, spec_E4]
