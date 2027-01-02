import OMAStatements.S_mo_409053_c2
import Mathlib

namespace Pf409053
open Polynomial OMA.S_mo_409053_c2

lemma lead_nonneg (A B C : ℝ) (h : ∀ s : ℝ, 0 < A * s ^ 2 + B * s + C) : 0 ≤ A := by
  by_contra hA
  push Not at hA
  have hC : 0 < C := by simpa using h 0
  have h1 := h (Real.sqrt (C / (-A)))
  have h2 := h (-Real.sqrt (C / (-A)))
  have h3 : Real.sqrt (C / (-A)) ^ 2 = C / (-A) := Real.sq_sqrt (by
    apply div_nonneg hC.le; linarith)
  have h4 : A * (C / (-A)) = -C := by
    rw [div_neg, mul_neg, mul_div_cancel₀ _ hA.ne]
  rw [neg_sq, h3, h4] at h2
  rw [h3, h4] at h1
  linarith

lemma det_nonneg' (a b c d e f : ℝ)
    (h : ∀ x y : ℝ, 0 < a * x ^ 2 + b * (x * y) + c * x + d * y ^ 2 + e * y + f) :
    0 ≤ Matrix.det !![a, 1/2*b, 1/2*c; 1/2*b, d, 1/2*e; 1/2*c, 1/2*e, f] := by
  have hz : ∀ x y z : ℝ, 0 ≤ a * x ^ 2 + b * (x * y) + c * x * z + d * y ^ 2 + e * y * z
      + f * z ^ 2 := by
    intro x y z
    by_cases hz : z = 0
    · subst hz
      have := lead_nonneg (a * x ^ 2 + b * (x * y) + d * y ^ 2) (c * x + e * y) f (fun s => by
        have := h (s * x) (s * y)
        convert this using 1; ring)
      linarith
    · have h1 := h (x / z) (y / z)
      have h2 : a * x ^ 2 + b * (x * y) + c * x * z + d * y ^ 2 + e * y * z + f * z ^ 2
        = z ^ 2 * (a * (x / z) ^ 2 + b * ((x / z) * (y / z)) + c * (x / z) + d * (y / z) ^ 2
          + e * (y / z) + f) := by field_simp
      rw [h2]; positivity
  apply Matrix.PosSemidef.det_nonneg
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro v
    have := hz (v 0) (v 1) (v 2)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linarith

lemma eval_P (a : Fin 6 → ℝ[X]) (t : ℝ) : (P a).eval t =
    Matrix.det !![(a 0).eval t, 1/2*(a 1).eval t, 1/2*(a 2).eval t;
      1/2*(a 1).eval t, (a 3).eval t, 1/2*(a 4).eval t;
      1/2*(a 2).eval t, 1/2*(a 4).eval t, (a 5).eval t] := by
  simp [P, Matrix.det_fin_three]

lemma P_neg (a : Fin 6 → ℝ[X]) : P (fun i => - a i) = - P a := by
  simp only [P, Matrix.det_fin_three]
  simp
  ring

lemma odd_contra (p : ℝ[X]) (ho : Odd p.natDegree) (h : ∀ t, 0 ≤ p.eval t) : False := by
  have key : ∀ q : ℝ[X], 0 < q.natDegree → q.leadingCoeff ≤ 0 → (∀ t, 0 ≤ q.eval t) → False := by
    intro q h1 h2 h3
    have := q.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.1 h1) h2
    obtain ⟨t, ht⟩ := (this.eventually (Filter.eventually_lt_atBot 0)).exists
    exact absurd (h3 t) (not_le.2 ht)
  rcases le_total p.leadingCoeff 0 with h0 | h0
  · exact key p ho.pos h0 h
  · refine key (p.comp (-X)) ?_ ?_ ?_
    · rw [natDegree_comp]; simpa using ho.pos
    · rw [leadingCoeff_comp (by simp)]
      simp [ho.neg_one_pow, h0]
    · intro t; simpa using h (-t)

lemma pos_contra (a : Fin 6 → ℝ[X]) (ho : Odd (P a).natDegree)
    (h : ∀ x y t, 0 < surf a x y t) : False := by
  refine odd_contra _ ho fun t => ?_
  rw [eval_P]
  exact det_nonneg' _ _ _ _ _ _ fun x y => h x y t

theorem part1 (a : Fin 6 → ℝ[X]) (ho : Odd (P a).natDegree) : ∃ x y t : ℝ, surf a x y t = 0 := by
  by_contra hne
  push Not at hne
  have hc : Continuous fun p : ℝ × ℝ × ℝ => surf a p.1 p.2.1 p.2.2 := by
    unfold surf; fun_prop
  have hs : (∀ p : ℝ × ℝ × ℝ, 0 < surf a p.1 p.2.1 p.2.2) ∨
      (∀ p : ℝ × ℝ × ℝ, surf a p.1 p.2.1 p.2.2 < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hcon
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, hp⟩ ⟨q, hq⟩
    exact hne _ _ _ hr
  rcases hs with hs | hs
  · exact pos_contra a ho fun x y t => hs (x, y, t)
  · refine pos_contra (fun i => - a i) (by rw [P_neg, natDegree_neg]; exact ho) fun x y t => ?_
    have := hs (x, y, t)
    simp only [surf, eval_neg] at this ⊢
    linarith

theorem part2 (n : ℕ) (hn : Even n) : ∃ a : Fin 6 → ℝ[X], (P a).natDegree = n ∧
    ∀ x y t : ℝ, surf a x y t ≠ 0 := by
  refine ⟨![1, 0, 0, 1, 0, if n = 0 then 1 else X ^ n + 1], ?_, ?_⟩
  · simp only [P, Matrix.det_fin_three]
    split_ifs with h
    · simp [h]
    · simp
      exact natDegree_X_pow_add_C (r := (1:ℝ))
  · intro x y t
    have h1 := hn.pow_nonneg t
    apply ne_of_gt
    split_ifs with h
    · simp [surf]; positivity
    · simp [surf]; positivity

end Pf409053

theorem OMA.solution : type_of% @OMA.S_mo_409053_c2.main :=
  ⟨Pf409053.part1, Pf409053.part2⟩
