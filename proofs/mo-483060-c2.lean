import OMAStatements.S_mo_483060_c2
import Mathlib

namespace W3hNil
open Matrix OMA.S_mo_483060_c2

variable {F : Type} [Field F]

lemma sl_symm {A B : Matrix (Fin 2) (Fin 2) F} (h : SLConj A B) : SLConj B A := by
  obtain ⟨g, hd, hg⟩ := h
  have h1 : g * g.adjugate = 1 := by rw [mul_adjugate, hd, one_smul]
  have h2 : g.adjugate * g = 1 := by rw [adjugate_mul, hd, one_smul]
  refine ⟨g.adjugate, by rw [det_adjugate, hd, one_pow], ?_⟩
  calc g.adjugate * B = g.adjugate * (B * g) * g.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
    _ = A * g.adjugate := by rw [← hg, ← Matrix.mul_assoc, h2, Matrix.one_mul]

lemma sl_trans {A B C : Matrix (Fin 2) (Fin 2) F} (h : SLConj A B) (h' : SLConj B C) :
    SLConj A C := by
  obtain ⟨g, hd, hg⟩ := h
  obtain ⟨k, kd, hk⟩ := h'
  refine ⟨k * g, by rw [det_mul, kd, hd, one_mul], ?_⟩
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hk, Matrix.mul_assoc]

lemma entries {A : Matrix (Fin 2) (Fin 2) F} (h : IsNilpotent A) :
    A 1 1 = - A 0 0 ∧ A 0 0 ^ 2 + A 0 1 * A 1 0 = 0 := by
  have ht : A.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
  have hd : A.det = 0 := by
    obtain ⟨k, hk⟩ := h
    have : A.det ^ k = 0 := by
      rw [← det_pow, hk]
      rcases k with _ | k
      · have := congrFun (congrFun hk 0) 0
        simp at this
      · simp
    exact (IsNilpotent.eq_zero ⟨k, this⟩)
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  have h1 : A 1 1 = - A 0 0 := by linear_combination ht
  refine ⟨h1, ?_⟩
  rw [h1] at hd
  linear_combination -hd

lemma model {A : Matrix (Fin 2) (Fin 2) F} (h : IsNilpotent A) (h0 : A ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ SLConj A (e a) := by
  obtain ⟨h1, h2⟩ := entries h
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 = 0 := by simpa [hc] using h2
    refine ⟨A 0 1, fun hb => h0 ?_, 1, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h1]
    · refine ⟨det_one, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e, ha, hc, h1]
  · refine ⟨-A 1 0, neg_ne_zero.mpr hc, !![0, -1; 1, -(A 0 0 / A 1 0)], by simp [det_fin_two], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two, h1]
    all_goals field_simp
    all_goals first | linear_combination h2 | ring

lemma models {a b : F} (ha : a ≠ 0) (_hb : b ≠ 0) :
    SLConj (e a) (e b) ↔ ∃ t : F, t ≠ 0 ∧ b = a * t ^ 2 := by
  constructor
  · rintro ⟨g, hd, hg⟩
    rw [det_fin_two] at hd
    have h00 := congrFun (congrFun hg 0) 0
    have h01 := congrFun (congrFun hg 0) 1
    have h11 := congrFun (congrFun hg 1) 1
    simp [e, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    have hc : g 1 0 = 0 := by tauto
    rw [hc, mul_zero, sub_zero] at hd
    refine ⟨g 0 0, left_ne_zero_of_mul_eq_one hd, ?_⟩
    linear_combination (-b) * hd - g 0 0 * h01
  · rintro ⟨t, ht, rfl⟩
    refine ⟨!![t, 0; 0, t⁻¹], by simp [det_fin_two, ht], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp

lemma gl_all {A B : Matrix (Fin 2) (Fin 2) F} (hA : IsNilpotent A) (hA0 : A ≠ 0)
    (hB : IsNilpotent B) (hB0 : B ≠ 0) : GLConj A B := by
  obtain ⟨a, ha, g, gd, hg⟩ := model hA hA0
  obtain ⟨b, hb, k'⟩ := model hB hB0
  obtain ⟨k, kd, hk⟩ := sl_symm k'
  let D : Matrix (Fin 2) (Fin 2) F := !![b, 0; 0, a]
  have hD : D * e a = e b * D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, e, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (k * D * g).det ≠ 0 := by
    rw [det_mul, det_mul, kd, gd]
    simp [D, det_fin_two, ha, hb]
  refine ⟨_, hdet, ?_⟩
  calc k * D * g * A = k * (D * (g * A)) := by simp only [Matrix.mul_assoc]
    _ = k * (D * e a * g) := by rw [hg, Matrix.mul_assoc]
    _ = k * e b * (D * g) := by rw [hD]; simp only [Matrix.mul_assoc]
    _ = B * (k * D * g) := by rw [hk]; simp only [Matrix.mul_assoc]

end W3hNil

open Matrix OMA.S_mo_483060_c2 W3hNil in
theorem OMA.solution : type_of% @OMA.S_mo_483060_c2.main := by
  refine ⟨fun F _ => ⟨fun A => model, fun a b => models, fun A B => gl_all⟩, fun A hA h0 => ?_⟩
  have no : ¬ SLConj (e (1 : ℝ)) (e (-1)) := by
    rw [models one_ne_zero (by norm_num)]
    rintro ⟨t, -, ht⟩
    nlinarith [sq_nonneg t]
  obtain ⟨a, ha, h⟩ := model hA h0
  rcases lt_or_gt_of_ne ha with hn | hp
  · have h2 : SLConj A (e (-1)) := by
      refine sl_trans h (sl_symm ((models (by norm_num) ha).mpr
        ⟨√(-a), (Real.sqrt_pos.mpr (by linarith)).ne', ?_⟩))
      rw [Real.sq_sqrt (by linarith)]; ring
    exact Or.inr ⟨h2, fun h1 => no (sl_trans (sl_symm h1) h2)⟩
  · have h1 : SLConj A (e 1) := by
      refine sl_trans h (sl_symm ((models one_ne_zero ha).mpr
        ⟨√a, (Real.sqrt_pos.mpr hp).ne', ?_⟩))
      rw [Real.sq_sqrt hp.le]; ring
    exact Or.inl ⟨h1, fun h2 => no (sl_trans (sl_symm h1) h2)⟩
