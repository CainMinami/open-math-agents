import OMAStatements.S_mo_491943_c2
import Mathlib

namespace P491943
open MvPolynomial OMA.S_mo_491943_c2

/-! ### degrees -/

noncomputable def quad (A B D E F G : ℝ) : PlanePoly :=
  monomial (Finsupp.single 0 2) A + monomial (Finsupp.single 0 1 + Finsupp.single 1 1) B +
    monomial (Finsupp.single 1 2) D + monomial (Finsupp.single 0 1) E +
    monomial (Finsupp.single 1 1) F + monomial 0 G

lemma eval_quad (A B D E F G : ℝ) (p : Point) : eval p (quad A B D E F G) =
    A * p 0 ^ 2 + B * (p 0 * p 1) + D * p 1 ^ 2 + E * p 0 + F * p 1 + G := by
  unfold quad
  simp [eval_monomial, Finsupp.prod_add_index', pow_add]

lemma deg_quad {A B D E F G : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ D ≠ 0) :
    (quad A B D E F G).totalDegree = 2 := by
  have e1 : (Finsupp.single (0 : Fin 2) 2) 1 = 0 := by simp
  apply le_antisymm
  · unfold quad
    have hm : ∀ (d : Fin 2 →₀ ℕ) (z : ℝ), d 0 + d 1 ≤ 2 → (monomial d z).totalDegree ≤ 2 := by
      intro d z hd
      refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simpa using hd
    refine (totalDegree_add _ _).trans (max_le ?_ (hm _ _ (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ (hm _ _ (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ (hm _ _ (by simp)))
    refine (totalDegree_add _ _).trans (max_le ?_ (hm _ _ (by simp)))
    exact (totalDegree_add _ _).trans (max_le (hm _ _ (by simp)) (hm _ _ (by simp)))
  · have key : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = 2 → coeff d (quad A B D E F G) ≠ 0 →
        2 ≤ (quad A B D E F G).totalDegree := by
      intro d hd hc
      have := le_totalDegree (mem_support_iff.2 hc)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      simpa [hd] using this
    rcases h with h | h | h
    · refine key (Finsupp.single 0 2) (by simp) ?_
      unfold quad
      simpa [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two] using h
    · refine key (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) ?_
      unfold quad
      simpa [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two] using h
    · refine key (Finsupp.single 1 2) (by simp) ?_
      unfold quad
      simpa [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two] using h

lemma eval_sq (a p : Point) : eval p (distPoly a) = sqDist p a := by simp [distPoly, sqDist]

lemma eval_conic (a b : Point) (m : ℝ) (p : Point) : eval p (conic a b m) =
    (m ^ 2 + sqDist p a - sqDist p b) ^ 2 - 4 * m ^ 2 * sqDist p a := by
  simp only [conic, map_sub, map_mul, map_pow, map_add, eval_C, eval_sq]

lemma conic_eq (a b : Point) (m : ℝ) : ∃ E F G, conic a b m =
    quad ((2 * (b 0 - a 0)) ^ 2 - 4 * m ^ 2) (2 * (2 * (b 0 - a 0)) * (2 * (b 1 - a 1)))
      ((2 * (b 1 - a 1)) ^ 2 - 4 * m ^ 2) E F G := by
  let k := m ^ 2 + a 0 ^ 2 + a 1 ^ 2 - b 0 ^ 2 - b 1 ^ 2
  refine ⟨2 * (2 * (b 0 - a 0)) * k + 8 * m ^ 2 * a 0, 2 * (2 * (b 1 - a 1)) * k + 8 * m ^ 2 * a 1,
    k ^ 2 - 4 * m ^ 2 * (a 0 ^ 2 + a 1 ^ 2), ?_⟩
  apply MvPolynomial.funext
  intro p
  rw [eval_conic, eval_quad]
  simp only [k, sqDist]
  ring

lemma deg_conic {a b : Point} (hab : a ≠ b) (m : ℝ) : (conic a b m).totalDegree = 2 := by
  obtain ⟨E, F, G, h⟩ := conic_eq a b m
  rw [h]
  apply deg_quad
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  apply hab
  have hm : (b 0 - a 0) * (b 1 - a 1) = 0 := by linarith
  have h4 : (b 0 - a 0) ^ 2 = (b 1 - a 1) ^ 2 := by linarith
  have h5 : b 0 - a 0 = 0 ∧ b 1 - a 1 = 0 := by
    rcases mul_eq_zero.1 hm with h | h
    · refine ⟨h, ?_⟩; rw [h] at h4; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
    · refine ⟨?_, h⟩; rw [h] at h4; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  funext i
  fin_cases i
  · show a 0 = b 0; linarith [h5.1]
  · show a 1 = b 1; linarith [h5.2]

lemma ne_zero_of_deg {f : PlanePoly} (h : f.totalDegree = 2) : f ≠ 0 := by
  rintro rfl; simp at h

/-! ### circles -/

lemma foot_circle (a : Point) (r : ℝ) (p q : Point) : IsNormalFoot (circle a r) p q ↔
    (q 0 - a 0) ^ 2 + (q 1 - a 1) ^ 2 = r ^ 2 ∧
      (q 0 - a 0) * (p 1 - a 1) = (q 1 - a 1) * (p 0 - a 0) := by
  unfold IsNormalFoot circle distPoly
  simp [pderiv_X, Pi.single_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

lemma foot_dist {a : Point} {r : ℝ} (hr : 0 < r) (p : Point) {S : ℝ} (hS : 0 ≤ S)
    (hS2 : S ^ 2 = sqDist p a) (D : ℝ) :
    (∃ q, IsNormalFoot (circle a r) p q ∧ sqDist p q = D) ↔ D = (S - r) ^ 2 ∨ D = (S + r) ^ 2 := by
  unfold sqDist at *
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [foot_circle] at hq
    obtain ⟨h1, h2⟩ := hq
    have h3 : ((p 0 - a 0) * (q 0 - a 0) + (p 1 - a 1) * (q 1 - a 1)) ^ 2 = (S * r) ^ 2 := by
      have : (S * r) ^ 2 = ((p 0 - a 0) ^ 2 + (p 1 - a 1) ^ 2) *
          ((q 0 - a 0) ^ 2 + (q 1 - a 1) ^ 2) := by rw [h1, ← hS2]; ring
      rw [this]
      have h4 : ((q 0 - a 0) * (p 1 - a 1) - (q 1 - a 1) * (p 0 - a 0)) ^ 2 = 0 := by
        rw [h2]; ring
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · left; linarith
    · right; linarith
  · intro h
    obtain ⟨e, he, hD⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ D = (S - e * r) ^ 2 := by
      rcases h with h | h
      · exact ⟨1, by norm_num, by rw [h]; ring⟩
      · exact ⟨-1, by norm_num, by rw [h]; ring⟩
    rcases hS.eq_or_lt with h0 | h0
    · subst h0
      have hp0 : p 0 - a 0 = 0 := by
        have := sq_nonneg (p 0 - a 0); have := sq_nonneg (p 1 - a 1)
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have hp1 : p 1 - a 1 = 0 := by
        have := sq_nonneg (p 0 - a 0); have := sq_nonneg (p 1 - a 1)
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      refine ⟨![a 0 + r, a 1], (foot_circle _ _ _ _).2 ⟨?_, ?_⟩, ?_⟩
      · simp
      · simp [hp0, hp1]
      · have e0 : p 0 = a 0 := by linarith
        have e1 : p 1 = a 1 := by linarith
        rw [hD]
        simp [e0, e1]
        linear_combination (-r ^ 2) * he
    · refine ⟨![a 0 + e * r * (p 0 - a 0) / S, a 1 + e * r * (p 1 - a 1) / S],
        (foot_circle _ _ _ _).2 ⟨?_, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
        field_simp
        rw [← hS2, he, one_mul]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
        ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : ∀ x y : ℝ, x - (y + e * r * (x - y) / S) = (x - y) * ((S - e * r) / S) := by
          intro x y; field_simp; ring
        rw [h1, h1, mul_pow, mul_pow, ← add_mul, ← hS2, hD]
        field_simp

lemma circles {a b : Point} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    DefinesBisector (circle a r) (circle b s) (conic a b (r - s) * conic a b (r + s)) := by
  intro p
  have hnn : ∀ c : Point, 0 ≤ sqDist p c := fun c => by unfold sqDist; positivity
  obtain ⟨S, hS, hS2⟩ : ∃ S, 0 ≤ S ∧ S ^ 2 = sqDist p a :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (hnn a)⟩
  obtain ⟨T, hT, hT2⟩ : ∃ S, 0 ≤ S ∧ S ^ 2 = sqDist p b :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (hnn b)⟩
  have h1 : (∃ q q' : Point, IsNormalFoot (circle a r) p q ∧ IsNormalFoot (circle b s) p q' ∧
      sqDist p q = sqDist p q') ↔
      ∃ D, (D = (S - r) ^ 2 ∨ D = (S + r) ^ 2) ∧ (D = (T - s) ^ 2 ∨ D = (T + s) ^ 2) := by
    constructor
    · rintro ⟨q, q', hq, hq', h⟩
      exact ⟨sqDist p q, (foot_dist hr p hS hS2 _).1 ⟨q, hq, rfl⟩,
        (foot_dist hs p hT hT2 _).1 ⟨q', hq', h.symm⟩⟩
    · rintro ⟨D, h1, h2⟩
      obtain ⟨q, hq, h3⟩ := (foot_dist hr p hS hS2 _).2 h1
      obtain ⟨q', hq', h4⟩ := (foot_dist hs p hT hT2 _).2 h2
      exact ⟨q, q', hq, hq', h3.trans h4.symm⟩
  rw [h1, map_mul, eval_conic, eval_conic, ← hS2, ← hT2]
  have h2 : (((r - s) ^ 2 + S ^ 2 - T ^ 2) ^ 2 - 4 * (r - s) ^ 2 * S ^ 2) *
      (((r + s) ^ 2 + S ^ 2 - T ^ 2) ^ 2 - 4 * (r + s) ^ 2 * S ^ 2) =
      (((S - r) ^ 2 - (T - s) ^ 2) * ((S - r) ^ 2 - (T + s) ^ 2)) *
      (((S + r) ^ 2 - (T - s) ^ 2) * ((S + r) ^ 2 - (T + s) ^ 2)) := by ring
  rw [h2, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨_, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, Or.inr rfl, Or.inl h⟩
    · exact ⟨_, Or.inr rfl, Or.inr h⟩
  · rintro ⟨D, rfl | rfl, h | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma focal (a b : Point) (m : ℝ) (p : Point) : eval p (conic a b m) = 0 ↔
    √(sqDist p a) + √(sqDist p b) = |m| ∨ |√(sqDist p a) - √(sqDist p b)| = |m| := by
  have hnn : ∀ c : Point, 0 ≤ sqDist p c := fun c => by unfold sqDist; positivity
  have hS2 := Real.sq_sqrt (hnn a)
  have hT2 := Real.sq_sqrt (hnn b)
  have hS := Real.sqrt_nonneg (sqDist p a)
  have hT := Real.sqrt_nonneg (sqDist p b)
  rw [eval_conic]
  generalize √(sqDist p a) = S at *
  generalize √(sqDist p b) = T at *
  rw [← hS2, ← hT2]
  have h : (m ^ 2 + S ^ 2 - T ^ 2) ^ 2 - 4 * m ^ 2 * S ^ 2 =
      ((S + T) ^ 2 - m ^ 2) * ((S - T) ^ 2 - m ^ 2) := by ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, sq_eq_sq_iff_abs_eq_abs,
    abs_of_nonneg (add_nonneg hS hT)]

/-! ### lines -/

lemma eval_line (n : Point) (c : ℝ) (p : Point) : eval p (line n c) = n 0 * p 0 + n 1 * p 1 + c := by
  simp [line]

lemma foot_line {n : Point} (hn : 0 < n 0 ^ 2 + n 1 ^ 2) (c : ℝ) (p : Point) (D : ℝ) :
    (∃ q, IsNormalFoot (line n c) p q ∧ sqDist p q = D) ↔
      D = (n 0 * p 0 + n 1 * p 1 + c) ^ 2 / (n 0 ^ 2 + n 1 ^ 2) := by
  have hf : ∀ q, IsNormalFoot (line n c) p q ↔ n 0 * q 0 + n 1 * q 1 + c = 0 ∧
      -(n 1) * (p 0 - q 0) + n 0 * (p 1 - q 1) = 0 := by
    intro q
    unfold IsNormalFoot
    rw [eval_line]
    simp [line, pderiv_X, Pi.single_apply]
  unfold sqDist
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := (hf q).1 hq
    rw [eq_div_iff hn.ne']
    have h3 : n 0 * p 0 + n 1 * p 1 + c = n 0 * (p 0 - q 0) + n 1 * (p 1 - q 1) := by linarith
    rw [h3]
    linear_combination (-(n 1) * (p 0 - q 0) + n 0 * (p 1 - q 1)) * h2
  · rintro rfl
    let t := (n 0 * p 0 + n 1 * p 1 + c) / (n 0 ^ 2 + n 1 ^ 2)
    have ht : t * (n 0 ^ 2 + n 1 ^ 2) = n 0 * p 0 + n 1 * p 1 + c := div_mul_cancel₀ _ hn.ne'
    refine ⟨![p 0 - t * n 0, p 1 - t * n 1], (hf _).2 ⟨?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_div_iff hn.ne', ← ht]; ring

lemma lines {n n' : Point} (c c' : ℝ) (h : n 0 * n' 1 - n 1 * n' 0 ≠ 0) :
    DefinesBisector (line n c) (line n' c')
      (C (n' 0 ^ 2 + n' 1 ^ 2) * line n c ^ 2 - C (n 0 ^ 2 + n 1 ^ 2) * line n' c' ^ 2) ∧
    (C (n' 0 ^ 2 + n' 1 ^ 2) * line n c ^ 2 - C (n 0 ^ 2 + n 1 ^ 2) * line n' c' ^ 2 :
      PlanePoly).totalDegree = 2 := by
  have hpos : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < x ^ 2 + y ^ 2 := by
    rintro x y (h | h) <;> positivity
  have hn : 0 < n 0 ^ 2 + n 1 ^ 2 := hpos _ _ (by
    by_contra hc; push Not at hc; apply h; rw [hc.1, hc.2]; ring)
  have hn' : 0 < n' 0 ^ 2 + n' 1 ^ 2 := hpos _ _ (by
    by_contra hc; push Not at hc; apply h; rw [hc.1, hc.2]; ring)
  constructor
  · intro p
    have h1 : (∃ q q' : Point, IsNormalFoot (line n c) p q ∧ IsNormalFoot (line n' c') p q' ∧
        sqDist p q = sqDist p q') ↔ (n 0 * p 0 + n 1 * p 1 + c) ^ 2 / (n 0 ^ 2 + n 1 ^ 2) =
          (n' 0 * p 0 + n' 1 * p 1 + c') ^ 2 / (n' 0 ^ 2 + n' 1 ^ 2) := by
      constructor
      · rintro ⟨q, q', hq, hq', h⟩
        rw [← (foot_line hn c p _).1 ⟨q, hq, rfl⟩, ← (foot_line hn' c' p _).1 ⟨q', hq', rfl⟩, h]
      · intro h
        obtain ⟨q, hq, h3⟩ := (foot_line hn c p _).2 rfl
        obtain ⟨q', hq', h4⟩ := (foot_line hn' c' p _).2 rfl
        exact ⟨q, q', hq, hq', by rw [h3, h4, h]⟩
    rw [h1, div_eq_div_iff hn.ne' hn'.ne']
    simp only [map_sub, map_mul, map_pow, eval_C, eval_line]
    constructor <;> intro h <;> linarith
  · have he : (C (n' 0 ^ 2 + n' 1 ^ 2) * line n c ^ 2 - C (n 0 ^ 2 + n 1 ^ 2) * line n' c' ^ 2 :
        PlanePoly) =
        quad ((n' 0 ^ 2 + n' 1 ^ 2) * n 0 ^ 2 - (n 0 ^ 2 + n 1 ^ 2) * n' 0 ^ 2)
          (2 * ((n' 0 ^ 2 + n' 1 ^ 2) * (n 0 * n 1) - (n 0 ^ 2 + n 1 ^ 2) * (n' 0 * n' 1)))
          ((n' 0 ^ 2 + n' 1 ^ 2) * n 1 ^ 2 - (n 0 ^ 2 + n 1 ^ 2) * n' 1 ^ 2)
          (2 * ((n' 0 ^ 2 + n' 1 ^ 2) * n 0 * c - (n 0 ^ 2 + n 1 ^ 2) * n' 0 * c'))
          (2 * ((n' 0 ^ 2 + n' 1 ^ 2) * n 1 * c - (n 0 ^ 2 + n 1 ^ 2) * n' 1 * c'))
          ((n' 0 ^ 2 + n' 1 ^ 2) * c ^ 2 - (n 0 ^ 2 + n 1 ^ 2) * c' ^ 2) := by
      apply MvPolynomial.funext
      intro p
      rw [eval_quad]
      simp only [map_sub, map_mul, map_pow, eval_C, eval_line]
      ring
    rw [he]
    apply deg_quad
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h4 : (n' 0 ^ 2 + n' 1 ^ 2) * (n 0 * n' 1 - n 1 * n' 0) ^ 2 = 0 := by
      linear_combination n' 1 ^ 2 * h1 - n' 0 * n' 1 * h2 + n' 0 ^ 2 * h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hn'.ne' h5
    · exact h (pow_eq_zero_iff two_ne_zero |>.1 h5)

end P491943

open P491943 OMA.S_mo_491943_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_491943_c2.main := by
  refine ⟨fun a b r s hab hr hs => ⟨circles hr hs, ?_⟩, focal, fun n n' c c' h => lines c c' h⟩
  rw [MvPolynomial.totalDegree_mul_of_isDomain (ne_zero_of_deg (deg_conic hab _))
    (ne_zero_of_deg (deg_conic hab _)), deg_conic hab, deg_conic hab]
