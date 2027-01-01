import OMAStatements.S_arxiv_2603_21457_c2
import Mathlib

namespace P2603
open OMA.S_arxiv_2603_21457_c2

lemma shift {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ∑ i, f (i - 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) f

lemma entropy {N : ℕ} [NeZero N] (h γ : ℝ) (hh : 0 < h) (u : ZMod N → ℝ) :
    ∑ i, u i * rhs h γ u i = -(γ / (2 * h)) * ∑ i, (u (i + 1) - u i) ^ 2 := by
  have e : ∀ i, u i * rhs h γ u i =
      (-(1 / (6 * h)) * (u i * u (i + 1) * (u (i + 1) + u i)) + γ / (2 * h) * (u i * (u (i + 1) - u i)))
      - (-(1 / (6 * h)) * (u (i - 1) * u (i - 1 + 1) * (u (i - 1 + 1) + u (i - 1)))
          + γ / (2 * h) * (u (i - 1) * (u (i - 1 + 1) - u (i - 1))))
      - γ / (2 * h) * (u (i - 1 + 1) - u (i - 1)) ^ 2 := by
    intro i
    rw [sub_add_cancel]
    unfold rhs Dc Ds
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    shift (fun i => -(1 / (6 * h)) * (u i * u (i + 1) * (u (i + 1) + u i)) + γ / (2 * h) * (u i * (u (i + 1) - u i))),
    shift (fun i => γ / (2 * h) * (u (i + 1) - u i) ^ 2), ← Finset.mul_sum]
  ring

lemma energy {N : ℕ} [NeZero N] (h γ : ℝ) (hh : 0 < h) (U w : ZMod N → ℝ) :
    ∑ i, U i * w i * lin h γ U w i =
      -(1 / (2 * h)) * ∑ i, ((U (i + 1) - U i) / 3 + γ) * ((w (i + 1) - w i) * (U (i + 1) * w (i + 1) - U i * w i)) := by
  have e : ∀ i, U i * w i * lin h γ U w i =
      (-(1 / (2 * h)) * (U i * w i * (U (i + 1) * w (i + 1)))
        + (1 / (2 * h)) * ((U (i + 1) - U i) / 3 + γ) * (U i * w i * (w (i + 1) - w i)))
      - (-(1 / (2 * h)) * (U (i - 1) * w (i - 1) * (U (i - 1 + 1) * w (i - 1 + 1)))
        + (1 / (2 * h)) * ((U (i - 1 + 1) - U (i - 1)) / 3 + γ) * (U (i - 1) * w (i - 1) * (w (i - 1 + 1) - w (i - 1))))
      - (1 / (2 * h)) * (((U (i - 1 + 1) - U (i - 1)) / 3 + γ) *
          ((w (i - 1 + 1) - w (i - 1)) * (U (i - 1 + 1) * w (i - 1 + 1) - U (i - 1) * w (i - 1)))) := by
    intro i
    rw [sub_add_cancel]
    unfold lin Dc Ds
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    shift (fun i => -(1 / (2 * h)) * (U i * w i * (U (i + 1) * w (i + 1)))
        + (1 / (2 * h)) * ((U (i + 1) - U i) / 3 + γ) * (U i * w i * (w (i + 1) - w i))),
    shift (fun i => (1 / (2 * h)) * (((U (i + 1) - U i) / 3 + γ) *
          ((w (i + 1) - w i) * (U (i + 1) * w (i + 1) - U i * w i)))), ← Finset.mul_sum]
  ring

lemma edge (m L K h γ a b x y : ℝ) (hm : 0 < m) (hh : 0 < h) (ha : m ≤ a) (hb : m ≤ b) (hL : |b - a| ≤ L * h)
    (h1 : L * h / 3 ≤ γ) (h2 : γ ≤ K * h) :
    -(((b - a) / 3 + γ) * ((y - x) * (b * y - a * x))) ≤
      (L / 3 + K) * h * (L * h) ^ 2 / (4 * m) * ((x ^ 2 + y ^ 2) / 2) := by
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have g0 : 0 ≤ (b - a) / 3 + γ := by linarith
  have g1 : (b - a) / 3 + γ ≤ (L / 3 + K) * h := by linarith
  have sq : (b - a) ^ 2 ≤ (L * h) ^ 2 := sq_le_sq' l1 l2
  have key : -((y - x) * (b * y - a * x)) ≤ (L * h) ^ 2 / (4 * m) * ((x ^ 2 + y ^ 2) / 2) := by
    have s1 : (b - a) ^ 2 * ((x + y) / 2) ^ 2 ≤ (L * h) ^ 2 * ((x ^ 2 + y ^ 2) / 2) := by
      apply mul_le_mul sq _ (sq_nonneg _) (sq_nonneg _)
      nlinarith [sq_nonneg (x - y)]
    have s2 : -((y - x) * (b * y - a * x)) * (4 * m) ≤ (b - a) ^ 2 * ((x + y) / 2) ^ 2 := by
      have : (y - x) * (b * y - a * x) = (a + b) / 2 * (y - x) ^ 2 + (x + y) / 2 * (b - a) * (y - x) := by ring
      rw [this]
      nlinarith [sq_nonneg (2 * m * (y - x) + (x + y) / 2 * (b - a)),
        mul_nonneg (mul_nonneg hm.le (by linarith : 0 ≤ (a + b) / 2 - m)) (sq_nonneg (y - x))]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have r0 : 0 ≤ (L * h) ^ 2 / (4 * m) * ((x ^ 2 + y ^ 2) / 2) := by positivity
  calc _ = ((b - a) / 3 + γ) * (-((y - x) * (b * y - a * x))) := by ring
    _ ≤ ((b - a) / 3 + γ) * ((L * h) ^ 2 / (4 * m) * ((x ^ 2 + y ^ 2) / 2)) := mul_le_mul_of_nonneg_left key g0
    _ ≤ (L / 3 + K) * h * ((L * h) ^ 2 / (4 * m) * ((x ^ 2 + y ^ 2) / 2)) := mul_le_mul_of_nonneg_right g1 r0
    _ = _ := by ring

lemma shift' {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f

lemma growth {N : ℕ} [NeZero N] (m L K h γ : ℝ) (U w : ZMod N → ℝ) (hm : 0 < m) (hh : 0 < h) (hU : ∀ i, m ≤ U i)
    (hL : ∀ i, |U (i + 1) - U i| ≤ L * h) (h1 : L * h / 3 ≤ γ) (h2 : γ ≤ K * h) :
    2 * ∑ i, U i * w i * lin h γ U w i ≤ (L / 3 + K) * L ^ 2 / (4 * m ^ 2) * h ^ 2 * ∑ i, U i * w i ^ 2 := by
  have hL0 : 0 ≤ L * h := (abs_nonneg _).trans (hL 0)
  have hc : 0 ≤ (L / 3 + K) * h := by nlinarith
  have s1 : ∑ i, -(((U (i + 1) - U i) / 3 + γ) * ((w (i + 1) - w i) * (U (i + 1) * w (i + 1) - U i * w i))) ≤
      ∑ i, (L / 3 + K) * h * (L * h) ^ 2 / (4 * m) * ((w i ^ 2 + w (i + 1) ^ 2) / 2) :=
    Finset.sum_le_sum fun i _ => edge m L K h γ _ _ _ _ hm hh (hU i) (hU (i + 1)) (hL i) h1 h2
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, shift' (fun i => w i ^ 2), Finset.sum_neg_distrib] at s1
  have s2 : m * ∑ i, w i ^ 2 ≤ ∑ i, U i * w i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU i) (sq_nonneg _)
  rw [energy h γ hh]
  set S := ∑ i, ((U (i + 1) - U i) / 3 + γ) * ((w (i + 1) - w i) * (U (i + 1) * w (i + 1) - U i * w i))
  set W := ∑ i, w i ^ 2
  set V := ∑ i, U i * w i ^ 2
  have c0 : 0 ≤ (L / 3 + K) * h * (L * h) ^ 2 / (4 * m ^ 2) := by positivity
  calc 2 * (-(1 / (2 * h)) * S) = (1 / h) * (-S) := by field_simp
    _ ≤ (1 / h) * ((L / 3 + K) * h * (L * h) ^ 2 / (4 * m) * ((W + W) / 2)) :=
        mul_le_mul_of_nonneg_left s1 (by positivity)
    _ = (1 / h) * ((L / 3 + K) * h * (L * h) ^ 2 / (4 * m ^ 2) * (m * W)) := by field_simp; ring
    _ ≤ (1 / h) * ((L / 3 + K) * h * (L * h) ^ 2 / (4 * m ^ 2) * V) := by gcongr
    _ = _ := by field_simp

end P2603

open OMA.S_arxiv_2603_21457_c2 P2603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_21457_c2.main := by
  intro N _ h hh
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ u hu
    have hd : ∀ t, HasDerivAt (fun t => h * ∑ i, u t i ^ 2) (h * ∑ i, 2 * (u t i * rhs h γ (u t) i)) t := by
      intro t
      refine HasDerivAt.const_mul h (HasDerivAt.fun_sum fun i _ => ?_)
      have := (hu t i).fun_pow 2
      refine this.congr_deriv ?_
      norm_num; ring
    refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv, ← Finset.mul_sum, entropy h γ hh]
    have : 0 ≤ ∑ i, (u t (i + 1) - u t i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have p : 0 ≤ h * (γ / (2 * h)) * ∑ i, (u t (i + 1) - u t i) ^ 2 := by positivity
    linarith
  · intro γ U w i
    have l : ∀ j, HasDerivAt (fun ε : ℝ => U j + ε * w j) (w j) 0 := fun j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (U j)
    have q : ∀ j, HasDerivAt (fun ε : ℝ => (U j + ε * w j) ^ 2) (2 * U j * w j) 0 := fun j => by
      simpa using (l j).fun_pow 2
    unfold rhs lin Dc Ds
    have a1 := (((q (i + 1)).sub (q (i - 1))).div_const (2 * h)).const_mul (-(1 / 3))
    have a2 := ((l i).mul (((l (i + 1)).sub (l (i - 1))).div_const (2 * h))).const_mul (1 / 3)
    have a3 := ((((l (i + 1)).sub ((l i).const_mul 2)).add (l (i - 1))).div_const (2 * h)).const_mul γ
    refine ((a1.sub a2).add a3).congr_deriv ?_
    simp
  · intro m M L K γ U hm hU hL h1 h2 w hw T hT
    set η := (L / 3 + K) * L ^ 2 / (4 * m ^ 2) * h ^ 2 with hη
    have hd : ∀ t, HasDerivAt (fun t => ∑ i, U i * w t i ^ 2) (2 * ∑ i, U i * w t i * lin h γ U (w t) i) t := by
      intro t
      rw [Finset.mul_sum]
      refine HasDerivAt.fun_sum fun i _ => ?_
      refine (((hw t i).fun_pow 2).const_mul (U i)).congr_deriv ?_
      norm_num; ring
    have he : ∀ t, HasDerivAt (fun t => Real.exp (-(η * t))) (Real.exp (-(η * t)) * (-η)) t := by
      intro t
      have : HasDerivAt (fun t : ℝ => -(η * t)) (-η) t := by
        simpa using ((hasDerivAt_id' t).const_mul η).fun_neg
      exact this.exp
    have anti : Antitone (fun t => Real.exp (-(η * t)) * ∑ i, U i * w t i ^ 2) := by
      refine antitone_of_deriv_nonpos (fun t => ((he t).mul (hd t)).differentiableAt) fun t => ?_
      rw [((he t).fun_mul (hd t)).deriv]
      have g := growth m L K h γ U (w t) hm hh (fun i => (hU i).1) hL h1 h2
      have := mul_le_mul_of_nonneg_left g (Real.exp_pos (-(η * t))).le
      rw [← hη] at this
      linarith
    have a := anti hT
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at a
    have a' : ∑ i, U i * w T i ^ 2 ≤ Real.exp (η * T) * ∑ i, U i * w 0 i ^ 2 := by
      have := mul_le_mul_of_nonneg_left a (Real.exp_pos (η * T)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    have b1 : m * ∑ i, w T i ^ 2 ≤ ∑ i, U i * w T i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU i).1 (sq_nonneg _)
    have b2 : ∑ i, U i * w 0 i ^ 2 ≤ M * ∑ i, w 0 i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU i).2 (sq_nonneg _)
    have c : m * ∑ i, w T i ^ 2 ≤ Real.exp (η * T) * (M * ∑ i, w 0 i ^ 2) :=
      b1.trans (a'.trans (mul_le_mul_of_nonneg_left b2 (Real.exp_pos _).le))
    have d : ∑ i, w T i ^ 2 ≤ Real.exp (η * T) * (M * ∑ i, w 0 i ^ 2) / m := by
      rw [le_div_iff₀ hm]; linarith
    calc h * ∑ i, w T i ^ 2 ≤ h * (Real.exp (η * T) * (M * ∑ i, w 0 i ^ 2) / m) := mul_le_mul_of_nonneg_left d hh.le
      _ = _ := by ring
