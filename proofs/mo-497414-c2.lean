import OMAStatements.S_mo_497414_c2
import Mathlib

namespace Y1_497414
open OMA.S_mo_497414_c2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma der {p q v : E} (hpq : p ≠ q) (hv : inner ℝ p v = 0) :
    HasDerivAt (fun t : ℝ => 1 / ‖Real.cos t • p + Real.sin t • v - q‖) ((‖p - q‖ ^ 3)⁻¹ * inner ℝ q v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t • p + Real.sin t • v - q) v 0 := by
    have := (((Real.hasDerivAt_cos 0).smul_const p).add ((Real.hasDerivAt_sin 0).smul_const v)).sub_const q
    simpa using this
  have h2 := h1.norm_sq
  have h0 : Real.cos 0 • p + Real.sin 0 • v - q = p - q := by simp
  rw [h0] at h2
  have hpos : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  have h3 := (h2.sqrt (by rw [h0]; positivity)).inv (by rw [h0]; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _), h0] at h3
  have h4 : (fun t : ℝ => 1 / ‖Real.cos t • p + Real.sin t • v - q‖) =
      (fun t : ℝ => ‖Real.cos t • p + Real.sin t • v - q‖)⁻¹ := by
    funext t; simp
  rw [h4]
  refine h3.congr_deriv ?_
  rw [inner_sub_left, hv]
  field_simp
  ring

lemma der' {p q v : E} (hpq : p ≠ q) (hv : inner ℝ p v = 0) :
    HasDerivAt (fun t : ℝ => 1 / ‖q - (Real.cos t • p + Real.sin t • v)‖) ((‖p - q‖ ^ 3)⁻¹ * inner ℝ q v) 0 := by
  have := der hpq hv
  simpa only [norm_sub_rev q] using this

/-- a vector orthogonal to all unit `v ⊥ p` is a multiple of `p` -/
lemma mult {p w : E} (hp : ‖p‖ = 1) (h : ∀ v : E, ‖v‖ = 1 → inner ℝ p v = 0 → inner ℝ w v = 0) :
    ∃ μ : ℝ, w = μ • p := by
  refine ⟨inner ℝ p w, ?_⟩
  by_contra hne
  set r := w - (inner ℝ p w : ℝ) • p with hr
  have hr0 : r ≠ 0 := sub_ne_zero.2 hne
  have hrp : inner ℝ p r = 0 := by
    rw [hr, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
  have h1 := h (‖r‖⁻¹ • r) (norm_smul_inv_norm hr0) (by rw [inner_smul_right, hrp, mul_zero])
  rw [inner_smul_right] at h1
  have h2 : inner ℝ w r = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (norm_eq_zero.1 (inv_eq_zero.1 h)) hr0
    · exact h
  have h3 : inner ℝ r r = 0 := by
    conv_lhs => rw [hr]
    rw [inner_sub_left, inner_smul_left, hrp, h2]; simp
  exact hr0 (inner_self_eq_zero.1 h3)

lemma anti {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) {μ : ℝ} (h : q = μ • p) : q = -p := by
  have h1 : |μ| = 1 := by
    have := congrArg norm h
    rw [norm_smul, hp, hq, Real.norm_eq_abs] at this
    linarith
  rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
  · exact absurd (by rw [h, h2, one_smul]) hpq
  · rw [h, h2, neg_one_smul]

lemma parallel {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hpq' : q ≠ -p) {s t : ℝ}
    (h : s • q = t • p) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by
    by_contra hs
    refine hpq' (anti hp hq hpq (μ := s⁻¹ * t) ?_)
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  refine ⟨hs, ?_⟩
  rw [hs, zero_smul] at h
  rcases smul_eq_zero.1 h.symm with h | h
  · exact h
  · rw [h, norm_zero] at hp; norm_num at hp

lemma real_eq {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hy2 : y ≤ 2) (hz2 : z ≤ 2)
    (h1 : (x ^ 3 + y ^ 3) ^ 2 - (z ^ 3) ^ 2 = x ^ 3 * y ^ 3 * z ^ 2)
    (h2 : (x ^ 3 + z ^ 3) ^ 2 - (y ^ 3) ^ 2 = x ^ 3 * z ^ 3 * y ^ 2) : y = z := by
  by_contra hne
  have h3 : (y - z) * (2 * (y ^ 2 + y * z + z ^ 2) * (x ^ 3 + y ^ 3 + z ^ 3) - x ^ 3 * y ^ 2 * z ^ 2) = 0 := by
    linear_combination h1 - h2
  have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
  have hyz : y * z ≤ 4 := by nlinarith
  have h5 : x ^ 3 * y ^ 2 * z ^ 2 ≤ 4 * (x ^ 3 * (y * z)) := by
    have : 0 ≤ x ^ 3 * (y * z) := by positivity
    nlinarith
  have h6 : 3 * (y * z) * x ^ 3 ≤ (y ^ 2 + y * z + z ^ 2) * (x ^ 3 + y ^ 3 + z ^ 3) := by
    apply mul_le_mul
    · nlinarith [sq_nonneg (y - z)]
    · have : 0 < y ^ 3 := by positivity
      have : 0 < z ^ 3 := by positivity
      linarith
    · positivity
    · positivity
  have : 0 < x ^ 3 * (y * z) := by positivity
  linarith

/-- the norm relation from `α p + β q + γ r = 0` -/
lemma rel {p q r : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {α β γ : ℝ}
    (h : α • p + β • q + γ • r = 0) : (α + β) ^ 2 - γ ^ 2 = α * β * ‖p - q‖ ^ 2 := by
  have h1 : α • p + β • q = -(γ • r) := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg (fun x => ‖x‖ ^ 2) h1
  simp only [norm_neg, norm_add_sq_real, norm_smul, hp, hq, hr, mul_one, inner_smul_left, inner_smul_right,
    Real.norm_eq_abs, sq_abs] at h2
  rw [norm_sub_sq_real, hp, hq]
  simp only [RCLike.conj_to_real] at h2
  linear_combination h2

omit [InnerProductSpace ℝ E] in
lemma le_two {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖p - q‖ ≤ 2 := by
  have := norm_sub_le p q; linarith

lemma three {p q r : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {μ ν : ℝ} (h1 : (‖p - q‖ ^ 3)⁻¹ • q + (‖p - r‖ ^ 3)⁻¹ • r = μ • p)
    (h2 : (‖q - p‖ ^ 3)⁻¹ • p + (‖q - r‖ ^ 3)⁻¹ • r = ν • q) : p + q + r = 0 := by
  rw [norm_sub_rev q p] at h2
  have hz : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  have hy : 0 < ‖p - r‖ := norm_pos_iff.2 (sub_ne_zero.2 hpr)
  have hx : 0 < ‖q - r‖ := norm_pos_iff.2 (sub_ne_zero.2 hqr)
  have hz2 := le_two hp hq
  have hy2 := le_two hp hr
  have hx2 := le_two hq hr
  have hq' : q ≠ -p := by
    intro hq'
    have hc : (‖q - r‖ ^ 3)⁻¹ ≠ 0 := by positivity
    have h3 : r = ((‖q - r‖ ^ 3) * (-ν - (‖p - q‖ ^ 3)⁻¹)) • p := by
      have h9 : ∀ a c : ℝ, a • p + c • r = ν • q → c • r = (-ν - a) • p := by
        intro a c h
        rw [eq_sub_of_add_eq' h, hq']
        module
      have h4 := h9 _ _ h2
      rw [mul_smul, ← h4, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    exact hqr (hq'.trans (anti hp hr hpr h3).symm)
  -- eliminate r
  have h5 : ((‖p - q‖ ^ 3)⁻¹ * (‖q - r‖ ^ 3)⁻¹ + (‖p - r‖ ^ 3)⁻¹ * ν) • q =
      ((‖q - r‖ ^ 3)⁻¹ * μ + (‖p - q‖ ^ 3)⁻¹ * (‖p - r‖ ^ 3)⁻¹) • p := by
    have h9 : (‖q - r‖ ^ 3)⁻¹ • ((‖p - q‖ ^ 3)⁻¹ • q + (‖p - r‖ ^ 3)⁻¹ • r - μ • p) -
        (‖p - r‖ ^ 3)⁻¹ • ((‖p - q‖ ^ 3)⁻¹ • p + (‖q - r‖ ^ 3)⁻¹ • r - ν • q) = 0 := by
      rw [h1, h2]; simp
    rw [← sub_eq_zero, ← h9]
    module
  have h6 := (parallel hp hq hpq hq' h5).2
  have hμ : μ = -((‖p - q‖ ^ 3)⁻¹ * (‖p - r‖ ^ 3)⁻¹ * ‖q - r‖ ^ 3) := by
    field_simp at h6 ⊢
    linear_combination h6
  have h7 : (‖q - r‖ ^ 3) • p + (‖p - r‖ ^ 3) • q + (‖p - q‖ ^ 3) • r = 0 := by
    have h8 : ((‖p - q‖ ^ 3) * (‖p - r‖ ^ 3)) • ((‖p - q‖ ^ 3)⁻¹ • q + (‖p - r‖ ^ 3)⁻¹ • r - μ • p) = 0 := by
      rw [h1, sub_self, smul_zero]
    rw [← h8, hμ]
    match_scalars <;> field_simp
  have e1 := rel hp hq hr h7
  have e2 : (‖q - r‖ ^ 3 + ‖p - q‖ ^ 3) ^ 2 - (‖p - r‖ ^ 3) ^ 2 = ‖q - r‖ ^ 3 * ‖p - q‖ ^ 3 * ‖p - r‖ ^ 2 :=
    rel hp hr hq (by rw [← h7]; abel)
  have e3 : (‖p - r‖ ^ 3 + ‖p - q‖ ^ 3) ^ 2 - (‖q - r‖ ^ 3) ^ 2 = ‖p - r‖ ^ 3 * ‖p - q‖ ^ 3 * ‖q - r‖ ^ 2 :=
    rel hq hr hp (by rw [← h7]; abel)
  have f1 : ‖p - r‖ = ‖p - q‖ := real_eq hx hy hz hy2 hz2 e1 e2
  have f2 : ‖q - r‖ = ‖p - q‖ := real_eq hy hx hz hx2 hz2 (by linear_combination e1) e3
  rw [f1, f2, ← smul_add, ← smul_add] at h7
  exact (smul_eq_zero.1 h7).resolve_left (by positivity)

lemma equi {p q r : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (h : p + q + r = 0) :
    ‖p - q‖ = √3 := by
  have := rel (α := 1) (β := 1) (γ := 1) hp hq hr (by simpa using h)
  rw [← Real.sqrt_sq (norm_nonneg (p - q))]
  congr 1
  linear_combination -this

end Y1_497414

open OMA.S_mo_497414_c2 Y1_497414 in
theorem OMA.solution : type_of% @OMA.S_mo_497414_c2.main := by
  intro n
  constructor
  · rintro p ⟨hn, hi⟩
    have h01 : p 0 ≠ p 1 := fun h => by simpa using hi h
    have D0 : ∀ v, inner ℝ (p 0) v = 0 → HasDerivAt (fun t : ℝ => energy (Function.update p 0
        (Real.cos t • p 0 + Real.sin t • v))) ((‖p 0 - p 1‖ ^ 3)⁻¹ * inner ℝ (p 1) v) 0 := by
      intro v hv
      simpa [energy, Fin.sum_univ_two] using der h01 hv
    have D1 : ∀ v, inner ℝ (p 1) v = 0 → HasDerivAt (fun t : ℝ => energy (Function.update p 1
        (Real.cos t • p 1 + Real.sin t • v))) ((‖p 1 - p 0‖ ^ 3)⁻¹ * inner ℝ (p 0) v) 0 := by
      intro v hv
      simpa [energy, Fin.sum_univ_two] using der' h01.symm hv
    have hpos : 0 < ‖p 0 - p 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h01)
    constructor
    · intro hc
      obtain ⟨μ, hμ⟩ := mult (hn 0) (w := p 1) fun v hv hv0 => by
        have := (D0 v hv0).unique (hc 0 v hv hv0)
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      exact anti (hn 0) (hn 1) h01 hμ
    · intro h i v hv hv0
      fin_cases i
      · have := D0 v hv0
        rwa [h, inner_neg_left, show inner ℝ (p 0) v = 0 from hv0, neg_zero, mul_zero] at this
      · have := D1 v hv0
        rwa [show inner ℝ (p 0) v = 0 by
          have h' : p 0 = -p 1 := by rw [h, neg_neg]
          rw [h', inner_neg_left, show inner ℝ (p 1) v = 0 from hv0, neg_zero], mul_zero] at this
  · rintro p ⟨hn, hi⟩
    have h01 : p 0 ≠ p 1 := fun h => by simpa using hi h
    have h02 : p 0 ≠ p 2 := fun h => by simpa using hi h
    have h12 : p 1 ≠ p 2 := fun h => by simpa using hi h
    have D0 : ∀ v, inner ℝ (p 0) v = 0 → HasDerivAt (fun t : ℝ => energy (Function.update p 0
        (Real.cos t • p 0 + Real.sin t • v)))
        ((‖p 0 - p 1‖ ^ 3)⁻¹ * inner ℝ (p 1) v + (‖p 0 - p 2‖ ^ 3)⁻¹ * inner ℝ (p 2) v) 0 := by
      intro v hv
      simpa [energy, Fin.sum_univ_three] using ((der h01 hv).add (der h02 hv)).add_const (1 / ‖p 1 - p 2‖)
    have D1 : ∀ v, inner ℝ (p 1) v = 0 → HasDerivAt (fun t : ℝ => energy (Function.update p 1
        (Real.cos t • p 1 + Real.sin t • v)))
        ((‖p 1 - p 0‖ ^ 3)⁻¹ * inner ℝ (p 0) v + (‖p 1 - p 2‖ ^ 3)⁻¹ * inner ℝ (p 2) v) 0 := by
      intro v hv
      simpa [energy, Fin.sum_univ_three] using
        ((der' h01.symm hv).add_const (1 / ‖p 0 - p 2‖)).fun_add (der h12 hv)
    have D2 : ∀ v, inner ℝ (p 2) v = 0 → HasDerivAt (fun t : ℝ => energy (Function.update p 2
        (Real.cos t • p 2 + Real.sin t • v)))
        ((‖p 2 - p 0‖ ^ 3)⁻¹ * inner ℝ (p 0) v + (‖p 2 - p 1‖ ^ 3)⁻¹ * inner ℝ (p 1) v) 0 := by
      intro v hv
      simpa [energy, Fin.sum_univ_three] using
        ((der' h02.symm hv).const_add (1 / ‖p 0 - p 1‖)).fun_add (der' h12.symm hv)
    constructor
    · intro hc
      obtain ⟨μ, hμ⟩ := mult (hn 0) (w := (‖p 0 - p 1‖ ^ 3)⁻¹ • p 1 + (‖p 0 - p 2‖ ^ 3)⁻¹ • p 2)
        fun v hv hv0 => by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          exact (D0 v hv0).unique (hc 0 v hv hv0)
      obtain ⟨ν, hν⟩ := mult (hn 1) (w := (‖p 1 - p 0‖ ^ 3)⁻¹ • p 0 + (‖p 1 - p 2‖ ^ 3)⁻¹ • p 2)
        fun v hv hv0 => by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          exact (D1 v hv0).unique (hc 1 v hv hv0)
      exact three (hn 0) (hn 1) (hn 2) h01 h02 h12 hμ hν
    · intro h i v hv hv0
      have e01 := equi (hn 0) (hn 1) (hn 2) h
      have e02 := equi (hn 0) (hn 2) (hn 1) (by rw [← h]; abel)
      have e12 := equi (hn 1) (hn 2) (hn 0) (by rw [← h]; abel)
      have hs : inner ℝ (p 0) v + inner ℝ (p 1) v + inner ℝ (p 2) v = 0 := by
        rw [← inner_add_left, ← inner_add_left, h, inner_zero_left]
      fin_cases i
      · have h0 : inner ℝ (p 0) v = 0 := hv0
        have := D0 v hv0
        rwa [e01, e02, ← mul_add, show inner ℝ (p 1) v + inner ℝ (p 2) v = 0 by linarith, mul_zero] at this
      · have h0 : inner ℝ (p 1) v = 0 := hv0
        have := D1 v hv0
        rwa [norm_sub_rev (p 1) (p 0), e01, e12, ← mul_add,
          show inner ℝ (p 0) v + inner ℝ (p 2) v = 0 by linarith, mul_zero] at this
      · have h0 : inner ℝ (p 2) v = 0 := hv0
        have := D2 v hv0
        rwa [norm_sub_rev (p 2) (p 0), norm_sub_rev (p 2) (p 1), e02, e12, ← mul_add,
          show inner ℝ (p 0) v + inner ℝ (p 1) v = 0 by linarith, mul_zero] at this
