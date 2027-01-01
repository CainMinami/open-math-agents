import OMAStatements.S_mo_87548_c2
import Mathlib

namespace W87548
open OMA.S_mo_87548_c2 Polynomial Complex

lemma ee (θ : ℝ) : exp (-(θ * I)) * exp (θ * I) = 1 := by rw [← Complex.exp_add]; simp

lemma real_mul (w : ℂ) (θ : ℝ) : (∃ r : ℝ, w = r * exp (θ * I)) ↔ (w * exp (-(θ * I))).im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [mul_assoc, mul_comm (exp (θ * I)), ee, mul_one, ofReal_im]
  · intro h
    refine ⟨(w * exp (-(θ * I))).re, ?_⟩
    have : ((w * exp (-(θ * I))).re : ℂ) = w * exp (-(θ * I)) := by
      apply Complex.ext <;> simp [h]
    rw [this, mul_assoc, ee, mul_one]

lemma sq_pos_iff {w : ℂ} (hw : w ≠ 0) : (∃ r : ℝ, 0 < r ∧ w ^ 2 = r) ↔ w.im = 0 := by
  constructor
  · rintro ⟨r, hr, h⟩
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at h1 h2
    by_contra hi
    have : w.re = 0 := by
      have : w.re * w.im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hi
    rw [this] at h1
    nlinarith [mul_self_nonneg w.im]
  · intro h
    have e : w = (w.re : ℂ) := by apply Complex.ext <;> simp [h]
    have h0 : w.re ≠ 0 := fun h0 => hw (by rw [e, h0]; simp)
    exact ⟨w.re ^ 2, by positivity, by rw [e]; simp⟩

lemma part1 (f : ℂ[X]) (θ : ℝ) (p : ℝ → ℂ) (hp : Differentiable ℝ p) (h1 : ∀ t, deriv p t ≠ 0)
    (h2 : ∀ t, f.derivative.eval (p t) ≠ 0) (h0 : ∃ t, p t ∈ levelSet f θ) :
    (∀ t, p t ∈ levelSet f θ) ↔ IsTrajectory (f.derivative ^ 2) (-θ) p Set.univ := by
  let E := exp (-(θ * I))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  let g : ℝ → ℂ := fun t => f.eval (p t) * E
  let g' : ℝ → ℂ := fun t => f.derivative.eval (p t) * deriv p t * E
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t =>
    ((f.hasDerivAt (p t)).comp_of_eq t (hp t).hasDerivAt rfl |>.mul_const E)
  have him : ∀ t, HasDerivAt (fun t => (g t).im) (g' t).im t := fun t =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t))
  have hL : ∀ t, p t ∈ levelSet f θ ↔ (g t).im = 0 := fun t => real_mul _ _
  have hT : IsTrajectory (f.derivative ^ 2) (-θ) p Set.univ ↔ ∀ t, (g' t).im = 0 := by
    unfold IsTrajectory
    simp only [Set.mem_univ, true_implies]
    refine forall_congr' fun t => ?_
    rw [← sq_pos_iff (mul_ne_zero (mul_ne_zero (h2 t) (h1 t)) hE)]
    have : deriv p t ^ 2 * (f.derivative ^ 2).eval (p t) * exp (2 * ((-θ : ℝ) : ℂ) * I) = (g' t) ^ 2 := by
      have hE2 : exp (2 * ((-θ : ℝ) : ℂ) * I) = E ^ 2 := by
        simp only [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hE2, eval_pow]; simp only [g']; ring
    rw [this]
  rw [hT]
  simp_rw [hL] at h0 ⊢
  constructor
  · intro h t
    have e : (fun t => (g t).im) = fun _ => 0 := funext h
    have := him t
    rw [e] at this
    exact this.unique (hasDerivAt_const t 0)
  · intro h t
    obtain ⟨t0, h0⟩ := h0
    have := is_const_of_deriv_eq_zero (fun t => (him t).differentiableAt) (fun t => by rw [(him t).deriv, h t]) t t0
    simpa [h0] using this

lemma md (c : ℂ) (θ : ℝ) : MatchingDegenerate c θ ↔ ∃ r : ℝ, c = r * exp (θ * I) := by
  unfold MatchingDegenerate levelSet
  simp only [Set.mem_setOf_eq, eval_sub, eval_pow, eval_X, eval_C]
  constructor
  · rintro ⟨r, h⟩; exact ⟨-r, by push_cast; linear_combination -h⟩
  · rintro ⟨r, h⟩; exact ⟨-r, by push_cast; linear_combination -h⟩

lemma conjE (θ : ℝ) : (starRingEnd ℂ) (exp (θ * I)) = exp (-(θ * I)) := by
  rw [← Complex.exp_conj]; simp

lemma td (a : ℂ) (ha : a ≠ 0) (θ : ℝ) :
    TriangulationDegenerate a θ ↔ MatchingDegenerate (I * (starRingEnd ℂ) (a ^ 2)) θ := by
  rw [md, real_mul]
  let w : ℂ := I * (a ^ 2 * exp (θ * I))
  have hw : w ≠ 0 := mul_ne_zero I_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Complex.exp_ne_zero _))
  have hw2 : w ^ 2 = -(a ^ 4 * exp (2 * θ * I)) := by
    have : exp (2 * θ * I) = exp (θ * I) ^ 2 := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; simp only [w]; linear_combination (a ^ 4 * exp (θ * I) ^ 2) * I_sq
  have h1 : (I * (starRingEnd ℂ) (a ^ 2) * exp (-(θ * I))).im = w.im := by
    rw [← conjE, mul_assoc, ← map_mul]
    simp only [w, I_mul_im, conj_re]
  rw [h1, ← sq_pos_iff hw, hw2]
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => (t : ℂ) * a) t = a := by
    intro t
    have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const a
    simpa using this.deriv
  unfold TriangulationDegenerate IsTrajectory
  simp only [hd, eval_sub, eval_pow, eval_X, eval_C]
  constructor
  · intro h
    obtain ⟨r, hr, e⟩ := h 0 (by norm_num)
    exact ⟨r, hr, by rw [← e]; push_cast; ring⟩
  · rintro ⟨r, hr, e⟩ t ht
    refine ⟨(1 - t ^ 2) * r, mul_pos (by nlinarith [ht.1, ht.2]) hr, ?_⟩
    push_cast
    rw [← e]; ring

lemma uniq {c : ℂ} (hc : c ≠ 0) : ∃! θ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ MatchingDegenerate c θ := by
  simp_rw [md]
  have hpi := Real.pi_pos
  have hex : ∃ θ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ ∃ r : ℝ, c = r * exp (θ * I) := by
    refine ⟨toIcoMod hpi 0 c.arg, by simpa using toIcoMod_mem_Ico hpi 0 c.arg, ?_⟩
    have h1 := toIcoMod_add_toIcoDiv_zsmul hpi 0 c.arg
    set θ := toIcoMod hpi 0 c.arg
    set k := toIcoDiv hpi 0 c.arg
    have h2 : exp (c.arg * I) = ((-1 : ℝ) ^ k : ℝ) * exp (θ * I) := by
      rw [← h1]
      push_cast
      rw [zsmul_eq_mul, add_mul, Complex.exp_add, mul_comm (exp _)]
      congr 1
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    refine ⟨‖c‖ * (-1 : ℝ) ^ k, ?_⟩
    rw [ofReal_mul, mul_assoc, ← h2, Complex.norm_mul_exp_arg_mul_I]
  have key : ∀ θ φ : ℝ, θ ∈ Set.Ico 0 Real.pi → φ ∈ Set.Ico 0 Real.pi → (∃ r : ℝ, c = r * exp (θ * I)) →
      (∃ r : ℝ, c = r * exp (φ * I)) → θ = φ := by
    rintro θ φ hθ hφ ⟨r, h1⟩ ⟨s, h2⟩
    have hr : r ≠ 0 := by rintro rfl; simp at h1; exact hc h1
    have h3 : ((r : ℂ) * exp (θ * I) * exp (-(φ * I))).im = 0 := (real_mul _ _).1 ⟨s, by rw [← h1, h2]⟩
    rw [mul_assoc, ← Complex.exp_add, show (θ : ℂ) * I + -(φ * I) = ((θ - φ : ℝ) : ℂ) * I by push_cast; ring,
      im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left hr
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, hφ.2]) (by linarith [hθ.2, hφ.1])).1 h4
    linarith
  obtain ⟨θ, h1, h2⟩ := hex
  exact ⟨θ, ⟨h1, h2⟩, fun φ h => key φ θ h.1 h1 h.2 h2⟩

lemma agree {a : ℂ} (ha : a ≠ 0) :
    (∃ θ : ℝ, MatchingDegenerate (a ^ 2) θ ∧ TriangulationDegenerate a θ) ↔ (a ^ 4).re = 0 := by
  have hr : (a ^ 4).re = (I * (starRingEnd ℂ) (a ^ 2) ^ 2).im := by
    rw [I_mul_im, ← map_pow, conj_re]; ring_nf
  have hc : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [hr]
  simp_rw [td a ha, md]
  generalize a ^ 2 = c at *
  constructor
  · rintro ⟨θ, ⟨r, h1⟩, ⟨s, h2⟩⟩
    have h3 : (starRingEnd ℂ) c = r * exp (-(θ * I)) := by rw [h1, map_mul, conjE, conj_ofReal]
    have : I * (starRingEnd ℂ) c ^ 2 = ((s * r : ℝ) : ℂ) := by
      rw [sq, ← mul_assoc, h2, h3]; push_cast
      linear_combination (s * r : ℂ) * ee θ
    rw [this, ofReal_im]
  · intro h
    obtain ⟨θ, ⟨_, hθ⟩, _⟩ := uniq hc
    obtain ⟨r, h1⟩ := (md _ _).1 hθ
    have hr : (r : ℂ) ≠ 0 := by rintro h0; rw [h0, zero_mul] at h1; exact hc h1
    have h3 : (starRingEnd ℂ) c = r * exp (-(θ * I)) := by rw [h1, map_mul, conjE, conj_ofReal]
    refine ⟨θ, ⟨r, h1⟩, (I * (starRingEnd ℂ) c ^ 2).re / r, ?_⟩
    have h4 : ((I * (starRingEnd ℂ) c ^ 2).re : ℂ) = I * (starRingEnd ℂ) c ^ 2 := by
      apply Complex.ext
      · simp only [ofReal_re]
      · rw [h, ofReal_im]
    rw [ofReal_div, h4, h3]
    rw [div_mul_eq_mul_div, eq_div_iff hr]
    linear_combination (-I * r ^ 2 * exp (-(θ * I))) * ee θ

end W87548

open W87548 OMA.S_mo_87548_c2 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_87548_c2.main := by
  refine ⟨part1, fun a ha => ⟨uniq (pow_ne_zero 2 ha), ?_, td a ha, agree ha⟩⟩
  simp_rw [td a ha]
  exact uniq (mul_ne_zero I_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 ha)))
