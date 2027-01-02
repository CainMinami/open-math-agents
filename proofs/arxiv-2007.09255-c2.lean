import OMAStatements.S_arxiv_2007_09255_c2
import Mathlib

namespace SuffAux
open Complex Set Filter Topology
open OMA.S_arxiv_2007_09255_c2 (G)

/-- three times the difference quotient of `z + (b/3) z² + z³/3` -/
noncomputable def Q (b : ℝ) (z w : ℂ) : ℂ := 3 + b * (z + w) + (z ^ 2 + z * w + w ^ 2)

/-- a real quadratic with `b² ≤ 8`, `|c| ≤ 1` has no zero in the open disc -/
lemma quad {b c : ℝ} (hb : b ^ 2 ≤ 8) (hc : c ^ 2 ≤ 1) (ζ : ℂ) (hζ : ‖ζ‖ < 1)
    (h : 3 + 2 * b * c * ζ + (4 * c ^ 2 - 1) * ζ ^ 2 = 0) : False := by
  obtain ⟨x, y⟩ := ζ
  have hn : x ^ 2 + y ^ 2 < 1 := by
    have h1 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x * x + y * y := by rw [Complex.sq_norm, Complex.normSq_mk]
    have h2 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
    nlinarith
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im] at hr hi
  have hi' : y * (b * c + (4 * c ^ 2 - 1) * x) = 0 := by nlinarith
  have hr' : 3 + 2 * b * c * x + (4 * c ^ 2 - 1) * (x ^ 2 - y ^ 2) = 0 := by nlinarith
  rcases mul_eq_zero.1 hi' with hy | hy
  · subst hy
    have hx1 : x ^ 2 < 1 := by nlinarith
    have hx := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 hx1)
    have hg : 3 + 2 * b * c * x + (4 * c ^ 2 - 1) * x ^ 2 = 0 := by nlinarith
    have g1 : 0 ≤ 4 * c ^ 2 + 2 * b * c + 2 := by nlinarith [sq_nonneg (4 * c + b)]
    have g2 : 0 ≤ 4 * c ^ 2 - 2 * b * c + 2 := by nlinarith [sq_nonneg (4 * c - b)]
    -- `g(x) = ((1+x) g(1) + (1-x) g(-1)) / 2 + (1 - x²)(3 - A) ... `
    have e : 3 + 2 * b * c * x + (4 * c ^ 2 - 1) * x ^ 2 =
        (1 + x) / 2 * (4 * c ^ 2 + 2 * b * c + 2) + (1 - x) / 2 * (4 * c ^ 2 - 2 * b * c + 2)
          - (4 * c ^ 2 - 1) * (1 - x ^ 2) := by ring
    rcases le_or_gt (4 * c ^ 2 - 1) 0 with hA | hA
    · have p1 : 0 ≤ (1 + x) / 2 * (4 * c ^ 2 + 2 * b * c + 2) := by
        apply mul_nonneg _ g1; linarith
      have p2 : 0 ≤ (1 - x) / 2 * (4 * c ^ 2 - 2 * b * c + 2) := by
        apply mul_nonneg _ g2; linarith
      have p3 : 0 ≤ -(4 * c ^ 2 - 1) * (1 - x ^ 2) := by apply mul_nonneg <;> linarith
      have q1 : (1 + x) / 2 * (4 * c ^ 2 + 2 * b * c + 2) = 0 := by linarith
      have q2 : (1 - x) / 2 * (4 * c ^ 2 - 2 * b * c + 2) = 0 := by linarith
      have q3 : -(4 * c ^ 2 - 1) * (1 - x ^ 2) = 0 := by linarith
      have r1 := (mul_eq_zero.1 q1).resolve_left (by linarith)
      have r2 := (mul_eq_zero.1 q2).resolve_left (by linarith)
      nlinarith
    · -- the second root `3 / (A x)` is outside the disc; use the factorization
      have hx0 : x ≠ 0 := by rintro rfl; norm_num at hg
      rcases lt_or_gt_of_ne hx0 with hneg | hposx
      · -- g(-1) ≥ 0 and g(x) = 0 with x ∈ (-1,0)
        have k : x * (4 * c ^ 2 - 2 * b * c + 2) = (1 + x) * ((4 * c ^ 2 - 1) * x + 3) := by
          linear_combination (-1 : ℝ) * hg
        have k1 : 0 < (4 * c ^ 2 - 1) * x + 3 := by nlinarith
        have k2 : 0 < (1 + x) * ((4 * c ^ 2 - 1) * x + 3) := mul_pos (by linarith) k1
        nlinarith
      · have k : x * (4 * c ^ 2 + 2 * b * c + 2) = -((1 - x) * (3 - (4 * c ^ 2 - 1) * x)) := by
          linear_combination hg
        have k1 : 0 < 3 - (4 * c ^ 2 - 1) * x := by nlinarith
        have k2 : 0 < (1 - x) * (3 - (4 * c ^ 2 - 1) * x) := mul_pos (by linarith) k1
        nlinarith
  · -- non-real root: modulus squared is `3 / A`
    have h3 : (4 * c ^ 2 - 1) * (x ^ 2 + y ^ 2) = 3 := by
      have : b * c = -((4 * c ^ 2 - 1) * x) := by linarith
      have h4 : 2 * b * c * x = -2 * (4 * c ^ 2 - 1) * x ^ 2 := by linear_combination 2 * x * this
      rw [h4] at hr'; linarith
    nlinarith [sq_nonneg x, sq_nonneg y]

/-- no zero of `Q` with `‖z‖ = ‖w‖ < 1` -/
lemma circle {b : ℝ} (hb : b ^ 2 ≤ 8) {z w : ℂ} (h : ‖z‖ = ‖w‖) (hz : ‖z‖ < 1) : Q b z w ≠ 0 := by
  intro h0
  set ρ := ‖z‖
  have ez : z = ρ * exp (arg z * I) := (norm_mul_exp_arg_mul_I z).symm
  have ew : w = ρ * exp (arg w * I) := by rw [h]; exact (norm_mul_exp_arg_mul_I w).symm
  set φ : ℝ := (arg z + arg w) / 2
  set θ : ℝ := (arg z - arg w) / 2
  have a1 : z = ρ * exp (φ * I) * exp (θ * I) := by
    rw [mul_assoc, ← Complex.exp_add]
    conv_lhs => rw [ez]
    congr 2; simp only [φ, θ]; push_cast; ring
  have a2 : w = ρ * exp (φ * I) * exp (-(θ * I)) := by
    rw [mul_assoc, ← Complex.exp_add]
    conv_lhs => rw [ew]
    congr 2; simp only [φ, θ]; push_cast; ring
  set ζ := ρ * exp (φ * I) with hζ
  have hm : exp (θ * I) * exp (-(θ * I)) = 1 := by rw [← Complex.exp_add]; simp
  have hs : exp (θ * I) + exp (-(θ * I)) = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring_nf
  have hnorm : ‖ζ‖ = ρ := by
    rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact abs_of_nonneg (norm_nonneg z)
  refine quad (c := Real.cos θ) hb (Real.cos_sq_le_one θ) ζ (by rw [hnorm]; exact hz) ?_
  have e1 : Q b z w = 3 + b * ζ * (exp (θ * I) + exp (-(θ * I))) +
      ζ ^ 2 * ((exp (θ * I) + exp (-(θ * I))) ^ 2 - exp (θ * I) * exp (-(θ * I))) := by
    rw [a1, a2]; unfold Q; ring
  rw [hm, hs] at e1
  rw [← h0, e1]; ring

/-- no zero of `Q` in the open bidisc, by looking at a zero closest to the origin -/
lemma nozero {b : ℝ} (hb : b ^ 2 ≤ 8) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : Q b z w ≠ 0 := by
  intro h0
  set ρ := max ‖z‖ ‖w‖
  have hρ : ρ < 1 := max_lt hz hw
  let Z : Set (ℂ × ℂ) := Metric.closedBall 0 ρ ∩ {p | Q b p.1 p.2 = 0}
  have hQc : Continuous fun p : ℂ × ℂ => Q b p.1 p.2 := by unfold Q; fun_prop
  have hZ : IsCompact Z := (isCompact_closedBall _ _).inter_right (isClosed_eq hQc continuous_const)
  have hne : Z.Nonempty := ⟨(z, w), by simp [ρ, Prod.norm_def], h0⟩
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := hZ.exists_isMinOn hne continuous_norm.continuousOn
  have hQ0 : Q b u v = 0 := huv.2
  have hle : ‖(u, v)‖ ≤ ρ := by simpa using huv.1
  have hsymm : ∀ p q, Q b p q = Q b q p := fun p q => by unfold Q; ring
  -- a minimal zero has both coordinates of the same modulus
  have key : ∀ u v : ℂ, Q b u v = 0 → ‖(u, v)‖ ≤ ρ → (∀ p ∈ Z, ‖(u, v)‖ ≤ ‖p‖) → ‖v‖ ≤ ‖u‖ := by
    intro u v hQ hle hmin
    by_contra hlt
    push Not at hlt
    have hnorm : ‖(u, v)‖ = ‖v‖ := by rw [Prod.norm_def]; exact max_eq_right hlt.le
    have hvpos : 0 < ‖v‖ := (norm_nonneg u).trans_lt hlt
    let d := ‖v‖ - ‖u‖
    have hd : 0 < d := sub_pos.2 hlt
    have hc : Tendsto (fun t : ℝ => Q b u (((1 - t : ℝ) : ℂ) * v)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => Q b u (((1 - t : ℝ) : ℂ) * v) := by unfold Q; fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hQ] using h2
    have hev := hc.eventually (Metric.ball_mem_nhds 0 (show 0 < d ^ 2 by positivity))
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨t, ht1, ht0, ht2⟩ := (hev.and hev2).exists
    rw [dist_zero_right] at ht1
    set v' := ((1 - t : ℝ) : ℂ) * v with hv'
    have hv'n : ‖v'‖ < ‖v‖ := by
      rw [hv', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    -- factor the quadratic `Q b · v'`
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((b + v') ^ 2 - 4 * (3 + b * v' + v' ^ 2)) two_pos
    set r1 := (-(b + v') + δ) / 2
    set r2 := (-(b + v') - δ) / 2
    have hfac : ∀ x, Q b x v' = (x - r1) * (x - r2) := by
      intro x; unfold Q; simp only [r1, r2]; linear_combination (1/4 : ℂ) * hδ
    obtain ⟨r, hr, hrn⟩ : ∃ r, Q b r v' = 0 ∧ ‖u - r‖ < d := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon r1 (by rw [hfac]; simp)
      have h2 := hcon r2 (by rw [hfac]; simp)
      rw [hfac, norm_mul] at ht1
      have := mul_le_mul h1 h2 hd.le (hd.le.trans h1)
      nlinarith
    have hrn' : ‖r‖ < ‖v‖ := by
      have : ‖r‖ ≤ ‖u‖ + ‖u - r‖ := by
        have := norm_sub_le u (u - r); rwa [sub_sub_cancel] at this
      simp only [d] at hrn; linarith
    have hlt2 : ‖(r, v')‖ < ‖(u, v)‖ := by rw [hnorm, Prod.norm_def]; exact max_lt hrn' hv'n
    have hmem : (r, v') ∈ Z := ⟨by simpa using hlt2.le.trans hle, hr⟩
    exact absurd (hmin _ hmem) (not_le.2 hlt2)
  have hmin1 : ∀ p ∈ Z, ‖(u, v)‖ ≤ ‖p‖ := fun p hp => hmin hp
  have hsw : ‖(v, u)‖ = ‖(u, v)‖ := by rw [Prod.norm_def, Prod.norm_def, max_comm]
  have e1 := key u v hQ0 hle hmin1
  have e2 := key v u (by rw [hsymm]; exact hQ0) (by rw [hsw]; exact hle) (by rw [hsw]; exact hmin1)
  refine circle hb (le_antisymm e2 e1) ?_ hQ0
  have : ‖u‖ ≤ ‖(u, v)‖ := norm_fst_le (u, v)
  linarith

/-- for `8 < b² < 16` the cubic is not injective in the disc -/
lemma notinj {b : ℝ} (hb : 8 < b ^ 2) (hb2 : |b| < 4) :
    ∃ z w : ℂ, ‖z‖ < 1 ∧ ‖w‖ < 1 ∧ z ≠ w ∧ Q b z w = 0 := by
  have hb' := abs_lt.1 hb2
  set θ := Real.arccos (b / 4)
  have hcos : Real.cos θ = b / 4 := Real.cos_arccos (by linarith [hb'.1]) (by linarith [hb'.2])
  have hsin : Real.sin θ ≠ 0 := by
    intro h
    have := Real.sin_sq_add_cos_sq θ
    rw [h, hcos] at this; nlinarith
  let g : ℝ → ℝ := fun x => 3 + 2 * b * (b / 4) * x + (4 * (b / 4) ^ 2 - 1) * x ^ 2
  have hg : ContinuousOn g (Icc (-1) 0) := by fun_prop
  have h1 : g (-1) < 0 := by simp only [g]; nlinarith
  have h2 : 0 < g 0 := by simp [g]
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num) hg ⟨h1.le, h2.le⟩
  have hxne : x ≠ 0 := by rintro rfl; linarith
  have hxne1 : x ≠ -1 := by rintro rfl; linarith
  have hxl : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hxne1)
  have hxabs : |x| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.2]
  have hm : exp (θ * I) * exp (-(θ * I)) = 1 := by rw [← Complex.exp_add]; simp
  have hs : exp (θ * I) + exp (-(θ * I)) = 2 * ((b / 4 : ℝ) : ℂ) := by
    rw [← hcos, Complex.ofReal_cos, Complex.cos]; ring_nf
  refine ⟨x * exp (θ * I), x * exp (-(θ * I)), ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; exact hxabs
  · have : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; exact hxabs
  · intro h
    have h3 := mul_left_cancel₀ (by exact_mod_cast hxne) h
    have h4 := congrArg Complex.im h3
    have : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at h4
    exact hsin (by linarith)
  · have e1 : Q b (x * exp (θ * I)) (x * exp (-(θ * I))) =
        3 + b * x * (exp (θ * I) + exp (-(θ * I))) +
        (x : ℂ) ^ 2 * ((exp (θ * I) + exp (-(θ * I))) ^ 2 - exp (θ * I) * exp (-(θ * I))) := by
      unfold Q; ring
    rw [e1, hm, hs]
    have := congrArg (fun r : ℝ => (r : ℂ)) hx0
    simp only [g] at this
    push_cast at this ⊢
    linear_combination this

/-- `G_{3,μ}` written out -/
lemma G_three {μ : ℝ} (hμ : -2 < μ) : G 3 μ = Polynomial.X +
    Polynomial.C (((4 * Real.cos (Real.pi / (3 + μ)) : ℝ) : ℂ) / 3) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 3 : ℂ) * Polynomial.X ^ 3 := by
  have h3 : 0 < 3 + μ := by linarith
  by_cases h1 : μ = -1
  · subst h1
    have : Real.pi / (3 + -1) = Real.pi / 2 := by norm_num
    rw [this, Real.cos_pi_div_two]
    simp [G]
  · set t := Real.pi / (3 + μ) with ht
    have ht0 : 0 < t := by positivity
    have htpi : t < Real.pi := by
      rw [ht, div_lt_iff₀ h3]; nlinarith [Real.pi_pos]
    have hs1 : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'
    have hc : Real.cos t ≠ 0 := by
      intro h
      have h2 : Real.cos t = Real.cos (Real.pi / 2) := by rw [h, Real.cos_pi_div_two]
      have := Real.injOn_cos ⟨ht0.le, htpi.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ h2
      rw [ht, div_eq_div_iff h3.ne' two_ne_zero] at this
      have := mul_left_cancel₀ Real.pi_ne_zero this
      exact h1 (by linarith)
    have a1 : Real.sin (Real.pi * (1 + μ) / (3 + μ)) = 2 * Real.sin t * Real.cos t := by
      rw [← Real.sin_two_mul, ← Real.sin_pi_sub]; congr 1; rw [ht]; field_simp; ring
    have a2 : Real.sin (Real.pi * (2 + μ) / (3 + μ)) = Real.sin t := by
      rw [← Real.sin_pi_sub]; congr 1; rw [ht]; field_simp; ring
    have a3 : Real.sin (Real.pi * 2 / (3 + μ)) = 2 * Real.sin t * Real.cos t := by
      rw [← Real.sin_two_mul]; congr 1; rw [ht]; ring
    have a4 : Real.sin (Real.pi * 1 / (3 + μ)) = Real.sin t := by rw [mul_one]
    have i2 : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := rfl
    have i1 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := rfl
    have i0 : Finset.Icc 1 1 = ({1} : Finset ℕ) := rfl
    rw [G, if_neg h1, i2, Finset.sum_pair (by norm_num), ← add_assoc]
    simp only [show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, i1, i0]
    rw [Finset.prod_pair (by norm_num), Finset.prod_singleton]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [a1, a2, a3, a4]
    congr 3
    · congr 1
      rw [show (((4 * Real.cos t : ℝ) : ℂ) / 3) = ((4 * Real.cos t / 3 : ℝ) : ℂ) by push_cast; ring]
      congr 1; field_simp; ring
    · rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring]
      congr 1; field_simp; ring

end SuffAux

open SuffAux Complex Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_09255_c2.main := by
  intro μ hμ
  have h3 : 0 < 3 + μ := by linarith
  set t := Real.pi / (3 + μ) with ht
  have ht0 : 0 < t := by positivity
  have htpi : t < Real.pi := by rw [ht, div_lt_iff₀ h3]; nlinarith [Real.pi_pos]
  set b := 4 * Real.cos t with hbdef
  have hG := G_three hμ
  have hpi := Real.pi_pos
  have hrange : -5 / 3 ≤ μ ∧ μ ≤ 1 ↔ b ^ 2 ≤ 8 := by
    have e1 : b ^ 2 ≤ 8 ↔ Real.cos (2 * t) ≤ 0 := by
      rw [Real.cos_two_mul, hbdef]; constructor <;> intro h <;> nlinarith
    have e2 : μ ≤ 1 ↔ Real.pi / 4 ≤ t := by
      rw [ht, div_le_div_iff_of_pos_left hpi (by norm_num) h3]; constructor <;> intro h <;> linarith
    have e3 : -5 / 3 ≤ μ ↔ t ≤ 3 * Real.pi / 4 := by
      rw [ht, div_le_iff₀ h3]; constructor <;> intro h <;> nlinarith
    rw [e1, e2, e3]
    constructor
    · rintro ⟨h1, h2⟩
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    · intro h
      constructor
      · by_contra h1
        push Not at h1
        have : 0 < Real.cos (2 * t - 2 * Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_two_pi] at this; linarith
      · by_contra h1
        push Not at h1
        have : 0 < Real.cos (2 * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        linarith
  have heval : ∀ z w : ℂ, (OMA.S_arxiv_2007_09255_c2.G 3 μ).eval z -
      (OMA.S_arxiv_2007_09255_c2.G 3 μ).eval w = (z - w) * Q b z w / 3 := by
    intro z w
    rw [hG]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow]
    unfold Q; ring
  refine ⟨?_, ?_⟩
  · rw [hrange]
    constructor
    · intro hinj
      by_contra hb
      push Not at hb
      have hb4 : |b| < 4 := by
        have h1 : Real.cos t < 1 := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl htpi.le ht0; simpa using this
        have h2 : -1 < Real.cos t := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi ht0.le le_rfl htpi; simpa using this
        rw [hbdef, abs_lt]; constructor <;> linarith
      obtain ⟨z, w, hz, hw, hne, hQ⟩ := notinj hb hb4
      refine hne (hinj hz hw ?_)
      have := heval z w
      rw [hQ, mul_zero, zero_div] at this
      exact sub_eq_zero.1 this
    · intro hb z hz w hw h
      have h1 := heval z w
      have h2 : (OMA.S_arxiv_2007_09255_c2.G 3 μ).eval z -
        (OMA.S_arxiv_2007_09255_c2.G 3 μ).eval w = 0 := sub_eq_zero.2 h
      rw [h2] at h1
      have h4 : (z - w) * Q b z w = 0 := by
        have := h1.symm; rwa [div_eq_zero_iff, or_iff_left (by norm_num)] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (nozero hb hz hw))
  · intro h1 h2 z hz
    have hb := hrange.1 ⟨h1, h2⟩
    rw [hG] at hz
    have hz' : 3 + 2 * (b : ℂ) * z + 3 * z ^ 2 = 0 := by
      have hz2 : 1 + (b : ℂ) / 3 * (2 * z) + 1 / 3 * (3 * z ^ 2) = 0 := by
        rw [← hz]
        simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C_mul,
          Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
        norm_num
        left; rw [hbdef, ht]; push_cast; rfl
      linear_combination 3 * hz2
    obtain ⟨x, y⟩ := z
    have hr := congrArg Complex.re hz'
    have hi := congrArg Complex.im hz'
    simp [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im] at hr hi
    have hi' : y * (b + 3 * x) = 0 := by nlinarith
    have hsq : x ^ 2 + y ^ 2 = 1 := by
      rcases mul_eq_zero.1 hi' with hy | hy
      · subst hy; exfalso
        nlinarith [sq_nonneg (3 * x + b)]
      · have : b = -3 * x := by linarith
        rw [this] at hr; nlinarith
    have h5 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
