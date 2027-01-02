import OMAStatements.S_arxiv_1906_11352_c2
import Mathlib

/-!
Proof of arxiv-1906.11352-c2. The theorem is the main theorem of E. Bryden, M. Khuri and C. Sormani,
Stability of the Spacetime Positive Mass Theorem in Spherical Symmetry,
https://arxiv.org/abs/1906.11352. The argument below is elementary and differs from the paper: the
spacetime Hawking mass is monotone, hence between `0` and the ADM mass `m`. Write
`(ρ', ρ k_t) = Q (cosh φ, sinh φ)`; then `Q² = 1 - 2 M / ρ^{n-2}` is close to `1` and the dominant
energy condition bounds the total variation of `φ - ∫ k_n` by a multiple of `m / δ^{n-2}` where the
area radius is at least `δ`. The graph function has slope `v / √(1 - v²)` with
`v = η tanh (∫ k_n)`, where `η` is a cut-off between the area radii `δ` and `2 δ`, and `δ → 0`
slowly compared with the mass.
-/

namespace BKS

open Filter Topology MeasureTheory Set OMA.S_arxiv_1906_11352_c2
open scoped ENNReal ContDiff

/-! Elementary facts about the hyperbolic angle. -/

lemma sq_lt_one_of {σ x : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    ((1 - (1 - σ) ^ 2) * Real.tanh x) ^ 2 ≤ Real.tanh x ^ 2 := by
  have h2 : 0 ≤ 1 - (1 - σ) ^ 2 := by nlinarith
  have h3 : 1 - (1 - σ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - σ)]
  have h4 : (1 - (1 - σ) ^ 2) ^ 2 ≤ 1 := by nlinarith
  rw [mul_pow]
  nlinarith [sq_nonneg (Real.tanh x)]

lemma one_sub_tanh (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
  have hc := Real.cosh_pos x
  rw [Real.tanh_eq_sinh_div_cosh]
  have := Real.cosh_sq x
  field_simp
  linarith

lemma v_lt {σ x : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    0 < 1 - ((1 - (1 - σ) ^ 2) * Real.tanh x) ^ 2 := by
  have := sq_lt_one_of (x := x) h0 h1
  have h2 := one_sub_tanh x
  have h3 : 0 < (Real.cosh x ^ 2)⁻¹ := by have := Real.cosh_pos x; positivity
  linarith

lemma lap_eq {v : ℝ} (h : 0 < 1 - v ^ 2) :
    Real.sqrt (1 + (v / Real.sqrt (1 - v ^ 2)) ^ 2) = (Real.sqrt (1 - v ^ 2))⁻¹ := by
  rw [div_pow, Real.sq_sqrt h.le, ← Real.sqrt_inv]
  congr 1
  field_simp
  ring

lemma W_le_cosh {σ x : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh x) ^ 2))⁻¹ ≤ Real.cosh x := by
  have hc := Real.cosh_pos x
  have h2 := sq_lt_one_of (x := x) h0 h1
  have h3 := one_sub_tanh x
  have h4 : (Real.cosh x)⁻¹ ≤ Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh x) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [inv_pow, ← h3]
    linarith
  exact inv_le_of_inv_le₀ hc h4

lemma W_mul_le {σ x : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (1 - σ) * (Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh x) ^ 2))⁻¹ ≤ 1 := by
  have h2 := v_lt (x := x) h0 h1
  have h5 := Real.sqrt_pos.2 h2
  have hc : Real.tanh x ^ 2 ≤ 1 := by
    have h3 := one_sub_tanh x
    have h4 : 0 < (Real.cosh x ^ 2)⁻¹ := by have := Real.cosh_pos x; positivity
    linarith
  have h6 : 1 - σ ≤ Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh x) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have h7 : (1 - (1 - σ) ^ 2) ^ 2 ≤ 1 - (1 - σ) ^ 2 := by
      nlinarith [sq_nonneg (1 - σ), mul_nonneg h0 (by linarith : 0 ≤ 1 - σ)]
    rw [mul_pow]
    nlinarith [sq_nonneg (1 - (1 - σ) ^ 2)]
  rw [← div_eq_mul_inv, div_le_one h5]
  exact h6

lemma beta_mid {σ x u Q : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hQ : 0 < Q) (hQ1 : Q ≤ 1) :
    (Q * Real.cosh x * ((1 - (1 - σ) ^ 2) * Real.tanh (x + u)) - Q * Real.sinh x) ^ 2 *
      (Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh (x + u)) ^ 2))⁻¹ ≤
      2 * Real.sinh u ^ 2 + 2 * (Q * Real.sinh x) ^ 2 := by
  have hW := W_le_cosh (x := x + u) h0 h1
  have hW2 := W_mul_le (x := x + u) h0 h1
  have hW0 : 0 < (Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh (x + u)) ^ 2))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (v_lt h0 h1))
  set W := (Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * Real.tanh (x + u)) ^ 2))⁻¹ with hWdef
  have hc := Real.cosh_pos (x + u)
  have hc1 := Real.one_le_cosh (x + u)
  have hs : Real.cosh x * Real.sinh (x + u) - Real.sinh x * Real.cosh (x + u) = Real.sinh u := by
    rw [Real.sinh_add, Real.cosh_add]
    have := Real.cosh_sq x
    linear_combination Real.sinh u * this
  have e : Q * Real.cosh x * ((1 - (1 - σ) ^ 2) * Real.tanh (x + u)) - Q * Real.sinh x =
      (1 - (1 - σ) ^ 2) * Q * (Real.sinh u / Real.cosh (x + u)) -
        (1 - σ) ^ 2 * (Q * Real.sinh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← hs]
    field_simp
    ring
  rw [e]
  have h2 : 0 ≤ 1 - (1 - σ) ^ 2 := by nlinarith
  have h3 : 1 - (1 - σ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - σ)]
  have hη : (1 - (1 - σ) ^ 2) * Q ≤ 1 := by nlinarith
  have hη0 : 0 ≤ (1 - (1 - σ) ^ 2) * Q := by positivity
  have t1 : ((1 - (1 - σ) ^ 2) * Q * (Real.sinh u / Real.cosh (x + u))) ^ 2 * W ≤
      Real.sinh u ^ 2 := by
    have : ((1 - (1 - σ) ^ 2) * Q * (Real.sinh u / Real.cosh (x + u))) ^ 2 * W =
      ((1 - (1 - σ) ^ 2) * Q) ^ 2 * (W / Real.cosh (x + u) ^ 2) * Real.sinh u ^ 2 := by
      rw [mul_pow _ (Real.sinh u / Real.cosh (x + u)), div_pow]; ring
    rw [this]
    have a1 : ((1 - (1 - σ) ^ 2) * Q) ^ 2 ≤ 1 := by nlinarith
    have a2 : W / Real.cosh (x + u) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have a3 : 0 ≤ W / Real.cosh (x + u) ^ 2 := by positivity
    have a4 : ((1 - (1 - σ) ^ 2) * Q) ^ 2 * (W / Real.cosh (x + u) ^ 2) ≤ 1 := by
      calc _ ≤ 1 * (1 : ℝ) := by gcongr
        _ = 1 := by ring
    nlinarith [sq_nonneg (Real.sinh u)]
  have t2 : ((1 - σ) ^ 2 * (Q * Real.sinh x)) ^ 2 * W ≤ (Q * Real.sinh x) ^ 2 := by
    have : ((1 - σ) ^ 2 * (Q * Real.sinh x)) ^ 2 * W =
      ((1 - σ) ^ 3 * ((1 - σ) * W)) * (Q * Real.sinh x) ^ 2 := by ring
    rw [this]
    have a0 : 0 ≤ 1 - σ := by linarith
    have a1 : (1 - σ) ^ 3 ≤ 1 := pow_le_one₀ a0 (by linarith)
    have a4 : (1 - σ) ^ 3 * ((1 - σ) * W) ≤ 1 := by
      calc _ ≤ 1 * (1 : ℝ) := by gcongr
        _ = 1 := by ring
    nlinarith [sq_nonneg (Q * Real.sinh x)]
  have key : ∀ p q : ℝ, (p - q) ^ 2 * W ≤ 2 * (p ^ 2 * W) + 2 * (q ^ 2 * W) := by
    intro p q
    nlinarith [mul_nonneg (sq_nonneg (p + q)) hW0.le]
  refine (key _ _).trans ?_
  linarith

lemma beta_out {x u Q : ℝ} (hQ : 0 < Q) (hQ1 : Q ≤ 1) :
    (Q * Real.cosh x * Real.tanh (x + u) - Q * Real.sinh x) ^ 2 * Real.cosh (x + u) ≤
      Real.sinh u ^ 2 := by
  have hc := Real.cosh_pos (x + u)
  have hc1 := Real.one_le_cosh (x + u)
  have hs : Real.cosh x * Real.sinh (x + u) - Real.sinh x * Real.cosh (x + u) = Real.sinh u := by
    rw [Real.sinh_add, Real.cosh_add]
    have := Real.cosh_sq x
    linear_combination Real.sinh u * this
  have e : (Q * Real.cosh x * Real.tanh (x + u) - Q * Real.sinh x) ^ 2 * Real.cosh (x + u) =
      (Q ^ 2 / Real.cosh (x + u)) * Real.sinh u ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, ← hs]
    field_simp
  rw [e]
  have : Q ^ 2 / Real.cosh (x + u) ≤ 1 := by
    rw [div_le_one hc]; nlinarith
  nlinarith [sq_nonneg (Real.sinh u)]

lemma alpha_mid {σ τ W dη kn c : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hτ : τ ^ 2 ≤ 1)
    (hv : 0 < 1 - ((1 - (1 - σ) ^ 2) * τ) ^ 2)
    (hW : W = (Real.sqrt (1 - ((1 - (1 - σ) ^ 2) * τ) ^ 2))⁻¹)
    (hW2 : (1 - σ) * W ≤ 1) (hη : dη ^ 2 ≤ (2 * (1 - σ) * c) ^ 2) :
    (dη * τ + (1 - (1 - σ) ^ 2) * ((1 - τ ^ 2) * kn) -
      (1 - ((1 - (1 - σ) ^ 2) * τ) ^ 2) * kn) ^ 2 * W ≤ 8 * c ^ 2 + 2 * kn ^ 2 := by
  have hW0 : 0 < W := by rw [hW]; exact inv_pos.2 (Real.sqrt_pos.2 hv)
  set z := 1 - ((1 - (1 - σ) ^ 2) * τ) ^ 2 with hz
  have h2 : 0 ≤ 1 - (1 - σ) ^ 2 := by nlinarith
  have h3 : 1 - (1 - σ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - σ)]
  have hz1 : z ≤ 1 := by rw [hz]; nlinarith [sq_nonneg ((1 - (1 - σ) ^ 2) * τ)]
  have hzW : z * W ≤ 1 := by
    have : z * W = Real.sqrt z := by
      rw [hW]
      have h5 := Real.sqrt_pos.2 hv
      have h6 := Real.mul_self_sqrt hv.le
      field_simp
      nlinarith
    rw [this]
    exact Real.sqrt_le_one.2 hz1
  have t1 : (dη * τ) ^ 2 * W ≤ 4 * c ^ 2 := by
    have a0 : 0 ≤ 1 - σ := by linarith
    calc (dη * τ) ^ 2 * W = dη ^ 2 * (τ ^ 2 * W) := by ring
      _ ≤ (2 * (1 - σ) * c) ^ 2 * (1 * W) := by gcongr
      _ = 4 * c ^ 2 * ((1 - σ) * ((1 - σ) * W)) := by ring
      _ ≤ 4 * c ^ 2 * (1 * 1) := by gcongr; linarith
      _ = _ := by ring
  have hdiff0 : (1 - (1 - σ) ^ 2) * (1 - τ ^ 2) ≤ z := by
    have : (1 - (1 - σ) ^ 2) ^ 2 ≤ 1 := by nlinarith
    have a1 : (1 - (1 - σ) ^ 2) * (1 - τ ^ 2) ≤ 1 - τ ^ 2 := by nlinarith
    have a2 : 1 - τ ^ 2 ≤ z := by rw [hz, mul_pow]; nlinarith [sq_nonneg τ]
    linarith
  have hdiff1 : 0 ≤ (1 - (1 - σ) ^ 2) * (1 - τ ^ 2) := mul_nonneg h2 (by linarith)
  have t2 : (((1 - (1 - σ) ^ 2) * (1 - τ ^ 2) - z) * kn) ^ 2 * W ≤ kn ^ 2 := by
    have a1 : ((1 - (1 - σ) ^ 2) * (1 - τ ^ 2) - z) ^ 2 ≤ z ^ 2 := by nlinarith
    calc _ = ((1 - (1 - σ) ^ 2) * (1 - τ ^ 2) - z) ^ 2 * W * kn ^ 2 := by ring
      _ ≤ z ^ 2 * W * kn ^ 2 := by gcongr
      _ = z * (z * W) * kn ^ 2 := by ring
      _ ≤ 1 * 1 * kn ^ 2 := by gcongr
      _ = _ := by ring
  have key : ∀ p q : ℝ, (p + q) ^ 2 * W ≤ 2 * (p ^ 2 * W) + 2 * (q ^ 2 * W) := by
    intro p q
    nlinarith [mul_nonneg (sq_nonneg (p - q)) hW0.le]
  have e : dη * τ + (1 - (1 - σ) ^ 2) * ((1 - τ ^ 2) * kn) - z * kn =
      dη * τ + ((1 - (1 - σ) ^ 2) * (1 - τ ^ 2) - z) * kn := by ring
  rw [e]
  refine (key _ _).trans ?_
  linarith

lemma cosh_cmp {x u ε : ℝ} (h : |u| ≤ ε) :
    Real.exp (-ε) * Real.cosh x ≤ Real.cosh (x + u) ∧
      Real.cosh (x + u) ≤ Real.exp ε * Real.cosh x := by
  have h1 := abs_le.1 h
  have e1 : Real.exp (-ε) ≤ Real.exp u := Real.exp_le_exp.2 h1.1
  have e2 : Real.exp u ≤ Real.exp ε := Real.exp_le_exp.2 h1.2
  have e3 : Real.exp (-ε) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (-u) ≤ Real.exp ε := Real.exp_le_exp.2 (by linarith)
  have p1 := Real.exp_pos x
  have p2 := Real.exp_pos (-x)
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left e1 p1.le, mul_le_mul_of_nonneg_left e2 p1.le,
    mul_le_mul_of_nonneg_left e3 p2.le, mul_le_mul_of_nonneg_left e4 p2.le]

lemma sinh_sq_le {u ε : ℝ} (h : |u| ≤ ε) : Real.sinh u ^ 2 ≤ Real.sinh ε ^ 2 := by
  have h1 := abs_le.1 h
  have a1 : Real.sinh u ≤ Real.sinh ε := Real.sinh_le_sinh.2 h1.2
  have a2 : Real.sinh (-ε) ≤ Real.sinh u := Real.sinh_le_sinh.2 h1.1
  rw [Real.sinh_neg] at a2
  exact sq_le_sq' a2 a1

lemma exp_half_le : Real.exp (1 / 2) ≤ 17 / 10 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

lemma sinh_half_sq_le : Real.sinh (1 / 2) ^ 2 ≤ 1 := by
  have h1 := exp_half_le
  have h2 := Real.exp_pos (-(1 / 2 : ℝ))
  have h3 : 0 ≤ Real.sinh (1 / 2) := Real.sinh_nonneg_iff.2 (by norm_num)
  have h4 : Real.sinh (1 / 2) ≤ 1 := by
    rw [Real.sinh_eq]; linarith
  nlinarith

/-- the derivative of the smooth step is bounded -/
lemma step_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |deriv Real.smoothTransition x| ≤ c := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨c, hc'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hc' x hx).trans (le_max_left _ _)
  · have : deriv Real.smoothTransition x = 0 := by
      rcases lt_or_ge x 0 with h | h
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have h1 : 1 < x := by
          by_contra h2
          exact hx ⟨h, not_lt.1 h2⟩
        have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [this]; simp

/-- derivative of `v / √(1 - v²)` -/
lemma hasDerivAt_slope {v : ℝ → ℝ} {v' s : ℝ} (hv : HasDerivAt v v' s) (h : 0 < 1 - v s ^ 2) :
    HasDerivAt (fun t => v t / Real.sqrt (1 - v t ^ 2))
      (v' * ((Real.sqrt (1 - v s ^ 2))⁻¹) ^ 3) s := by
  have h1 : HasDerivAt (fun t => 1 - v t ^ 2) (-(2 * v s * v')) s := by
    have := (hv.fun_pow 2).const_sub 1
    refine this.congr_deriv ?_
    simp
  have h2 := h1.sqrt h.ne'
  have h3 := Real.sqrt_pos.2 h
  have h4 := hv.fun_div h2 h3.ne'
  refine h4.congr_deriv ?_
  have h5 := Real.sq_sqrt h.le
  set q := Real.sqrt (1 - v s ^ 2) with hq
  clear_value q
  rw [inv_pow, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
  have : v s * (-(2 * v s * v') / (2 * q)) = -(v s ^ 2 * v') / q := by
    field_simp
  rw [this]
  field_simp
  linear_combination v' * h5

/-- comparison of the increment of `u` with that of `V` when `|u'| ≤ V'` -/
lemma incr_le {u V u' V' : ℝ → ℝ} {c : ℝ} (hu : ∀ s ≥ c, HasDerivAt u (u' s) s)
    (hV : ∀ s ≥ c, HasDerivAt V (V' s) s) (h : ∀ s ≥ c, |u' s| ≤ V' s) {s t : ℝ} (hs : c ≤ s)
    (ht : c ≤ t) : |u s - u t| ≤ |V s - V t| := by
  have m1 : MonotoneOn (fun s => V s - u s) (Ici c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici c)
    · exact fun x hx => ((hV x hx).sub (hu x hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact ((hV x (le_of_lt hx)).sub (hu x (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have := ((hV x (le_of_lt hx)).fun_sub (hu x (le_of_lt hx))).deriv
      rw [this]
      have := (abs_le.1 (h x (le_of_lt hx))).2
      linarith
  have m2 : MonotoneOn (fun s => V s + u s) (Ici c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici c)
    · exact fun x hx => ((hV x hx).add (hu x hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact ((hV x (le_of_lt hx)).add (hu x (le_of_lt hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have := ((hV x (le_of_lt hx)).fun_add (hu x (le_of_lt hx))).deriv
      rw [this]
      have := (abs_le.1 (h x (le_of_lt hx))).1
      linarith
  rcases le_total s t with hst | hst
  · have a := m1 hs ht hst
    have b := m2 hs ht hst
    simp only at a b
    rw [abs_sub_comm (V s), abs_of_nonneg (by linarith : 0 ≤ V t - V s)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a := m1 ht hs hst
    have b := m2 ht hs hst
    simp only at a b
    rw [abs_of_nonneg (by linarith : 0 ≤ V s - V t)]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- a continuous function without zeros on `(0, ∞)`, positive near infinity, is positive -/
lemma pos_of_ne {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) (h0 : ∀ s, 0 < s → g s ≠ 0)
    (h1 : ∀ᶠ s in atTop, 0 < g s) : ∀ s, 0 < s → 0 < g s := by
  intro s hs
  by_contra hn
  have hn' : g s ≤ 0 := not_lt.1 hn
  obtain ⟨t, ht, hst⟩ := (h1.and (eventually_ge_atTop s)).exists
  have : (0 : ℝ) ∈ g '' Icc s t := by
    apply intermediate_value_Icc hst (hg.mono fun x hx => lt_of_lt_of_le hs hx.1)
    exact ⟨hn', ht.le⟩
  obtain ⟨x, hx, hx0⟩ := this
  exact h0 x (lt_of_lt_of_le hs hx.1) hx0

end BKS

namespace BKS

open Filter Topology MeasureTheory Set OMA.S_arxiv_1906_11352_c2
open scoped ENNReal ContDiff

/-! The constraint equations in terms of the two null expansions. -/

lemma hd_rho (D : InitialData) (s : ℝ) : HasDerivAt D.rho (deriv D.rho s) s :=
  ((D.rho_smooth.differentiable (by simp)) s).hasDerivAt

lemma cd_drho (D : InitialData) : ContDiff ℝ ∞ (deriv D.rho) :=
  (contDiff_infty_iff_deriv.1 D.rho_smooth).2

lemma hd_drho (D : InitialData) (s : ℝ) :
    HasDerivAt (deriv D.rho) (deriv (deriv D.rho) s) s :=
  (((cd_drho D).differentiable (by simp)) s).hasDerivAt

lemma hd_kt (D : InitialData) (s : ℝ) : HasDerivAt D.kt (deriv D.kt s) s :=
  ((D.kt_smooth.differentiable (by simp)) s).hasDerivAt

lemma hd_kn (D : InitialData) (s : ℝ) : HasDerivAt D.kn (deriv D.kn s) s :=
  ((D.kn_smooth.differentiable (by simp)) s).hasDerivAt

/-- the outward part `ρ' + ρ k_t` -/
noncomputable def P (D : InitialData) (s : ℝ) : ℝ := deriv D.rho s + D.rho s * D.kt s

/-- the outward part `ρ' - ρ k_t` -/
noncomputable def N (D : InitialData) (s : ℝ) : ℝ := deriv D.rho s - D.rho s * D.kt s

/-- derivative of `P` -/
noncomputable def P' (D : InitialData) (s : ℝ) : ℝ :=
  deriv (deriv D.rho) s + (deriv D.rho s * D.kt s + D.rho s * deriv D.kt s)

/-- derivative of `N` -/
noncomputable def N' (D : InitialData) (s : ℝ) : ℝ :=
  deriv (deriv D.rho) s - (deriv D.rho s * D.kt s + D.rho s * deriv D.kt s)

lemma hd_P (D : InitialData) (s : ℝ) : HasDerivAt (P D) (P' D s) s :=
  (hd_drho D s).add ((hd_rho D s).mul (hd_kt D s))

lemma hd_N (D : InitialData) (s : ℝ) : HasDerivAt (N D) (N' D s) s :=
  (hd_drho D s).sub ((hd_rho D s).mul (hd_kt D s))

/-- the spacetime Hawking mass -/
noncomputable def M (k : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  D.rho s ^ (k + 1) / 2 * (1 - P D s * N D s)

/-- the mass term `F` -/
noncomputable def F (k : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  ((k : ℝ) + 1) * (1 - P D s * N D s) / (2 * D.rho s)

lemma dec_pm (k : ℕ) (D : InitialData) (h : DominantEnergy (k + 3) D) {s : ℝ} (hs : 0 < s) :
    0 ≤ P D s * D.kn s + F k D s - P' D s ∧ 0 ≤ -(N D s * D.kn s) + F k D s - N' D s := by
  have hr := D.rho_pos s hs
  have h1 := h s hs
  have htr : deriv (trK (k + 3) D) s = deriv D.kn s + (((k + 3 : ℕ) : ℝ) - 1) * deriv D.kt s := by
    have := (hd_kn D s).add ((hd_kt D s).const_mul (((k + 3 : ℕ) : ℝ) - 1))
    exact this.deriv
  have hpi := Real.pi_pos
  have h2 := abs_le.1 h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : mu (k + 3) D s + momentum (k + 3) D s =
      (((k : ℝ) + 2) / (8 * Real.pi * D.rho s)) * (P D s * D.kn s + F k D s - P' D s) := by
    unfold mu momentum divK
    rw [htr]
    unfold scal trK normSqK F P N P'
    push_cast
    field_simp
    ring
  have e2 : mu (k + 3) D s - momentum (k + 3) D s =
      (((k : ℝ) + 2) / (8 * Real.pi * D.rho s)) * (-(N D s * D.kn s) + F k D s - N' D s) := by
    unfold mu momentum divK
    rw [htr]
    unfold scal trK normSqK F P N N'
    push_cast
    field_simp
    ring
  have hc : 0 < ((k : ℝ) + 2) / (8 * Real.pi * D.rho s) := by positivity
  constructor
  · by_contra hn
    have := mul_neg_of_pos_of_neg hc (not_le.1 hn)
    rw [← e1] at this
    linarith
  · by_contra hn
    have := mul_neg_of_pos_of_neg hc (not_le.1 hn)
    rw [← e2] at this
    linarith

/-- derivative of the Hawking mass -/
noncomputable def M' (k : ℕ) (D : InitialData) (s : ℝ) : ℝ :=
  D.rho s ^ (k + 1) / 2 * ((P D s * D.kn s + F k D s - P' D s) * N D s +
    (-(N D s * D.kn s) + F k D s - N' D s) * P D s)

lemma hd_M (k : ℕ) (D : InitialData) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (M k D) (M' k D s) s := by
  have hr := D.rho_pos s hs
  have h1 := (((hd_rho D s).fun_pow (k + 1)).div_const 2).mul
    (((hd_P D s).mul (hd_N D s)).const_sub 1)
  refine h1.congr_deriv ?_
  unfold M' F
  have e : deriv D.rho s = (P D s + N D s) / 2 := by unfold P N; ring
  simp only [Pi.mul_apply]
  rw [e]
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma cont_P (D : InitialData) : Continuous (P D) :=
  continuous_iff_continuousAt.2 fun s => (hd_P D s).continuousAt

lemma cont_N (D : InitialData) : Continuous (N D) :=
  continuous_iff_continuousAt.2 fun s => (hd_N D s).continuousAt

lemma cont_M (k : ℕ) (D : InitialData) : Continuous (M k D) :=
  ((D.rho_smooth.continuous.pow _).div_const _).mul
    (continuous_const.sub ((cont_P D).mul (cont_N D)))

/-- decay of `ρ k_t` -/
lemma decay (k : ℕ) (D : InitialData) (h : AsymptoticallyFlat (k + 3) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, 1 ≤ D.rho s ∧ |D.rho s * D.kt s| ≤ C / D.rho s ^ (k + 1) := by
  obtain ⟨h1, -, C, hC⟩ := h
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [hC, h1.eventually_ge_atTop 1] with s hs hs1
  refine ⟨hs1, ?_⟩
  have h0 : 0 < D.rho s := by linarith
  have h2 : |D.kt s| ≤ C / D.rho s ^ (k + 2) := hs.2
  rw [abs_mul, abs_of_pos h0]
  calc D.rho s * |D.kt s| ≤ D.rho s * (C / D.rho s ^ (k + 2)) := by gcongr
    _ = C / D.rho s ^ (k + 1) := by rw [pow_succ _ (k + 1)]; field_simp
    _ ≤ _ := by gcongr; exact le_abs_self C

lemma tendsto_rkt (k : ℕ) (D : InitialData) (h : AsymptoticallyFlat (k + 3) D) :
    Tendsto (fun s => D.rho s * D.kt s) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := decay k D h
  apply squeeze_zero_norm' (a := fun s => C / D.rho s ^ (k + 1))
  · filter_upwards [hC] with s hs using hs.2
  · exact ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp h.1).const_div_atTop C

lemma PN_pos (k : ℕ) (D : InitialData) (h : AsymptoticallyFlat (k + 3) D)
    (hH : NoInteriorHorizon (k + 3) D) : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s := by
  have h1 := tendsto_rkt k D h
  have hP : Tendsto (P D) atTop (𝓝 1) := by
    have := h.2.1.add h1
    rw [add_zero] at this
    exact this
  have hN : Tendsto (N D) atTop (𝓝 1) := by
    have := h.2.1.sub h1
    rw [sub_zero] at this
    exact this
  have a1 := pos_of_ne (g := P D) (cont_P D).continuousOn (fun s hs h0 => by
    apply (hH s hs).1
    have hr := D.rho_pos s hs
    have : deriv D.rho s / D.rho s + D.kt s = P D s / D.rho s := by unfold P; field_simp
    unfold thetaPlus
    rw [this, h0]; simp) (hP.eventually (lt_mem_nhds one_pos))
  have a2 := pos_of_ne (g := N D) (cont_N D).continuousOn (fun s hs h0 => by
    apply (hH s hs).2
    have hr := D.rho_pos s hs
    have : deriv D.rho s / D.rho s - D.kt s = N D s / D.rho s := by unfold N; field_simp
    unfold thetaMinus
    rw [this, h0]; simp) (hN.eventually (lt_mem_nhds one_pos))
  exact fun s hs => ⟨a1 s hs, a2 s hs⟩

lemma M'_nonneg (k : ℕ) (D : InitialData) (h : DominantEnergy (k + 3) D)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) {s : ℝ} (hs : 0 < s) : 0 ≤ M' k D s := by
  have h1 := dec_pm k D h hs
  have h2 := hp s hs
  have hr := D.rho_pos s hs
  unfold M'
  have := mul_nonneg h1.1 h2.2.le
  have := mul_nonneg h1.2 h2.1.le
  positivity

lemma M_mono (k : ℕ) (D : InitialData) (h : DominantEnergy (k + 3) D)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) : MonotoneOn (M k D) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (cont_M k D).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd_M k D hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hd_M k D hx).deriv]
    exact M'_nonneg k D h hp hx

lemma M_tendsto (k : ℕ) (D : InitialData) (h : AsymptoticallyFlat (k + 3) D) {m : ℝ}
    (hm : HasADMMass (k + 3) D m) : Tendsto (M k D) atTop (𝓝 m) := by
  obtain ⟨C, hC0, hC⟩ := decay k D h
  have h2 : Tendsto (fun s => D.rho s ^ (k + 1) / 2 * (D.rho s * D.kt s) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => C ^ 2 / D.rho s ^ (k + 1))
    · filter_upwards [hC] with s hs
      have h0 : 0 < D.rho s := by linarith [hs.1]
      rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
      calc D.rho s ^ (k + 1) / 2 * |D.rho s * D.kt s| ^ 2
          ≤ D.rho s ^ (k + 1) / 2 * (C / D.rho s ^ (k + 1)) ^ 2 := by gcongr; exact hs.2
        _ = (C ^ 2 / D.rho s ^ (k + 1)) / 2 := by field_simp
        _ ≤ _ := half_le_self (by positivity)
    · exact ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp h.1).const_div_atTop _
  have h3 : Tendsto (fun s => D.rho s ^ (k + 1) / 2 * (1 - deriv D.rho s ^ 2)) atTop (𝓝 m) := hm
  have h4 := h3.add h2
  rw [add_zero] at h4
  refine h4.congr fun s => ?_
  unfold M P N
  ring

lemma M_bounds (k : ℕ) (D : InitialData) (h : DominantEnergy (k + 3) D)
    (hH : NoInteriorHorizon (k + 3) D) (hI : InnerEnd (k + 3) D)
    (hA : AsymptoticallyFlat (k + 3) D) {m : ℝ} (hm : HasADMMass (k + 3) D m) :
    0 ≤ D.rho 0 ∧ D.rho 0 ^ (k + 1) ≤ 2 * m ∧ ∀ s, 0 < s → 0 ≤ M k D s ∧ M k D s ≤ m := by
  have hp := PN_pos k D hA hH
  have hmono := M_mono k D h hp
  have hle : ∀ s, 0 ≤ s → M k D s ≤ m := by
    intro s hs
    refine ge_of_tendsto (M_tendsto k D hA hm) ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hmono hs (le_trans hs ht : (0 : ℝ) ≤ t) ht
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : 0 ≤ D.rho 0 ∧ M k D 0 = D.rho 0 ^ (k + 1) / 2 := by
    rcases hI with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1.ge, ?_⟩
      unfold M; rw [h1]; simp
    · refine ⟨h1.le, ?_⟩
      have hc : (((k + 3 : ℕ) : ℝ) - 1) ≠ 0 := by push_cast; linarith
      have : P D 0 * N D 0 = 0 := by
        rcases h2 with h2 | h2
        · have h3 : deriv D.rho 0 / D.rho 0 + D.kt 0 = 0 := by
            rcases mul_eq_zero.1 h2 with h | h
            · exact absurd h hc
            · exact h
          have : P D 0 = D.rho 0 * (deriv D.rho 0 / D.rho 0 + D.kt 0) := by unfold P; field_simp
          rw [this, h3]; simp
        · have h3 : deriv D.rho 0 / D.rho 0 - D.kt 0 = 0 := by
            rcases mul_eq_zero.1 h2 with h | h
            · exact absurd h hc
            · exact h
          have : N D 0 = D.rho 0 * (deriv D.rho 0 / D.rho 0 - D.kt 0) := by unfold N; field_simp
          rw [this, h3]; simp
      unfold M; rw [this]; ring
  have h5 := hle 0 le_rfl
  rw [h0.2] at h5
  refine ⟨h0.1, by linarith, fun s hs => ⟨?_, hle s hs.le⟩⟩
  have := hmono (le_rfl : (0 : ℝ) ≤ 0) hs.le hs.le
  rw [h0.2] at this
  have h6 := pow_nonneg h0.1 (k + 1)
  linarith

lemma drho_pos (D : InitialData) (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) {s : ℝ} (hs : 0 < s) :
    0 < deriv D.rho s := by
  have := hp s hs
  unfold P N at this
  linarith

lemma rho_mono (D : InitialData) (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) :
    StrictMonoOn D.rho (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) D.rho_smooth.continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  exact drho_pos D hp hx

/-- spheres of every larger area radius exist -/
lemma exists_radius (D : InitialData)
    (hA : Tendsto D.rho atTop atTop) {R : ℝ} (hR : D.rho 0 < R) : ∃ s, 0 < s ∧ D.rho s = R := by
  obtain ⟨t, ht, ht0⟩ := ((hA.eventually_ge_atTop R).and (eventually_ge_atTop 0)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc ht0 D.rho_smooth.continuous.continuousOn
    (show R ∈ Icc (D.rho 0) (D.rho t) from ⟨hR.le, ht⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hx0⟩
  rintro rfl
  exact absurd hx0 hR.ne

end BKS

namespace BKS

open Filter Topology MeasureTheory Set OMA.S_arxiv_1906_11352_c2
open scoped ENNReal ContDiff

/-! The graph function for one initial data set. -/

/-- What the construction gives for one initial data set: `f` is constant up to area radius `δ`
(at `s1`), and its slope follows `k` from area radius `2 δ` (at `s2`) on. -/
structure Good (k : ℕ) (C0 δ m : ℝ) (D : InitialData) (f : ℝ → ℝ) (s1 s2 : ℝ) : Prop where
  s1pos : 0 < s1
  lt : s1 < s2
  r1 : D.rho s1 = δ
  r2 : D.rho s2 = 2 * δ
  flat : ∀ s ≤ s1, deriv f s = 0
  le2 : ∀ s ≥ s1, lapse f s ≤ 2 * deriv D.rho s
  lo : ∀ s ≥ s2, Real.exp (-(4 * (m / δ ^ (k + 1)))) * deriv D.rho s ≤ lapse f s
  hi : ∀ s ≥ s2, lapse f s ≤
    Real.exp (4 * (m / δ ^ (k + 1))) / Real.sqrt (1 - 2 * (m / δ ^ (k + 1))) * deriv D.rho s
  inn : ∀ s < s1, diffNorm (k + 3) D f s = Real.sqrt (normSqK (k + 3) D s)
  mid : ∀ s ∈ Icc s1 s2, diffNorm (k + 3) D f s ^ 2 * lapse f s ≤
    8 * (C0 / (s2 - s1)) ^ 2 + 2 * D.kn s ^ 2 +
      ((k : ℝ) + 2) * (2 * D.kt s ^ 2 + 4 / D.rho s ^ 2)
  out : ∀ s ≥ s2, diffNorm (k + 3) D f s ^ 2 * lapse f s ≤
    ((k : ℝ) + 2) * (Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 / D.rho s ^ 2)

lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  have := Real.cosh_pos x
  field_simp

lemma contDiff_tanh' : ContDiff ℝ ∞ Real.tanh := by
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [e]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

lemma contDiff_prim {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a c : ℝ) :
    ContDiff ℝ ∞ (fun s => c + ∫ t in a..s, g t) ∧
      ∀ s, HasDerivAt (fun s => c + ∫ t in a..s, g t) (g s) s := by
  have h : ∀ s, HasDerivAt (fun s => c + ∫ t in a..s, g t) (g s) s := fun s =>
    ((hg.continuous.integral_hasStrictDerivAt a s).hasDerivAt).const_add c
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun s => (h s).differentiableAt, ?_⟩, h⟩
  have : deriv (fun s => c + ∫ t in a..s, g t) = g := by
    funext s; exact (h s).deriv
  rw [this]; exact hg

/-- the hyperbolic angle of `k` -/
noncomputable def ang (D : InitialData) (s : ℝ) : ℝ := (Real.log (P D s) - Real.log (N D s)) / 2

/-- the size of `(ρ', ρ k_t)` -/
noncomputable def Q (D : InitialData) (s : ℝ) : ℝ :=
  Real.exp ((Real.log (P D s) + Real.log (N D s)) / 2)

lemma Q_facts (D : InitialData) {s : ℝ} (h : 0 < P D s ∧ 0 < N D s) :
    0 < Q D s ∧ Q D s ^ 2 = P D s * N D s ∧ Q D s * Real.cosh (ang D s) = deriv D.rho s ∧
      Q D s * Real.sinh (ang D s) = D.rho s * D.kt s := by
  have e1 : Q D s * Real.exp (ang D s) = P D s := by
    unfold Q ang
    rw [← Real.exp_add]
    conv_rhs => rw [← Real.exp_log h.1]
    congr 1; ring
  have e2 : Q D s * Real.exp (-ang D s) = N D s := by
    unfold Q ang
    rw [← Real.exp_add]
    conv_rhs => rw [← Real.exp_log h.2]
    congr 1; ring
  have e3 : Real.exp (ang D s) * Real.exp (-ang D s) = 1 := by
    rw [← Real.exp_add]; simp
  refine ⟨Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [← e1, ← e2]; linear_combination (-(Q D s ^ 2)) * e3
  · rw [Real.cosh_eq]
    have : deriv D.rho s = (P D s + N D s) / 2 := by unfold P N; ring
    rw [this, ← e1, ← e2]; ring
  · rw [Real.sinh_eq]
    have : D.rho s * D.kt s = (P D s - N D s) / 2 := by unfold P N; ring
    rw [this, ← e1, ← e2]; ring

/-- the comparison function for the angle -/
noncomputable def V (k : ℕ) (D : InitialData) (m δ s : ℝ) : ℝ :=
  2 * M k D s / δ ^ (k + 1) - 2 * m * (D.rho s ^ (k + 1))⁻¹

/-- derivative of `V` -/
noncomputable def V' (k : ℕ) (D : InitialData) (m δ s : ℝ) : ℝ :=
  2 * M' k D s / δ ^ (k + 1) + 2 * (((k : ℝ) + 1) * m / D.rho s ^ (k + 2)) * deriv D.rho s

lemma hd_V (k : ℕ) (D : InitialData) (m δ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (V k D m δ) (V' k D m δ s) s := by
  have hr := D.rho_pos s hs
  have h1 := (((hd_M k D hs).const_mul 2).div_const (δ ^ (k + 1))).sub
    ((((hd_rho D s).fun_pow (k + 1)).fun_inv (pow_pos hr _).ne').const_mul (2 * m))
  refine h1.congr_deriv ?_
  unfold V'
  push_cast
  rw [pow_succ _ (k + 1), pow_succ _ k]
  field_simp
  ring

lemma ang_bound (k : ℕ) (D : InitialData) (h : DominantEnergy (k + 3) D)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) {m δ : ℝ} (hδ : 0 < δ)
    (hμ : m / δ ^ (k + 1) ≤ 1 / 8)
    (hM : ∀ s, 0 < s → 0 ≤ M k D s ∧ M k D s ≤ m) {s : ℝ} (hs : 0 < s) (hsδ : δ ≤ D.rho s) :
    1 - 2 * (m / δ ^ (k + 1)) ≤ P D s * N D s ∧ P D s * N D s ≤ 1 ∧
    |D.kn s - (P' D s / P D s - N' D s / N D s) / 2| ≤ V' k D m δ s := by
  have hr := D.rho_pos s hs
  have hps := hp s hs
  have hd := dec_pm k D h hs
  have hMs := hM s hs
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : 0 ≤ m := hMs.1.trans hMs.2
  have hpow : δ ^ (k + 1) ≤ D.rho s ^ (k + 1) := by gcongr
  have hrp : 0 < D.rho s ^ (k + 1) := pow_pos hr _
  have hdp : 0 < δ ^ (k + 1) := pow_pos hδ _
  have e1 : 1 - P D s * N D s = 2 * (M k D s / D.rho s ^ (k + 1)) := by
    unfold M; field_simp
  have e2 : M k D s / D.rho s ^ (k + 1) ≤ m / δ ^ (k + 1) := by
    gcongr
    exact hMs.2
  have e3 : 0 ≤ M k D s / D.rho s ^ (k + 1) := div_nonneg hMs.1 hrp.le
  refine ⟨by linarith, by linarith, ?_⟩
  set X := D.kn s - (P' D s / P D s - N' D s / N D s) / 2 with hX
  set Gp := P D s * D.kn s + F k D s - P' D s with hGp
  set Gm := -(N D s * D.kn s) + F k D s - N' D s with hGm
  have hPN : 0 < P D s * N D s := mul_pos hps.1 hps.2
  have hF : F k D s = ((k : ℝ) + 1) * M k D s / D.rho s ^ (k + 2) := by
    unfold F
    rw [e1, pow_succ _ (k + 1)]
    field_simp
  have hF0 : 0 ≤ F k D s := by rw [hF]; have := hMs.1; positivity
  have eX : X * (P D s * N D s) = (Gp * N D s - Gm * P D s - F k D s * (N D s - P D s)) / 2 := by
    rw [hX, hGp, hGm]
    have := hps.1.ne'
    have := hps.2.ne'
    field_simp
    ring
  have hda : deriv D.rho s = (P D s + N D s) / 2 := by unfold P N; ring
  have g1 := mul_nonneg hd.1 hps.2.le
  have g2 := mul_nonneg hd.2 hps.1.le
  have g3 := mul_nonneg hF0 hps.1.le
  have g4 := mul_nonneg hF0 hps.2.le
  have hM' : M' k D s / D.rho s ^ (k + 1) = (Gp * N D s + Gm * P D s) / 2 := by
    unfold M'; rw [hGp, hGm]; field_simp
  have hM'0 : 0 ≤ M' k D s := M'_nonneg k D h hp hs
  have eA : |X| * (P D s * N D s) ≤
      F k D s * deriv D.rho s + M' k D s / D.rho s ^ (k + 1) := by
    rw [show |X| * (P D s * N D s) = |X * (P D s * N D s)| by rw [abs_mul, abs_of_pos hPN],
      eX, hM', hda]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hPN34 : 3 / 4 ≤ P D s * N D s := by linarith
  have eB : |X| ≤ 2 * (F k D s * deriv D.rho s + M' k D s / D.rho s ^ (k + 1)) := by
    nlinarith [abs_nonneg X]
  have eC : M' k D s / D.rho s ^ (k + 1) ≤ M' k D s / δ ^ (k + 1) := by gcongr
  have hda0 : 0 < deriv D.rho s := drho_pos D hp hs
  have eD : F k D s * deriv D.rho s ≤ ((k : ℝ) + 1) * m / D.rho s ^ (k + 2) * deriv D.rho s := by
    rw [hF]
    gcongr
    exact hMs.2
  unfold V'
  have : 2 * M' k D s / δ ^ (k + 1) = 2 * (M' k D s / δ ^ (k + 1)) := by ring
  rw [this]
  linarith

theorem core (k : ℕ) {C0 : ℝ} (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C0)
    (D : InitialData) (h : DominantEnergy (k + 3) D)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) (hA : Tendsto D.rho atTop atTop) {m δ : ℝ}
    (hδ : 0 < δ) (hμ : m / δ ^ (k + 1) ≤ 1 / 8)
    (h0 : D.rho 0 ^ (k + 1) ≤ 2 * m)
    (hM : ∀ s, 0 < s → 0 ≤ M k D s ∧ M k D s ≤ m) :
    ∃ f s1 s2, ContDiff ℝ ∞ f ∧ Good k C0 δ m D f s1 s2 := by
  have hm0 : 0 ≤ m := (hM 1 one_pos).1.trans (hM 1 one_pos).2
  have hdp : 0 < δ ^ (k + 1) := pow_pos hδ _
  have hμ0 : 0 ≤ m / δ ^ (k + 1) := by positivity
  have hρ0 : D.rho 0 < δ := by
    apply lt_of_pow_lt_pow_left₀ (k + 1) hδ.le
    rw [div_le_iff₀ hdp] at hμ
    linarith
  obtain ⟨s1, hs1, hr1⟩ := exists_radius D hA hρ0
  obtain ⟨s2, hs2, hr2⟩ := exists_radius D hA (by linarith : D.rho 0 < 2 * δ)
  have hmono := rho_mono D hp
  have h12 : s1 < s2 := by
    have := (hmono.lt_iff_lt hs1.le hs2.le).1 (by rw [hr1, hr2]; linarith)
    exact this
  have hL : 0 < s2 - s1 := by linarith
  have hge : ∀ s ≥ s1, δ ≤ D.rho s := fun s hs => by
    rw [← hr1]; exact hmono.monotoneOn hs1.le (hs1.le.trans hs) hs
  /- the angle -/
  set y : ℝ → ℝ := fun s => ang D s2 + ∫ t in s2..s, D.kn t with hy
  obtain ⟨hysm, hyd⟩ := contDiff_prim D.kn_smooth s2 (ang D s2)
  set μ := m / δ ^ (k + 1) with hμdef
  have hyang : ∀ s ≥ s1, |y s - ang D s| ≤ 4 * μ := by
    intro s hs
    have hV : ∀ t ≥ s1, -(2 * μ) ≤ V k D m δ t ∧ V k D m δ t ≤ 2 * μ := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hs1 ht
      have a1 := hM t ht0
      have a2 := hge t ht
      have a3 : δ ^ (k + 1) ≤ D.rho t ^ (k + 1) := by gcongr
      have a4 : (D.rho t ^ (k + 1))⁻¹ ≤ (δ ^ (k + 1))⁻¹ := by gcongr
      have a5 : 0 ≤ (D.rho t ^ (k + 1))⁻¹ := by have := D.rho_pos t ht0; positivity
      have a6 : m * (D.rho t ^ (k + 1))⁻¹ ≤ μ := by
        rw [hμdef, div_eq_mul_inv]; gcongr
      have a7 : M k D t / δ ^ (k + 1) ≤ μ := by rw [hμdef]; gcongr; exact a1.2
      have a8 : 0 ≤ M k D t / δ ^ (k + 1) := div_nonneg a1.1 hdp.le
      have a9 : 0 ≤ m * (D.rho t ^ (k + 1))⁻¹ := by positivity
      unfold V
      rw [mul_div_assoc, mul_assoc]
      constructor <;> linarith
    have hinc := incr_le (u := fun t => y t - ang D t) (V := V k D m δ)
      (u' := fun t => D.kn t - (P' D t / P D t - N' D t / N D t) / 2) (V' := V' k D m δ) (c := s1)
      (fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le hs1 ht
        have hpt := hp t ht0
        exact (hyd t).sub ((((hd_P D t).log hpt.1.ne').sub ((hd_N D t).log hpt.2.ne')).div_const 2))
      (fun t ht => hd_V k D m δ (lt_of_lt_of_le hs1 ht))
      (fun t ht => (ang_bound k D h hp hδ hμ hM (lt_of_lt_of_le hs1 ht) (hge t ht)).2.2)
      hs h12.le
    have e0 : y s2 - ang D s2 = 0 := by simp [hy]
    simp only [e0, sub_zero] at hinc
    refine hinc.trans ?_
    have b1 := hV s hs
    have b2 := hV s2 h12.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the cut-off slope
  set σ : ℝ → ℝ := fun s => Real.smoothTransition ((s - s1) / (s2 - s1)) with hσ
  have hσ0 : ∀ s, 0 ≤ σ s := fun s => Real.smoothTransition.nonneg _
  have hσ1 : ∀ s, σ s ≤ 1 := fun s => Real.smoothTransition.le_one _
  have hσsm : ContDiff ℝ ∞ σ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.sub contDiff_const).div_const _)
  set dσ : ℝ → ℝ := fun s => deriv Real.smoothTransition ((s - s1) / (s2 - s1)) * (1 / (s2 - s1))
    with hdσ
  have hσd : ∀ s, HasDerivAt σ (dσ s) s := by
    intro s
    have a1 : HasDerivAt (fun s => (s - s1) / (s2 - s1)) (1 / (s2 - s1)) s :=
      ((hasDerivAt_id' s).sub_const s1).div_const _
    have a2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((s - s1) / (s2 - s1))) ((s - s1) / (s2 - s1)) :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt
    exact a2.comp s a1
  set v : ℝ → ℝ := fun s => (1 - (1 - σ s) ^ 2) * Real.tanh (y s) with hv
  have hvsm : ContDiff ℝ ∞ v :=
    (contDiff_const.sub ((contDiff_const.sub hσsm).pow 2)).mul (contDiff_tanh'.comp hysm)
  have hv1 : ∀ s, 0 < 1 - v s ^ 2 := fun s => v_lt (hσ0 s) (hσ1 s)
  set dv : ℝ → ℝ := fun s => (2 * (1 - σ s) * dσ s) * Real.tanh (y s) +
    (1 - (1 - σ s) ^ 2) * ((1 - Real.tanh (y s) ^ 2) * D.kn s) with hdv
  have hvd : ∀ s, HasDerivAt v (dv s) s := by
    intro s
    have a1 := (((hσd s).const_sub 1).fun_pow 2).const_sub 1
    have a2 := (hasDerivAt_tanh' (y s)).comp s (hyd s)
    refine (a1.fun_mul a2).congr_deriv ?_
    simp [hdv]
  set g : ℝ → ℝ := fun s => v s / Real.sqrt (1 - v s ^ 2) with hg
  have hgsm : ContDiff ℝ ∞ g :=
    hvsm.div ((contDiff_const.sub (hvsm.pow 2)).sqrt fun s => (hv1 s).ne')
      fun s => (Real.sqrt_pos.2 (hv1 s)).ne'
  obtain ⟨hfsm, hfd⟩ := contDiff_prim hgsm 0 0
  set f : ℝ → ℝ := fun s => 0 + ∫ t in (0 : ℝ)..s, g t with hf
  have hdf : deriv f = g := by funext s; exact (hfd s).deriv
  set W : ℝ → ℝ := fun s => (Real.sqrt (1 - v s ^ 2))⁻¹ with hW
  have hW0 : ∀ s, 0 < W s := fun s => inv_pos.2 (Real.sqrt_pos.2 (hv1 s))
  have hWsq : ∀ s, W s ^ 2 * (1 - v s ^ 2) = 1 := by
    intro s
    simp only [hW]
    rw [inv_pow, Real.sq_sqrt (hv1 s).le]
    exact inv_mul_cancel₀ (hv1 s).ne'
  have hlap : ∀ s, lapse f s = W s := by
    intro s
    unfold lapse
    rw [hdf]
    exact lap_eq (hv1 s)
  have hlap2 : ∀ s, 1 + deriv f s ^ 2 = W s ^ 2 := by
    intro s
    rw [← hlap s, lapse, Real.sq_sqrt (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdiff : ∀ s, 0 < s → diffNorm (k + 3) D f s ^ 2 * lapse f s =
      (dv s - (1 - v s ^ 2) * D.kn s) ^ 2 * W s +
        ((k : ℝ) + 2) * ((deriv D.rho s * v s - D.rho s * D.kt s) ^ 2 * W s / D.rho s ^ 2) := by
    intro s hs
    have hr := D.rho_pos s hs
    have a0 := (hW0 s).ne'
    have a1 : (hn f s - D.kn s) / (1 + deriv f s ^ 2) = dv s - (1 - v s ^ 2) * D.kn s := by
      unfold hn
      rw [hlap2, hlap, hdf, (hasDerivAt_slope (hvd s) (hv1 s)).deriv]
      have a2 := hWsq s
      change (dv s * W s ^ 3 / W s - D.kn s) / W s ^ 2 = _
      field_simp
      linear_combination D.kn s * a2
    have a3 : ht D f s - D.kt s = (deriv D.rho s * v s - D.rho s * D.kt s) / D.rho s := by
      unfold ht
      rw [hlap, hdf]
      have : g s = v s * W s := by simp only [hg, hW]; rw [div_eq_mul_inv]
      rw [this]
      field_simp
    have hn0 : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) - 1 := by push_cast; linarith
    unfold diffNorm
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hn0 (sq_nonneg _))), a1, a3, hlap]
    push_cast
    field_simp
    ring
  have hWcosh : ∀ s, W s ≤ Real.cosh (y s) := fun s => W_le_cosh (hσ0 s) (hσ1 s)
  have hσs : ∀ s ≥ s2, σ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hL]; linarith)
  have hσz : ∀ s ≤ s1, σ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hvz : ∀ s ≤ s1, v s = 0 := fun s hs => by simp [hv, hσz s hs]
  have hvs : ∀ s ≥ s2, v s = Real.tanh (y s) := fun s hs => by simp [hv, hσs s hs]
  have hWs : ∀ s ≥ s2, W s = Real.cosh (y s) := by
    intro s hs
    simp only [hW]
    rw [hvs s hs, one_sub_tanh, Real.sqrt_inv, inv_inv, Real.sqrt_sq (Real.cosh_pos _).le]
  have hgz : ∀ s ≤ s1, g s = 0 := fun s hs => by simp [hg, hvz s hs]
  -- the facts about `Q`
  have hQ : ∀ s ≥ s1, 0 < Q D s ∧ Q D s ≤ 1 ∧ Real.sqrt (1 - 2 * μ) ≤ Q D s ∧
      (86 / 100 : ℝ) ≤ Q D s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs
    have a1 := Q_facts D (hp s hs0)
    have a2 := ang_bound k D h hp hδ hμ hM hs0 (hge s hs)
    refine ⟨a1.1, ?_, ?_, ?_⟩
    · have := a1.2.1; nlinarith [a1.1]
    · rw [Real.sqrt_le_left a1.1.le, a1.2.1]; exact a2.1
    · have := a1.2.1
      by_contra hn
      have hn := not_le.1 hn
      nlinarith [a1.1]
  have hcmp : ∀ s ≥ s1, Real.cosh (y s) * Q D s ≤ Real.exp (4 * μ) * deriv D.rho s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs
    have a1 := Q_facts D (hp s hs0)
    have a2 := (cosh_cmp (x := ang D s) (hyang s hs)).2
    rw [add_sub_cancel] at a2
    rw [← a1.2.2.1]
    nlinarith [a1.1]
  refine ⟨f, s1, s2, hfsm, ⟨hs1, h12, hr1, hr2, fun s hs => by rw [hdf]; exact hgz s hs,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    rw [hlap]
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs
    have a1 := hcmp s hs
    have a2 := hQ s hs
    have a3 := hWcosh s
    have a4 : Real.exp (4 * μ) ≤ 17 / 10 :=
      (Real.exp_le_exp.2 (by linarith)).trans exp_half_le
    have a5 := drho_pos D hp hs0
    have a6 := Real.cosh_pos (y s)
    have a7 : Real.cosh (y s) * (86 / 100) ≤ 17 / 10 * deriv D.rho s := by
      calc _ ≤ Real.cosh (y s) * Q D s := by gcongr; exact a2.2.2.2
        _ ≤ _ := a1
        _ ≤ _ := by gcongr
    linarith
  · intro s hs
    have hs' : s1 ≤ s := h12.le.trans hs
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs'
    rw [hlap, hWs s hs]
    have a1 := Q_facts D (hp s hs0)
    have a2 := (cosh_cmp (x := ang D s) (hyang s hs')).1
    rw [add_sub_cancel] at a2
    refine le_trans ?_ a2
    rw [← a1.2.2.1]
    have a3 := (hQ s hs').2.1
    have a4 := Real.cosh_pos (ang D s)
    gcongr
    nlinarith
  · intro s hs
    have hs' : s1 ≤ s := h12.le.trans hs
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs'
    rw [hlap]
    have a1 := hcmp s hs'
    have a2 := hQ s hs'
    have a3 := hWcosh s
    have a4 : 0 < Real.sqrt (1 - 2 * μ) := Real.sqrt_pos.2 (by linarith)
    have a6 := Real.cosh_pos (y s)
    rw [div_mul_eq_mul_div, le_div_iff₀ a4]
    calc W s * Real.sqrt (1 - 2 * μ) ≤ Real.cosh (y s) * Q D s := by
          gcongr
          exact a2.2.2.1
      _ ≤ _ := a1
  · intro s hs
    have e1 : deriv f s = 0 := by rw [hdf]; exact hgz s hs.le
    have e2 : deriv (deriv f) s = 0 := by
      have : deriv f =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        rw [hdf]; exact hgz t (le_of_lt ht)
      rw [this.deriv_eq]; simp
    unfold diffNorm normSqK hn ht
    rw [e1, e2]
    congr 1
    simp
  · intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs.1
    have hr := D.rho_pos s hs0
    have a1 := Q_facts D (hp s hs0)
    have a2 := hQ s hs.1
    rw [hdiff s hs0]
    have b1 := alpha_mid (σ := σ s) (τ := Real.tanh (y s)) (W := W s) (kn := D.kn s)
      (dη := 2 * (1 - σ s) * dσ s) (c := C0 / (s2 - s1)) (hσ0 s) (hσ1 s)
      (by
        have h3 := one_sub_tanh (y s)
        have h4 : 0 < (Real.cosh (y s) ^ 2)⁻¹ := by have := Real.cosh_pos (y s); positivity
        linarith) (hv1 s) rfl (W_mul_le (hσ0 s) (hσ1 s))
      (by
        apply sq_le_sq'
        · have c1 : -(C0 / (s2 - s1)) ≤ dσ s := by
            have := (abs_le.1 (hC ((s - s1) / (s2 - s1)))).1
            simp only [hdσ]
            rw [mul_one_div, ← neg_div]
            gcongr
          have c2 : 0 ≤ 2 * (1 - σ s) := by linarith [hσ1 s]
          nlinarith
        · have c1 : dσ s ≤ C0 / (s2 - s1) := by
            have := (abs_le.1 (hC ((s - s1) / (s2 - s1)))).2
            simp only [hdσ]
            rw [mul_one_div]
            gcongr
          have c2 : 0 ≤ 2 * (1 - σ s) := by linarith [hσ1 s]
          nlinarith)
    have b2 := beta_mid (σ := σ s) (x := ang D s) (u := y s - ang D s) (Q := Q D s)
      (hσ0 s) (hσ1 s) a2.1 a2.2.1
    rw [add_sub_cancel, a1.2.2.1, a1.2.2.2] at b2
    have b3 : Real.sinh (y s - ang D s) ^ 2 ≤ 1 :=
      (sinh_sq_le ((hyang s hs.1).trans (by linarith : 4 * μ ≤ 1 / 2))).trans sinh_half_sq_le
    have b4 : (deriv D.rho s * v s - D.rho s * D.kt s) ^ 2 * W s / D.rho s ^ 2 ≤
        2 * D.kt s ^ 2 + 4 / D.rho s ^ 2 := by
      have : 2 * D.kt s ^ 2 + 4 / D.rho s ^ 2 =
        (2 * (D.rho s * D.kt s) ^ 2 + 4) / D.rho s ^ 2 := by field_simp
      rw [this]
      gcongr
      refine le_trans b2 ?_
      linarith
    have b5 := mul_le_mul_of_nonneg_left b4 (by linarith : (0 : ℝ) ≤ (k : ℝ) + 2)
    exact add_le_add b1 b5
  · intro s hs
    have hs' : s1 ≤ s := h12.le.trans hs
    have hs0 : 0 < s := lt_of_lt_of_le hs1 hs'
    have hr := D.rho_pos s hs0
    have a1 := Q_facts D (hp s hs0)
    have a2 := hQ s hs'
    rw [hdiff s hs0]
    have b1 : dv s - (1 - v s ^ 2) * D.kn s = 0 := by
      rw [hvs s hs]; simp only [hdv, hσs s hs]; ring
    have b2 := beta_out (x := ang D s) (u := y s - ang D s) a2.1 a2.2.1
    rw [add_sub_cancel, a1.2.2.1, a1.2.2.2, ← hvs s hs, ← hWs s hs] at b2
    have b3 := sinh_sq_le (hyang s hs')
    rw [b1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
    gcongr
    exact b2.trans b3

end BKS

namespace BKS

open Filter Topology MeasureTheory Set OMA.S_arxiv_1906_11352_c2
open scoped ENNReal ContDiff

/-! Integral estimates for one initial data set. -/

lemma lint_Icc {g : ℝ → ℝ} (hg : Continuous g) {u v : ℝ} (h : u ≤ v)
    (h0 : ∀ s ∈ Icc u v, 0 ≤ g s) :
    ∫⁻ s in Icc u v, ENNReal.ofReal (g s) = ENNReal.ofReal (∫ s in u..v, g s) := by
  rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hg.continuousOn.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc h0)]

lemma cont_lapse {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (lapse f) :=
  (continuous_const.add ((contDiff_infty_iff_deriv.1 hf).2.continuous.pow 2)).sqrt

lemma one_le_lapse (f : ℝ → ℝ) (s : ℝ) : 1 ≤ lapse f s := by
  unfold lapse
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg (deriv f s)]

lemma int_drho (D : InitialData) (u v : ℝ) :
    ∫ s in u..v, deriv D.rho s = D.rho v - D.rho u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_rho D x)
    ((cd_drho D).continuous.intervalIntegrable _ _)

lemma int_pow_drho (k : ℕ) (D : InitialData) (u v : ℝ) :
    ∫ s in u..v, D.rho s ^ (k + 2) * deriv D.rho s =
      (D.rho v ^ (k + 3) - D.rho u ^ (k + 3)) / ((k : ℝ) + 3) := by
  have h : ∀ s, HasDerivAt (fun s => D.rho s ^ (k + 3) / ((k : ℝ) + 3))
      (D.rho s ^ (k + 2) * deriv D.rho s) s := by
    intro s
    refine (((hd_rho D s).fun_pow (k + 3)).div_const ((k : ℝ) + 3)).congr_deriv ?_
    push_cast
    have : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (((D.rho_smooth.continuous.pow _).mul (cd_drho D).continuous).intervalIntegrable _ _)]
  ring

/-- the radial set of `Ω_R ∩ T_d(Σ_R)` sits in an interval of `ḡ`-length at most `d` -/
lemma region_cover (D : InitialData) (hmono : StrictMonoOn D.rho (Ici 0)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {R d sR : ℝ} (hd : 0 ≤ d) (hsR : 0 < sR) (hR : D.rho sR = R) :
    ∃ s0, 0 ≤ s0 ∧ s0 ≤ sR ∧ region D f R d ⊆ Icc s0 sR ∧ ∫ u in s0..sR, lapse f u ≤ d := by
  have hc := cont_lapse hf
  have hsub : ∀ s ∈ region D f R d, 0 < s ∧ s ≤ sR ∧ ∫ u in s..sR, lapse f u ≤ d := by
    rintro s ⟨h1, h2, t, ht, ht1, ht2⟩
    have : t = sR := hmono.injOn (le_of_lt ht) (le_of_lt hsR) (by rw [ht1, hR])
    subst this
    refine ⟨h1, ?_, (le_abs_self _).trans ht2.le⟩
    exact (hmono.le_iff_le (le_of_lt h1) (le_of_lt ht)).1 (by rw [ht1]; exact h2)
  rcases (region D f R d).eq_empty_or_nonempty with he | hne
  · exact ⟨sR, hsR.le, le_rfl, by rw [he]; exact empty_subset _, by simpa using hd⟩
  · have hb : BddBelow (region D f R d) := ⟨0, fun s hs => (hsub s hs).1.le⟩
    have hcl := csInf_mem_closure hne hb
    have hG : Continuous fun s => ∫ u in s..sR, lapse f u := by
      have : (fun s => ∫ u in s..sR, lapse f u) = fun s => -∫ u in sR..s, lapse f u := by
        funext s; exact intervalIntegral.integral_symm _ _
      rw [this]
      exact (intervalIntegral.continuous_primitive
        (fun a b => hc.intervalIntegrable a b) sR).neg
    have h3 : region D f R d ⊆ {s | ∫ u in s..sR, lapse f u ≤ d} := fun s hs => (hsub s hs).2.2
    have h4 := closure_minimal h3 (isClosed_le hG continuous_const) hcl
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, le_csInf ⟨x, hx⟩ fun s hs => (hsub s hs).1.le,
      (csInf_le hb hx).trans (hsub x hx).2.1,
      fun s hs => ⟨csInf_le hb hs, (hsub s hs).2.1⟩, h4⟩

lemma int_le (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) {u v : ℝ} (huv : u ≤ v)
    (H : ∀ s ∈ Icc u v, g s ≤ h s) : ∫ s in u..v, g s ≤ ∫ s in u..v, h s :=
  intervalIntegral.integral_mono_on huv (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _) H

lemma int_lin {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (a b u v : ℝ) :
    ∫ s in u..v, (a * g s + b * h s) = a * (∫ s in u..v, g s) + b * ∫ s in u..v, h s := by
  have h1 : IntervalIntegrable (fun s => a * g s) volume u v :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s => b * h s) volume u v :=
    (continuous_const.mul hh).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma int_lin' {h : ℝ → ℝ} (hh : Continuous h) (c a u v : ℝ) :
    ∫ s in u..v, (c + a * h s) = (v - u) * c + a * ∫ s in u..v, h s := by
  have h1 : IntervalIntegrable (fun _ : ℝ => c) volume u v :=
    continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s => a * h s) volume u v :=
    (continuous_const.mul hh).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]

theorem vol_bounds (k : ℕ) {C0 δ m : ℝ} {D : InitialData} {f : ℝ → ℝ} {s1 s2 : ℝ}
    (hG : Good k C0 δ m D f s1 s2) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) (h00 : 0 ≤ D.rho 0) (hδ : 0 < δ) {R d sR : ℝ}
    (hd : 0 ≤ d) (hsR : 0 < sR) (hR : D.rho sR = R) (hδR : 2 * δ < R)
    (hlen : Real.exp (4 * (m / δ ^ (k + 1))) / Real.sqrt (1 - 2 * (m / δ ^ (k + 1))) *
      (R - 2 * δ) < d) :
    ENNReal.ofReal (Real.exp (-(4 * (m / δ ^ (k + 1)))) *
        ((R ^ (k + 3) - (2 * δ) ^ (k + 3)) / ((k : ℝ) + 3))) ≤
      ∫⁻ s in region D f R d, ENNReal.ofReal (D.rho s ^ (k + 2) * lapse f s) ∧
    ∫⁻ s in region D f R d, ENNReal.ofReal (D.rho s ^ (k + 2) * lapse f s) ≤
      ENNReal.ofReal ((2 * δ) ^ (k + 2) * d) +
      ENNReal.ofReal (Real.exp (4 * (m / δ ^ (k + 1))) / Real.sqrt (1 - 2 * (m / δ ^ (k + 1))) *
        ((R ^ (k + 3) - (2 * δ) ^ (k + 3)) / ((k : ℝ) + 3))) := by
  have hmono := rho_mono D hp
  have hc := cont_lapse hf
  have hρc := D.rho_smooth.continuous
  have hdc := (cd_drho D).continuous
  set c1 := Real.exp (-(4 * (m / δ ^ (k + 1))))
  set c2 := Real.exp (4 * (m / δ ^ (k + 1))) / Real.sqrt (1 - 2 * (m / δ ^ (k + 1)))
  have hs2 : 0 < s2 := hG.s1pos.trans hG.lt
  have h2R : s2 ≤ sR := by
    refine (hmono.le_iff_le hs2.le hsR.le).1 ?_
    rw [hG.r2, hR]; exact hδR.le
  have hρ0 : ∀ s, 0 ≤ s → 0 ≤ D.rho s := fun s hs =>
    h00.trans (hmono.monotoneOn (le_rfl : (0 : ℝ) ≤ 0) hs hs)
  have hl0 : ∀ s, 0 ≤ lapse f s := fun s => zero_le_one.trans (one_le_lapse f s)
  constructor
  · have hsub : Icc s2 sR ⊆ region D f R d := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hs2 hs.1
      refine ⟨hs0, by rw [← hR]; exact hmono.monotoneOn hs0.le hsR.le hs.2, sR, hsR, hR, ?_⟩
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hs.2 fun u _ => hl0 u)]
      refine lt_of_le_of_lt ?_ hlen
      have a1 : ∫ u in s..sR, lapse f u ≤ ∫ u in s..sR, c2 * deriv D.rho u :=
        int_le _ _ hc (continuous_const.mul hdc) hs.2 fun u hu => hG.hi u (hs.1.trans hu.1)
      rw [intervalIntegral.integral_const_mul, int_drho, hR] at a1
      refine a1.trans ?_
      have a2 : 2 * δ ≤ D.rho s := by rw [← hG.r2]; exact hmono.monotoneOn hs2.le hs0.le hs.1
      have a3 : 0 ≤ c2 := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      gcongr
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lint_Icc (g := fun s => D.rho s ^ (k + 2) * lapse f s) ((hρc.pow _).mul hc) h2R fun s hs =>
      mul_nonneg (pow_nonneg (hρ0 s (hs2.le.trans hs.1)) _) (hl0 s)]
    apply ENNReal.ofReal_le_ofReal
    rw [← hG.r2, ← hR, ← int_pow_drho, ← intervalIntegral.integral_const_mul]
    refine int_le _ _ (continuous_const.mul ((hρc.pow _).mul hdc)) ((hρc.pow _).mul hc) h2R ?_
    intro s hs
    have b1 := hG.lo s hs.1
    have b2 := pow_nonneg (hρ0 s (hs2.le.trans hs.1)) (k + 2)
    show c1 * (D.rho s ^ (k + 2) * deriv D.rho s) ≤ D.rho s ^ (k + 2) * lapse f s
    calc _ = D.rho s ^ (k + 2) * (c1 * deriv D.rho s) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨s0, h0, h0R, hsub, hlen0⟩ := region_cover D hmono hf hd hsR hR
    have hsub2 : region D f R d ⊆ (Icc s0 sR ∩ Iic s2) ∪ Icc s2 sR := by
      intro s hs
      have := hsub hs
      rcases le_total s s2 with h | h
      · exact Or.inl ⟨this, h⟩
      · exact Or.inr ⟨h, this.2⟩
    refine (lintegral_mono_set hsub2).trans ((lintegral_union_le _ _ _).trans ?_)
    gcongr ?_ + ?_
    · calc _ ≤ ∫⁻ s in Icc s0 sR ∩ Iic s2, ENNReal.ofReal ((2 * δ) ^ (k + 2) * lapse f s) := by
            apply setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Iic)
            intro s hs
            apply ENNReal.ofReal_le_ofReal
            have b1 : 0 ≤ s := h0.trans hs.1.1
            have b2 : D.rho s ≤ 2 * δ := by
              rw [← hG.r2]; exact hmono.monotoneOn b1 hs2.le hs.2
            have b3 := hρ0 s b1
            have b4 := hl0 s
            gcongr
        _ ≤ ∫⁻ s in Icc s0 sR, ENNReal.ofReal ((2 * δ) ^ (k + 2) * lapse f s) :=
            lintegral_mono_set inter_subset_left
        _ = ENNReal.ofReal (∫ s in s0..sR, (2 * δ) ^ (k + 2) * lapse f s) :=
            lint_Icc (continuous_const.mul hc) h0R fun s _ => mul_nonneg (by positivity) (hl0 s)
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [intervalIntegral.integral_const_mul]
            gcongr
    · rw [lint_Icc (g := fun s => D.rho s ^ (k + 2) * lapse f s) ((hρc.pow _).mul hc) h2R fun s hs =>
        mul_nonneg (pow_nonneg (hρ0 s (hs2.le.trans hs.1)) _) (hl0 s)]
      apply ENNReal.ofReal_le_ofReal
      rw [← hG.r2, ← hR, ← int_pow_drho, ← intervalIntegral.integral_const_mul]
      refine int_le _ _ ((hρc.pow _).mul hc) (continuous_const.mul ((hρc.pow _).mul hdc)) h2R ?_
      intro s hs
      have b1 := hG.hi s hs.1
      have b2 := pow_nonneg (hρ0 s (hs2.le.trans hs.1)) (k + 2)
      show D.rho s ^ (k + 2) * lapse f s ≤ c2 * (D.rho s ^ (k + 2) * deriv D.rho s)
      calc _ ≤ D.rho s ^ (k + 2) * (c2 * deriv D.rho s) := by gcongr
        _ = _ := by ring

lemma rpow_split {x T p : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hp1 : 1 ≤ p) (hp2 : p < 2) :
    x ^ p ≤ T ^ p + T ^ (p - 2) * x ^ 2 := by
  have h1 : 0 ≤ T ^ p := Real.rpow_nonneg hT.le _
  have h2 : 0 ≤ T ^ (p - 2) := Real.rpow_nonneg hT.le _
  rcases le_or_gt x T with h | h
  · have := Real.rpow_le_rpow hx h (by linarith : 0 ≤ p)
    nlinarith [sq_nonneg x, mul_nonneg h2 (sq_nonneg x)]
  · have hx0 : 0 < x := hT.trans h
    have e : x ^ p = x ^ (p - 2) * x ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
    have := Real.rpow_le_rpow_of_nonpos hT h.le (by linarith : p - 2 ≤ 0)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg x)]

lemma cont_normSq (n : ℕ) (D : InitialData) : Continuous (normSqK n D) :=
  (D.kn_smooth.continuous.pow 2).add (continuous_const.mul (D.kt_smooth.continuous.pow 2))

/-- a lower bound for the length of the transition layer -/
lemma layer_length (k : ℕ) {C0 δ m : ℝ} {D : InitialData} {f : ℝ → ℝ} {s1 s2 : ℝ}
    (hG : Good k C0 δ m D f s1 s2)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) (hPN : ∀ s, 0 < s → P D s * N D s ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hint : ∫ s in s1..s2, normSqK (k + 3) D s * D.rho s ^ (k + 2) ≤ K) :
    δ ^ (k + 2) ≤ (s2 - s1) * (K + 3) := by
  have hmono := rho_mono D hp
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set l := (K + 1) / δ ^ (k + 1) with hl
  have hl0 : 0 < l := by positivity
  set e := 1 / (2 * l * δ ^ k) with he
  have he0 : 0 < e := by positivity
  have hpt : ∀ s ∈ Icc s1 s2, deriv D.rho s ≤
      (1 + l / 2) + e * (normSqK (k + 3) D s * D.rho s ^ (k + 2)) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hG.s1pos hs.1
    have a1 := hPN s hs0
    have hr := D.rho_pos s hs0
    have hda := drho_pos D hp hs0
    set b := D.rho s * D.kt s with hb
    have a2 : deriv D.rho s ≤ 1 + |b| := by
      have : P D s * N D s = deriv D.rho s ^ 2 - b ^ 2 := by unfold P N; rw [hb]; ring
      rw [this] at a1
      have h3 := abs_nonneg b
      have h4 := sq_abs b
      by_contra hn
      have hn := not_le.1 hn
      nlinarith
    have a3 : |b| ≤ l / 2 + b ^ 2 / (2 * l) := by
      have h4 := sq_abs b
      rw [← h4]
      have : l / 2 + |b| ^ 2 / (2 * l) - |b| = (l - |b|) ^ 2 / (2 * l) := by field_simp; ring
      have : 0 ≤ (l - |b|) ^ 2 / (2 * l) := by positivity
      linarith
    have a4 : b ^ 2 / (2 * l) ≤ e * (normSqK (k + 3) D s * D.rho s ^ (k + 2)) := by
      have h5 : δ ^ k ≤ D.rho s ^ k := by
        have : δ ≤ D.rho s := by
          rw [← hG.r1]; exact hmono.monotoneOn hG.s1pos.le hs0.le hs.1
        gcongr
      have h6 : D.kt s ^ 2 ≤ normSqK (k + 3) D s := by
        unfold normSqK; push_cast
        nlinarith [sq_nonneg (D.kn s), sq_nonneg (D.kt s), mul_nonneg hk (sq_nonneg (D.kt s))]
      have h7 : 0 ≤ normSqK (k + 3) D s := (sq_nonneg _).trans h6
      calc b ^ 2 / (2 * l) = e * (D.kt s ^ 2 * (δ ^ k * D.rho s ^ 2)) := by
            rw [he, hb]; field_simp
        _ ≤ e * (normSqK (k + 3) D s * (D.rho s ^ k * D.rho s ^ 2)) := by gcongr
        _ = _ := by rw [← pow_add]
    linarith
  have h1 := int_le (deriv D.rho)
    (fun s => (1 + l / 2) + e * (normSqK (k + 3) D s * D.rho s ^ (k + 2))) (cd_drho D).continuous
    (continuous_const.add (continuous_const.mul ((cont_normSq (k + 3) D).mul
      (D.rho_smooth.continuous.pow (k + 2))))) hG.lt.le hpt
  rw [int_drho, hG.r1, hG.r2, int_lin' (h := fun s => normSqK (k + 3) D s * D.rho s ^ (k + 2))
    ((cont_normSq (k + 3) D).mul (D.rho_smooth.continuous.pow (k + 2)))] at h1
  have h2 : e * ∫ s in s1..s2, normSqK (k + 3) D s * D.rho s ^ (k + 2) ≤ δ / 2 := by
    calc _ ≤ e * K := by gcongr
      _ = δ / 2 * (K / (K + 1)) := by
        rw [he, hl, pow_succ]; field_simp
      _ ≤ δ / 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
      _ = _ := by ring
  have h3 : δ / 2 ≤ (s2 - s1) * (1 + l / 2) := by linarith
  have hL : 0 < s2 - s1 := by linarith [hG.lt]
  have h4 : δ ^ (k + 2) = δ / 2 * (2 * δ ^ (k + 1)) := by rw [pow_succ _ (k + 1)]; ring
  rw [h4]
  calc _ ≤ (s2 - s1) * (1 + l / 2) * (2 * δ ^ (k + 1)) := by gcongr
    _ = (s2 - s1) * (2 * δ ^ (k + 1) + (K + 1)) := by rw [hl]; field_simp
    _ ≤ _ := by
      have : δ ^ (k + 1) ≤ 1 := pow_le_one₀ hδ.le hδ1
      exact mul_le_mul_of_nonneg_left (by linarith) hL.le

theorem lp_bound (k : ℕ) {C0 δ m : ℝ} {D : InitialData} {f : ℝ → ℝ} {s1 s2 : ℝ}
    (hG : Good k C0 δ m D f s1 s2) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s, 0 < s → 0 < P D s ∧ 0 < N D s) (hPN : ∀ s, 0 < s → P D s * N D s ≤ 1)
    (h00 : 0 ≤ D.rho 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R d sR : ℝ}
    (hd : 0 ≤ d) (hsR : 0 < sR) (hR : D.rho sR = R) (hδR : 2 * δ < R) {K : ℝ} (hK : 0 ≤ K)
    (hI : ∫⁻ s in Ici 0, ENNReal.ofReal (normSqK (k + 3) D s * D.rho s ^ (k + 2)) ≤
      ENNReal.ofReal K) {p T t : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hT : 0 < T) (ht : 0 < t) :
    ∫⁻ s in region D f R d, ENNReal.ofReal (|diffNorm (k + 3) D f s| ^ p *
        (D.rho s ^ (k + 2) * lapse f s)) ≤
      ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2) * d) + T ^ (p - 2) * K) +
      (ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2) * (2 * δ)) + T ^ (p - 2) *
        (8 * C0 ^ 2 * 2 ^ (k + 2) * (K + 3) + 8 * ((k : ℝ) + 2) * 2 ^ k + 2 * K)) +
      ENNReal.ofReal (t ^ p * (R ^ (k + 2) * (2 * R)) + t ^ (p - 2) *
        ((((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k) * (2 * R)))) := by
  have hmono := rho_mono D hp
  have hc := cont_lapse hf
  have hρc := D.rho_smooth.continuous
  have hdc := (cd_drho D).continuous
  have hnc := cont_normSq (k + 3) D
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs2 : 0 < s2 := hG.s1pos.trans hG.lt
  have hR0 : 0 < R := by linarith
  have h2R : s2 ≤ sR := by
    refine (hmono.le_iff_le hs2.le hsR.le).1 ?_
    rw [hG.r2, hR]; exact hδR.le
  have hρ0 : ∀ s, 0 ≤ s → 0 ≤ D.rho s := fun s hs =>
    h00.trans (hmono.monotoneOn (le_rfl : (0 : ℝ) ≤ 0) hs hs)
  have hl0 : ∀ s, 0 ≤ lapse f s := fun s => zero_le_one.trans (one_le_lapse f s)
  have hdn : ∀ s, 0 ≤ diffNorm (k + 3) D f s := fun s => Real.sqrt_nonneg _
  have hn0 : ∀ s, 0 ≤ normSqK (k + 3) D s := by
    intro s; unfold normSqK; push_cast
    have : (0 : ℝ) ≤ (k : ℝ) + 3 - 1 := by linarith
    positivity
  have hTp : 0 ≤ T ^ p := Real.rpow_nonneg hT.le _
  have hTq : 0 ≤ T ^ (p - 2) := Real.rpow_nonneg hT.le _
  have htp : 0 ≤ t ^ p := Real.rpow_nonneg ht.le _
  have htq : 0 ≤ t ^ (p - 2) := Real.rpow_nonneg ht.le _
  -- pointwise splitting
  have hsplit : ∀ (X : ℝ), 0 < X → ∀ s, 0 ≤ s → |diffNorm (k + 3) D f s| ^ p *
      (D.rho s ^ (k + 2) * lapse f s) ≤ X ^ p * (D.rho s ^ (k + 2) * lapse f s) +
        X ^ (p - 2) * (diffNorm (k + 3) D f s ^ 2 * lapse f s * D.rho s ^ (k + 2)) := by
    intro X hX s hs
    rw [abs_of_nonneg (hdn s)]
    have a1 := rpow_split (hdn s) hX hp1 hp2
    have a2 : 0 ≤ D.rho s ^ (k + 2) * lapse f s := mul_nonneg (pow_nonneg (hρ0 s hs) _) (hl0 s)
    calc _ ≤ (X ^ p + X ^ (p - 2) * diffNorm (k + 3) D f s ^ 2) *
          (D.rho s ^ (k + 2) * lapse f s) := by gcongr
      _ = _ := by ring
  -- lengths
  have hlen : ∀ u v, s1 ≤ u → u ≤ v → ∫ s in u..v, lapse f s ≤ 2 * (D.rho v - D.rho u) := by
    intro u v hu huv
    rw [← int_drho, ← intervalIntegral.integral_const_mul]
    exact int_le _ _ hc (continuous_const.mul hdc) huv fun s hs => hG.le2 s (hu.trans hs.1)
  have hlen' : ∀ u v, s1 ≤ u → u ≤ v → v - u ≤ 2 * (D.rho v - D.rho u) := by
    intro u v hu huv
    refine le_trans ?_ (hlen u v hu huv)
    have := int_le _ _ continuous_const hc huv fun s _ => one_le_lapse f s
    simpa using this
  obtain ⟨s0, h0, h0R, hsub, hlen0⟩ := region_cover D hmono hf hd hsR hR
  have hsub2 : region D f R d ⊆ (Icc s0 sR ∩ Iio s1) ∪ (Icc s1 s2 ∪ Icc s2 sR) := by
    intro s hs
    have := hsub hs
    rcases lt_or_ge s s1 with h | h
    · exact Or.inl ⟨this, h⟩
    · rcases le_total s s2 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h', this.2⟩)
  refine (lintegral_mono_set hsub2).trans ((lintegral_union_le _ _ _).trans ?_)
  refine add_le_add ?_ ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · -- the part where `f` is constant
    calc _ ≤ ∫⁻ s in Icc s0 sR ∩ Iio s1, (ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s) +
          ENNReal.ofReal (T ^ (p - 2)) *
            ENNReal.ofReal (normSqK (k + 3) D s * D.rho s ^ (k + 2))) := by
          apply setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Iio)
          intro s hs
          have b0 : 0 ≤ s := h0.trans hs.1.1
          rw [← ENNReal.ofReal_mul hTq, ← ENNReal.ofReal_add
            (mul_nonneg (by positivity) (hl0 s))
            (mul_nonneg hTq (mul_nonneg (hn0 s) (pow_nonneg (hρ0 s b0) _)))]
          apply ENNReal.ofReal_le_ofReal
          refine (hsplit T hT s b0).trans ?_
          have b2 : D.rho s ≤ 2 * δ := by
            rw [← hG.r2]; exact hmono.monotoneOn b0 hs2.le ((le_of_lt hs.2).trans hG.lt.le)
          have b3 := hρ0 s b0
          have b4 := hl0 s
          have b5 : lapse f s = 1 := by
            unfold lapse; rw [hG.flat s (le_of_lt hs.2)]; simp
          have b6 : diffNorm (k + 3) D f s ^ 2 = normSqK (k + 3) D s := by
            rw [hG.inn s hs.2, Real.sq_sqrt (hn0 s)]
          rw [b6, b5, mul_one, mul_one, mul_one]
          gcongr
      _ = (∫⁻ s in Icc s0 sR ∩ Iio s1,
            ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s)) +
          ENNReal.ofReal (T ^ (p - 2)) * ∫⁻ s in Icc s0 sR ∩ Iio s1,
            ENNReal.ofReal (normSqK (k + 3) D s * D.rho s ^ (k + 2)) := by
          have hme : Measurable fun s =>
              ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s) :=
            ENNReal.measurable_ofReal.comp (continuous_const.mul hc).measurable
          rw [lintegral_add_left hme, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2) * d)) +
          ENNReal.ofReal (T ^ (p - 2)) * ENNReal.ofReal K := by
          gcongr ?_ + _ * ?_
          · refine (lintegral_mono_set inter_subset_left).trans ?_
            rw [lint_Icc (g := fun s => T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s)
              (continuous_const.mul hc) h0R fun s _ =>
              mul_nonneg (by positivity) (hl0 s)]
            apply ENNReal.ofReal_le_ofReal
            rw [intervalIntegral.integral_const_mul, mul_assoc]
            gcongr
          · refine (lintegral_mono_set ?_).trans hI
            exact fun s hs => h0.trans hs.1.1
      _ = _ := by
          rw [← ENNReal.ofReal_mul hTq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · -- the transition layer
    have hL : 0 < s2 - s1 := by linarith [hG.lt]
    have hintK : ∫ s in s1..s2, normSqK (k + 3) D s * D.rho s ^ (k + 2) ≤ K := by
      have b1 := lint_Icc (g := fun s => normSqK (k + 3) D s * D.rho s ^ (k + 2))
        (hnc.mul (hρc.pow (k + 2))) hG.lt.le fun s hs =>
        mul_nonneg (hn0 s) (pow_nonneg (hρ0 s (hG.s1pos.le.trans hs.1)) _)
      have b2 : ENNReal.ofReal (∫ s in s1..s2, normSqK (k + 3) D s * D.rho s ^ (k + 2)) ≤
          ENNReal.ofReal K := by
        rw [← b1]
        refine (lintegral_mono_set ?_).trans hI
        exact fun s hs => hG.s1pos.le.trans hs.1
      exact (ENNReal.ofReal_le_ofReal_iff hK).1 b2
    have hLlow := layer_length k hG hp hPN hδ hδ1 hK hintK
    have hLup : s2 - s1 ≤ 2 := by
      have := hlen' s1 s2 le_rfl hG.lt.le
      rw [hG.r1, hG.r2] at this; linarith
    set A := 8 * (C0 / (s2 - s1)) ^ 2 * (2 * δ) ^ (k + 2) + 4 * ((k : ℝ) + 2) * (2 * δ) ^ k with hA
    have hA0 : 0 ≤ A := by positivity
    have hAL : (s2 - s1) * A ≤
        8 * C0 ^ 2 * 2 ^ (k + 2) * (K + 3) + 8 * ((k : ℝ) + 2) * 2 ^ k := by
      have e1 : (s2 - s1) * A = 8 * C0 ^ 2 * 2 ^ (k + 2) * (δ ^ (k + 2) / (s2 - s1)) +
          4 * ((k : ℝ) + 2) * ((2 * δ) ^ k * (s2 - s1)) := by
        rw [hA, mul_pow 2 δ (k + 2)]; field_simp
      have e2 : δ ^ (k + 2) / (s2 - s1) ≤ K + 3 := by
        rw [div_le_iff₀ hL]; linarith
      have e3 : (2 * δ) ^ k ≤ 2 ^ k := by gcongr; linarith
      have e4 : (2 * δ) ^ k * (s2 - s1) ≤ 2 ^ k * 2 := by gcongr
      rw [e1]
      calc _ ≤ 8 * C0 ^ 2 * 2 ^ (k + 2) * (K + 3) + 4 * ((k : ℝ) + 2) * (2 ^ k * 2) := by gcongr
        _ = _ := by ring
    calc _ ≤ ∫⁻ s in Icc s1 s2, ENNReal.ofReal (T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s +
          T ^ (p - 2) * (A + 2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2)))) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro s hs
          have b0 : 0 < s := lt_of_lt_of_le hG.s1pos hs.1
          have hr := D.rho_pos s b0
          apply ENNReal.ofReal_le_ofReal
          refine (hsplit T hT s b0.le).trans ?_
          have b2 : D.rho s ≤ 2 * δ := by
            rw [← hG.r2]; exact hmono.monotoneOn b0.le hs2.le hs.2
          have b4 := hl0 s
          have b5 := hG.mid s hs
          have b6 : diffNorm (k + 3) D f s ^ 2 * lapse f s * D.rho s ^ (k + 2) ≤
              A + 2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2)) := by
            calc _ ≤ (8 * (C0 / (s2 - s1)) ^ 2 + 2 * D.kn s ^ 2 +
                  ((k : ℝ) + 2) * (2 * D.kt s ^ 2 + 4 / D.rho s ^ 2)) * D.rho s ^ (k + 2) := by
                  gcongr
              _ = 8 * (C0 / (s2 - s1)) ^ 2 * D.rho s ^ (k + 2) +
                  4 * ((k : ℝ) + 2) * D.rho s ^ k +
                  2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2)) := by
                  unfold normSqK; push_cast
                  rw [pow_add _ k 2]
                  field_simp
                  ring
              _ ≤ _ := by rw [hA]; gcongr
          have b7 : D.rho s ^ (k + 2) * lapse f s ≤ (2 * δ) ^ (k + 2) * lapse f s := by gcongr
          calc _ ≤ T ^ p * ((2 * δ) ^ (k + 2) * lapse f s) +
                T ^ (p - 2) * (A + 2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2))) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (∫ s in s1..s2, (T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s +
          T ^ (p - 2) * (A + 2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2))))) := by
          apply lint_Icc (g := fun s => T ^ p * ((2 * δ) ^ (k + 2)) * lapse f s +
            T ^ (p - 2) * (A + 2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2))))
            ((continuous_const.mul hc).add (continuous_const.mul
            (continuous_const.add (continuous_const.mul (hnc.mul (hρc.pow _)))))) hG.lt.le
          intro s hs
          have b3 := hρ0 s (hG.s1pos.le.trans hs.1)
          have b4 := hl0 s
          have b5 := hn0 s
          positivity
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hq : Continuous fun s => normSqK (k + 3) D s * D.rho s ^ (k + 2) :=
            hnc.mul (hρc.pow _)
          rw [int_lin (h := fun s => A + 2 * (normSqK (k + 3) D s * D.rho s ^ (k + 2))) hc
            (continuous_const.add (continuous_const.mul hq)),
            int_lin' (h := fun s => normSqK (k + 3) D s * D.rho s ^ (k + 2)) hq]
          have c1 := hlen s1 s2 le_rfl hG.lt.le
          rw [hG.r1, hG.r2] at c1
          have c2 : ∫ s in s1..s2, lapse f s ≤ 2 * δ := by linarith
          rw [mul_assoc (T ^ p)]
          gcongr
  · -- the outer part
    have hsi := sq_nonneg (Real.sinh (4 * (m / δ ^ (k + 1))))
    calc _ ≤ ∫⁻ s in Icc s2 sR, ENNReal.ofReal (t ^ p * R ^ (k + 2) * lapse f s +
          t ^ (p - 2) * (((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k)) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro s hs
          have b0 : 0 < s := lt_of_lt_of_le hs2 hs.1
          have hr := D.rho_pos s b0
          apply ENNReal.ofReal_le_ofReal
          refine (hsplit t ht s b0.le).trans ?_
          have b2 : D.rho s ≤ R := by
            rw [← hR]; exact hmono.monotoneOn b0.le hsR.le hs.2
          have b4 := hl0 s
          have b5 := hG.out s hs.1
          have b6 : diffNorm (k + 3) D f s ^ 2 * lapse f s * D.rho s ^ (k + 2) ≤
              ((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k := by
            calc _ ≤ (((k : ℝ) + 2) * (Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 / D.rho s ^ 2)) *
                  D.rho s ^ (k + 2) := by gcongr
              _ = ((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * D.rho s ^ k := by
                  rw [pow_add _ k 2]; field_simp
              _ ≤ _ := by gcongr
          rw [mul_assoc (t ^ p)]
          gcongr
      _ = ENNReal.ofReal (∫ s in s2..sR, (t ^ p * R ^ (k + 2) * lapse f s +
          t ^ (p - 2) * (((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k))) := by
          apply lint_Icc (g := fun s => t ^ p * R ^ (k + 2) * lapse f s +
            t ^ (p - 2) * (((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k))
            ((continuous_const.mul hc).add continuous_const) h2R
          intro s hs
          have b4 := hl0 s
          positivity
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [int_lin (h := fun _ => ((k : ℝ) + 2) *
            Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k) hc continuous_const,
            intervalIntegral.integral_const, smul_eq_mul]
          have c1 := hlen s2 sR hG.lt.le h2R
          have c3 := hlen' s2 sR hG.lt.le h2R
          rw [hG.r2, hR] at c1 c3
          have c2 : ∫ s in s2..sR, lapse f s ≤ 2 * R := by linarith
          have c4 : sR - s2 ≤ 2 * R := by linarith
          rw [mul_assoc (t ^ p)]
          have c5 : t ^ (p - 2) * ((sR - s2) *
              (((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k)) ≤
              t ^ (p - 2) * ((2 * R) *
              (((k : ℝ) + 2) * Real.sinh (4 * (m / δ ^ (k + 1))) ^ 2 * R ^ k)) := by
            gcongr
          have c6 : t ^ p * (R ^ (k + 2) * ∫ s in s2..sR, lapse f s) ≤
              t ^ p * (R ^ (k + 2) * (2 * R)) := by gcongr
          linarith

end BKS

namespace BKS

open Filter Topology MeasureTheory Set OMA.S_arxiv_1906_11352_c2
open scoped ENNReal ContDiff

/-! The sequence. -/

/-- a scale tending to zero slowly compared with the mass -/
lemma exists_scale (k : ℕ) (m : ℕ → ℝ) (hm : ∀ j, 0 ≤ m j) (h : Tendsto m atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun j => m j / δ j ^ (k + 1)) atTop (𝓝 0) := by
  set x : ℕ → ℝ := fun j => m j + 1 / ((j : ℝ) + 1) with hx
  have hx0 : ∀ j, 0 < x j := fun j => by
    have := hm j
    have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    simp only [hx]; linarith
  have hxt : Tendsto x atTop (𝓝 0) := by
    have := h.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at this
    exact this
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set e : ℝ := 1 / 2 / ((k : ℝ) + 1) with he
  have he0 : 0 < e := by positivity
  refine ⟨fun j => x j ^ e, fun j => Real.rpow_pos_of_pos (hx0 j) _, ?_, ?_⟩
  · have := hxt.rpow_const (p := e) (Or.inr he0.le)
    rwa [Real.zero_rpow he0.ne'] at this
  · have hp : ∀ j, (x j ^ e) ^ (k + 1) = Real.sqrt (x j) := by
      intro j
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx0 j).le, Real.sqrt_eq_rpow]
      congr 1
      rw [he]; push_cast; field_simp
    have hs : Tendsto (fun j => Real.sqrt (x j)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hxt
      rwa [Real.sqrt_zero] at this
    refine squeeze_zero (fun j => ?_) (fun j => ?_) hs
    · exact div_nonneg (hm j) (pow_nonneg (Real.rpow_nonneg (hx0 j).le _) _)
    · rw [hp j, div_le_iff₀ (Real.sqrt_pos.2 (hx0 j)), Real.mul_self_sqrt (hx0 j).le]
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      simp only [hx]; linarith

lemma sphereArea_ne_top (n : ℕ) : sphereArea n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) measure_ball_lt_top.ne

lemma sphereArea_ne_zero (k : ℕ) : sphereArea (k + 3) ≠ 0 := by
  unfold sphereArea
  refine mul_ne_zero ?_ (Metric.measure_ball_pos _ _ one_pos).ne'
  exact_mod_cast Nat.succ_ne_zero (k + 2)

lemma vol_ball (k : ℕ) {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 3))) R) =
      sphereArea (k + 3) * ENNReal.ofReal (R ^ (k + 3) / ((k : ℝ) + 3)) := by
  rw [Measure.addHaar_ball_of_pos _ _ hR, finrank_euclideanSpace_fin]
  unfold sphereArea
  have h1 : ((k + 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) + 3) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [h1, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem final (k : ℕ) (D : ℕ → InitialData) (m : ℕ → ℝ)
    (hE : ∀ j, DominantEnergy (k + 3) (D j)) (hH : ∀ j, NoInteriorHorizon (k + 3) (D j))
    (hI : ∀ j, InnerEnd (k + 3) (D j)) (hA : ∀ j, AsymptoticallyFlat (k + 3) (D j))
    (hm : ∀ j, HasADMMass (k + 3) (D j) (m j)) (hlim : Tendsto m atTop (𝓝 0)) :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ ∀ᶠ s in 𝓝 0, deriv (f j) s = 0) ∧
      (∀ j s, 0 < s → 0 < deriv (D j).rho s) ∧
      Tendsto (fun j => (D j).rho 0) atTop (𝓝 0) ∧
      (∀ δ > 0, ∀ ε > 0, ∀ᶠ j in atTop, ∀ s, 0 < s → δ ≤ (D j).rho s →
        |(1 + deriv (f j) s ^ 2) / deriv (D j).rho s ^ 2 - 1| < ε) ∧
      (∀ R > 0, ∀ d > R, Tendsto
        (fun j => vol (k + 3) (D j) (f j) (region (D j) (f j) R d)) atTop
        (𝓝 (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 3))) R)))) ∧
      ((∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, radialLpNorm (k + 3) (D j) (fun _ => 0) 2 (Ioi 0)
          (fun s => Real.sqrt (normSqK (k + 3) (D j) s)) ≤ C) →
        ∀ p : ℝ, 1 ≤ p → p < 2 → ∀ R > 0, ∀ d > R,
          Tendsto (fun j => radialLpNorm (k + 3) (D j) (f j) p (region (D j) (f j) R d)
            (diffNorm (k + 3) (D j) (f j))) atTop (𝓝 0)) := by
  obtain ⟨C0, hC00, hC0⟩ := step_bound
  have hp : ∀ j s, 0 < s → 0 < P (D j) s ∧ 0 < N (D j) s := fun j => PN_pos k (D j) (hA j) (hH j)
  have hb := fun j => M_bounds k (D j) (hE j) (hH j) (hI j) (hA j) (hm j)
  have hm0 : ∀ j, 0 ≤ m j := fun j => ((hb j).2.2 1 one_pos).1.trans ((hb j).2.2 1 one_pos).2
  have hPN1 : ∀ j s, 0 < s → P (D j) s * N (D j) s ≤ 1 := by
    intro j s hs
    have h1 := ((hb j).2.2 s hs).1
    have h2 := (D j).rho_pos s hs
    unfold M at h1
    have h3 : 0 < (D j).rho s ^ (k + 1) / 2 := by positivity
    have := nonneg_of_mul_nonneg_right h1 h3
    linarith
  obtain ⟨δ, hδ0, hδt, hμt⟩ := exists_scale k m hm0 hlim
  have hex : ∀ j, ∃ f : ℝ → ℝ, (ContDiff ℝ ∞ f ∧ ∀ᶠ s in 𝓝 0, deriv f s = 0) ∧
      (m j / δ j ^ (k + 1) ≤ 1 / 8 → ∃ s1 s2, Good k C0 (δ j) (m j) (D j) f s1 s2) := by
    intro j
    by_cases h : m j / δ j ^ (k + 1) ≤ 1 / 8
    · obtain ⟨f, s1, s2, hf, hG⟩ := core k hC0 (D j) (hE j) (hp j) (hA j).1 (hδ0 j) h
        (hb j).2.1 (hb j).2.2
      refine ⟨f, ⟨hf, ?_⟩, fun _ => ⟨s1, s2, hG⟩⟩
      filter_upwards [Iio_mem_nhds hG.s1pos] with s hs using hG.flat s (le_of_lt hs)
    · exact ⟨fun _ => 0, ⟨contDiff_const, Eventually.of_forall fun s => by simp⟩,
        fun h' => absurd h' h⟩
  choose f hf1 hf2 using hex
  have hev : ∀ᶠ j in atTop, m j / δ j ^ (k + 1) ≤ 1 / 8 :=
    hμt.eventually (Iic_mem_nhds (by norm_num))
  -- limits of the constants
  have hlo : Tendsto (fun j => Real.exp (-(4 * (m j / δ j ^ (k + 1))))) atTop (𝓝 1) := by
    have h1 : Continuous fun x : ℝ => Real.exp (-(4 * x)) := by fun_prop
    have : Tendsto (fun j => Real.exp (-(4 * (m j / δ j ^ (k + 1))))) atTop
        (𝓝 (Real.exp (-(4 * 0)))) := (h1.tendsto 0).comp hμt
    simpa using this
  have hhi : Tendsto (fun j => Real.exp (4 * (m j / δ j ^ (k + 1))) /
      Real.sqrt (1 - 2 * (m j / δ j ^ (k + 1)))) atTop (𝓝 1) := by
    have h1 : ContinuousAt (fun x : ℝ => Real.exp (4 * x) / Real.sqrt (1 - 2 * x)) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp
    have : Tendsto (fun j => Real.exp (4 * (m j / δ j ^ (k + 1))) /
        Real.sqrt (1 - 2 * (m j / δ j ^ (k + 1)))) atTop
        (𝓝 (Real.exp (4 * 0) / Real.sqrt (1 - 2 * 0))) := h1.tendsto.comp hμt
    simpa using this
  have hsi : Tendsto (fun j => Real.sinh (4 * (m j / δ j ^ (k + 1))) ^ 2) atTop (𝓝 0) := by
    have h1 : Continuous fun x : ℝ => Real.sinh (4 * x) ^ 2 :=
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2
    have : Tendsto (fun j => Real.sinh (4 * (m j / δ j ^ (k + 1))) ^ 2) atTop
        (𝓝 (Real.sinh (4 * 0) ^ 2)) := (h1.tendsto 0).comp hμt
    simpa using this
  have h2δ : Tendsto (fun j => 2 * δ j) atTop (𝓝 0) := by simpa using hδt.const_mul 2
  have hρ0 : Tendsto (fun j => (D j).rho 0) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => (hb j).1) ?_ hδt
    filter_upwards [hev] with j hj
    have hdp : 0 < δ j ^ (k + 1) := pow_pos (hδ0 j) _
    rw [div_le_iff₀ hdp] at hj
    apply le_of_lt
    apply lt_of_pow_lt_pow_left₀ (k + 1) (hδ0 j).le
    have := (hb j).2.1
    linarith
  refine ⟨f, hf1, fun j s hs => drho_pos (D j) (hp j) hs, hρ0, ?_, ?_, ?_⟩
  · -- convergence of the metrics
    intro δ' hδ' ε hε
    have h1 := (hlo.pow 2).eventually (lt_mem_nhds (show 1 - ε < (1 : ℝ) ^ 2 by linarith))
    have h2 := (hhi.pow 2).eventually (gt_mem_nhds (show (1 : ℝ) ^ 2 < 1 + ε by linarith))
    filter_upwards [hev, h1, h2, h2δ.eventually (gt_mem_nhds hδ')] with j hj h1 h2 h3 s hs hsδ
    obtain ⟨s1, s2, hG⟩ := hf2 j hj
    have hda := drho_pos (D j) (hp j) hs
    have hs2 : 0 < s2 := hG.s1pos.trans hG.lt
    have hge : s2 ≤ s := by
      refine ((rho_mono (D j) (hp j)).le_iff_le hs2.le hs.le).1 ?_
      rw [hG.r2]; linarith
    have a1 := hG.lo s hge
    have a2 := hG.hi s hge
    have a3 : 1 + deriv (f j) s ^ 2 = lapse (f j) s ^ 2 := by
      unfold lapse; rw [Real.sq_sqrt (by positivity)]
    rw [a3, ← div_pow]
    rw [← le_div_iff₀ hda] at a1
    rw [← div_le_iff₀ hda] at a2
    have a0 := Real.exp_pos (-(4 * (m j / δ j ^ (k + 1))))
    have b1 := pow_le_pow_left₀ a0.le a1 2
    have b2 := pow_le_pow_left₀ (a0.le.trans a1) a2 2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · -- convergence of the volumes
    intro R hR d hd
    rw [vol_ball k hR]
    unfold vol
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (sphereArea_ne_top _))
    have hpw : Tendsto (fun j => (R ^ (k + 3) - (2 * δ j) ^ (k + 3)) / ((k : ℝ) + 3)) atTop
        (𝓝 (R ^ (k + 3) / ((k : ℝ) + 3))) := by
      have := ((h2δ.pow (k + 3)).const_sub (R ^ (k + 3))).div_const ((k : ℝ) + 3)
      simpa using this
    have hL := ENNReal.tendsto_ofReal (hlo.mul hpw)
    have hU1 := ENNReal.tendsto_ofReal (hhi.mul hpw)
    have hU2 : Tendsto (fun j => ENNReal.ofReal ((2 * δ j) ^ (k + 2) * d)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((h2δ.pow (k + 2)).mul_const d)
      simpa using this
    have hU := hU2.add hU1
    rw [one_mul] at hL hU
    rw [zero_add] at hU
    have hlen : Tendsto (fun j => Real.exp (4 * (m j / δ j ^ (k + 1))) /
        Real.sqrt (1 - 2 * (m j / δ j ^ (k + 1))) * (R - 2 * δ j)) atTop (𝓝 R) := by
      have := hhi.mul (h2δ.const_sub R)
      simpa using this
    have hall : ∀ᶠ j in atTop,
        ENNReal.ofReal (Real.exp (-(4 * (m j / δ j ^ (k + 1)))) *
          ((R ^ (k + 3) - (2 * δ j) ^ (k + 3)) / ((k : ℝ) + 3))) ≤
        ∫⁻ s in region (D j) (f j) R d,
          ENNReal.ofReal ((D j).rho s ^ (k + 2) * lapse (f j) s) ∧
        ∫⁻ s in region (D j) (f j) R d,
          ENNReal.ofReal ((D j).rho s ^ (k + 2) * lapse (f j) s) ≤
        ENNReal.ofReal ((2 * δ j) ^ (k + 2) * d) +
        ENNReal.ofReal (Real.exp (4 * (m j / δ j ^ (k + 1))) /
          Real.sqrt (1 - 2 * (m j / δ j ^ (k + 1))) *
          ((R ^ (k + 3) - (2 * δ j) ^ (k + 3)) / ((k : ℝ) + 3))) := by
      filter_upwards [hev, hlen.eventually (gt_mem_nhds hd), h2δ.eventually (gt_mem_nhds hR)]
        with j hj h1 h2
      obtain ⟨s1, s2, hG⟩ := hf2 j hj
      obtain ⟨sR, hsR, hsR1⟩ := exists_radius (D j) (hA j).1
        (show (D j).rho 0 < R by
          have hdp : 0 < δ j ^ (k + 1) := pow_pos (hδ0 j) _
          have hs1 := (rho_mono (D j) (hp j)) (le_rfl : (0 : ℝ) ≤ 0) hG.s1pos.le hG.s1pos
          rw [hG.r1] at hs1
          have := hδ0 j
          linarith)
      exact vol_bounds k hG (hf1 j).1 (hp j) (hb j).1 (hδ0 j) (by linarith : 0 ≤ d) hsR hsR1 h2 h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU (hall.mono fun j h => h.1)
      (hall.mono fun j h => h.2)
  · -- convergence of the second fundamental forms
    rintro ⟨C, hC, hCb⟩ p hp1 hp2 R hR d hd
    have hc0 := sphereArea_ne_zero k
    have hct := sphereArea_ne_top (k + 3)
    set K' : ℝ≥0∞ := C ^ (2 : ℝ) / sphereArea (k + 3) with hK'
    have hK't : K' ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC) hc0
    have hK : ∀ j, ∫⁻ s in Ici 0, ENNReal.ofReal (normSqK (k + 3) (D j) s *
        (D j).rho s ^ (k + 2)) ≤ ENNReal.ofReal K'.toReal := by
      intro j
      rw [ENNReal.ofReal_toReal hK't, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
      have h1 := hCb j
      unfold radialLpNorm at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show (1 / 2 * 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
      rw [hK', ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct), mul_comm]
      refine le_trans (le_of_eq ?_) h2
      congr 1
      apply lintegral_congr
      intro s
      have hn0 : 0 ≤ normSqK (k + 3) (D j) s := by
        unfold normSqK; push_cast
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : (0 : ℝ) ≤ (k : ℝ) + 3 - 1 := by linarith
        positivity
      have e1 : lapse (fun _ => 0) s = 1 := by unfold lapse; simp
      have e2 : |Real.sqrt (normSqK (k + 3) (D j) s)| ^ (2 : ℝ) = normSqK (k + 3) (D j) s := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hn0]
      rw [e1, e2, mul_one]
      rfl
    set K := K'.toReal with hKdef
    have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
    set B := 8 * C0 ^ 2 * 2 ^ (k + 2) * (K + 3) + 8 * ((k : ℝ) + 2) * 2 ^ k + 2 * K with hB
    have hB0 : 0 ≤ B := by positivity
    have hmain : Tendsto (fun j => ∫⁻ s in region (D j) (f j) R d,
        ENNReal.ofReal (|diffNorm (k + 3) (D j) (f j) s| ^ p *
          ((D j).rho s ^ (k + 2) * lapse (f j) s))) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      -- reduce to a real number
      obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
        rcases eq_or_ne ε ⊤ with h | h
        · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
        · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
      -- choose the two levels
      have hT : ∃ T : ℝ, 0 < T ∧ T ^ (p - 2) * (K + B) < e / 4 := by
        have h1 : Tendsto (fun T : ℝ => T ^ (-(2 - p)) * (K + B)) atTop (𝓝 (0 * (K + B))) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - p)).mul_const _
        rw [zero_mul] at h1
        obtain ⟨T, hT1, hT2⟩ := ((h1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < e / 4))).and
          (eventually_gt_atTop 0)).exists
        refine ⟨T, hT2, ?_⟩
        rwa [show p - 2 = -(2 - p) by ring]
      obtain ⟨T, hT0, hT⟩ := hT
      have ht : ∃ t : ℝ, 0 < t ∧ t ^ p * (R ^ (k + 2) * (2 * R)) < e / 4 := by
        have h1 : Tendsto (fun t : ℝ => t ^ p * (R ^ (k + 2) * (2 * R))) (𝓝[>] 0)
            (𝓝 (0 ^ p * (R ^ (k + 2) * (2 * R)))) :=
          ((Real.continuousAt_rpow_const 0 p (Or.inr (by linarith))).tendsto.mono_left
            nhdsWithin_le_nhds).mul_const _
        rw [Real.zero_rpow (by linarith), zero_mul] at h1
        obtain ⟨t, ht1, ht2⟩ := ((h1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < e / 4))).and
          self_mem_nhdsWithin).exists
        exact ⟨t, ht2, ht1⟩
      obtain ⟨t, ht0, ht⟩ := ht
      have c1 : Tendsto (fun j => T ^ p * ((2 * δ j) ^ (k + 2) * d) +
          T ^ p * ((2 * δ j) ^ (k + 2) * (2 * δ j))) atTop (𝓝 0) := by
        have a1 := ((h2δ.pow (k + 2)).mul_const d).const_mul (T ^ p)
        have a2 := ((h2δ.pow (k + 2)).mul h2δ).const_mul (T ^ p)
        have := a1.add a2
        simpa using this
      have c2 : Tendsto (fun j => t ^ (p - 2) * ((((k : ℝ) + 2) *
          Real.sinh (4 * (m j / δ j ^ (k + 1))) ^ 2 * R ^ k) * (2 * R))) atTop (𝓝 0) := by
        have := (((hsi.const_mul ((k : ℝ) + 2)).mul_const (R ^ k)).mul_const (2 * R)).const_mul
          (t ^ (p - 2))
        simpa using this
      filter_upwards [hev, h2δ.eventually (gt_mem_nhds hR), hδt.eventually (gt_mem_nhds one_pos),
        c1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < e / 4)),
        c2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < e / 4))] with j hj h2 h3 h4 h5
      obtain ⟨s1, s2, hG⟩ := hf2 j hj
      obtain ⟨sR, hsR, hsR1⟩ := exists_radius (D j) (hA j).1
        (show (D j).rho 0 < R by
          have hs1 := (rho_mono (D j) (hp j)) (le_rfl : (0 : ℝ) ≤ 0) hG.s1pos.le hG.s1pos
          rw [hG.r1] at hs1
          have := hδ0 j
          linarith)
      refine (lp_bound k hG (hf1 j).1 (hp j) (hPN1 j) (hb j).1 (hδ0 j) h3.le
        (by linarith : 0 ≤ d) hsR hsR1 h2 hK0 (hK j) hp1 hp2 hT0 ht0).trans ?_
      have hδj := hδ0 j
      have hTp : 0 ≤ T ^ p := Real.rpow_nonneg hT0.le _
      have hTq : 0 ≤ T ^ (p - 2) := Real.rpow_nonneg hT0.le _
      have htp : 0 ≤ t ^ p := Real.rpow_nonneg ht0.le _
      have htq : 0 ≤ t ^ (p - 2) := Real.rpow_nonneg ht0.le _
      have hd0 : 0 ≤ d := by linarith
      rw [← hB, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans he
      have : T ^ (p - 2) * (K + B) = T ^ (p - 2) * K + T ^ (p - 2) * B := by ring
      linarith
    unfold radialLpNorm
    have h1 : Tendsto (fun j => sphereArea (k + 3) * ∫⁻ s in region (D j) (f j) R d,
        ENNReal.ofReal (|diffNorm (k + 3) (D j) (f j) s| ^ p *
          ((D j).rho s ^ (k + 2) * lapse (f j) s))) atTop (𝓝 (sphereArea (k + 3) * 0)) :=
      ENNReal.Tendsto.const_mul hmain (Or.inr hct)
    rw [mul_zero] at h1
    have h2 := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp h1
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
    exact h2

end BKS

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_11352_c2.main := by
  intro n hn D m hE hH hI hA hm hlim
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact BKS.final k D m hE hH hI hA hm hlim
