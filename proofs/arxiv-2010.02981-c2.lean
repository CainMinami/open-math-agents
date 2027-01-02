import OMAStatements.S_arxiv_2010_02981_c2
import Mathlib

/-!
Proof of arxiv-2010.02981-c2. Source of the argument: R. L. Frank, D. Gontier, M. Lewin, The periodic
Lieb-Thirring inequality, Theorem 2.1, https://arxiv.org/abs/2010.02981 (the explicit one-gap Bloch waves, the
density of states of the Lame operator and the elliptic moment identity). The details (the exclusion of
energies in the gap by a quadratic first integral, the derivative of the quasimomentum through an exact
derivative, and the limits at the band edges by the third kind kernel) are worked out here.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
open OMA.S_arxiv_2010_02981_c2

/-- The Jacobi functions sn, cn, dn and am, by the properties used in the argument. -/
structure Ell (m l : ℝ) (s c d A : ℝ → ℝ) : Prop where
  hm0 : 0 < m
  hm1 : m < 1
  hl : 0 < l
  hs : ∀ x, HasDerivAt s (c x * d x) x
  hc : ∀ x, HasDerivAt c (-(s x * d x)) x
  hd : ∀ x, HasDerivAt d (-(m * s x * c x)) x
  hA : ∀ x, HasDerivAt A (d x) x
  sc : ∀ x, s x ^ 2 + c x ^ 2 = 1
  dd : ∀ x, d x ^ 2 = 1 - m * s x ^ 2
  dpos : ∀ x, 0 < d x
  s0 : s 0 = 0
  sp : ∀ x, s (x + l) = -s x
  cp : ∀ x, c (x + l) = -c x
  dp : ∀ x, d (x + l) = d x
  Al : A l = A 0 + Real.pi

lemma Ell.s2 {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A) (x : ℝ) :
    0 ≤ s x ^ 2 ∧ s x ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [h.sc x, sq_nonneg (c x)]⟩

lemma Ell.ms2 {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A) (x : ℝ) :
    0 ≤ m * s x ^ 2 ∧ m * s x ^ 2 ≤ m :=
  ⟨mul_nonneg h.hm0.le (h.s2 x).1, by nlinarith [h.s2 x, h.hm0]⟩

lemma Ell.cs {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A) : Continuous s :=
  continuous_iff_continuousAt.2 fun x => (h.hs x).continuousAt
lemma Ell.cc {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A) : Continuous c :=
  continuous_iff_continuousAt.2 fun x => (h.hc x).continuousAt
lemma Ell.cd {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A) : Continuous d :=
  continuous_iff_continuousAt.2 fun x => (h.hd x).continuousAt

lemma ode_zero (W : ℝ → ℝ) (C : ℝ) (hC : ∀ x, |W x| ≤ C) (v v1 : ℝ → ℂ)
    (h1 : ∀ x, HasDerivAt v (v1 x) x) (h2 : ∀ x, HasDerivAt v1 ((W x : ℂ) * v x) x)
    (x0 : ℝ) (h0 : v x0 = 0) (h0' : v1 x0 = 0) : ∀ x, v x = 0 := by
  let F : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p => (p.2, (W t : ℂ) * p.1)
  have hlip : ∀ t, LipschitzOnWith (max 1 C).toNNReal (F t) univ := by
    intro t
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun p q => ?_)
    have hK : ((max 1 C).toNNReal : ℝ) = max 1 C := Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))
    rw [hK, dist_eq_norm, dist_eq_norm]
    have hp1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
    have hp2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
    have hn : 0 ≤ ‖p - q‖ := norm_nonneg _
    have hm1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
    have hm2 : C ≤ max 1 C := le_max_right _ _
    have e : F t p - F t q = (p.2 - q.2, (W t : ℂ) * (p.1 - q.1)) := by
      simp only [F, Prod.mk_sub_mk, mul_sub]
    rw [e, Prod.norm_mk]
    refine max_le ?_ ?_
    · nlinarith
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((hC t).trans hm2) hp1 (norm_nonneg _) (by linarith)
  have key : (fun t => (v t, v1 t)) = fun _ => ((0 : ℂ), (0 : ℂ)) := by
    refine ODE_solution_unique_univ (v := F) (s := fun _ => univ) (t₀ := x0) hlip ?_ ?_ ?_
    · intro t
      exact ⟨(h1 t).prodMk (h2 t), mem_univ _⟩
    · intro t
      refine ⟨?_, mem_univ _⟩
      have : F t ((0 : ℂ), (0 : ℂ)) = 0 := by simp [F]
      rw [this]; exact hasDerivAt_const _ _
    · simp [h0, h0']
  intro x
  exact congrArg Prod.fst (congrFun key x)

lemma const_of_deriv_zero {f : ℝ → ℂ} (h : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) x y

lemma gap {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A) (E : ℝ) (hE : E < 0)
    (hR : E * (E + 1) * (E + m) ≤ 0) (μ : ℂ) (hμ : μ ^ 2 ≠ 1) (hμn : μ * conj μ = 1)
    (u u1 : ℝ → ℂ) (h1 : ∀ x, HasDerivAt u (u1 x) x)
    (h2 : ∀ x, HasDerivAt u1 (((2 * m * s x ^ 2 - 1 - m - E : ℝ) : ℂ) * u x) x)
    (h3 : ∀ x, u (x + l) = μ * u x) (h4 : ∀ x, u1 (x + l) = μ * u1 x) : ∀ x, u x = 0 := by
  have sc' : ∀ x, (s x : ℂ) ^ 2 + (c x : ℂ) ^ 2 = 1 := fun x => by exact_mod_cast h.sc x
  have dd' : ∀ x, (d x : ℂ) ^ 2 = 1 - m * (s x : ℂ) ^ 2 := fun x => by exact_mod_cast h.dd x
  let Q : ℝ → ℂ := fun x => ((E : ℂ) + m * (s x : ℂ) ^ 2) * u1 x ^ 2
    - 2 * m * ((s x : ℂ) * c x * d x) * (u x * u1 x)
    + (m * (1 - 2 * (1 + m) * (s x : ℂ) ^ 2 + 3 * m * (s x : ℂ) ^ 4)
        - ((E : ℂ) + m * (s x : ℂ) ^ 2) * (2 * m * (s x : ℂ) ^ 2 - 1 - m - E)) * u x ^ 2
  have hQ : ∀ x, HasDerivAt Q 0 x := by
    intro x
    have es := (h.hs x).ofReal_comp
    have ec := (h.hc x).ofReal_comp
    have ed := (h.hd x).ofReal_comp
    have a1 := (((es.pow 2).const_mul (m : ℂ)).const_add (E : ℂ)).mul ((h2 x).pow 2)
    have a2 := (((es.mul ec).mul ed).const_mul (2 * m : ℂ)).mul ((h1 x).mul (h2 x))
    have b1 := ((((es.pow 2).const_mul (2 * (1 + m) : ℂ)).const_sub 1).add
      ((es.pow 4).const_mul (3 * m : ℂ))).const_mul (m : ℂ)
    have b2 := (((es.pow 2).const_mul (m : ℂ)).const_add (E : ℂ)).mul
      ((((es.pow 2).const_mul (2 * m : ℂ)).sub_const 1).sub_const (m : ℂ) |>.sub_const (E : ℂ))
    have a3 := (b1.sub b2).mul ((h1 x).pow 2)
    have := (a1.sub a2).add a3
    refine (show HasDerivAt Q _ x from this).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      push_cast
      linear_combination (-2 * m * u x * u1 x * ((d x : ℂ) ^ 2 - m * (s x : ℂ) ^ 2)) * sc' x
        + (-2 * m * u x * u1 x * (1 - 2 * (s x : ℂ) ^ 2)) * dd' x
  have hQ0 : ∀ x, Q x = 0 := by
    intro x
    have e1 : Q (x + l) = μ ^ 2 * Q x := by
      simp only [Q, h3, h4, h.sp, h.cp, h.dp]
      push_cast
      ring
    have e2 : Q (x + l) = Q x := const_of_deriv_zero hQ _ _
    have e3 : (μ ^ 2 - 1) * Q x = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.1 e3 with e | e
    · exact absurd (sub_eq_zero.1 e) hμ
    · exact e
  -- the Wronskian of `u` and its conjugate vanishes at the origin
  have hJ0 : conj (u 0) * u1 0 - u 0 * conj (u1 0) = 0 := by
    have q := hQ0 0
    simp only [Q, h.s0] at q
    set z : ℂ := conj (u 0) * ((E : ℂ) * u1 0) with hz
    have hz2 : z ^ 2 = ((-(E * (E + 1) * (E + m)) * (Complex.normSq (u 0)) ^ 2 : ℝ) : ℂ) := by
      have hn : ((Complex.normSq (u 0) : ℝ) : ℂ) = conj (u 0) * u 0 := Complex.normSq_eq_conj_mul_self
      push_cast
      rw [hn, hz]
      push_cast at q
      linear_combination (conj (u 0)) ^ 2 * (E : ℂ) * q
    have hre := congrArg Complex.re hz2
    have him := congrArg Complex.im hz2
    rw [Complex.ofReal_re] at hre
    rw [Complex.ofReal_im] at him
    simp only [pow_two, Complex.mul_re, Complex.mul_im] at hre him
    have hpos : 0 ≤ -(E * (E + 1) * (E + m)) * (Complex.normSq (u 0) * Complex.normSq (u 0)) :=
      mul_nonneg (by linarith) (mul_self_nonneg _)
    have hzim : z.im = 0 := by
      by_contra hne
      have : z.re = 0 := by
        have : z.re * z.im = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hne
      rw [this] at hre
      have := mul_self_pos.2 hne
      linarith
    have hzc : conj z = z := Complex.conj_eq_iff_im.2 hzim
    rw [hz] at hzc
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at hzc
    have hEc : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne
    apply mul_left_cancel₀ hEc
    linear_combination -hzc
  have hJ : ∀ x, conj (u x) * u1 x - u x * conj (u1 x) = 0 := by
    intro x
    rw [← hJ0]
    refine const_of_deriv_zero (f := fun x => conj (u x) * u1 x - u x * conj (u1 x)) (fun y => ?_) x 0
    have k1 : HasDerivAt (fun y => conj (u y)) (conj (u1 y)) y := (h1 y).star
    have k2 : HasDerivAt (fun y => conj (u1 y))
      (conj (((2 * m * s y ^ 2 - 1 - m - E : ℝ) : ℂ) * u y)) y := (h2 y).star
    refine ((k1.mul (h2 y)).sub ((h1 y).mul k2)).congr_deriv ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  intro x0
  have hv : ∀ x, conj (u x0) * u x - u x0 * conj (u x) = 0 := by
    refine ode_zero (fun x => 2 * m * s x ^ 2 - 1 - m - E) (2 * m + 1 + m + |E|) ?_ _
      (fun x => conj (u x0) * u1 x - u x0 * conj (u1 x)) ?_ ?_ x0 (by ring) (hJ x0)
    · intro x
      have := h.ms2 x
      have h5 := abs_nonneg E
      have h6 := le_abs_self E
      have h7 := neg_abs_le E
      have h8 := h.hm0
      rw [abs_le]; constructor <;> nlinarith
    · intro y
      have k1 : HasDerivAt (fun y => conj (u y)) (conj (u1 y)) y := (h1 y).star
      exact ((h1 y).const_mul _).sub (k1.const_mul _)
    · intro y
      have k2 : HasDerivAt (fun y => conj (u1 y))
        (conj (((2 * m * s y ^ 2 - 1 - m - E : ℝ) : ℂ) * u y)) y := (h2 y).star
      refine (((h2 y).const_mul _).sub (k2.const_mul _)).congr_deriv ?_
      rw [map_mul, Complex.conj_ofReal]
      ring
  have e := hv (x0 + l)
  rw [h3, map_mul] at e
  by_contra hne
  have hc : conj (u x0) ≠ 0 := by simpa using hne
  have e' : μ - conj μ = 0 := by
    have : (conj (u x0) * u x0) * (μ - conj μ) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hc hne)
  apply hμ
  linear_combination hμn + μ * e'

lemma bloch_ode {V : ℝ → ℝ} {l ξ E : ℝ} {u : ℝ → ℂ} (hu : u ∈ blochSpace V l ξ E) :
    ∃ u1 : ℝ → ℂ, (∀ x, HasDerivAt u (u1 x) x) ∧
      (∀ x, HasDerivAt u1 (((V x - E : ℝ) : ℂ) * u x) x) ∧
      (∀ x, u (x + l) = Complex.exp (Complex.I * (ξ * l : ℝ)) * u x) ∧
      ∀ x, u1 (x + l) = Complex.exp (Complex.I * (ξ * l : ℝ)) * u1 x := by
  obtain ⟨hu0, hu1, hu2⟩ := hu
  have du : Differentiable ℝ u := hu0.differentiable (by norm_num)
  have du' : Differentiable ℝ (deriv u) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) u by
      simpa [one_add_one_eq_two] using hu0)).2.2.differentiable (by norm_num)
  refine ⟨deriv u, fun x => (du x).hasDerivAt, fun x => ?_, hu2, fun x => ?_⟩
  · refine (du' x).hasDerivAt.congr_deriv ?_
    push_cast
    linear_combination -hu1 x
  · have e1 : HasDerivAt (fun y => u (y + l)) (deriv u (x + l)) x :=
      (du (x + l)).hasDerivAt.comp_add_const x l
    have e2 : HasDerivAt (fun y => u (y + l))
        (Complex.exp (Complex.I * (ξ * l : ℝ)) * deriv u x) x := by
      have : (fun y => u (y + l)) = fun y => Complex.exp (Complex.I * (ξ * l : ℝ)) * u y :=
        funext hu2
      rw [this]
      exact (du x).hasDerivAt.const_mul _
    exact e1.unique e2

lemma bloch_of_ode {V : ℝ → ℝ} {l ξ E : ℝ} {u u1 : ℝ → ℂ} (hV : Continuous V)
    (h1 : ∀ x, HasDerivAt u (u1 x) x) (h2 : ∀ x, HasDerivAt u1 (((V x - E : ℝ) : ℂ) * u x) x)
    (h3 : ∀ x, u (x + l) = Complex.exp (Complex.I * (ξ * l : ℝ)) * u x) :
    u ∈ blochSpace V l ξ E := by
  have d1 : deriv u = u1 := funext fun x => (h1 x).deriv
  have d2 : deriv u1 = fun x => ((V x - E : ℝ) : ℂ) * u x := funext fun x => (h2 x).deriv
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  refine ⟨?_, fun x => ?_, h3⟩
  · have : ContDiff ℝ (1 + 1) u := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
      rw [d1, contDiff_one_iff_deriv]
      refine ⟨fun x => (h2 x).differentiableAt, ?_⟩
      rw [d2]
      fun_prop
    simpa [one_add_one_eq_two] using this
  · rw [d1, d2]; push_cast; ring

/-- energy in the band, parametrised by an angle -/
noncomputable def en (m y : ℝ) : ℝ := m + (1 - m) * Real.sin y ^ 2
/-- square root of the spectral polynomial -/
noncomputable def rt (m y : ℝ) : ℝ := Real.sqrt (en m y) * ((1 - m) * (Real.sin y * Real.cos y))
/-- phase gained over a period -/
noncomputable def qq (m l : ℝ) (s : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..l, rt m y / (en m y - m * s x ^ 2)

lemma gen_cancel (d X W N : ℝ) (hX : X ≠ 0) (hW : W ≠ 0) :
    (d + X / W * (N / X)) * W = d * W + N := by
  rw [add_mul]; congr 1; field_simp

lemma sincos_pos {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin y ∧ 0 < Real.cos y :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩⟩

lemma en_bounds {m y : ℝ} (h0 : 0 < m) (h1 : m < 1) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    m < en m y ∧ en m y < 1 := by
  obtain ⟨a, b⟩ := sincos_pos hy
  have := Real.sin_sq_add_cos_sq y
  have h2 : 0 < 1 - m := by linarith
  constructor
  · unfold en; have := mul_pos h2 (pow_pos a 2); linarith
  · unfold en; have := mul_pos h2 (pow_pos b 2); nlinarith

lemma rt_pos {m y : ℝ} (h0 : 0 < m) (h1 : m < 1) (hy : y ∈ Ioo 0 (Real.pi / 2)) : 0 < rt m y := by
  obtain ⟨a, b⟩ := sincos_pos hy
  have h2 : 0 < 1 - m := by linarith
  have := (en_bounds h0 h1 hy).1
  have := Real.sqrt_pos.2 (h0.trans this)
  unfold rt; positivity

lemma rt_sq {m y : ℝ} (h0 : 0 < m) (h1 : m < 1) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    rt m y ^ 2 = en m y * (1 - en m y) * (en m y - m) := by
  have := (en_bounds h0 h1 hy).1
  unfold rt
  rw [mul_pow, Real.sq_sqrt (h0.trans this).le]
  unfold en
  have := Real.sin_sq_add_cos_sq y
  have e : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith
  rw [mul_pow, mul_pow, e]; ring

lemma en_surj {m e : ℝ} (h0 : m < e) (h1 : e < 1) : ∃ y ∈ Ioo 0 (Real.pi / 2), en m y = e := by
  have h2 : 0 < 1 - m := by linarith
  have p : 0 < (e - m) / (1 - m) := div_pos (by linarith) h2
  have p1 : (e - m) / (1 - m) < 1 := (div_lt_one h2).2 (by linarith)
  have q : 0 < Real.sqrt ((e - m) / (1 - m)) := Real.sqrt_pos.2 p
  have q1 : Real.sqrt ((e - m) / (1 - m)) < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using p1)
  refine ⟨Real.arcsin (Real.sqrt ((e - m) / (1 - m))), ⟨Real.arcsin_pos.2 q, Real.arcsin_lt_pi_div_two.2 q1⟩, ?_⟩
  unfold en
  rw [Real.sin_arcsin (by linarith) q1.le, Real.sq_sqrt p.le]
  field_simp; ring

lemma en_deriv (m y : ℝ) :
    HasDerivAt (en m) (2 * (1 - m) * (Real.sin y * Real.cos y)) y := by
  have := (((Real.hasDerivAt_sin y).pow 2).const_mul (1 - m)).const_add m
  refine (show HasDerivAt (en m) _ y from this).congr_deriv ?_
  push_cast; ring

lemma rt_deriv {m y : ℝ} (h0 : 0 < m) (h1 : m < 1) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (rt m) ((-3 * en m y ^ 2 + 2 * (1 + m) * en m y - m) / Real.sqrt (en m y)) y := by
  have he := h0.trans (en_bounds h0 h1 hy).1
  have h3 := (en_deriv m y).sqrt he.ne'
  have h4 := ((Real.hasDerivAt_sin y).mul (Real.hasDerivAt_cos y)).const_mul (1 - m)
  have h5 := h3.mul h4
  refine (show HasDerivAt (rt m) _ y from h5).congr_deriv ?_
  have hs := Real.sqrt_pos.2 he
  have hs2 := Real.sq_sqrt he.le
  simp only [Pi.mul_apply]
  rw [eq_div_iff hs.ne']
  have e : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  have h6 : 2 * (1 - m) * (Real.sin y * Real.cos y) / (2 * Real.sqrt (en m y)) * Real.sqrt (en m y)
      = (1 - m) * (Real.sin y * Real.cos y) := by field_simp
  calc _ = (2 * (1 - m) * (Real.sin y * Real.cos y) / (2 * Real.sqrt (en m y)) * Real.sqrt (en m y))
        * ((1 - m) * (Real.sin y * Real.cos y))
        + Real.sqrt (en m y) ^ 2 * ((1 - m) * (Real.cos y ^ 2 - Real.sin y ^ 2)) := by ring
    _ = _ := by
      rw [h6, hs2, e]
      have e2 : (1 - m) * (Real.sin y * Real.cos y) * ((1 - m) * (Real.sin y * Real.cos y))
        = (1 - m) ^ 2 * Real.sin y ^ 2 * Real.cos y ^ 2 := by ring
      rw [e2, e]; unfold en; ring

section
variable {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A)
include h

lemma wpos {e : ℝ} (he : m < e) (x : ℝ) : 0 < e - m * s x ^ 2 := by linarith [(h.ms2 x).2]

lemma H_deriv {e : ℝ} (he : m < e) :
    HasDerivAt (fun e => ∫ x in (0 : ℝ)..l, 1 / (e - m * s x ^ 2))
      (∫ x in (0 : ℝ)..l, -1 / (e - m * s x ^ 2) ^ 2) e := by
  have cs := h.cs
  have hδ : 0 < (e - m) / 2 := by linarith
  have hw : ∀ e' ∈ Ioi ((e + m) / 2), ∀ x, (e - m) / 2 < e' - m * s x ^ 2 := by
    intro e' he' x
    have := (h.ms2 x).2
    have := mem_Ioi.1 he'
    linarith
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun e x => 1 / (e - m * s x ^ 2)) (F' := fun e x => -1 / (e - m * s x ^ 2) ^ 2)
    (bound := fun _ => 1 / ((e - m) / 2) ^ 2) (s := Ioi ((e + m) / 2))
    (Ioi_mem_nhds (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun e' => Measurable.aestronglyMeasurable ?_
    have := cs.measurable
    fun_prop
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.div (by fun_prop) fun x => (wpos h he x).ne'
  · refine Measurable.aestronglyMeasurable ?_
    have := cs.measurable
    fun_prop
  · refine ae_of_all _ fun x _ e' he' => ?_
    have h1 := hw e' he' x
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity [hδ.trans h1])]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδ.le h1.le 2)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun x _ e' he' => ?_
    have h1 := hδ.trans (hw e' he' x)
    have h2 := ((hasDerivAt_id e').sub_const (m * s x ^ 2)).inv h1.ne'
    simp only [one_div]
    exact h2

lemma H_id {e : ℝ} (he : m < e) :
    (∫ x in (0 : ℝ)..l, ((-3 * e ^ 2 + 2 * (1 + m) * e - m) / (e - m * s x ^ 2)
      - 2 * (e * (1 - e) * (e - m)) / (e - m * s x ^ 2) ^ 2 + (e - m * s x ^ 2))) = 0 := by
  have cs := h.cs
  have hd : ∀ x, HasDerivAt (fun x => m * (s x * c x * d x) / (e - m * s x ^ 2))
      ((-3 * e ^ 2 + 2 * (1 + m) * e - m) / (e - m * s x ^ 2)
      - 2 * (e * (1 - e) * (e - m)) / (e - m * s x ^ 2) ^ 2 + (e - m * s x ^ 2)) x := by
    intro x
    have w := wpos h he x
    have h1 := ((((h.hs x).mul (h.hc x)).mul (h.hd x)).const_mul m).div
      ((((h.hs x).pow 2).const_mul m).const_sub e) w.ne'
    refine HasDerivAt.congr_deriv h1 ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    have ec : c x ^ 2 = 1 - s x ^ 2 := by linarith [h.sc x]
    have ed := h.dd x
    rw [div_sub_div _ _ w.ne' (pow_ne_zero 2 w.ne'), div_add' _ _ _ (mul_ne_zero w.ne' (pow_ne_zero 2 w.ne')),
      div_eq_div_iff (pow_ne_zero 2 w.ne') (mul_ne_zero w.ne' (pow_ne_zero 2 w.ne'))]
    push_cast
    have k1 : m * ((c x * d x * c x + s x * -(s x * d x)) * d x + s x * c x * -(m * s x * c x))
      = m * (1 - 2 * (1 + m) * s x ^ 2 + 3 * m * s x ^ 4) := by
      have : (c x * d x * c x + s x * -(s x * d x)) * d x + s x * c x * -(m * s x * c x)
        = c x ^ 2 * d x ^ 2 - s x ^ 2 * d x ^ 2 - m * s x ^ 2 * c x ^ 2 := by ring
      rw [this, ec, ed]; ring
    have k2 : m * (s x * c x * d x) * -(m * (2 * s x ^ (2 - 1) * (c x * d x)))
      = - 2 * m ^ 2 * s x ^ 2 * (1 - s x ^ 2) * (1 - m * s x ^ 2) := by
      have : m * (s x * c x * d x) * -(m * (2 * s x ^ (2 - 1) * (c x * d x)))
        = - 2 * m ^ 2 * s x ^ 2 * c x ^ 2 * d x ^ 2 := by norm_num; ring
      rw [this, ec, ed]
    rw [k1, k2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · have e1 := h.sp 0
    have e2 := h.cp 0
    rw [zero_add] at e1 e2
    simp [e1, h.s0]
  · refine Continuous.intervalIntegrable ?_ _ _
    have w : ∀ x, e - m * s x ^ 2 ≠ 0 := fun x => (wpos h he x).ne'
    have w2 : ∀ x, (e - m * s x ^ 2) ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (w x)
    exact ((continuous_const.div (by fun_prop) w).sub (continuous_const.div (by fun_prop) w2)).add
      (by fun_prop)

lemma qq_deriv {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (qq m l s)
      (-(∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2)) / Real.sqrt (en m y)) y := by
  have cs := h.cs
  obtain ⟨he, he1⟩ := en_bounds h.hm0 h.hm1 hy
  have e0 := h.hm0.trans he
  have hq : qq m l s = fun y => rt m y * ∫ x in (0 : ℝ)..l, 1 / (en m y - m * s x ^ 2) := by
    funext y
    unfold qq
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; ring
  rw [hq]
  have hH := (H_deriv h he).comp y (en_deriv m y)
  refine ((rt_deriv h.hm0 h.hm1 hy).mul hH).congr_deriv ?_
  have hid := H_id h he
  have w : ∀ x, en m y - m * s x ^ 2 ≠ 0 := fun x => (wpos h he x).ne'
  have w2 : ∀ x, (en m y - m * s x ^ 2) ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (w x)
  have i1 : IntervalIntegrable (fun x => 1 / (en m y - m * s x ^ 2)) volume 0 l :=
    (continuous_const.div (by fun_prop) w).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => -1 / (en m y - m * s x ^ 2) ^ 2) volume 0 l :=
    (continuous_const.div (by fun_prop) w2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => en m y - m * s x ^ 2) volume 0 l :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hid2 : (-3 * en m y ^ 2 + 2 * (1 + m) * en m y - m) *
      (∫ x in (0 : ℝ)..l, 1 / (en m y - m * s x ^ 2))
      + 2 * (en m y * (1 - en m y) * (en m y - m)) *
      (∫ x in (0 : ℝ)..l, -1 / (en m y - m * s x ^ 2) ^ 2)
      + (∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2)) = 0 := by
    refine Eq.trans ?_ hid
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      ← intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) i3]
    congr 1; funext x; ring
  have hs := Real.sqrt_pos.2 e0
  have hr2 := rt_sq h.hm0 h.hm1 hy
  have hr3 : rt m y * (2 * (1 - m) * (Real.sin y * Real.cos y)) =
      2 * (en m y * (1 - en m y) * (en m y - m)) / Real.sqrt (en m y) := by
    rw [eq_div_iff hs.ne', ← hr2]; unfold rt; ring
  simp only [Function.comp]
  set I1 := ∫ x in (0 : ℝ)..l, 1 / (en m y - m * s x ^ 2)
  set I2 := ∫ x in (0 : ℝ)..l, -1 / (en m y - m * s x ^ 2) ^ 2
  set I3 := ∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2)
  calc _ = (-3 * en m y ^ 2 + 2 * (1 + m) * en m y - m) / Real.sqrt (en m y) * I1
      + (rt m y * (2 * (1 - m) * (Real.sin y * Real.cos y))) * I2 := by ring
    _ = _ := by
      rw [hr3, eq_div_iff hs.ne']
      field_simp
      linear_combination hid2

lemma I3_pos {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    0 < ∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2) := by
  have cs := h.cs
  refine intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x => wpos h (en_bounds h.hm0 h.hm1 hy).1 x) h.hl

lemma qq_anti : StrictAntiOn (qq m l s) (Ioo 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun y hy => (qq_deriv h hy).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ioo] at hy
  rw [(qq_deriv h hy).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (I3_pos h hy))
    (Real.sqrt_pos.2 (h.hm0.trans (en_bounds h.hm0 h.hm1 hy).1))

lemma kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 - b ^ 2 = m) :
    ∫ x in (0 : ℝ)..l, a * b * d x / (a ^ 2 - m * s x ^ 2) = Real.pi := by
  have cs := h.cs
  have ccd := h.cd
  have hD : ∀ x, 0 < a * c x ^ 2 + b * s x ^ 2 := by
    intro x
    rcases le_total a b with hh | hh
    · nlinarith [h.sc x, sq_nonneg (c x), sq_nonneg (s x), mul_nonneg (sub_nonneg.2 hh) (sq_nonneg (s x))]
    · nlinarith [h.sc x, sq_nonneg (c x), sq_nonneg (s x), mul_nonneg (sub_nonneg.2 hh) (sq_nonneg (c x))]
  have hw : ∀ x, a ^ 2 - m * s x ^ 2 = a ^ 2 * c x ^ 2 + b ^ 2 * s x ^ 2 := by
    intro x; rw [← hab]; linear_combination (-a ^ 2) * h.sc x
  have hwp : ∀ x, 0 < a ^ 2 - m * s x ^ 2 := fun x => wpos h (by nlinarith) x
  have hd : ∀ x, HasDerivAt
      (fun x => A x + Real.arctan ((b - a) * (s x * c x) / (a * c x ^ 2 + b * s x ^ 2)))
      (a * b * d x / (a ^ 2 - m * s x ^ 2)) x := by
    intro x
    have h1 := (((h.hs x).mul (h.hc x)).const_mul (b - a)).div
      ((((h.hc x).pow 2).const_mul a).add (((h.hs x).pow 2).const_mul b)) (hD x).ne'
    have h2 := (h.hA x).add h1.arctan
    refine HasDerivAt.congr_deriv h2 ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.div_apply]
    have D0 := (hD x).ne'
    have W0 := hwp x
    have key : (a * c x ^ 2 + b * s x ^ 2) ^ 2 + ((b - a) * (s x * c x)) ^ 2 = a ^ 2 - m * s x ^ 2 := by
      rw [hw]; linear_combination (a ^ 2 * c x ^ 2 + b ^ 2 * s x ^ 2) * h.sc x
    have e1 : 1 / (1 + ((b - a) * (s x * c x) / (a * c x ^ 2 + b * s x ^ 2)) ^ 2)
      = (a * c x ^ 2 + b * s x ^ 2) ^ 2 / (a ^ 2 - m * s x ^ 2) := by
      rw [← key]; field_simp
    rw [e1, eq_div_iff W0.ne']
    push_cast
    have D2 := pow_ne_zero 2 D0
    have e2 : ∀ N : ℝ, (d x + (a * c x ^ 2 + b * s x ^ 2) ^ 2 / (a ^ 2 - m * s x ^ 2) *
      (N / (a * c x ^ 2 + b * s x ^ 2) ^ 2)) * (a ^ 2 - m * s x ^ 2) = d x * (a ^ 2 - m * s x ^ 2) + N := by
      intro N; exact gen_cancel _ _ _ _ D2 W0.ne'
    rw [e2, hw]
    have e3 : c x ^ 2 = 1 - s x ^ 2 := by linarith [h.sc x]
    norm_num
    have e4 : ∀ p q : ℝ, (b - a) * (c x * d x * c x + -(s x * (s x * d x))) * p - (b - a) * (s x * c x) * q
      = (b - a) * d x * (c x ^ 2 - s x ^ 2) * p - (b - a) * (s x * c x) * q := by intro p q; ring
    rw [e4]
    have e5 : (b - a) * (s x * c x) * (-(a * (2 * c x * (s x * d x))) + b * (2 * s x * (c x * d x)))
      = 2 * (b - a) ^ 2 * d x * s x ^ 2 * c x ^ 2 := by ring
    rw [e5, e3]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · have e1 := h.sp 0
    rw [zero_add] at e1
    simp [e1, h.s0, h.Al]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.div (by fun_prop) (by fun_prop) fun x => (hwp x).ne'

lemma qq_bounds {y : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    0 < qq m l s y ∧ qq m l s y < Real.pi ∧ Real.pi - l * Real.sin y ≤ qq m l s y ∧
      qq m l s y ≤ l * (Real.cos y / Real.sin y) := by
  have cs := h.cs
  have ccd := h.cd
  obtain ⟨he, he1⟩ := en_bounds h.hm0 h.hm1 hy
  obtain ⟨hsin, hcos⟩ := sincos_pos hy
  have e0 := h.hm0.trans he
  have hr := rt_pos h.hm0 h.hm1 hy
  have w := fun x => wpos h he x
  have hm : 0 < 1 - m := by linarith [h.hm1]
  set κ := Real.sqrt (1 - m) with hκ
  have κ0 : 0 < κ := Real.sqrt_pos.2 hm
  have κ2 : κ ^ 2 = 1 - m := Real.sq_sqrt hm.le
  set a := Real.sqrt (en m y) with ha
  have a0 : 0 < a := Real.sqrt_pos.2 e0
  have a2 : a ^ 2 = en m y := Real.sq_sqrt e0.le
  have a1 : a ≤ 1 := by nlinarith
  have hb : 0 < κ * Real.sin y := by positivity
  have hker := kernel h a0 hb (by rw [a2, mul_pow, κ2]; unfold en; ring)
  simp only [a2] at hker
  have hrt : rt m y = a * (κ * Real.sin y) * (κ * Real.cos y) := by
    unfold rt; rw [← κ2]; ring
  have iq : Continuous fun x => rt m y / (en m y - m * s x ^ 2) :=
    continuous_const.div (by fun_prop) fun x => (w x).ne'
  have ik : Continuous fun x => a * (κ * Real.sin y) * d x / (en m y - m * s x ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => (w x).ne'
  have hdκ : ∀ x, κ ≤ d x := by
    intro x
    have := (h.ms2 x).2
    have := h.dd x
    nlinarith [h.dpos x]
  have hc1 : Real.cos y < 1 := by nlinarith [Real.sin_sq_add_cos_sq y]
  have hlt : ∀ x, rt m y / (en m y - m * s x ^ 2) < a * (κ * Real.sin y) * d x / (en m y - m * s x ^ 2) := by
    intro x
    rw [hrt]
    refine (div_lt_div_iff_of_pos_right (w x)).2 (mul_lt_mul_of_pos_left ?_ (by positivity))
    exact lt_of_lt_of_le (by nlinarith) (hdκ x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact intervalIntegral.intervalIntegral_pos_of_pos (iq.intervalIntegrable _ _)
      (fun x => div_pos hr (w x)) h.hl
  · rw [← hker]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt h.hl iq.continuousOn
      ik.continuousOn (fun x _ => (hlt x).le) ⟨0, ⟨le_rfl, h.hl.le⟩, hlt 0⟩
  · have : Real.pi - qq m l s y ≤ ∫ x in (0 : ℝ)..l, Real.sin y := by
      rw [← hker]; unfold qq
      rw [← intervalIntegral.integral_sub (ik.intervalIntegrable _ _) (iq.intervalIntegrable _ _)]
      refine intervalIntegral.integral_mono_on h.hl.le ((ik.sub iq).intervalIntegrable _ _)
        intervalIntegrable_const fun x _ => ?_
      rw [← sub_div, div_le_iff₀ (w x), hrt]
      have f1 : en m y - m * s x ^ 2 = (d x - κ * Real.cos y) * (d x + κ * Real.cos y) := by
        have := h.dd x
        have := Real.sin_sq_add_cos_sq y
        have e7 : (d x - κ * Real.cos y) * (d x + κ * Real.cos y) = d x ^ 2 - κ ^ 2 * Real.cos y ^ 2 := by ring
        rw [e7, h.dd x, κ2]; unfold en; linear_combination (1 - m) * this
      have f2 : 0 ≤ d x - κ * Real.cos y := by
        have := hdκ x; nlinarith
      have f3 : κ ≤ d x + κ * Real.cos y := by
        have := hdκ x; have := mul_pos κ0 hcos; linarith
      rw [f1]
      calc a * (κ * Real.sin y) * d x - a * (κ * Real.sin y) * (κ * Real.cos y)
          = a * (Real.sin y * (d x - κ * Real.cos y) * κ) := by ring
        _ ≤ 1 * (Real.sin y * (d x - κ * Real.cos y) * κ) :=
          mul_le_mul_of_nonneg_right a1 (by positivity)
        _ ≤ 1 * (Real.sin y * (d x - κ * Real.cos y) * (d x + κ * Real.cos y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f3 (by positivity)) zero_le_one
        _ = _ := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    linarith
  · have : qq m l s y ≤ ∫ x in (0 : ℝ)..l, Real.cos y / Real.sin y := by
      unfold qq
      refine intervalIntegral.integral_mono_on h.hl.le (iq.intervalIntegrable _ _)
        intervalIntegrable_const fun x _ => ?_
      rw [div_le_div_iff₀ (w x) hsin]
      have g1 : (1 - m) * Real.sin y ^ 2 ≤ en m y - m * s x ^ 2 := by
        have := (h.ms2 x).2; unfold en; linarith
      calc rt m y * Real.sin y = a * (Real.cos y * ((1 - m) * Real.sin y ^ 2)) := by unfold rt; ring
        _ ≤ 1 * (Real.cos y * ((1 - m) * Real.sin y ^ 2)) := mul_le_mul_of_nonneg_right a1 (by positivity)
        _ ≤ 1 * (Real.cos y * (en m y - m * s x ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hcos.le) zero_le_one
        _ = _ := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this

lemma qq_image : qq m l s '' Ioo 0 (Real.pi / 2) = Ioo 0 Real.pi := by
  have hp := Real.pi_pos
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(qq_bounds h hy).1, (qq_bounds h hy).2.1⟩
  · rintro t ⟨ht0, ht1⟩
    have n1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (Real.pi / 2) := Ioo_mem_nhdsGT (by linarith)
    have n2 : ∀ᶠ y in 𝓝[<] (Real.pi / 2), y ∈ Ioo 0 (Real.pi / 2) := Ioo_mem_nhdsLT (by linarith)
    have t1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), l * Real.sin y < Real.pi - t := by
      have : ContinuousAt (fun y => l * Real.sin y) 0 := by fun_prop
      refine (this.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
      simp only [Real.sin_zero, mul_zero]; linarith
    have t2 : ∀ᶠ y in 𝓝[<] (Real.pi / 2), l * (Real.cos y / Real.sin y) < t := by
      have : ContinuousAt (fun y => l * (Real.cos y / Real.sin y)) (Real.pi / 2) :=
        continuousAt_const.mul (Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt (by simp))
      refine (this.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
      simpa using ht0
    obtain ⟨y1, hy1, k1⟩ := (n1.and t1).exists
    obtain ⟨y2, hy2, k2⟩ := (n2.and t2).exists
    refine isPreconnected_Ioo.intermediate_value hy2 hy1
      (fun y hy => (qq_deriv h hy).continuousAt.continuousWithinAt) ⟨?_, ?_⟩
    · exact (lt_of_le_of_lt (qq_bounds h hy2).2.2.2 k2).le
    · linarith [(qq_bounds h hy1).2.2.1]
end

lemma expinj {a b : ℝ} (hab : |a - b| < 2 * Real.pi)
    (he : Complex.exp (Complex.I * (a : ℝ)) = Complex.exp (Complex.I * (b : ℝ))) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : a = b + n * (2 * Real.pi) := by
    have : (Complex.I) * (a : ℂ) = Complex.I * ((b + n * (2 * Real.pi) : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero this
  have h2 : a - b = n * (2 * Real.pi) := by linarith
  rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h3 : |(n : ℝ)| < 1 := by
    have := Real.two_pi_pos
    by_contra hh
    push Not at hh
    nlinarith
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h1, h4]; simp

section
variable {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A)
include h

/-- The data of the explicit Bloch waves of energy `-e` in the band. -/
lemma band {e r : ℝ} (he : m < e) (hr : 0 < r) (hr2 : r ^ 2 = e * (1 - e) * (e - m)) :
    ∃ w T : ℝ → ℝ, (∀ x, 0 < w x) ∧ (∀ x, w x ^ 2 * (e - m * s x ^ 2) = 1) ∧
      (∀ x, HasDerivAt w (m * (s x * c x * d x) / (e - m * s x ^ 2) * w x) x) ∧
      (∀ x, HasDerivAt T (r / (e - m * s x ^ 2)) x) ∧
      (∀ x, w (x + l) = w x) ∧
      (∀ x, T (x + l) = T x + ∫ x in (0 : ℝ)..l, r / (e - m * s x ^ 2)) := by
  have cs := h.cs
  have hw : ∀ x, 0 < e - m * s x ^ 2 := fun x => by linarith [(h.ms2 x).2]
  have hcont : Continuous fun x => r / (e - m * s x ^ 2) :=
    continuous_const.div (by fun_prop) fun x => (hw x).ne'
  have hT : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, r / (e - m * s t ^ 2)) (r / (e - m * s x ^ 2)) x :=
    fun x => intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  refine ⟨fun x => (Real.sqrt (e - m * s x ^ 2))⁻¹, _, fun x => inv_pos.2 (Real.sqrt_pos.2 (hw x)),
    fun x => ?_, fun x => ?_, hT, fun x => by simp only [h.sp, neg_sq], fun x => ?_⟩
  · simp only
    rw [inv_pow, Real.sq_sqrt (hw x).le, inv_mul_cancel₀ (hw x).ne']
  · have h1 := ((((h.hs x).pow 2).const_mul m).const_sub e).sqrt (hw x).ne'
    have h2 := h1.inv (Real.sqrt_pos.2 (hw x)).ne'
    refine HasDerivAt.congr_deriv h2 ?_
    have hs := Real.sqrt_pos.2 (hw x)
    have hs2 := Real.sq_sqrt (hw x).le
    simp only [Pi.pow_apply]
    rw [hs2]
    push_cast
    have := (hw x).ne'
    field_simp
  · have hper : Function.Periodic (fun x => r / (e - m * s x ^ 2)) l := by
      intro x; simp only [h.sp, neg_sq]
    have := hper.intervalIntegral_add_eq 0 x
    simp only [zero_add] at this
    rw [this, intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]

lemma lam_cont : Continuous fun x => 2 * m * s x ^ 2 - 1 - m := by
  have := h.cs; fun_prop

lemma band_rank {e r ξ : ℝ} (he : m < e) (hr : 0 < r) (hr2 : r ^ 2 = e * (1 - e) * (e - m))
    (q : ℝ) (hqd : q = ∫ x in (0 : ℝ)..l, r / (e - m * s x ^ 2)) (hq0 : 0 < q) (hq1 : q < Real.pi)
    (hξ0 : 0 < |ξ| * l) (hξ1 : |ξ| * l < Real.pi) :
    Module.finrank ℂ (blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (-e)) =
      if |ξ| * l = q then 1 else 0 := by
  obtain ⟨w, T, w0, w2, dw, dT, wp, Tp⟩ := band h he hr hr2
  rw [← hqd] at Tp
  have hP : ∀ x, 0 < e - m * s x ^ 2 := fun x => by linarith [(h.ms2 x).2]
  have hPc : ∀ x, ((e : ℂ) - m * (s x : ℂ) ^ 2) ≠ 0 := fun x => by exact_mod_cast (hP x).ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have sc' : ∀ x, (s x : ℂ) ^ 2 + (c x : ℂ) ^ 2 = 1 := fun x => by exact_mod_cast h.sc x
  have dd' : ∀ x, (d x : ℂ) ^ 2 = 1 - m * (s x : ℂ) ^ 2 := fun x => by exact_mod_cast h.dd x
  have hr2' : (r : ℂ) ^ 2 = e * (1 - e) * (e - m) := by exact_mod_cast hr2
  have K2 : ∀ (σ : ℂ) x, σ ^ 2 = 1 → ((e : ℂ) - m * (s x : ℂ) ^ 2) ^ 2 * (2 * m * (s x : ℂ) ^ 2 - 1 - m + e)
      + ((e : ℂ) - m * (s x : ℂ) ^ 2) * (m * (((c x : ℂ) * d x * c x + s x * (-((s x : ℂ) * d x))) * d x
        + (s x : ℂ) * c x * (-(m * (s x : ℂ) * c x))))
      + (m * ((s x : ℂ) * c x * d x)) ^ 2 + σ ^ 2 * (r : ℂ) ^ 2 = 0 := by
    intro σ x hσ
    linear_combination (((e : ℂ) - m * (s x : ℂ) ^ 2) * m * ((d x : ℂ) ^ 2 - m * (s x : ℂ) ^ 2)
        + m ^ 2 * (s x : ℂ) ^ 2 * (d x : ℂ) ^ 2) * sc' x
      + (((e : ℂ) - m * (s x : ℂ) ^ 2) * m * (1 - 2 * (s x : ℂ) ^ 2)
        + m ^ 2 * (s x : ℂ) ^ 2 * (1 - (s x : ℂ) ^ 2)) * dd' x + (r : ℂ) ^ 2 * hσ + hr2'
  -- first integrals
  have first : ∀ u ∈ blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (-e), ∀ σ : ℝ, σ ^ 2 = 1 →
      ∃ u1 : ℝ → ℂ, (∀ x, HasDerivAt u (u1 x) x) ∧ ∃ K : ℂ,
        (∀ x, (((e : ℂ) - m * (s x : ℂ) ^ 2) * u1 x + m * ((s x : ℂ) * c x * d x) * u x
          + σ * Complex.I * r * u x) * w x = K * Complex.exp (Complex.I * ((σ * T x : ℝ) : ℂ))) ∧
        (K ≠ 0 → Complex.exp (Complex.I * ((ξ * l : ℝ) : ℂ)) = Complex.exp (Complex.I * ((σ * q : ℝ) : ℂ))) := by
    intro u hu σ hσ
    obtain ⟨u1, h1, h2, h3, h4⟩ := bloch_ode hu
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    let F : ℝ → ℂ := fun x => (((e : ℂ) - m * (s x : ℂ) ^ 2) * u1 x + m * ((s x : ℂ) * c x * d x) * u x
          + σ * Complex.I * r * u x) * w x * Complex.exp (Complex.I * (-(σ * T x) : ℝ))
    have hF : ∀ x, HasDerivAt F 0 x := by
      intro x
      have es := (h.hs x).ofReal_comp
      have ec := (h.hc x).ofReal_comp
      have ed := (h.hd x).ofReal_comp
      have ew := (dw x).ofReal_comp
      have eT := ((((dT x).const_mul σ).neg).ofReal_comp.const_mul Complex.I).cexp
      have a1 := (((es.pow 2).const_mul (m : ℂ)).const_sub (e : ℂ)).mul (h2 x)
      have a2 := (((es.mul ec).mul ed).const_mul (m : ℂ)).mul (h1 x)
      have a3 := (h1 x).const_mul (σ * Complex.I * r : ℂ)
      have := ((((a1.add a2).add a3).mul ew).mul eT)
      refine (show HasDerivAt F _ x from this).congr_deriv ?_
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      generalize Complex.exp (Complex.I * (-(σ * T x) : ℝ)) = X
      push_cast
      have p := mul_inv_cancel₀ (hPc x)
      have k2 := K2 σ x hσ'
      have i2 := Complex.I_sq
      simp only [div_eq_mul_inv]
      generalize ((e : ℂ) - m * (s x : ℂ) ^ 2)⁻¹ = iP at p ⊢
      have key : (-(m * (2 * (s x : ℂ) * (c x * d x))) * u1 x
          + ((e : ℂ) - m * (s x : ℂ) ^ 2) * ((2 * m * (s x : ℂ) ^ 2 - 1 - m + e) * u x)
          + (m * (((c x : ℂ) * d x * c x + s x * (-((s x : ℂ) * d x))) * d x
            + (s x : ℂ) * c x * (-(m * (s x : ℂ) * c x))) * u x + m * ((s x : ℂ) * c x * d x) * u1 x)
          + σ * Complex.I * r * u1 x) * ((e : ℂ) - m * (s x : ℂ) ^ 2)
          = (((e : ℂ) - m * (s x : ℂ) ^ 2) * u1 x + m * ((s x : ℂ) * c x * d x) * u x
            + σ * Complex.I * r * u x) * (-(m * ((s x : ℂ) * c x * d x)) + σ * Complex.I * r) := by
        linear_combination u x * k2 - u x * (σ : ℂ) ^ 2 * (r : ℂ) ^ 2 * i2
      linear_combination (w x : ℂ) * X * iP * key - (w x : ℂ) * X *
        (-(m * (2 * (s x : ℂ) * (c x * d x))) * u1 x
          + ((e : ℂ) - m * (s x : ℂ) ^ 2) * ((2 * m * (s x : ℂ) ^ 2 - 1 - m + e) * u x)
          + (m * (((c x : ℂ) * d x * c x + s x * (-((s x : ℂ) * d x))) * d x
            + (s x : ℂ) * c x * (-(m * (s x : ℂ) * c x))) * u x + m * ((s x : ℂ) * c x * d x) * u1 x)
          + σ * Complex.I * r * u1 x) * p
    have hc : ∀ x, F x = F 0 := fun x => const_of_deriv_zero hF x 0
    refine ⟨u1, h1, F 0, fun x => ?_, fun hK => ?_⟩
    · rw [← hc x]
      simp only [F]
      rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      have : Complex.I * ((-(σ * T x) : ℝ) : ℂ) + Complex.I * ((σ * T x : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, mul_one]
    · have e1 : F (0 + l) * Complex.exp (Complex.I * ((σ * q : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((ξ * l : ℝ) : ℂ)) * F 0 := by
        simp only [F, h3, h4, h.sp, h.cp, h.dp, wp, Tp]
        have : Complex.exp (Complex.I * ((-(σ * (T 0 + q)) : ℝ) : ℂ)) * Complex.exp (Complex.I * ((σ * q : ℝ) : ℂ))
          = Complex.exp (Complex.I * ((-(σ * T 0) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_assoc, this]
        push_cast
        ring
      rw [hc] at e1
      have : F 0 * (Complex.exp (Complex.I * ((σ * q : ℝ) : ℂ)) - Complex.exp (Complex.I * ((ξ * l : ℝ) : ℂ))) = 0 := by
        linear_combination e1
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hK)).symm
  -- which sign
  have hl := h.hl
  have hξlt : |ξ * l| < Real.pi := by rw [abs_mul, abs_of_pos hl]; exact hξ1
  have sgn : ∀ σ : ℝ, σ ^ 2 = 1 →
      Complex.exp (Complex.I * ((ξ * l : ℝ) : ℂ)) = Complex.exp (Complex.I * ((σ * q : ℝ) : ℂ)) → ξ * l = σ * q := by
    intro σ hσ hh
    refine expinj ?_ hh
    have : |σ * q| < Real.pi := by
      rw [abs_mul, abs_of_pos hq0]
      have : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ]; norm_num
      rw [this, one_mul]; exact hq1
    rw [abs_lt] at *
    constructor <;> linarith
  have recon : ∀ u ∈ blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (-e), ∃ Kp Km : ℂ,
      (∀ x, 2 * Complex.I * r * u x * w x = Kp * Complex.exp (Complex.I * ((1 * T x : ℝ) : ℂ))
        - Km * Complex.exp (Complex.I * ((-1 * T x : ℝ) : ℂ))) ∧ (Kp ≠ 0 → ξ * l = 1 * q) ∧
        (Km ≠ 0 → ξ * l = -1 * q) := by
    intro u hu
    obtain ⟨u1, h1, Kp, k1, k2⟩ := first u hu 1 (by norm_num)
    obtain ⟨u1', h1', Km, k1', k2'⟩ := first u hu (-1) (by norm_num)
    have hu1 : u1' = u1 := funext fun x => (h1' x).unique (h1 x)
    subst hu1
    refine ⟨Kp, Km, fun x => ?_, fun hh => sgn 1 (by norm_num) (k2 hh), fun hh => sgn (-1) (by norm_num) (k2' hh)⟩
    rw [← k1, ← k1']; push_cast; ring
  have wc : ∀ x, (w x : ℂ) ≠ 0 := fun x => by exact_mod_cast (w0 x).ne'
  split_ifs with hcase
  · -- one-dimensional
    obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ξ * l = σ * q := by
      rcases le_total 0 ξ with hh | hh
      · exact ⟨1, by norm_num, by rw [← hcase, abs_of_nonneg hh, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [← hcase, abs_of_nonpos hh]; ring⟩
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    let ψ : ℝ → ℂ := fun x => (w x : ℂ)⁻¹ * Complex.exp (Complex.I * ((σ * T x : ℝ) : ℂ))
    have hψ : ψ ∈ blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (-e) := by
      have d1 : ∀ x, HasDerivAt ψ ((-(m * ((s x : ℂ) * c x * d x)) + σ * Complex.I * r) /
          ((e : ℂ) - m * (s x : ℂ) ^ 2) * ψ x) x := by
        intro x
        have ew := (dw x).ofReal_comp.inv (wc x)
        have eT := (((dT x).const_mul σ).ofReal_comp.const_mul Complex.I).cexp
        refine (show HasDerivAt ψ _ x from ew.mul eT).congr_deriv ?_
        simp only [ψ, Pi.inv_apply]
        generalize Complex.exp (Complex.I * ((σ * T x : ℝ) : ℂ)) = X
        have p := hPc x
        have p2 := wc x
        push_cast
        field_simp
      refine bloch_of_ode (lam_cont h) d1 (fun x => ?_) (fun x => ?_)
      · have es := (h.hs x).ofReal_comp
        have ec := (h.hc x).ofReal_comp
        have ed := (h.hd x).ofReal_comp
        have a1 := (((((es.mul ec).mul ed).const_mul (m : ℂ)).neg.add_const (σ * Complex.I * r : ℂ)).div
          (((es.pow 2).const_mul (m : ℂ)).const_sub (e : ℂ)) (hPc x)).mul (d1 x)
        refine HasDerivAt.congr_deriv a1 ?_
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.div_apply]
        generalize ψ x = X
        have p := mul_inv_cancel₀ (hPc x)
        have k2 := K2 σ x hσ'
        have i2 := Complex.I_sq
        push_cast
        simp only [div_eq_mul_inv, ← inv_pow]
        generalize ((e : ℂ) - m * (s x : ℂ) ^ 2)⁻¹ = iP at p ⊢
        linear_combination (-X * iP ^ 2) * k2 + X * iP ^ 2 * (σ : ℂ) ^ 2 * (r : ℂ) ^ 2 * i2
          + X * (2 * m * (s x : ℂ) ^ 2 - 1 - m + e) *
            (((e : ℂ) - m * (s x : ℂ) ^ 2) * iP + 1) * p
      · simp only [ψ, wp, Tp]
        rw [hσ2]
        have : Complex.exp (Complex.I * ((σ * (T x + q) : ℝ) : ℂ)) = Complex.exp (Complex.I * ((σ * q : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((σ * T x : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
    have hspan : blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (-e) = Submodule.span ℂ {ψ} := by
      apply le_antisymm
      · intro u hu
        rw [Submodule.mem_span_singleton]
        obtain ⟨Kp, Km, k, kp, km⟩ := recon u hu
        have hne : ξ * l ≠ 0 := by
          intro h0; rw [h0] at hσ2
          rcases mul_eq_zero.1 hσ2.symm with h1 | h1
          · rw [h1] at hσ; norm_num at hσ
          · exact hq0.ne' h1
        have hσc : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 (by rw [← pow_two]; exact hσ)
        have hi : (2 * Complex.I * r : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hrc
        rcases hσc with rfl | rfl
        · have hz : Km = 0 := by
            by_contra hh
            have := km hh
            linarith
          refine ⟨Kp / (2 * Complex.I * r), funext fun x => ?_⟩
          have k' := k x
          rw [hz] at k'
          have p2 := wc x
          simp only [ψ, Pi.smul_apply, smul_eq_mul]
          generalize Complex.exp (Complex.I * ((1 * T x : ℝ) : ℂ)) = X at k' ⊢
          rw [div_mul_eq_mul_div, div_eq_iff hi, ← mul_assoc, mul_right_comm, mul_inv_eq_iff_eq_mul₀ p2]
          linear_combination -k'
        · have hz : Kp = 0 := by
            by_contra hh
            have := kp hh
            linarith
          refine ⟨-Km / (2 * Complex.I * r), funext fun x => ?_⟩
          have k' := k x
          rw [hz] at k'
          have p2 := wc x
          simp only [ψ, Pi.smul_apply, smul_eq_mul]
          generalize Complex.exp (Complex.I * ((-1 * T x : ℝ) : ℂ)) = X at k' ⊢
          rw [div_mul_eq_mul_div, div_eq_iff hi, ← mul_assoc, mul_right_comm, mul_inv_eq_iff_eq_mul₀ p2]
          linear_combination -k'
      · rw [Submodule.span_singleton_le_iff_mem]; exact hψ
    rw [hspan]
    refine finrank_span_singleton fun h0 => ?_
    have := congrFun h0 0
    simp only [ψ, Pi.zero_apply] at this
    exact (mul_ne_zero (inv_ne_zero (wc 0)) (Complex.exp_ne_zero _)) this
  · have : blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (-e) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      obtain ⟨Kp, Km, k, kp, km⟩ := recon u hu
      have e1 : Kp = 0 := by
        by_contra hh
        have := kp hh
        apply hcase
        have h2 : |ξ * l| = |1 * q| := by rw [this]
        rwa [abs_mul, abs_of_pos hl, one_mul, abs_of_pos hq0] at h2
      have e2 : Km = 0 := by
        by_contra hh
        have := km hh
        apply hcase
        have h2 : |ξ * l| = |-1 * q| := by rw [this]
        rwa [abs_mul, abs_of_pos hl, neg_one_mul, abs_neg, abs_of_pos hq0] at h2
      funext x
      have := k x
      rw [e1, e2] at this
      have h3 : (2 * Complex.I * r * w x) * u x = 0 := by linear_combination this
      exact (mul_eq_zero.1 h3).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hrc) (wc x))
    rw [this, finrank_bot]
end

lemma angle_int (m C : ℝ) : ∫ y in (0 : ℝ)..(Real.pi / 2), en m y * (en m y - C)
    = Real.pi / 16 * (3 * m ^ 2 + 2 * m + 3) - C * (Real.pi / 4 * (1 + m)) := by
  have hd : ∀ y, HasDerivAt (fun y => (m ^ 2 + m * (1 - m) + 3 / 8 * (1 - m) ^ 2 - C * (1 + m) / 2) * y
      - (m * (1 - m) + 3 / 8 * (1 - m) ^ 2 - C * (1 - m) / 2) * (Real.sin y * Real.cos y)
      - (1 - m) ^ 2 / 4 * (Real.sin y ^ 3 * Real.cos y)) (en m y * (en m y - C)) y := by
    intro y
    have h1 := ((Real.hasDerivAt_sin y).mul (Real.hasDerivAt_cos y))
    have h2 := (((Real.hasDerivAt_sin y).pow 3).mul (Real.hasDerivAt_cos y))
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id y).const_mul
      (m ^ 2 + m * (1 - m) + 3 / 8 * (1 - m) ^ 2 - C * (1 + m) / 2)).sub
      (h1.const_mul (m * (1 - m) + 3 / 8 * (1 - m) ^ 2 - C * (1 - m) / 2))).sub
      (h2.const_mul ((1 - m) ^ 2 / 4))) ?_
    simp only [Pi.pow_apply]
    push_cast
    have e : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have e1 : Real.cos y * Real.cos y + Real.sin y * -Real.sin y = 1 - 2 * Real.sin y ^ 2 := by
      linear_combination e
    have e2 : 3 * Real.sin y ^ (3 - 1) * Real.cos y * Real.cos y + Real.sin y ^ 3 * -Real.sin y
        = 3 * Real.sin y ^ 2 - 4 * Real.sin y ^ 4 := by
      norm_num; linear_combination 3 * Real.sin y ^ 2 * e
    rw [e1, e2]; unfold en; ring
  have cen : Continuous (en m) := by unfold en; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

section
variable {m l : ℝ} {s c d A : ℝ → ℝ} (h : Ell m l s c d A)
include h

lemma fibre_sum {y ξ : ℝ} (hy : y ∈ Ioo 0 (Real.pi / 2)) (hξ : |ξ| * l = qq m l s y) :
    ∑' E : Set.Iio (0 : ℝ),
        (Module.finrank ℂ (blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (E : ℝ)) : ℝ≥0∞)
          * ENNReal.ofReal (|(E : ℝ)| ^ (3 / 2 : ℝ)) = ENNReal.ofReal (en m y ^ (3 / 2 : ℝ)) := by
  obtain ⟨he, he1⟩ := en_bounds h.hm0 h.hm1 hy
  have e0 := h.hm0.trans he
  obtain ⟨hq0, hq1, -, -⟩ := qq_bounds h hy
  have hξ0 : 0 < |ξ| * l := by rw [hξ]; exact hq0
  have hξ1 : |ξ| * l < Real.pi := by rw [hξ]; exact hq1
  rw [tsum_eq_single (⟨-en m y, by simpa using e0⟩ : Set.Iio (0 : ℝ))]
  · simp only
    rw [band_rank h he (rt_pos h.hm0 h.hm1 hy) (rt_sq h.hm0 h.hm1 hy) (qq m l s y) rfl hq0 hq1 hξ0 hξ1,
      if_pos hξ, abs_neg, abs_of_pos e0]
    simp
  · rintro ⟨E, hE⟩ hne
    have hE' : E < 0 := hE
    have hne' : E ≠ -en m y := fun hh => hne (Subtype.ext hh)
    have hz : Module.finrank ℂ (blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ E) = 0 := by
      by_cases hb : m < -E ∧ -E < 1
      · obtain ⟨y', hy', hey⟩ := en_surj hb.1 hb.2
        obtain ⟨hq0', hq1', -, -⟩ := qq_bounds h hy'
        have hEe : E = -en m y' := by rw [hey]; ring
        rw [hEe, band_rank h (en_bounds h.hm0 h.hm1 hy').1 (rt_pos h.hm0 h.hm1 hy')
          (rt_sq h.hm0 h.hm1 hy') (qq m l s y') rfl hq0' hq1' hξ0 hξ1, if_neg]
        intro hh
        have : y = y' := (qq_anti h).injOn hy hy' (by rw [← hξ, hh])
        exact hne' (by rw [hEe, this])
      · have hR : E * (E + 1) * (E + m) ≤ 0 := by
          have hm1 := h.hm1
          by_cases h1 : m < -E
          · have h2 : 1 ≤ -E := by by_contra hh; exact hb ⟨h1, not_le.1 hh⟩
            have : 0 ≤ E * (E + 1) := by nlinarith
            nlinarith
          · have : 0 ≤ E + m := by linarith
            have : E * (E + 1) ≤ 0 := by nlinarith
            nlinarith
        have : blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ E = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro u hu
          obtain ⟨u1, h1, h2, h3, h4⟩ := bloch_ode hu
          refine funext (gap h E hE' hR _ ?_ ?_ u u1 h1 h2 h3 h4)
          · intro hh
            rw [← Complex.exp_nat_mul] at hh
            have h5 : Complex.exp (Complex.I * ((2 * (ξ * l) : ℝ) : ℂ)) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by
              rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← hh]
              congr 1; push_cast; ring
            have hab : |ξ * l| = |ξ| * l := by rw [abs_mul, abs_of_pos h.hl]
            have h6 := expinj (by rw [sub_zero, abs_mul, hab, abs_two]; linarith) h5
            have h7 : ξ * l = 0 := by linarith
            rw [← hab, h7, abs_zero] at hξ0
            exact lt_irrefl _ hξ0
          · rw [← Complex.exp_conj, ← Complex.exp_add]
            simp
        rw [this, finrank_bot]
    simp only
    rw [hz]; simp

lemma half_zone (σ : ℝ) (hσ : |σ| = 1) :
    ∫⁻ ξ in (fun y => σ * qq m l s y / l) '' Ioo 0 (Real.pi / 2),
      ∑' E : Set.Iio (0 : ℝ),
        (Module.finrank ℂ (blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (E : ℝ)) : ℝ≥0∞)
          * ENNReal.ofReal (|(E : ℝ)| ^ (3 / 2 : ℝ))
      = ENNReal.ofReal (∫ y in (0 : ℝ)..(Real.pi / 2),
          en m y * (l⁻¹ * ∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2))) := by
  have hl := h.hl
  have hσ0 : σ ≠ 0 := by intro hh; rw [hh] at hσ; simp at hσ
  have cs := h.cs
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun y hy => (((qq_deriv h hy).const_mul σ).div_const l).hasDerivWithinAt)]
  · have hI : ∀ y, (∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2)) = en m y * l - ∫ x in (0 : ℝ)..l, m * s x ^ 2 := by
      intro y
      rw [intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [mul_comm]
    have cen : Continuous (en m) := by unfold en; fun_prop
    have hcont : Continuous fun y => en m y * (l⁻¹ * ∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2)) := by
      simp only [hI]; fun_prop
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have e0 := h.hm0.trans (en_bounds h.hm0 h.hm1 hy).1
      have hI3 := I3_pos h hy
      have hs := Real.sqrt_pos.2 e0
      rw [fibre_sum h hy (by rw [abs_div, abs_mul, hσ, abs_of_pos hl, abs_of_pos (qq_bounds h hy).1]; field_simp),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      rw [abs_div, abs_mul, hσ, abs_div, abs_neg, abs_of_pos hI3, abs_of_pos hs, abs_of_pos hl]
      have : en m y ^ (3 / 2 : ℝ) = en m y * Real.sqrt (en m y) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add e0, Real.rpow_one]
      rw [this]
      field_simp
    · exact (hcont.integrableOn_Icc (a := 0) (b := Real.pi / 2)).mono_set Ioo_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_)
      have e0 := h.hm0.trans (en_bounds h.hm0 h.hm1 hy).1
      have hI3 := I3_pos h hy
      simp only [Pi.zero_apply]; positivity
  · intro y hy y' hy' hh
    refine (qq_anti h).injOn hy hy' ?_
    simp only at hh
    have := (div_left_inj' hl.ne').1 hh
    exact mul_left_cancel₀ hσ0 this

lemma zone : ∫⁻ ξ in Ioc (-(Real.pi / l)) (Real.pi / l),
      ∑' E : Set.Iio (0 : ℝ),
        (Module.finrank ℂ (blochSpace (fun x => 2 * m * s x ^ 2 - 1 - m) l ξ (E : ℝ)) : ℝ≥0∞)
          * ENNReal.ofReal (|(E : ℝ)| ^ (3 / 2 : ℝ))
      = 2 * ENNReal.ofReal (∫ y in (0 : ℝ)..(Real.pi / 2),
          en m y * (l⁻¹ * ∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2))) := by
  have hl := h.hl
  have hp : 0 < Real.pi / l := div_pos Real.pi_pos hl
  have i1 : (fun y => 1 * qq m l s y / l) '' Ioo 0 (Real.pi / 2) = Ioo 0 (Real.pi / l) := by
    have : (fun y => 1 * qq m l s y / l) = (fun t => t / l) ∘ qq m l s := by funext y; simp
    rw [this, image_comp, qq_image h]
    ext t; constructor
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact ⟨div_pos hz hl, (div_lt_div_iff_of_pos_right hl).2 hz1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨t * l, ⟨mul_pos h1 hl, (lt_div_iff₀ hl).1 h2⟩, by field_simp⟩
  have i2 : (fun y => -1 * qq m l s y / l) '' Ioo 0 (Real.pi / 2) = Ioo (-(Real.pi / l)) 0 := by
    have : (fun y => -1 * qq m l s y / l) = (fun t => -t) ∘ (fun y => 1 * qq m l s y / l) := by
      funext y; simp; ring
    rw [this, image_comp, i1]
    simp
  have h1 := half_zone h 1 (by simp)
  have h2 := half_zone h (-1) (by simp)
  rw [i1] at h1
  rw [i2] at h2
  rw [← Ioc_union_Ioc_eq_Ioc (show -(Real.pi / l) ≤ 0 by linarith) hp.le,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    setLIntegral_congr (Ioo_ae_eq_Ioc (a := -(Real.pi / l)) (b := (0 : ℝ))).symm,
    setLIntegral_congr (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := Real.pi / l)).symm, h1, h2, two_mul]

lemma sn_moments : (∫ x in (0 : ℝ)..l, (1 - 2 * (1 + m) * s x ^ 2 + 3 * m * s x ^ 4)) = 0 := by
  have cs := h.cs
  have hd : ∀ x, HasDerivAt (fun x => s x * c x * d x) (1 - 2 * (1 + m) * s x ^ 2 + 3 * m * s x ^ 4) x := by
    intro x
    refine HasDerivAt.congr_deriv (((h.hs x).mul (h.hc x)).mul (h.hd x)) ?_
    simp only [Pi.mul_apply]
    have : (c x * d x * c x + s x * -(s x * d x)) * d x + s x * c x * -(m * s x * c x)
        = c x ^ 2 * d x ^ 2 - s x ^ 2 * d x ^ 2 - m * s x ^ 2 * c x ^ 2 := by ring
    rw [this, h.dd x, show c x ^ 2 = 1 - s x ^ 2 by linarith [h.sc x]]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 := h.sp 0
  rw [zero_add] at e1
  simp [e1, h.s0]

theorem trace_eq : traceVol (3 / 2) l (fun x => 2 * m * s x ^ 2 - 1 - m) =
    ENNReal.ofReal (3 / 16 * meanNegPart (3 / 2) l (fun x => 2 * m * s x ^ 2 - 1 - m)) := by
  have hl := h.hl
  have cs := h.cs
  have hp := Real.pi_pos
  unfold traceVol meanNegPart
  rw [zone h]
  have hI : ∀ y, l⁻¹ * (∫ x in (0 : ℝ)..l, (en m y - m * s x ^ 2))
      = en m y - l⁻¹ * (m * ∫ x in (0 : ℝ)..l, s x ^ 2) := by
    intro y
    rw [intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  simp only [hI]
  rw [angle_int, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hV : ∀ x, (max 0 (-(2 * m * s x ^ 2 - 1 - m))) ^ ((3 : ℝ) / 2 + 1 / 2)
      = 4 * m ^ 2 * s x ^ 4 - 4 * m * (1 + m) * s x ^ 2 + (1 + m) ^ 2 := by
    intro x
    have h1 := (h.ms2 x).2
    have h2 := h.hm1
    rw [show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, max_eq_right (by nlinarith)]
    ring
  simp only [hV]
  have j2 : IntervalIntegrable (fun x => s x ^ 2) volume 0 l := Continuous.intervalIntegrable (by fun_prop) _ _
  have j4 : IntervalIntegrable (fun x => s x ^ 4) volume 0 l := Continuous.intervalIntegrable (by fun_prop) _ _
  have mo := sn_moments h
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (j2.const_mul _)) (j4.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const (j2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at mo
  rw [intervalIntegral.integral_add ((j4.const_mul _).sub (j2.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (j4.const_mul _) (j2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  set a2 := ∫ x in (0 : ℝ)..l, s x ^ 2
  set a4 := ∫ x in (0 : ℝ)..l, s x ^ 4
  have hl' := hl.ne'
  have hp' := hp.ne'
  field_simp
  linear_combination (-16 * m) * mo
end

section
variable {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
include hk0 hk1

lemma rad_pos (t : ℝ) : 0 < 1 - k ^ 2 * Real.sin t ^ 2 := by
  have h1 := Real.sin_sq_le_one t
  have h2 : k ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (Real.sin t), sq_nonneg k]

lemma int_cont : Continuous fun t => 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2) :=
  continuous_const.div (by fun_prop) fun t => (Real.sqrt_pos.2 (rad_pos hk0 hk1 t)).ne'

lemma F_deriv (x : ℝ) : HasDerivAt (ellipticF k) (1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)) x :=
  intervalIntegral.integral_hasDerivAt_right ((int_cont hk0 hk1).intervalIntegrable _ _)
    ((int_cont hk0 hk1).stronglyMeasurableAtFilter _ _) (int_cont hk0 hk1).continuousAt

lemma F_mono : StrictMono (ellipticF k) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(F_deriv hk0 hk1 x).deriv]
  exact div_pos one_pos (Real.sqrt_pos.2 (rad_pos hk0 hk1 x))

lemma F_growth (x y : ℝ) (hxy : x ≤ y) : y - x ≤ ellipticF k y - ellipticF k x := by
  have : Monotone fun t => ellipticF k t - t := by
    refine monotone_of_deriv_nonneg (fun t => ((F_deriv hk0 hk1 t).sub (hasDerivAt_id t)).differentiableAt) fun t => ?_
    have hd : HasDerivAt (fun t => ellipticF k t - t) (1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2) - 1) t :=
      (F_deriv hk0 hk1 t).sub (hasDerivAt_id t)
    rw [hd.deriv, sub_nonneg,
      le_div_iff₀ (Real.sqrt_pos.2 (rad_pos hk0 hk1 t)), one_mul, Real.sqrt_le_iff]
    have := mul_nonneg (sq_nonneg k) (sq_nonneg (Real.sin t))
    exact ⟨zero_le_one, by linarith⟩
  have := this hxy
  simp only at this
  linarith

lemma F_zero : ellipticF k 0 = 0 := by unfold ellipticF; simp

lemma F_surj : Function.Surjective (ellipticF k) := by
  have hc : Continuous (ellipticF k) := continuous_iff_continuousAt.2 fun x => (F_deriv hk0 hk1 x).continuousAt
  have h0 := F_zero hk0 hk1
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have := F_growth hk0 hk1 0 x hx
    simp only [id]; linarith
  · refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have := F_growth hk0 hk1 x 0 hx
    simp only [id]; linarith

lemma F_add_pi (x : ℝ) : ellipticF k (x + Real.pi) = ellipticF k x + 2 * ellipticK k := by
  have hc := int_cont hk0 hk1
  have hper : Function.Periodic (fun t => 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)) Real.pi := by
    intro t; simp only [Real.sin_add_pi, neg_sq]
  have h1 := hper.intervalIntegral_add_eq 0 x
  rw [zero_add] at h1
  have h2 : ∫ t in (0 : ℝ)..Real.pi, 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2) = 2 * ellipticK k := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (Real.pi / 2))
      (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun t => 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)) Real.pi
    simp only [Real.sin_pi_sub, sub_zero] at h3
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h3
    rw [← h3]; unfold ellipticK ellipticF; ring
  unfold ellipticF at *
  rw [← h2, h1, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]

lemma F_am (x : ℝ) : ellipticF k (jacobiAm k x) = x := Function.invFun_eq (F_surj hk0 hk1 x)

lemma am_F (x : ℝ) : jacobiAm k (ellipticF k x) = x :=
  Function.leftInverse_invFun (F_mono hk0 hk1).injective x

lemma am_zero : jacobiAm k 0 = 0 := by
  have := am_F hk0 hk1 0
  rwa [F_zero hk0 hk1] at this

lemma am_add (x : ℝ) : jacobiAm k (x + 2 * ellipticK k) = jacobiAm k x + Real.pi := by
  rw [← am_F hk0 hk1 (jacobiAm k x + Real.pi), F_add_pi hk0 hk1, F_am hk0 hk1]

lemma K_pos : 0 < ellipticK k := by
  have := F_mono hk0 hk1 (show (0 : ℝ) < Real.pi / 2 by positivity)
  rwa [F_zero hk0 hk1] at this

lemma am_cont : Continuous (jacobiAm k) := by
  have hm : StrictMono (jacobiAm k) := by
    intro x y hxy
    rw [← (F_mono hk0 hk1).lt_iff_lt, F_am hk0 hk1, F_am hk0 hk1]; exact hxy
  exact hm.monotone.continuous_of_surjective fun x => ⟨_, am_F hk0 hk1 x⟩

lemma am_deriv (x : ℝ) :
    HasDerivAt (jacobiAm k) (Real.sqrt (1 - k ^ 2 * Real.sin (jacobiAm k x) ^ 2)) x := by
  have h1 := Real.sqrt_pos.2 (rad_pos hk0 hk1 (jacobiAm k x))
  have := HasDerivAt.of_local_left_inverse (am_cont hk0 hk1).continuousAt (F_deriv hk0 hk1 (jacobiAm k x))
    (one_div_pos.2 h1).ne' (Eventually.of_forall (F_am hk0 hk1))
  simpa using this

lemma ell : Ell (k ^ 2) (2 * ellipticK k) (jacobiSn k) (fun x => Real.cos (jacobiAm k x))
    (fun x => Real.sqrt (1 - k ^ 2 * Real.sin (jacobiAm k x) ^ 2)) (jacobiAm k) where
  hm0 := by positivity
  hm1 := by nlinarith
  hl := by have := K_pos hk0 hk1; positivity
  hs x := (am_deriv hk0 hk1 x).sin
  hc x := by
    refine (am_deriv hk0 hk1 x).cos.congr_deriv ?_
    unfold jacobiSn; ring
  hd x := by
    have hp := rad_pos hk0 hk1 (jacobiAm k x)
    have h1 := (((((am_deriv hk0 hk1 x).sin).pow 2).const_mul (k ^ 2)).const_sub 1).sqrt hp.ne'
    refine HasDerivAt.congr_deriv h1 ?_
    have hs := (Real.sqrt_pos.2 hp).ne'
    unfold jacobiSn
    simp only [Pi.pow_apply]
    push_cast
    field_simp
  hA x := am_deriv hk0 hk1 x
  sc x := Real.sin_sq_add_cos_sq _
  dd x := Real.sq_sqrt (rad_pos hk0 hk1 _).le
  dpos x := Real.sqrt_pos.2 (rad_pos hk0 hk1 _)
  s0 := by unfold jacobiSn; rw [am_zero hk0 hk1, Real.sin_zero]
  sp x := by unfold jacobiSn; rw [am_add hk0 hk1, Real.sin_add_pi]
  cp x := by rw [am_add hk0 hk1, Real.cos_add_pi]
  dp x := by rw [am_add hk0 hk1, Real.sin_add_pi, neg_sq]
  Al := by rw [← zero_add (2 * ellipticK k), am_add hk0 hk1]

lemma min_period (p : ℝ) (hp : 0 < p) (hper : Function.Periodic (lamePotential k) p) : 2 * ellipticK k ≤ p := by
  have h1 := hper 0
  rw [zero_add] at h1
  unfold lamePotential at h1
  have h2 : jacobiSn k 0 = 0 := (ell hk0 hk1).s0
  rw [h2] at h1
  have h3 : k ^ 2 * jacobiSn k p ^ 2 = 0 := by linarith
  have h4 : jacobiSn k p = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (by positivity)
    · exact pow_eq_zero_iff (by norm_num) |>.1 h
  unfold jacobiSn at h4
  by_contra hlt
  push Not at hlt
  have hmono : StrictMono (jacobiAm k) := by
    intro x y hxy
    rw [← (F_mono hk0 hk1).lt_iff_lt, F_am hk0 hk1, F_am hk0 hk1]; exact hxy
  have a1 := hmono hp
  have a2 := hmono hlt
  rw [am_zero hk0 hk1] at a1
  rw [← zero_add (2 * ellipticK k), am_add hk0 hk1, am_zero hk0 hk1, zero_add] at a2
  exact (Real.sin_pos_of_pos_of_lt_pi a1 a2).ne' h4
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981_c2.main := by
  intro k hk0 hk1
  have h := ell hk0 hk1
  refine ⟨h.hl, fun x => ?_, min_period hk0 hk1, ?_⟩
  · unfold lamePotential; rw [h.sp, neg_sq]
  · have e : lamePotential k = fun x => 2 * k ^ 2 * jacobiSn k x ^ 2 - 1 - k ^ 2 := rfl
    rw [e]
    exact trace_eq h
