import OMAStatements.S_arxiv_1811_05107_c2
import Mathlib

/-!
Proof of arxiv-1811.05107-c2. Source of the argument: N. Do and M. Karev, Towards the topological
recursion for double Hurwitz numbers, https://arxiv.org/abs/1811.05107, Sections 2.2 and 3.2.

The cut-and-join recursion gives differential equations in `s` for the generating functions; in the
coordinates `x_i = z_i exp (-s P(z_i))` they integrate to closed formulas for `F_{0,1}`, `F_{0,2}` and
`F_{0,3}`. The formula for `F_{0,3}` is expanded in simple poles at the branch points, and the residue
in the topological recursion is computed from the second order Taylor data of the local involution.
-/

open OMA.S_arxiv_1811_05107_c2

namespace DK

/-! residue -/
section Res
open Filter Topology
lemma residue_eq_of_double_pole {f G : ℂ → ℂ} {a : ℂ} (hG : AnalyticAt ℂ G a)
    (h : ∀ᶠ z in 𝓝[≠] a, f z = ((z - a) ^ 2)⁻¹ * G z) : residue f a = deriv G a := by
  unfold residue
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff_ball.1 hG.eventually_analyticAt
  have : Set.Ioo (0 : ℝ) (min r1 r2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hr1 hr2)
  filter_upwards [this] with r hr
  have hr1' : r < r1 := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hr2' : r < r2 := lt_of_lt_of_le hr.2 (min_le_right _ _)
  have key := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (U := Metric.ball a r2) (c := a) (w₀ := a) (R := r) (f := G) Metric.isOpen_ball
    (Metric.closedBall_subset_ball hr2')
    (fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt) (Metric.mem_ball_self hr.1)
  rw [← key]
  rw [smul_eq_mul]
  congr 1
  apply circleIntegral.integral_congr hr.1.le
  intro z hz
  have hz' : dist z a = r := by simpa [Complex.dist_eq] using hz
  have hne : z ≠ a := by
    rintro rfl; simp at hz'; exact absurd hz' hr.1.ne
  simp only [smul_eq_mul]
  exact (h1 z (by rw [Metric.mem_ball, hz']; exact hr1') hne).symm

end Res

lemma P_zero {d : ℕ} (q : Fin d → ℂ) : (P q).eval 0 = 0 := by
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [zero_pow (by omega), mul_zero]

lemma deriv_xCurve {d : ℕ} (q : Fin d → ℂ) (s z : ℂ) :
    HasDerivAt (xCurve q s) ((branchPoly q s).eval z * Complex.exp (-s * (P q).eval z)) z := by
  unfold xCurve
  have h1 : HasDerivAt (fun z => -s * (P q).eval z) (-s * (Polynomial.derivative (P q)).eval z) z :=
    ((P q).hasDerivAt z).const_mul _
  have := (hasDerivAt_id z).mul h1.cexp
  refine this.congr_deriv ?_
  simp [branchPoly]
  ring

lemma xCurve_ne {d : ℕ} (q : Fin d → ℂ) (s : ℂ) {z : ℂ} (hz : z ≠ 0) : xCurve q s z ≠ 0 :=
  mul_ne_zero hz (Complex.exp_ne_zero _)

lemma omega01_eq {d : ℕ} (q : Fin d → ℂ) (s z : ℂ) :
    omega01 q s z = (P q).eval z * (branchPoly q s).eval z / z := by
  unfold omega01
  rw [(deriv_xCurve q s z).deriv, xCurve]
  have := Complex.exp_ne_zero (-s * (P q).eval z)
  by_cases hz : z = 0
  · simp [hz]
  · field_simp

section Local
open Filter Topology

lemma ev_ne {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ z in 𝓝[≠] a, f z = g z) : ∀ᶠ z in 𝓝 a, f z = g z :=
  (hf.frequently_eq_iff_eventually_eq hg).1 h.frequently

/-- division by `z - a` -/
lemma exists_div {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h0 : f a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ (∀ᶠ z in 𝓝 a, f z = (z - a) * g z) := by
  have : (1 : ℕ∞) ≤ analyticOrderAt f a := by
    rw [Order.one_le_iff_ne_zero, Ne, hf.analyticOrderAt_eq_zero]
    simpa using h0
  obtain ⟨g, hg, h⟩ := (natCast_le_analyticOrderAt hf (n := 1)).1 (by exact_mod_cast this)
  exact ⟨g, hg, by simpa using h⟩

lemma exists_div_data {f f' : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h0 : f a = 0)
    {c1 c2 : ℂ} (h1 : ∀ᶠ z in 𝓝 a, HasDerivAt f (f' z) z) (hc1 : f' a = c1)
    (h2 : HasDerivAt f' c2 a) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ (∀ᶠ z in 𝓝 a, f z = (z - a) * g z) ∧ g a = c1 ∧
      HasDerivAt g (c2 / 2) a := by
  obtain ⟨g, hg, h⟩ := exists_div hf h0
  have hd : ∀ᶠ z in 𝓝 a, f' z = g z + (z - a) * deriv g z := by
    filter_upwards [h.eventually_nhds, h1, hg.eventually_analyticAt] with z hz hz1 hz2
    have e : HasDerivAt (fun z => (z - a) * g z) (1 * g z + (z - a) * deriv g z) z :=
      ((hasDerivAt_id z).sub_const a).mul hz2.differentiableAt.hasDerivAt
    have := (e.congr_of_eventuallyEq hz).unique hz1
    rw [← this]; ring
  have ha : g a = c1 := by
    have := hd.self_of_nhds
    simp at this
    rw [← this, hc1]
  have hg' := hg.deriv
  have e2 : HasDerivAt (fun z => g z + (z - a) * deriv g z)
      (deriv g a + (1 * deriv g a + (a - a) * deriv (deriv g) a)) a :=
    hg.differentiableAt.hasDerivAt.add
      (((hasDerivAt_id a).sub_const a).mul hg'.differentiableAt.hasDerivAt)
  have e3 := (e2.congr_of_eventuallyEq hd).unique h2
  refine ⟨g, hg, h, ha, ?_⟩
  have : deriv g a = c2 / 2 := by rw [← e3]; ring
  rw [← this]
  exact hg.differentiableAt.hasDerivAt

lemma xCurve_analytic {d : ℕ} (q : Fin d → ℂ) (s a : ℂ) : AnalyticAt ℂ (xCurve q s) a := by
  have : Differentiable ℂ (xCurve q s) := fun z => (deriv_xCurve q s z).differentiableAt
  exact this.analyticAt a

lemma poly_analytic (p : Polynomial ℂ) (a : ℂ) : AnalyticAt ℂ (fun z => p.eval z) a :=
  (p.differentiable).analyticAt a

/-- A local involution at a simple branch point has derivative `-1`. -/
lemma sigma_deriv {d : ℕ} (q : Fin d → ℂ) (s a : ℂ) (σ : ℂ → ℂ)
    (hroot : (branchPoly q s).eval a = 0)
    (hsimple : (Polynomial.derivative (branchPoly q s)).eval a ≠ 0)
    (hσ : IsLocalInvolution q s a σ) : deriv σ a = -1 := by
  obtain ⟨hσa, hσ0, hσx, hσne⟩ := hσ
  set e : ℂ → ℂ := fun z => Complex.exp (-s * (P q).eval z) with he
  set Q := branchPoly q s with hQ
  -- x - x(a) = (z-a)^2 n
  have hxan := (xCurve_analytic q s a).sub (analyticAt_const (v := xCurve q s a))
  have hed : ∀ z, DifferentiableAt ℂ e z := fun z =>
    (((P q).differentiable z).const_mul (-s)).cexp
  have hd2 : HasDerivAt (fun z => Q.eval z * e z)
      ((Polynomial.derivative Q).eval a * e a) a := by
    have := (Q.hasDerivAt a).mul (hed a).hasDerivAt
    refine this.congr_deriv ?_
    rw [hroot]; ring
  obtain ⟨n1, hn1, hn1e, hn1a, hn1d⟩ := exists_div_data (f := fun z => xCurve q s z - xCurve q s a)
    (f' := fun z => Q.eval z * e z) hxan (by simp) (c1 := 0)
    (Eventually.of_forall fun z => (deriv_xCurve q s z).sub_const _) (by simp [hroot]) hd2
  obtain ⟨n, hn, hne⟩ := exists_div hn1 hn1a
  have hna : n a ≠ 0 := by
    have e1 : HasDerivAt (fun z => (z - a) * n z) (1 * n a + (a - a) * deriv n a) a :=
      ((hasDerivAt_id a).sub_const a).mul hn.differentiableAt.hasDerivAt
    have := (e1.congr_of_eventuallyEq hne).unique hn1d
    simp only [one_mul, sub_self, zero_mul, add_zero] at this
    rw [this]
    exact div_ne_zero (mul_ne_zero hsimple (Complex.exp_ne_zero _)) two_ne_zero
  -- square root
  set r : ℂ → ℂ := fun z => (n z / n a) ^ ((2 : ℕ) : ℂ)⁻¹ with hr
  have hra : AnalyticAt ℂ r a := by
    apply AnalyticAt.cpow (hn.div analyticAt_const hna) analyticAt_const
    simp [div_self hna, Complex.one_mem_slitPlane]
  have hr2 : ∀ z, r z ^ 2 = n z / n a := fun z => Complex.cpow_nat_inv_pow _ two_ne_zero
  have hra1 : r a = 1 := by simp [hr, div_self hna]
  set φ : ℂ → ℂ := fun z => (z - a) * r z with hφ
  have hφan : AnalyticAt ℂ φ a := (analyticAt_id.sub analyticAt_const).mul hra
  have hφd : HasDerivAt φ 1 a := by
    have := ((hasDerivAt_id a).sub_const a).mul hra.differentiableAt.hasDerivAt
    refine this.congr_deriv ?_
    simp [hra1]
  have hφ0 : φ a = 0 := by simp [hφ]
  have hφx : ∀ᶠ z in 𝓝 a, xCurve q s z - xCurve q s a = n a * φ z ^ 2 := by
    filter_upwards [hn1e, hne] with z h1 h2
    rw [h1, h2, hφ]
    simp only [mul_pow, hr2]
    field_simp
  have hσc : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσa.continuousAt.tendsto
    rwa [hσ0] at this
  have hφσ : AnalyticAt ℂ (fun z => φ (σ z)) a := by
    have : AnalyticAt ℂ φ (σ a) := by rw [hσ0]; exact hφan
    exact this.comp hσa
  have hmul : ∀ᶠ z in 𝓝 a, (φ (σ z) - φ z) * (φ (σ z) + φ z) = 0 := by
    filter_upwards [hφx, hσc.eventually hφx, hσx] with z h1 h2 h3
    have : n a * φ (σ z) ^ 2 = n a * φ z ^ 2 := by rw [← h1, ← h2, h3]
    have := mul_left_cancel₀ hna this
    linear_combination this
  have hφσd : HasDerivAt (fun z => φ (σ z)) (1 * deriv σ a) a := by
    have h1 : HasDerivAt φ 1 (σ a) := by rw [hσ0]; exact hφd
    exact h1.comp a hσa.differentiableAt.hasDerivAt
  rcases (hφσ.sub hφan).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply hσne
    have hs := hφan.hasStrictDerivAt
    rw [hφd.deriv] at hs
    have hl := (hs.hasStrictFDerivAt_equiv one_ne_zero).eventually_left_inverse
    filter_upwards [h, hl, hσc.eventually hl] with z h1 h2 h3
    have h1' : φ (σ z) = φ z := sub_eq_zero.1 h1
    rw [h1', h2] at h3
    exact h3.symm
  · have h' : ∀ᶠ z in 𝓝[≠] a, φ (σ z) + φ z = 0 := by
      filter_upwards [h, hmul.filter_mono nhdsWithin_le_nhds] with z h1 h2
      exact (mul_eq_zero.1 h2).resolve_left h1
    have h'' := ev_ne (hφσ.add hφan) analyticAt_const h'
    have := ((hφσd.add hφd).congr_of_eventuallyEq
      (h''.mono fun z hz => hz.symm)).unique (hasDerivAt_const a (0:ℂ))
    linear_combination this

/-- The residue of the topological recursion for `(0,3)` at a simple branch point. -/
lemma residue_formula {d : ℕ} (q : Fin d → ℂ) (s a : ℂ) (σ : ℂ → ℂ)
    (hroot : (branchPoly q s).eval a = 0)
    (hsimple : (Polynomial.derivative (branchPoly q s)).eval a ≠ 0)
    (hσ : IsLocalInvolution q s a σ) (z₁ z₂ z₃ : ℂ) (h1 : z₁ ≠ a) (h2 : z₂ ≠ a) (h3 : z₃ ≠ a) :
    residue (fun z => kernel q s σ z₁ z *
      (omega02 z z₂ * (omega02 (σ z) z₃ * deriv σ z) +
        omega02 z z₃ * (omega02 (σ z) z₂ * deriv σ z))) a =
      - (s * a ^ 2 / (Polynomial.derivative (branchPoly q s)).eval a) *
        (1 / (z₁ - a) ^ 2 * (1 / (z₂ - a) ^ 2) * (1 / (z₃ - a) ^ 2)) := by
  have hσ' := sigma_deriv q s a σ hroot hsimple hσ
  obtain ⟨hσa, hσ0, hσx, hσne⟩ := hσ
  set Q := branchPoly q s with hQ
  set g0 := (Polynomial.derivative Q).eval a with hg0
  have hsa : s * a * (Polynomial.derivative (P q)).eval a = 1 := by
    have : Q.eval a = 1 - s * a * (Polynomial.derivative (P q)).eval a := by
      simp [hQ, branchPoly]
    rw [this] at hroot
    linear_combination -hroot
  have ha : a ≠ 0 := by rintro rfl; simp at hsa
  have hs : s ≠ 0 := by rintro rfl; simp at hsa
  set p1 := (Polynomial.derivative (P q)).eval a with hp1
  have hp1' : p1 ≠ 0 := by intro h; rw [h] at hsa; simp at hsa
  have hσc : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσa.continuousAt.tendsto
    rwa [hσ0] at this
  have hσd : HasDerivAt σ (-1) a := by rw [← hσ']; exact hσa.differentiableAt.hasDerivAt
  have hσan := hσa.eventually_analyticAt
  set c := deriv (deriv σ) a with hc
  have hσd2 : HasDerivAt (deriv σ) c a := hσa.deriv.differentiableAt.hasDerivAt
  -- Q = (z - a) g
  obtain ⟨g, hg, hge, hga, hgd⟩ := exists_div_data (f := fun z => Q.eval z)
    (f' := fun z => (Polynomial.derivative Q).eval z) (poly_analytic Q a) hroot
    (c1 := g0) (Eventually.of_forall fun z => Q.hasDerivAt z) rfl
    ((Polynomial.derivative Q).hasDerivAt a)
  set g1 := (Polynomial.derivative (Polynomial.derivative Q)).eval a / 2 with hg1
  -- σ z - a = (z - a) τ
  obtain ⟨τ, hτ, hτe, hτa, hτd⟩ := exists_div_data (f := fun z => σ z - a) (f' := deriv σ)
    (hσa.sub analyticAt_const) (by simp [hσ0]) (c1 := -1)
    (hσan.mono fun z hz => hz.differentiableAt.hasDerivAt.sub_const a) hσ' hσd2
  -- P z - P (σ z) = (z - a) δ
  have hPσ : AnalyticAt ℂ (fun z => (P q).eval (σ z)) a := by
    have : AnalyticAt ℂ (fun z => (P q).eval z) (σ a) := poly_analytic _ _
    exact this.comp hσa
  have hP'σ : HasDerivAt (fun z => (Polynomial.derivative (P q)).eval (σ z) * deriv σ z)
      ((Polynomial.derivative (Polynomial.derivative (P q))).eval a * (-1) * (-1) + p1 * c) a := by
    have h1 : HasDerivAt (fun z => (Polynomial.derivative (P q)).eval z)
      ((Polynomial.derivative (Polynomial.derivative (P q))).eval a) (σ a) := by
      rw [hσ0]; exact Polynomial.hasDerivAt _ _
    have := (h1.comp a hσd).mul hσd2
    refine this.congr_deriv ?_
    simp [hσ0, hσ', hp1]
  obtain ⟨δ, hδ, hδe, hδa, hδd⟩ := exists_div_data
    (f := fun z => (P q).eval z - (P q).eval (σ z))
    (f' := fun z => (Polynomial.derivative (P q)).eval z -
      (Polynomial.derivative (P q)).eval (σ z) * deriv σ z)
    ((poly_analytic _ _).sub hPσ) (by simp [hσ0]) (c1 := 2 * p1)
    (by
      filter_upwards [hσan] with z hz
      exact ((P q).hasDerivAt z).sub
        (((P q).hasDerivAt (σ z)).comp z hz.differentiableAt.hasDerivAt))
    (by simp only [hσ0, hσ', ← hp1]; ring) (((Polynomial.derivative (P q)).hasDerivAt a).sub hP'σ)
  -- derivative of x ∘ σ = x
  have hxσ : ∀ᶠ z in 𝓝 a, Q.eval (σ z) / σ z * deriv σ z = Q.eval z / z := by
    filter_upwards [hσx.eventually_nhds, hσan, eventually_ne_nhds ha,
      hσc.eventually (eventually_ne_nhds ha), hσx] with z hz1 hz2 hz3 hz4 hz5
    have e1 := (deriv_xCurve q s (σ z)).comp z hz2.differentiableAt.hasDerivAt
    have e2 := (e1.congr_of_eventuallyEq (f₁ := xCurve q s)
      (hz1.mono fun w hw => hw.symm)).unique (deriv_xCurve q s z)
    have n1 := Complex.exp_ne_zero (-s * (P q).eval z)
    have n2 := Complex.exp_ne_zero (-s * (P q).eval (σ z))
    unfold xCurve at hz5
    have e3 : Q.eval (σ z) * deriv σ z * z * (σ z * Complex.exp (-s * (P q).eval (σ z)))=
        Q.eval z * σ z * (z * Complex.exp (-s * (P q).eval z)) := by
      linear_combination σ z * z * e2
    rw [hz5] at e3
    have e4 := mul_right_cancel₀ (mul_ne_zero hz3 n1) e3
    field_simp
    linear_combination e4
  -- m = g / z and the third order relation
  have hm : ∀ᶠ z in 𝓝 a, τ z * (g (σ z) / σ z) * deriv σ z = g z / z := by
    have hgσ : AnalyticAt ℂ (fun z => g (σ z)) a := by
      have : AnalyticAt ℂ g (σ a) := by rw [hσ0]; exact hg
      exact this.comp hσa
    apply ev_ne ((hτ.mul (hgσ.div hσa (by rw [hσ0]; exact ha))).mul hσa.deriv)
      (hg.div analyticAt_id ha)
    have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := eventually_mem_nhdsWithin
    filter_upwards [hne, hxσ.filter_mono nhdsWithin_le_nhds, hge.filter_mono nhdsWithin_le_nhds,
      (hσc.eventually hge).filter_mono nhdsWithin_le_nhds,
      hτe.filter_mono nhdsWithin_le_nhds] with z n0 e1 e2 e3 e4
    have n0' := sub_ne_zero.2 n0
    rw [e3, e2, e4] at e1
    apply mul_left_cancel₀ n0'
    simp only [Pi.mul_apply, Pi.div_apply, id]
    linear_combination e1
  have hrel : 4 * (g1 * a - g0) = -3 * c * g0 * a := by
    have hgσd : HasDerivAt (fun z => g (σ z)) (g1 * (-1)) a := by
      have : HasDerivAt g g1 (σ a) := by rw [hσ0]; exact hgd
      exact this.comp a hσd
    have L := (hτd.mul (hgσd.div hσd (by rw [hσ0]; exact ha))).mul hσd2
    have R := hgd.div (hasDerivAt_id a) ha
    have := (L.congr_of_eventuallyEq (hm.mono fun z hz => by simpa using hz.symm)).unique R
    simp only [Pi.mul_apply, Pi.div_apply, hσ0, hσ', hτa, hga, id] at this
    field_simp at this
    linear_combination -1 * this
  -- the residue
  have hg0' : g0 ≠ 0 := hsimple
  have n1 := sub_ne_zero.2 h1
  have n2 := sub_ne_zero.2 h2
  have n3 := sub_ne_zero.2 h3
  have n2' := sub_ne_zero.2 h2.symm
  have n3' := sub_ne_zero.2 h3.symm
  have hB2 : HasDerivAt (fun z => (z - z₂) ^ 2) (2 * (a - z₂)) a := by
    have := ((hasDerivAt_id a).sub_const z₂).pow 2
    refine this.congr_deriv ?_; simp
  have hB3 : HasDerivAt (fun z => (z - z₃) ^ 2) (2 * (a - z₃)) a := by
    have := ((hasDerivAt_id a).sub_const z₃).pow 2
    refine this.congr_deriv ?_; simp
  have hB2σ : HasDerivAt (fun z => (σ z - z₂) ^ 2) (-2 * (a - z₂)) a := by
    have := (hσd.sub_const z₂).pow 2
    refine this.congr_deriv ?_; simp [hσ0]
  have hB3σ : HasDerivAt (fun z => (σ z - z₃) ^ 2) (-2 * (a - z₃)) a := by
    have := (hσd.sub_const z₃).pow 2
    refine this.congr_deriv ?_; simp [hσ0]
  set N : ℂ → ℂ := fun z => z * deriv σ z * ((z - z₃) ^ 2 * (σ z - z₂) ^ 2 +
    (z - z₂) ^ 2 * (σ z - z₃) ^ 2) with hN
  set D : ℂ → ℂ := fun z => (z₁ - z) * (δ z * g z) * (((z - z₂) ^ 2 * (σ z - z₃) ^ 2) *
    ((z - z₃) ^ 2 * (σ z - z₂) ^ 2)) with hD
  have hDa : D a ≠ 0 := by
    simp only [hD, hσ0, hδa, hga]
    exact mul_ne_zero (mul_ne_zero n1 (mul_ne_zero (mul_ne_zero two_ne_zero hp1') hg0'))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n2') (pow_ne_zero _ n3'))
        (mul_ne_zero (pow_ne_zero _ n3') (pow_ne_zero _ n2')))
  have hzan : AnalyticAt ℂ (fun z : ℂ => z) a := analyticAt_id
  have hNan : AnalyticAt ℂ N a := by
    apply ((hzan.mul hσa.deriv)).mul
    exact (((hzan.sub analyticAt_const).pow 2).mul ((hσa.sub analyticAt_const).pow 2)).add
      (((hzan.sub analyticAt_const).pow 2).mul ((hσa.sub analyticAt_const).pow 2))
  have hDan : AnalyticAt ℂ D a := by
    apply ((analyticAt_const.sub hzan).mul (hδ.mul hg)).mul
    exact (((hzan.sub analyticAt_const).pow 2).mul ((hσa.sub analyticAt_const).pow 2)).mul
      (((hzan.sub analyticAt_const).pow 2).mul ((hσa.sub analyticAt_const).pow 2))
  have hNd := ((hasDerivAt_id a).mul hσd2).mul ((hB3.mul hB2σ).add (hB2.mul hB3σ))
  have hDd := (((hasDerivAt_id a).const_sub z₁).mul (hδd.mul hgd)).mul
    ((hB2.mul hB3σ).mul (hB3.mul hB2σ))
  rw [residue_eq_of_double_pole (G := fun z => N z / D z) (hNan.div hDan hDa)]
  · have hG := (hNd.div hDd hDa).deriv
    refine hG.trans ?_
    simp only [id, Pi.mul_apply, Pi.add_apply, hσ0, hσ', hδa, hga, one_mul]
    have hs' : s = 1 / (a * p1) := by field_simp; linear_combination hsa
    have hg1' : g1 = (4 * g0 - 3 * c * g0 * a) / (4 * a) := by
      field_simp; linear_combination hrel
    have n1' : a - z₁ ≠ 0 := sub_ne_zero.2 h1.symm
    rw [hs', hg1', show z₂ - a = -(a - z₂) by ring, show z₃ - a = -(a - z₃) by ring]
    generalize a - z₂ = u2 at *
    generalize a - z₃ = u3 at *
    generalize z₁ - a = u1 at *
    field_simp
    ring
  · have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := eventually_mem_nhdsWithin
    have t1 : ∀ᶠ z in 𝓝 a, z ≠ 0 := eventually_ne_nhds ha
    have t2 : ∀ᶠ z in 𝓝 a, D z ≠ 0 := hDan.continuousAt.eventually_ne hDa
    filter_upwards [hne, hxσ.filter_mono nhdsWithin_le_nhds, hge.filter_mono nhdsWithin_le_nhds,
      hδe.filter_mono nhdsWithin_le_nhds, t1.filter_mono nhdsWithin_le_nhds,
      t2.filter_mono nhdsWithin_le_nhds] with z n0 e1 e2 e3 e4 e5
    have n0' := sub_ne_zero.2 n0
    have e6 : omega01 q s z - omega01 q s (σ z) * deriv σ z = (z - a) ^ 2 * (δ z * g z) / z := by
      rw [omega01_eq, omega01_eq]
      have : (P q).eval (σ z) * Q.eval (σ z) / σ z * deriv σ z =
          (P q).eval (σ z) * (Q.eval z / z) := by rw [← e1]; ring
      rw [← hQ, this, e2]
      field_simp
      linear_combination g z * e3
    unfold kernel omega02
    rw [e6]
    simp only [hD, mul_ne_zero_iff, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
      not_false_eq_true] at e5
    obtain ⟨⟨k1, k2, k3⟩, ⟨k4, k5⟩, k6, k7⟩ := e5
    simp only [hN, hD]
    field_simp

end Local

section Formal
open MvPowerSeries

/-- The coefficient ring: polynomials in `s`. -/
abbrev AA := Polynomial ℂ
/-- Formal power series in three variables over `ℂ[s]`. -/
abbrev BB := MvPowerSeries (Fin 3) AA

lemma prod_dvd_coeff {R : Type} [CommRing R] (a : Fin 3 → MvPowerSeries (Fin 3) R)
    (hdiv : ∀ i, X i ∣ a i) (μ v : Fin 3 →₀ ℕ)
    (h : coeff v (∏ i, a i ^ μ i) ≠ 0) : μ ≤ v := by
  choose b hb using hdiv
  have : ∏ i, a i ^ μ i = monomial μ (1 : R) * ∏ i, b i ^ μ i := by
    rw [monomial_one_eq, Finsupp.prod_fintype _ _ (by simp), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, ← hb i]
  rw [this, coeff_monomial_mul] at h
  by_contra hc
  simp [hc] at h

lemma coeff_mul_subst {R : Type} [CommRing R] (a : Fin 3 → MvPowerSeries (Fin 3) R)
    (ha : HasSubst a) (hdiv : ∀ i, X i ∣ a i) (f G : MvPowerSeries (Fin 3) R) (ν : Fin 3 →₀ ℕ) :
    coeff ν (G * f.subst a) = ∑ μ ∈ Finset.Iic ν, coeff ν (G * (C (coeff μ f) * ∏ i, a i ^ μ i)) := by
  have key : ∀ v ≤ ν, coeff v (f.subst a) =
      ∑ μ ∈ Finset.Iic ν, coeff v (C (coeff μ f) * ∏ i, a i ^ μ i) := by
    intro v hv
    rw [coeff_subst ha, finsum_eq_sum_of_support_subset (s := Finset.Iic ν)]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), smul_eq_mul]
    · intro μ hμ
      rw [Function.mem_support, Finsupp.prod_fintype _ _ (by simp), smul_eq_mul] at hμ
      have := prod_dvd_coeff a hdiv μ v (right_ne_zero_of_mul hμ)
      simpa using this.trans hv
  classical
  rw [coeff_mul]
  simp_rw [coeff_mul (ν) G]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [key p.2 (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]; exact le_add_self), Finset.mul_sum]

/-- `∂/∂s`, coefficientwise. -/
noncomputable def dS : Derivation ℂ BB BB :=
  Derivation.mk'
    { toFun := fun f ν => Polynomial.derivative (coeff ν f)
      map_add' := fun f g => by
        funext ν
        change Polynomial.derivative (coeff ν (f + g)) =
          Polynomial.derivative (coeff ν f) + Polynomial.derivative (coeff ν g)
        rw [map_add, map_add]
      map_smul' := fun c f => by
        funext ν
        change Polynomial.derivative (coeff ν (c • f)) = c • Polynomial.derivative (coeff ν f)
        rw [← Polynomial.derivative_smul]; rfl }
    (fun f g => by
      classical
      ext1 ν
      change Polynomial.derivative (coeff ν (f * g)) = coeff ν (f * _ + g * _)
      rw [map_add, mul_comm g, coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Polynomial.derivative_mul, add_comm]; rfl)

lemma coeff_dS (f : BB) (ν) : coeff ν (dS f) = Polynomial.derivative (coeff ν f) := rfl

/-- `z_i ∂/∂z_i`, coefficientwise. -/
noncomputable def th (i : Fin 3) : Derivation ℂ BB BB :=
  Derivation.mk'
    { toFun := fun f ν => ((ν i : ℕ) : AA) * coeff ν f
      map_add' := fun f g => by
        funext ν
        change ((ν i : ℕ) : AA) * coeff ν (f + g) =
          ((ν i : ℕ) : AA) * coeff ν f + ((ν i : ℕ) : AA) * coeff ν g
        rw [map_add, mul_add]
      map_smul' := fun c f => by
        funext ν
        change _ * coeff ν (c • f) = c • (_ * coeff ν f)
        rw [← mul_smul_comm]; rfl }
    (fun f g => by
      classical
      ext1 ν
      change ((ν i : ℕ) : AA) * (coeff ν (f * g)) = coeff ν (f * _ + g * _)
      rw [map_add, mul_comm g, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.add_apply]
      change _ = coeff p.1 f * (((p.2 i : ℕ) : AA) * coeff p.2 g) + (((p.1 i : ℕ) : AA) * coeff p.1 f) * coeff p.2 g
      push_cast; ring)

lemma coeff_th (i) (f : BB) (ν) : coeff ν (th i f) = ((ν i : ℕ) : AA) * coeff ν f := rfl

lemma dS_C (r : AA) : dS (C r) = C (Polynomial.derivative r) := by
  classical
  ext1 ν; rw [coeff_dS, coeff_C, coeff_C]; split_ifs <;> simp
lemma th_C (i) (r : AA) : th i (C r) = 0 := by
  classical
  ext1 ν; rw [coeff_th, coeff_C]; split_ifs with h <;> simp [h]
lemma dS_X (j : Fin 3) : dS (X j) = 0 := by
  classical
  ext1 ν; rw [coeff_dS, coeff_X]; split_ifs <;> simp
lemma th_X (i j : Fin 3) : th i (X j) = if i = j then X j else 0 := by
  classical
  ext1 ν; rw [coeff_th, coeff_X]
  by_cases h : ν = Finsupp.single j 1
  · subst h
    by_cases hij : i = j
    · simp [hij, coeff_X]
    · simp [hij, Finsupp.single_apply, Ne.symm hij]
  · by_cases hij : i = j
    · simp [h, hij, coeff_X]
    · simp [h, hij]

lemma deriv_prod (δ : Derivation ℂ BB BB) (a R : Fin 3 → BB) (hR : ∀ i, δ (a i) = R i * a i)
    (μ : Fin 3 →₀ ℕ) :
    δ (∏ i, a i ^ μ i) = (∑ i, ((μ i : ℕ) : BB) * R i) * ∏ i, a i ^ μ i := by
  have hp : ∀ i, δ (a i ^ μ i) = ((μ i : ℕ) : BB) * R i * a i ^ μ i := by
    intro i
    rw [Derivation.leibniz_pow, hR]
    rcases μ i with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]; ring
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Derivation.leibniz, hp, smul_eq_mul]
  ring

/-- The substitution `x_i = a_i(z)`. -/
noncomputable def sb (a : Fin 3 → BB) (f : BB) : BB := MvPowerSeries.subst a f

lemma term_eq (δ : Derivation ℂ BB BB) (e : AA → AA) (he : ∀ r, δ (C r) = C (e r))
    (a R : Fin 3 → BB) (hR : ∀ i, δ (a i) = R i * a i) (μ : Fin 3 →₀ ℕ) (r : AA) :
    δ (C r * ∏ i, a i ^ μ i) = 1 * (C (e r) * ∏ i, a i ^ μ i) +
      (R 0 * (C (((μ 0 : ℕ) : AA) * r) * ∏ i, a i ^ μ i) +
       R 1 * (C (((μ 1 : ℕ) : AA) * r) * ∏ i, a i ^ μ i) +
       R 2 * (C (((μ 2 : ℕ) : AA) * r) * ∏ i, a i ^ μ i)) := by
  have h1 : ∀ n : ℕ, (C ((n : AA) * r) : BB) = (n : BB) * C r := by
    intro n; rw [map_mul, map_natCast]
  rw [Derivation.leibniz, he, deriv_prod δ a R hR, h1, h1, h1, Fin.sum_univ_three]
  generalize (∏ i, a i ^ μ i) = pr
  generalize (C r : BB) = cr
  generalize (C (e r) : BB) = cer
  simp only [smul_eq_mul]
  ring

lemma coeff_sb (a : Fin 3 → BB) (ha : HasSubst a) (hdiv : ∀ i, X i ∣ a i) (f G : BB) (ν) :
    coeff ν (G * sb a f) = ∑ μ ∈ Finset.Iic ν, coeff ν (G * (C (coeff μ f) * ∏ i, a i ^ μ i)) :=
  coeff_mul_subst a ha hdiv f G ν

/-- Chain rule for the substitution `x_i = a_i(z)`. -/
lemma deriv_subst (δ : Derivation ℂ BB BB) (d : (Fin 3 →₀ ℕ) → AA →+ AA)
    (hd : ∀ ν F, coeff ν (δ F) = d ν (coeff ν F)) (e : AA → AA) (he : ∀ r, δ (C r) = C (e r))
    (a R : Fin 3 → BB) (ha : HasSubst a) (hdiv : ∀ i, X i ∣ a i)
    (hR : ∀ i, δ (a i) = R i * a i) (f f' : BB) (hf' : ∀ ν, coeff ν f' = e (coeff ν f)) :
    δ (sb a f) = sb a f' + (R 0 * sb a (th 0 f) + R 1 * sb a (th 1 f) + R 2 * sb a (th 2 f)) := by
  ext1 ν
  have h1 := coeff_sb a ha hdiv f 1 ν
  have h2 := coeff_sb a ha hdiv f' 1 ν
  have h3 := fun i => coeff_sb a ha hdiv (th i f) (R i) ν
  have L : coeff ν (δ (sb a f)) =
      ∑ μ ∈ Finset.Iic ν, coeff ν (δ (C (coeff μ f) * ∏ i, a i ^ μ i)) := by
    rw [hd, ← one_mul (sb a f), h1, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hd, one_mul]
  have T : ∀ μ : Fin 3 →₀ ℕ, coeff ν (δ (C (coeff μ f) * ∏ i, a i ^ μ i)) =
      coeff ν (1 * (C (coeff μ f') * ∏ i, a i ^ μ i)) +
      (coeff ν (R 0 * (C (coeff μ (th 0 f)) * ∏ i, a i ^ μ i)) +
       coeff ν (R 1 * (C (coeff μ (th 1 f)) * ∏ i, a i ^ μ i)) +
       coeff ν (R 2 * (C (coeff μ (th 2 f)) * ∏ i, a i ^ μ i))) := by
    intro μ
    have := congrArg (coeff ν) (term_eq δ e he a R hR μ (coeff μ f))
    rw [map_add, map_add, map_add, ← hf' μ] at this
    exact this
  rw [L, Finset.sum_congr rfl fun μ _ => T μ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← h2, ← h3 0, ← h3 1, ← h3 2, one_mul]
  rfl

lemma coeff_mul_exp (u : BB) (j : Fin 3) (hu : X j ∣ u) (G : BB) (ν : Fin 3 →₀ ℕ) (N : ℕ)
    (hN : ν j < N) :
    coeff ν (G * (PowerSeries.exp AA).subst u) =
      ∑ n ∈ Finset.range N, coeff ν (G * ((algebraMap ℚ ℂ (1 / (n.factorial : ℚ))) • u ^ n)) := by
  have hs : PowerSeries.HasSubst u := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    obtain ⟨b, rfl⟩ := hu; simp
  have key : ∀ v ≤ ν, coeff v ((PowerSeries.exp AA).subst u) =
      ∑ n ∈ Finset.range N, coeff v ((algebraMap ℚ ℂ (1 / (n.factorial : ℚ))) • u ^ n) := by
    intro v hv
    rw [PowerSeries.coeff_subst hs, finsum_eq_sum_of_support_subset (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [PowerSeries.coeff_exp]
      change _ = (algebraMap ℚ ℂ (1 / (n.factorial : ℚ))) • coeff v (u ^ n)
      rw [smul_eq_mul, Polynomial.smul_eq_C_mul]; rfl
    · intro n hn
      rw [Function.mem_support] at hn
      have hn := right_ne_zero_of_smul hn
      obtain ⟨b, rfl⟩ := hu
      rw [mul_pow, X_pow_eq, coeff_monomial_mul] at hn
      have : Finsupp.single j n ≤ v := by by_contra hc; simp [hc] at hn
      have h1 := this j
      have h2 := hv j
      simp at h1 ⊢
      omega
  classical
  rw [coeff_mul]
  simp_rw [coeff_mul (ν) G]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [key p.2 (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]; exact le_add_self), Finset.mul_sum]

lemma deriv_exp (δ : Derivation ℂ BB BB) (d : (Fin 3 →₀ ℕ) → AA →+ AA)
    (hd : ∀ ν F, coeff ν (δ F) = d ν (coeff ν F)) (u : BB) (j : Fin 3) (hu : X j ∣ u) :
    δ ((PowerSeries.exp AA).subst u) = δ u * (PowerSeries.exp AA).subst u := by
  ext1 ν
  have h1 := coeff_mul_exp u j hu 1 ν (ν j + 1 + 1) (by omega)
  rw [one_mul] at h1
  rw [hd, h1, map_sum, coeff_mul_exp u j hu (δ u) ν (ν j + 1) (by omega), Finset.sum_range_succ']
  simp only [← hd, one_mul, pow_zero, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero,
    map_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_smul_comm]
  have : (algebraMap ℚ ℂ (1 / ((n + 1).factorial : ℚ))) * ((n + 1 : ℕ) : ℂ) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) := by
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast [Nat.factorial_succ]
    field_simp
  rw [← this, mul_smul]
  congr 1
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  ring

/-- Specialisation of `s`. -/
noncomputable def ev (s : ℂ) : BB →+* MvPowerSeries (Fin 3) ℂ := MvPowerSeries.map (Polynomial.evalRingHom s)

lemma coeff_ev (s : ℂ) (f : BB) (ν) : coeff ν (ev s f) = (coeff ν f).eval s := by
  simp [ev]

lemma exists_s_mul {V : BB} (h : ev 0 V = 0) : ∃ V' : BB, V = C (Polynomial.X) * V' := by
  refine ⟨fun ν => (coeff ν V).divX, ?_⟩
  ext1 ν
  have h1 : (coeff ν V).eval 0 = 0 := by rw [← coeff_ev, h]; simp
  refine Eq.trans ?_ (coeff_C_mul ν _ _).symm
  change _ = _ * (coeff ν V).divX
  have := (coeff ν V).X_mul_divX_add
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h1
  rw [h1] at this
  simpa using this.symm

lemma ode_unique (a c V : BB) (ha : ev 0 a ≠ 0) (h : a * dS V = c * V) (hV : ev 0 V = 0) :
    V = 0 := by
  have key : ∀ m : ℕ, ∃ V' : BB, V = C Polynomial.X ^ m * V' := by
    intro m
    induction m with
    | zero => exact ⟨V, by simp⟩
    | succ m ih =>
      obtain ⟨V', hV'⟩ := ih
      have hX : (C (Polynomial.X : AA) : BB) ≠ 0 := by
        intro h0
        have := congrArg (coeff 0) h0
        rw [coeff_zero_C, map_zero] at this
        exact Polynomial.X_ne_zero this
      have e0 : ev 0 V' = 0 := by
        rcases m with _ | m
        · rw [pow_zero, one_mul] at hV'; rwa [← hV']
        · have h1 := h
          rw [hV', Derivation.leibniz, Derivation.leibniz_pow, dS_C] at h1
          simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Polynomial.derivative_X, map_one,
            mul_one] at h1
          have h2 : C (Polynomial.X : AA) ^ m * (((m + 1 : ℕ) : BB) * (a * V')) =
              C (Polynomial.X : AA) ^ m * (C Polynomial.X * (c * V' - a * dS V')) := by
            linear_combination h1
          have h3 := mul_left_cancel₀ (pow_ne_zero m hX) h2
          have h4 := congrArg (ev 0) h3
          have h5 : ev 0 (C (Polynomial.X : AA)) = 0 := by simp [ev]
          rw [map_mul, map_mul, map_mul, h5, zero_mul, map_natCast] at h4
          rcases mul_eq_zero.1 h4 with h6 | h6
          · exfalso
            have := congrArg (coeff 0) h6
            have h7 : (coeff (0 : Fin 3 →₀ ℕ)) ((m + 1 : ℕ) : MvPowerSeries (Fin 3) ℂ) = ((m + 1 : ℕ) : ℂ) := by
              rw [← map_natCast (C : ℂ →+* MvPowerSeries (Fin 3) ℂ), coeff_zero_C]
            rw [h7] at this
            simp only [map_zero] at this
            exact absurd this (by exact_mod_cast m.succ_ne_zero)
          · exact (mul_eq_zero.1 h6).resolve_left ha
      obtain ⟨V'', hV''⟩ := exists_s_mul e0
      exact ⟨V'', by rw [hV', hV'']; ring⟩
  ext1 ν
  rw [coeff_zero]
  by_contra hne
  obtain ⟨V', hV'⟩ := key ((coeff ν V).natDegree + 1)
  have : Polynomial.X ^ ((coeff ν V).natDegree + 1) ∣ coeff ν V := by
    refine ⟨coeff ν V', ?_⟩
    conv_lhs => rw [hV']
    rw [← map_pow, coeff_C_mul]
  have := Polynomial.natDegree_le_of_dvd this hne
  simp at this

end Formal

section Recursion
open Polynomial

lemma dh_vanish (q : ℕ → ℂ) : ∀ (m g : ℕ) (M : Multiset ℕ), 2 * g + M.card + M.sum < m + 2 →
    dhCoeff q m g M = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g M h
  rcases m with _ | m
  · rw [dhCoeff]
    split_ifs with hc
    · obtain ⟨rfl, hc⟩ := hc
      have : M.sum = 0 := by omega
      simp [this]
    · rfl
  · rw [dhCoeff]
    have h1 : ((M.powersetCard 2).map fun u : Multiset ℕ =>
        (u.sum : ℂ) * dhCoeff q m g (u.sum ::ₘ (M - u))).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨hu1, hu2⟩ := Multiset.mem_powersetCard.1 hu
      obtain ⟨v, rfl⟩ := Multiset.le_iff_exists_add.1 hu1
      rw [ih m (by omega), mul_zero]
      rw [add_tsub_cancel_left]
      simp only [Multiset.card_add, Multiset.sum_add, Multiset.card_cons, Multiset.sum_cons] at h ⊢
      omega
    have h2 : (M.map fun μ : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (p.1 : ℂ) * (p.2 : ℂ) *
          ((if g = 0 then 0 else dhCoeff q m (g - 1) (p.1 ::ₘ p.2 ::ₘ M.erase μ))
          + ∑ k : Fin (m + 1), ∑ h ∈ Finset.HasAntidiagonal.antidiagonal g,
              ((M.erase μ).antidiagonal.map fun S =>
                dhCoeff q k h.1 (p.1 ::ₘ S.1) * dhCoeff q (m - k) h.2 (p.2 ::ₘ S.2)).sum)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hμ
      simp only [Multiset.card_cons, Multiset.sum_cons] at h
      apply Finset.sum_eq_zero
      intro p hp
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Multiset.erase_cons_head]
      have e1 : (if g = 0 then 0 else dhCoeff q m (g - 1) (p.1 ::ₘ p.2 ::ₘ M')) = 0 := by
        split_ifs with hg
        · rfl
        · apply ih m (by omega)
          simp only [Multiset.card_cons, Multiset.sum_cons]
          omega
      rw [e1, zero_add, Finset.sum_eq_zero, mul_zero]
      intro k _
      apply Finset.sum_eq_zero
      intro h' hh'
      have hh' := Finset.HasAntidiagonal.mem_antidiagonal.1 hh'
      apply Multiset.sum_eq_zero
      intro y hy
      obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hy
      have hS := Multiset.mem_antidiagonal.1 hS
      have hS1 := congrArg Multiset.card hS
      have hS2 := congrArg Multiset.sum hS
      rw [Multiset.card_add] at hS1
      rw [Multiset.sum_add] at hS2
      have hk := k.2
      by_cases hc : 2 * h'.1 + (S.1.card + 1) + (p.1 + S.1.sum) < k + 2
      · rw [ih k (by omega) h'.1 _ (by simpa using hc), zero_mul]
      · rw [ih (m - k) (by omega) h'.2 (p.2 ::ₘ S.2) (by
          simp only [Multiset.card_cons, Multiset.sum_cons]; omega), mul_zero]
    rw [h1, h2]; simp

/-- Double Hurwitz numbers of genus zero as polynomials in `s`. -/
noncomputable def dhPoly (q : ℕ → ℂ) (M : Multiset ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (2 * 0 + M.card + M.sum), C (dhCoeff q m 0 M) * X ^ m

lemma dhPoly_eval (q : ℕ → ℂ) (s : ℂ) (M : Multiset ℕ) :
    (dhPoly q M).eval s = doubleHurwitz q s 0 M := by
  simp [dhPoly, doubleHurwitz, eval_finsetSum]

lemma dhPoly_coeff (q : ℕ → ℂ) (M : Multiset ℕ) (m : ℕ) :
    (dhPoly q M).coeff m = dhCoeff q m 0 M := by
  simp only [dhPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h
    rw [Finset.mem_range, not_lt] at h
    rw [dh_vanish q m 0 M (by omega), zero_mul]

lemma coeff_msum {α : Type} (M : Multiset α) (f : α → ℂ[X]) (m : ℕ) :
    ((M.map f).sum).coeff m = (M.map fun a => (f a).coeff m).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]

lemma dhPoly_deriv (q : ℕ → ℂ) (M : Multiset ℕ) :
    derivative (dhPoly q M) =
      ((M.powersetCard 2).map fun u : Multiset ℕ => (u.sum : ℂ[X]) * dhPoly q (u.sum ::ₘ (M - u))).sum
      + C (1 / 2) * (M.map fun μ : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ,
          (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
            ((M.erase μ).antidiagonal.map fun S => dhPoly q (p.1 ::ₘ S.1) * dhPoly q (p.2 ::ₘ S.2)).sum).sum := by
  ext m
  rw [coeff_derivative, dhPoly_coeff, dhCoeff, coeff_add, coeff_C_mul, coeff_msum, coeff_msum]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  rw [mul_comm, ← mul_assoc, mul_one_div_cancel hm, one_mul]
  congr 1
  · congr 1
    refine Multiset.map_congr rfl fun u _ => ?_
    rw [← C_eq_natCast, coeff_C_mul, dhPoly_coeff]
  · congr 2
    refine Multiset.map_congr rfl fun μ _ => ?_
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [if_pos rfl, zero_add, ← C_eq_natCast, ← C_eq_natCast, ← C_mul, coeff_C_mul, coeff_msum]
    congr 1
    have e1 : ∀ k : Fin (m + 1), ∑ h ∈ Finset.HasAntidiagonal.antidiagonal 0,
        ((M.erase μ).antidiagonal.map fun S =>
                dhCoeff q k h.1 (p.1 ::ₘ S.1) * dhCoeff q (m - k) h.2 (p.2 ::ₘ S.2)).sum =
        ((M.erase μ).antidiagonal.map fun S =>
                dhCoeff q k 0 (p.1 ::ₘ S.1) * dhCoeff q (m - k) 0 (p.2 ::ₘ S.2)).sum := by
      intro k; simp
    rw [Finset.sum_congr rfl fun k _ => e1 k]
    have e2 : ∀ S : Multiset ℕ × Multiset ℕ,
        (dhPoly q (p.1 ::ₘ S.1) * dhPoly q (p.2 ::ₘ S.2)).coeff m =
        ∑ k : Fin (m + 1), dhCoeff q k 0 (p.1 ::ₘ S.1) * dhCoeff q (m - k) 0 (p.2 ::ₘ S.2) := by
      intro S
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
      simp_rw [dhPoly_coeff]
    rw [Multiset.map_congr rfl fun S _ => e2 S]
    induction (M.erase μ).antidiagonal using Multiset.induction_on with
    | empty => simp
    | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]

lemma dhPoly_eval_zero (q : ℕ → ℂ) (M : Multiset ℕ) :
    (dhPoly q M).eval 0 = if M.card = 1 then q M.sum / M.sum else 0 := by
  rw [← coeff_zero_eq_eval_zero, dhPoly_coeff, dhCoeff]; simp

lemma dh1_deriv (q : ℕ → ℂ) (a : ℕ) :
    derivative (dhPoly q {a}) = C (1 / 2) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a,
      (p.1 : ℂ[X]) * (p.2 : ℂ[X]) * (dhPoly q {p.1} * dhPoly q {p.2}) := by
  rw [dhPoly_deriv]
  have : ({a} : Multiset ℕ).powersetCard 2 = 0 := by
    apply Multiset.powersetCard_eq_empty; simp
  rw [this]
  simp

lemma half_sym (a : ℕ) (A B : ℕ → ℂ[X]) :
    C (1 / 2) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (A p.1 * B p.2 + B p.1 * A p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) * (A p.1 * B p.2) := by
  have h : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) * (B p.1 * A p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) * (A p.1 * B p.2) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]; ring
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h, ← two_mul, ← mul_assoc, ← C_ofNat, ← C_mul]
  norm_num

lemma ad1 (c : ℕ) : (c ::ₘ (0 : Multiset ℕ)).antidiagonal = (0, {c}) ::ₘ ({c}, 0) ::ₘ 0 := by
  rw [Multiset.antidiagonal_cons]; simp [Prod.map]

lemma ad2 (b c : ℕ) : (b ::ₘ c ::ₘ (0 : Multiset ℕ)).antidiagonal =
    ({b}, {c}) ::ₘ (0, {b, c}) ::ₘ ({c}, {b}) ::ₘ ({b, c}, 0) ::ₘ 0 := by
  rw [Multiset.antidiagonal_cons, ad1]; simp [Prod.map]

lemma dh2_deriv (q : ℕ → ℂ) (a b : ℕ) :
    derivative (dhPoly q {a, b}) = ((a : ℂ[X]) + (b : ℂ[X])) * dhPoly q {a + b} +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1} * dhPoly q {p.2, b})
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1} * dhPoly q {a, p.2}) := by
  have hab : (a ::ₘ b ::ₘ 0 : Multiset ℕ) = b ::ₘ a ::ₘ 0 := Multiset.cons_swap a b 0
  have e2 : (a ::ₘ b ::ₘ 0 : Multiset ℕ).erase b = a ::ₘ 0 := by rw [hab, Multiset.erase_cons_head]
  have e1 : (a ::ₘ b ::ₘ 0 : Multiset ℕ).erase a = b ::ₘ 0 := Multiset.erase_cons_head a _
  have e3 : (a ::ₘ b ::ₘ 0 : Multiset ℕ).powersetCard 2 = (a ::ₘ b ::ₘ 0) ::ₘ 0 := by
    simp [Multiset.powersetCard_cons, Multiset.powersetCard_one]
  have hs : ∀ x y : ℕ, ({x, y} : Multiset ℕ) = {y, x} := fun x y => Multiset.cons_swap x y 0
  have key := dhPoly_deriv q (a ::ₘ b ::ₘ 0)
  rw [e3] at key
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero,
    e1, e2, ad1, tsub_self] at key
  have h1 := half_sym a (fun x => dhPoly q {x}) (fun x => dhPoly q {x, b})
  have h2 := half_sym b (fun x => dhPoly q {x}) (fun x => dhPoly q {x, a})
  have e5 : ∀ p : ℕ × ℕ, dhPoly q {a, p.2} = dhPoly q {p.2, a} := fun p => by rw [hs]
  simp_rw [e5]
  rw [← h1, ← h2]
  refine key.trans ?_
  rw [mul_add]
  push_cast
  ring_nf
  rfl

lemma dh3_deriv (q : ℕ → ℂ) (a b c : ℕ) :
    derivative (dhPoly q {a, b, c}) = ((a : ℂ[X]) + (b : ℂ[X])) * dhPoly q {a + b, c} +
      ((a : ℂ[X]) + (c : ℂ[X])) * dhPoly q {a + c, b} + ((b : ℂ[X]) + (c : ℂ[X])) * dhPoly q {b + c, a} +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1} * dhPoly q {p.2, b, c})
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1} * dhPoly q {a, p.2, c})
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal c, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1} * dhPoly q {a, b, p.2})
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1, b} * dhPoly q {p.2, c})
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {a, p.1} * dhPoly q {p.2, c})
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal c, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {a, p.1} * dhPoly q {b, p.2}) := by
  have hs : ∀ (x y : ℕ) (M : Multiset ℕ), x ::ₘ y ::ₘ M = y ::ₘ x ::ₘ M := Multiset.cons_swap
  have hs2 : ∀ x y : ℕ, ({x, y} : Multiset ℕ) = {y, x} := fun x y => Multiset.cons_swap x y 0
  have hs3 : ∀ x y z : ℕ, ({x, y, z} : Multiset ℕ) = {y, x, z} := fun x y z => Multiset.cons_swap x y _
  have hs4 : ∀ x y z : ℕ, ({x, y, z} : Multiset ℕ) = {z, x, y} := fun x y z => by
    rw [hs3 z x y, Multiset.insert_eq_cons, Multiset.insert_eq_cons x, hs2 y z]
  have e1 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).erase a = b ::ₘ c ::ₘ 0 := Multiset.erase_cons_head a _
  have e2 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).erase b = a ::ₘ c ::ₘ 0 := by
    rw [hs a b, Multiset.erase_cons_head]
  have e3 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).erase c = a ::ₘ b ::ₘ 0 := by
    rw [hs b c, hs a c, Multiset.erase_cons_head]
  have e4 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ).powersetCard 2 =
      (a ::ₘ c ::ₘ 0) ::ₘ (b ::ₘ c ::ₘ 0) ::ₘ (a ::ₘ b ::ₘ 0) ::ₘ 0 := by
    simp [Multiset.powersetCard_cons, Multiset.powersetCard_one]
  have d1 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) - (b ::ₘ c ::ₘ 0) = a ::ₘ 0 := by
    have : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = (b ::ₘ c ::ₘ 0) + (a ::ₘ 0) := by
      rw [hs a b, hs a c]; rfl
    rw [this, add_tsub_cancel_left]
  have d2 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) - (a ::ₘ c ::ₘ 0) = b ::ₘ 0 := by
    have : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = (a ::ₘ c ::ₘ 0) + (b ::ₘ 0) := by
      rw [hs b c]; rfl
    rw [this, add_tsub_cancel_left]
  have d3 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) - (a ::ₘ b ::ₘ 0) = c ::ₘ 0 := by
    have : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) = (a ::ₘ b ::ₘ 0) + (c ::ₘ 0) := rfl
    rw [this, add_tsub_cancel_left]
  have key := dhPoly_deriv q (a ::ₘ b ::ₘ c ::ₘ 0)
  rw [e4] at key
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero,
    e1, e2, e3, d1, d2, d3, ad2] at key
  have k1 : ∀ x y z : ℕ, C (1 / 2) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
      (dhPoly q (p.1 ::ₘ {y}) * dhPoly q (p.2 ::ₘ {z}) +
        (dhPoly q (p.1 ::ₘ 0) * dhPoly q (p.2 ::ₘ {y, z}) +
          (dhPoly q (p.1 ::ₘ {z}) * dhPoly q (p.2 ::ₘ {y}) + dhPoly q (p.1 ::ₘ {y, z}) * dhPoly q (p.2 ::ₘ 0)))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1} * dhPoly q {p.2, y, z}) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, (p.1 : ℂ[X]) * (p.2 : ℂ[X]) *
        (dhPoly q {p.1, y} * dhPoly q {p.2, z}) := by
    intro x y z
    rw [← half_sym x (fun t => dhPoly q {t}) (fun t => dhPoly q {t, y, z}),
      ← half_sym x (fun t => dhPoly q {t, y}) (fun t => dhPoly q {t, z}), ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Multiset.insert_eq_cons]
    change _ * (_ + (dhPoly q {p.1} * _ + (_ + _ * dhPoly q {p.2}))) = _
    ring
  rw [mul_add, mul_add, k1, k1, k1] at key
  refine key.trans ?_
  have r1 : ∀ p : ℕ × ℕ, dhPoly q {a, p.2, c} = dhPoly q {p.2, a, c} := fun p => by rw [hs3]
  have r2 : ∀ p : ℕ × ℕ, dhPoly q {a, b, p.2} = dhPoly q {p.2, a, b} := fun p => by rw [hs4]
  have r3 : ∀ p : ℕ × ℕ, dhPoly q {a, p.1} = dhPoly q {p.1, a} := fun p => by rw [hs2]
  have r4 : ∀ p : ℕ × ℕ, dhPoly q {b, p.2} = dhPoly q {p.2, b} := fun p => by rw [hs2]
  simp_rw [r1, r2, r3, r4]
  have w1 : ∀ x y z : ℕ, dhPoly q ((x + y) ::ₘ z ::ₘ 0) = dhPoly q {x + y, z} := fun _ _ _ => rfl
  simp only [w1]
  push_cast
  ring

end Recursion

section Series
open MvPowerSeries

/-- A series in three variables from its coefficient function. -/
def mk3 (f : ℕ → ℕ → ℕ → AA) : BB := fun ν => f (ν 0) (ν 1) (ν 2)

lemma coeff_mk3 (f) (ν : Fin 3 →₀ ℕ) : coeff ν (mk3 f) = f (ν 0) (ν 1) (ν 2) := rfl

lemma mk3_mul (f g : ℕ → ℕ → ℕ → AA) : mk3 f * mk3 g = mk3 fun a b c =>
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal a, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal b,
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal c, f x.1 y.1 z.1 * g x.2 y.2 z.2 := by
  classical
  ext1 ν
  rw [coeff_mul, coeff_mk3]
  simp_rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => ((p.1 0, p.2 0), ((p.1 1, p.2 1), (p.1 2, p.2 2))))
    (fun x => (Finsupp.equivFunOnFinite.symm ![x.1.1, x.2.1.1, x.2.2.1],
      Finsupp.equivFunOnFinite.symm ![x.1.2, x.2.1.2, x.2.2.2])) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← this]; simp
  · intro x hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    fin_cases i
    · simpa using hx.1
    · simpa using hx.2.1
    · simpa using hx.2.2
  · intro p hp
    ext i <;> fin_cases i <;> rfl
  · intro x hx; rfl
  · intro p hp; rfl

lemma sum_fst (b : ℕ) (F : ℕ × ℕ → AA) :
    ∑ y ∈ Finset.HasAntidiagonal.antidiagonal b, (if y.1 = 0 then F y else 0) = F (0, b) := by
  rw [Finset.sum_eq_single (0, b)]
  · simp
  · rintro ⟨u, v⟩ h hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    rw [if_neg]; rintro rfl; apply hne; simp at this; simp [this]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

lemma sum_snd (b : ℕ) (F : ℕ × ℕ → AA) :
    ∑ y ∈ Finset.HasAntidiagonal.antidiagonal b, (if y.2 = 0 then F y else 0) = F (b, 0) := by
  rw [Finset.sum_eq_single (b, 0)]
  · simp
  · rintro ⟨u, v⟩ h hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    rw [if_neg]; rintro rfl; apply hne; simp at this; simp [this]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

lemma sum_ite_c {ι : Type} (S : Finset ι) (c : Prop) [Decidable c] (F : ι → AA) :
    ∑ z ∈ S, (if c then F z else 0) = if c then ∑ z ∈ S, F z else 0 := by
  split_ifs <;> simp

/-- one-variable series in variable `0`, `1`, `2` -/
noncomputable def u0 (f : ℕ → AA) : BB := mk3 fun a b c => if b = 0 then if c = 0 then f a else 0 else 0
noncomputable def u1 (f : ℕ → AA) : BB := mk3 fun a b c => if a = 0 then if c = 0 then f b else 0 else 0
noncomputable def u2 (f : ℕ → AA) : BB := mk3 fun a b c => if a = 0 then if b = 0 then f c else 0 else 0
noncomputable def v01 (f : ℕ → ℕ → AA) : BB := mk3 fun a b c => if c = 0 then f a b else 0
noncomputable def v02 (f : ℕ → ℕ → AA) : BB := mk3 fun a b c => if b = 0 then f a c else 0
noncomputable def v12 (f : ℕ → ℕ → AA) : BB := mk3 fun a b c => if a = 0 then f b c else 0

open Finset.HasAntidiagonal (antidiagonal)

lemma u0_mul (f g) : u0 f * mk3 g = mk3 fun a b c => ∑ x ∈ antidiagonal a, f x.1 * g x.2 b c := by
  rw [u0, mk3_mul]; congr 1; funext a b c
  simp only [ite_mul, zero_mul, sum_ite_c, sum_fst]
lemma u1_mul (f g) : u1 f * mk3 g = mk3 fun a b c => ∑ x ∈ antidiagonal b, f x.1 * g a x.2 c := by
  rw [u1, mk3_mul]; congr 1; funext a b c
  simp only [ite_mul, zero_mul, sum_ite_c, sum_fst]
lemma u2_mul (f g) : u2 f * mk3 g = mk3 fun a b c => ∑ x ∈ antidiagonal c, f x.1 * g a b x.2 := by
  rw [u2, mk3_mul]; congr 1; funext a b c
  simp only [ite_mul, zero_mul, sum_ite_c, sum_fst]

lemma v01_v02 (f g) : v01 f * v02 g = mk3 fun a b c => ∑ x ∈ antidiagonal a, f x.1 b * g x.2 c := by
  rw [v01, v02, mk3_mul]; congr 1; funext a b c
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_c, sum_fst, sum_snd]
lemma v01_v12 (f g) : v01 f * v12 g = mk3 fun a b c => ∑ x ∈ antidiagonal b, f a x.1 * g x.2 c := by
  rw [v01, v12, mk3_mul]; congr 1; funext a b c
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_c, sum_fst, sum_snd]
lemma v02_v12 (f g) : v02 f * v12 g = mk3 fun a b c => ∑ x ∈ antidiagonal c, f a x.1 * g b x.2 := by
  rw [v02, v12, mk3_mul]; congr 1; funext a b c
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_c, sum_fst, sum_snd]

lemma sum_one (a : ℕ) (F : ℕ → AA) :
    ∑ x ∈ antidiagonal a, (if x.1 = 1 then 1 else 0) * F x.2 = if a = 0 then 0 else F (a - 1) := by
  rcases a with _ | a
  · simp
  · rw [Finset.sum_eq_single (1, a)]
    · simp
    · rintro ⟨u, v⟩ h hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
      rw [if_neg, zero_mul]; rintro rfl; apply hne; simp at this ⊢; omega
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp [add_comm])) h

lemma X0_eq : (X 0 : BB) = u0 fun a => if a = 1 then 1 else 0 := by
  classical
  ext1 ν; rw [coeff_X, u0, coeff_mk3]
  have : ν = Finsupp.single 0 1 ↔ ν 0 = 1 ∧ ν 1 = 0 ∧ ν 2 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  simp only [this]; split_ifs <;> simp_all
lemma X1_eq : (X 1 : BB) = u1 fun a => if a = 1 then 1 else 0 := by
  classical
  ext1 ν; rw [coeff_X, u1, coeff_mk3]
  have : ν = Finsupp.single 1 1 ↔ ν 0 = 0 ∧ ν 1 = 1 ∧ ν 2 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  simp only [this]; split_ifs <;> simp_all
lemma X2_eq : (X 2 : BB) = u2 fun a => if a = 1 then 1 else 0 := by
  classical
  ext1 ν; rw [coeff_X, u2, coeff_mk3]
  have : ν = Finsupp.single 2 1 ↔ ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 1 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  simp only [this]; split_ifs <;> simp_all

lemma X0_mul (g) : X 0 * mk3 g = mk3 fun a b c => if a = 0 then 0 else g (a - 1) b c := by
  rw [X0_eq, u0_mul]; congr 1; funext a b c; exact sum_one a fun t => g t b c
lemma X1_mul (g) : X 1 * mk3 g = mk3 fun a b c => if b = 0 then 0 else g a (b - 1) c := by
  rw [X1_eq, u1_mul]; congr 1; funext a b c; exact sum_one b fun t => g a t c
lemma X2_mul (g) : X 2 * mk3 g = mk3 fun a b c => if c = 0 then 0 else g a b (c - 1) := by
  rw [X2_eq, u2_mul]; congr 1; funext a b c; exact sum_one c fun t => g a b t

lemma th0_mk3 (f) : th 0 (mk3 f) = mk3 fun a b c => (a : AA) * f a b c := rfl
lemma th1_mk3 (f) : th 1 (mk3 f) = mk3 fun a b c => (b : AA) * f a b c := rfl
lemma th2_mk3 (f) : th 2 (mk3 f) = mk3 fun a b c => (c : AA) * f a b c := rfl
lemma dS_mk3 (f) : dS (mk3 f) = mk3 fun a b c => Polynomial.derivative (f a b c) := rfl
lemma mk3_add (f g) : mk3 f + mk3 g = mk3 fun a b c => f a b c + g a b c := rfl
lemma mk3_sub (f g) : mk3 f - mk3 g = mk3 fun a b c => f a b c - g a b c := rfl

end Series

section SeriesEq
open MvPowerSeries
open Finset.HasAntidiagonal (antidiagonal)

variable (q : ℕ → ℂ)

/-- polynomials `DH_{0,1}`, `DH_{0,2}`, `DH_{0,3}` -/
noncomputable def h1 (a : ℕ) : AA := dhPoly q {a}
noncomputable def h2 (a b : ℕ) : AA := dhPoly q {a, b}
noncomputable def h3 (a b c : ℕ) : AA := dhPoly q {a, b, c}

lemma h2_comm (a b) : h2 q a b = h2 q b a := by
  unfold h2; rw [show ({a, b} : Multiset ℕ) = {b, a} from Multiset.cons_swap a b 0]

/-- restriction to positive arguments -/
noncomputable def H2 (a b : ℕ) : AA := if 1 ≤ a ∧ 1 ≤ b then h2 q a b else 0
noncomputable def H3 (a b c : ℕ) : AA := if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then h3 q a b c else 0

noncomputable def p0 : BB := th 0 (u0 (h1 q))
noncomputable def p1 : BB := th 1 (u1 (h1 q))
noncomputable def p2 : BB := th 2 (u2 (h1 q))
noncomputable def G01 : BB := v01 (H2 q)
noncomputable def G02 : BB := v02 (H2 q)
noncomputable def G12 : BB := v12 (H2 q)
noncomputable def F3 : BB := mk3 (H3 q)
noncomputable def J01 : BB := v01 fun a b => if 1 ≤ a ∧ 1 ≤ b then ((a : AA) + b) * h1 q (a + b) else 0
noncomputable def J02 : BB := v02 fun a b => if 1 ≤ a ∧ 1 ≤ b then ((a : AA) + b) * h1 q (a + b) else 0
noncomputable def J12 : BB := v12 fun a b => if 1 ≤ a ∧ 1 ≤ b then ((a : AA) + b) * h1 q (a + b) else 0
noncomputable def K01 : BB := mk3 fun a b c =>
  if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then ((a : AA) + b) * h2 q (a + b) c else 0
noncomputable def K02 : BB := mk3 fun a b c =>
  if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then ((a : AA) + c) * h2 q (a + c) b else 0
noncomputable def K12 : BB := mk3 fun a b c =>
  if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then ((b : AA) + c) * h2 q (b + c) a else 0

lemma p0_eq : p0 q = u0 fun a => (a : AA) * h1 q a := by
  unfold p0 u0; rw [th0_mk3]; simp only [mul_ite, mul_zero]
lemma p1_eq : p1 q = u1 fun a => (a : AA) * h1 q a := by
  unfold p1 u1; rw [th1_mk3]; simp only [mul_ite, mul_zero]
lemma p2_eq : p2 q = u2 fun a => (a : AA) * h1 q a := by
  unfold p2 u2; rw [th2_mk3]; simp only [mul_ite, mul_zero]
lemma g01_eq : th 0 (G01 q) = v01 fun a b => (a : AA) * H2 q a b := by
  unfold G01 v01; rw [th0_mk3]; simp only [mul_ite, mul_zero]
lemma g10_eq : th 1 (G01 q) = v01 fun a b => (b : AA) * H2 q a b := by
  unfold G01 v01; rw [th1_mk3]; simp only [mul_ite, mul_zero]
lemma g02_eq : th 0 (G02 q) = v02 fun a b => (a : AA) * H2 q a b := by
  unfold G02 v02; rw [th0_mk3]; simp only [mul_ite, mul_zero]
lemma g20_eq : th 2 (G02 q) = v02 fun a b => (b : AA) * H2 q a b := by
  unfold G02 v02; rw [th2_mk3]; simp only [mul_ite, mul_zero]
lemma g12_eq : th 1 (G12 q) = v12 fun a b => (a : AA) * H2 q a b := by
  unfold G12 v12; rw [th1_mk3]; simp only [mul_ite, mul_zero]
lemma g21_eq : th 2 (G12 q) = v12 fun a b => (b : AA) * H2 q a b := by
  unfold G12 v12; rw [th2_mk3]; simp only [mul_ite, mul_zero]

lemma h1_deriv' (a : ℕ) : 2 * Polynomial.derivative (h1 q a) =
    ∑ p ∈ antidiagonal a, ((p.1 : AA) * h1 q p.1) * ((p.2 : AA) * h1 q p.2) := by
  unfold h1
  rw [dh1_deriv, ← mul_assoc, ← Polynomial.C_ofNat, ← Polynomial.C_mul]
  norm_num
  refine Finset.sum_congr rfl fun p _ => by ring

lemma two_eq : (2 : BB) = C (2 : AA) := (map_ofNat (C : AA →+* BB) 2).symm
lemma two_ne : (2 : BB) ≠ 0 := by
  rw [two_eq]; intro h
  have := congrArg (coeff 0) h
  rw [coeff_zero_C, map_zero] at this
  exact two_ne_zero this

lemma E1_0 : dS (p0 q) = p0 q * th 0 (p0 q) := by
  have h : (2 : BB) * dS (u0 (h1 q)) = p0 q * p0 q := by
    conv_rhs => rw [p0_eq]; rhs; unfold u0
    rw [u0_mul, two_mul]; unfold u0; rw [dS_mk3, mk3_add]
    congr 1; funext a b c
    by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc, ← h1_deriv', two_mul]
  have h2 := congrArg (th 0) h
  have h3 : th 0 (dS (u0 (h1 q))) = dS (p0 q) := by
    unfold p0; ext1 ν; rw [coeff_th, coeff_dS, coeff_dS, coeff_th, Polynomial.derivative_mul]; simp
  have h4 : th 0 (2 : BB) = 0 := by
    rw [two_eq]; exact th_C 0 _
  rw [Derivation.leibniz, Derivation.leibniz, h3, h4] at h2
  simp only [smul_eq_mul, mul_zero, add_zero] at h2
  have h5 : (2 : BB) ≠ 0 := two_ne
  apply mul_left_cancel₀ h5
  linear_combination h2
lemma E1_1 : dS (p1 q) = p1 q * th 1 (p1 q) := by
  have h : (2 : BB) * dS (u1 (h1 q)) = p1 q * p1 q := by
    conv_rhs => rw [p1_eq]; rhs; unfold u1
    rw [u1_mul, two_mul]; unfold u1; rw [dS_mk3, mk3_add]
    congr 1; funext a b c
    by_cases hb : a = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc, ← h1_deriv', two_mul]
  have h2 := congrArg (th 1) h
  have h3 : th 1 (dS (u1 (h1 q))) = dS (p1 q) := by
    unfold p1; ext1 ν; rw [coeff_th, coeff_dS, coeff_dS, coeff_th, Polynomial.derivative_mul]; simp
  have h4 : th 1 (2 : BB) = 0 := by
    rw [two_eq]; exact th_C 1 _
  rw [Derivation.leibniz, Derivation.leibniz, h3, h4] at h2
  simp only [smul_eq_mul, mul_zero, add_zero] at h2
  have h5 : (2 : BB) ≠ 0 := two_ne
  apply mul_left_cancel₀ h5
  linear_combination h2
lemma E1_2 : dS (p2 q) = p2 q * th 2 (p2 q) := by
  have h : (2 : BB) * dS (u2 (h1 q)) = p2 q * p2 q := by
    conv_rhs => rw [p2_eq]; rhs; unfold u2
    rw [u2_mul, two_mul]; unfold u2; rw [dS_mk3, mk3_add]
    congr 1; funext a b c
    by_cases hb : a = 0 <;> by_cases hc : b = 0 <;> simp [hb, hc, ← h1_deriv', two_mul]
  have h2 := congrArg (th 2) h
  have h3 : th 2 (dS (u2 (h1 q))) = dS (p2 q) := by
    unfold p2; ext1 ν; rw [coeff_th, coeff_dS, coeff_dS, coeff_th, Polynomial.derivative_mul]; simp
  have h4 : th 2 (2 : BB) = 0 := by
    rw [two_eq]; exact th_C 2 _
  rw [Derivation.leibniz, Derivation.leibniz, h3, h4] at h2
  simp only [smul_eq_mul, mul_zero, add_zero] at h2
  have h5 : (2 : BB) ≠ 0 := two_ne
  apply mul_left_cancel₀ h5
  linear_combination h2

set_option maxHeartbeats 1000000 in
/-- recursion for the restricted `H2` -/
lemma H2_deriv (a b : ℕ) : Polynomial.derivative (H2 q a b) =
    (if 1 ≤ a ∧ 1 ≤ b then ((a : AA) + b) * h1 q (a + b) else 0) +
    ∑ p ∈ antidiagonal a, ((p.1 : AA) * h1 q p.1) * ((p.2 : AA) * H2 q p.2 b) +
    ∑ p ∈ antidiagonal b, ((p.1 : AA) * h1 q p.1) * ((p.2 : AA) * H2 q a p.2) := by
  have w : ∀ x y : ℕ, 1 ≤ y → (x : AA) * H2 q x y = (x : AA) * h2 q x y := by
    intro x y hy; unfold H2
    rcases x with _ | x
    · simp
    · rw [if_pos ⟨by omega, hy⟩]
  have w' : ∀ x y : ℕ, 1 ≤ x → (y : AA) * H2 q x y = (y : AA) * h2 q x y := by
    intro x y hy; unfold H2
    rcases y with _ | y
    · simp
    · rw [if_pos ⟨hy, by omega⟩]
  have z : ∀ x, H2 q x 0 = 0 := fun x => by simp [H2]
  have z' : ∀ x, H2 q 0 x = 0 := fun x => by simp [H2]
  rcases a with _ | a
  · simp [z']
  rcases b with _ | b
  · simp [z]
  simp_rw [w _ (b + 1) (by omega), w' (a + 1) _ (by omega)]
  rw [H2, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, h2, dh2_deriv]
  unfold h1 h2
  have s1 := Finset.sum_congr (rfl : antidiagonal (a + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {p.1}) (p.2 : AA) (dhPoly q {p.2, b + 1})
  have s2 := Finset.sum_congr (rfl : antidiagonal (b + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {p.1}) (p.2 : AA) (dhPoly q {a + 1, p.2})
  rw [s1, s2]

lemma E2_01 : dS (G01 q) = J01 q + p0 q * th 0 (G01 q) + p1 q * th 1 (G01 q) := by
  rw [g01_eq, g10_eq, p0_eq, p1_eq]
  unfold G01 J01 v01
  rw [u0_mul, u1_mul, dS_mk3, mk3_add, mk3_add]
  congr 1; funext a b c
  by_cases hc : c = 0
  · simp only [hc, if_true]; exact H2_deriv q a b
  · simp [hc]
lemma E2_02 : dS (G02 q) = J02 q + p0 q * th 0 (G02 q) + p2 q * th 2 (G02 q) := by
  rw [g02_eq, g20_eq, p0_eq, p2_eq]
  unfold G02 J02 v02
  rw [u0_mul, u2_mul, dS_mk3, mk3_add, mk3_add]
  congr 1; funext a b c
  by_cases hc : b = 0
  · simp only [hc, if_true]; exact H2_deriv q a c
  · simp [hc]
lemma E2_12 : dS (G12 q) = J12 q + p1 q * th 1 (G12 q) + p2 q * th 2 (G12 q) := by
  rw [g12_eq, g21_eq, p1_eq, p2_eq]
  unfold G12 J12 v12
  rw [u1_mul, u2_mul, dS_mk3, mk3_add, mk3_add]
  congr 1; funext a b c
  by_cases hc : a = 0
  · simp only [hc, if_true]; exact H2_deriv q b c
  · simp [hc]

lemma J01_eq : (X 0 - X 1) * J01 q = X 1 * p0 q - X 0 * p1 q := by
  rw [p0_eq, p1_eq, sub_mul]
  unfold J01 v01 u0 u1
  simp only [X0_mul, X1_mul, mk3_sub]
  congr 1; funext a b c
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | c <;> simp <;> ring_nf
lemma J02_eq : (X 0 - X 2) * J02 q = X 2 * p0 q - X 0 * p2 q := by
  rw [p0_eq, p2_eq, sub_mul]
  unfold J02 v02 u0 u2
  simp only [X0_mul, X2_mul, mk3_sub]
  congr 1; funext a b c
  rcases a with _ | _ | a <;> rcases b with _ | b <;> rcases c with _ | _ | c <;> simp <;> ring_nf
lemma J12_eq : (X 1 - X 2) * J12 q = X 2 * p1 q - X 1 * p2 q := by
  rw [p1_eq, p2_eq, sub_mul]
  unfold J12 v12 u1 u2
  simp only [X1_mul, X2_mul, mk3_sub]
  congr 1; funext a b c
  rcases a with _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;> simp <;> ring_nf

set_option maxHeartbeats 2000000 in
lemma E3 : dS (F3 q) = K01 q + K02 q + K12 q + p0 q * th 0 (F3 q) + p1 q * th 1 (F3 q) +
    p2 q * th 2 (F3 q) + th 0 (G01 q) * th 0 (G02 q) + th 1 (G01 q) * th 1 (G12 q) +
    th 2 (G02 q) * th 2 (G12 q) := by
  rw [g01_eq, g10_eq, g02_eq, g20_eq, g12_eq, g21_eq, p0_eq, p1_eq, p2_eq, v01_v02, v01_v12, v02_v12]
  unfold F3 K01 K02 K12
  rw [th0_mk3, th1_mk3, th2_mk3, u0_mul, u1_mul, u2_mul, dS_mk3]
  simp only [mk3_add]
  congr 1; funext a b c
  have z : ∀ x, H2 q x 0 = 0 := fun x => by simp [H2]
  have z' : ∀ x, H2 q 0 x = 0 := fun x => by simp [H2]
  have y1 : ∀ x y, H3 q 0 x y = 0 := fun x y => by simp [H3]
  have y2 : ∀ x y, H3 q x 0 y = 0 := fun x y => by simp [H3]
  have y3 : ∀ x y, H3 q x y 0 = 0 := fun x y => by simp [H3]
  rcases a with _ | a
  · simp [z', y1]
  rcases b with _ | b
  · simp [z, z', y2]
  rcases c with _ | c
  · simp [z, y3]
  have w : ∀ x y : ℕ, (x : AA) * H2 q x (y + 1) = (x : AA) * h2 q x (y + 1) := by
    intro x y; unfold H2
    rcases x with _ | x
    · simp
    · rw [if_pos ⟨by omega, by omega⟩]
  have w' : ∀ x y : ℕ, (y : AA) * H2 q (x + 1) y = (y : AA) * h2 q (x + 1) y := by
    intro x y; unfold H2
    rcases y with _ | y
    · simp
    · rw [if_pos ⟨by omega, by omega⟩]
  have t1 : ∀ x : ℕ, (x : AA) * H3 q x (b + 1) (c + 1) = (x : AA) * h3 q x (b + 1) (c + 1) := by
    intro x; unfold H3
    rcases x with _ | x
    · simp
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
  have t2 : ∀ x : ℕ, (x : AA) * H3 q (a + 1) x (c + 1) = (x : AA) * h3 q (a + 1) x (c + 1) := by
    intro x; unfold H3
    rcases x with _ | x
    · simp
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
  have t3 : ∀ x : ℕ, (x : AA) * H3 q (a + 1) (b + 1) x = (x : AA) * h3 q (a + 1) (b + 1) x := by
    intro x; unfold H3
    rcases x with _ | x
    · simp
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
  simp_rw [w, w', t1, t2, t3]
  have hp : 1 ≤ a + 1 ∧ 1 ≤ b + 1 ∧ 1 ≤ c + 1 := ⟨by omega, by omega, by omega⟩
  rw [H3, if_pos hp, if_pos hp, if_pos hp, if_pos hp, h3, dh3_deriv]
  unfold h1 h2 h3
  have s1 := Finset.sum_congr (rfl : antidiagonal (a + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {p.1}) (p.2 : AA) (dhPoly q {p.2, b + 1, c + 1})
  have s2 := Finset.sum_congr (rfl : antidiagonal (b + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {p.1}) (p.2 : AA) (dhPoly q {a + 1, p.2, c + 1})
  have s3 := Finset.sum_congr (rfl : antidiagonal (c + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {p.1}) (p.2 : AA) (dhPoly q {a + 1, b + 1, p.2})
  have s4 := Finset.sum_congr (rfl : antidiagonal (a + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {p.1, b + 1}) (p.2 : AA) (dhPoly q {p.2, c + 1})
  have s5 := Finset.sum_congr (rfl : antidiagonal (b + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {a + 1, p.1}) (p.2 : AA) (dhPoly q {p.2, c + 1})
  have s6 := Finset.sum_congr (rfl : antidiagonal (c + 1) = _) fun p _ =>
    mul_mul_mul_comm (p.1 : AA) (dhPoly q {a + 1, p.1}) (p.2 : AA) (dhPoly q {b + 1, p.2})
  rw [s1, s2, s3, s4, s5, s6]

lemma H2_comm (a b) : H2 q a b = H2 q b a := by
  unfold H2
  by_cases h : 1 ≤ a ∧ 1 ≤ b
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, h2_comm]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]
lemma g21_eq' : th 2 (G12 q) = v12 fun a b => (b : AA) * H2 q b a := by
  rw [g21_eq]; unfold v12; congr 1; funext a b c; dsimp only; rw [H2_comm q b c]
lemma g10_eq' : th 1 (G01 q) = v01 fun a b => (b : AA) * H2 q b a := by
  rw [g10_eq]; unfold v01; congr 1; funext a b c; dsimp only; rw [H2_comm q a b]
lemma g20_eq' : th 2 (G02 q) = v02 fun a b => (b : AA) * H2 q b a := by
  rw [g20_eq]; unfold v02; congr 1; funext a b c; dsimp only; rw [H2_comm q a c]

lemma K01_eq : (X 0 - X 1) * K01 q = X 1 * th 0 (G02 q) - X 0 * th 1 (G12 q) := by
  rw [g02_eq, g12_eq, sub_mul]
  unfold K01 v02 v12
  simp only [X0_mul, X1_mul, mk3_sub]
  congr 1; funext a b c
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | c <;>
    simp [H2] <;> ring_nf
lemma K02_eq : (X 0 - X 2) * K02 q = X 2 * th 0 (G01 q) - X 0 * th 2 (G12 q) := by
  rw [g01_eq, g21_eq', sub_mul]
  unfold K02 v01 v12
  simp only [X0_mul, X2_mul, mk3_sub]
  congr 1; funext a b c
  rcases a with _ | _ | a <;> rcases b with _ | b <;> rcases c with _ | _ | c <;>
    simp [H2] <;> ring_nf
lemma K12_eq : (X 1 - X 2) * K12 q = X 2 * th 1 (G01 q) - X 1 * th 2 (G02 q) := by
  rw [g10_eq', g20_eq', sub_mul]
  unfold K12 v01 v02
  simp only [X1_mul, X2_mul, mk3_sub]
  congr 1; funext a b c
  rcases a with _ | a <;> rcases b with _ | _ | b <;> rcases c with _ | _ | c <;>
    simp [H2] <;> ring_nf

end SeriesEq

section Alg

lemma alg_field {F : Type} [Field F] (X0 X1 X2 x0 x1 x2 s R0 R1 R2 : F)
    (g01 g02 g10 g12 g20 g21 K01 K02 K12 W : F)
    (hX01 : X0 - X1 ≠ 0) (hX02 : X0 - X2 ≠ 0) (hX12 : X1 - X2 ≠ 0)
    (hx01 : x0 - x1 ≠ 0) (hx02 : x0 - x2 ≠ 0) (hx12 : x1 - x2 ≠ 0)
    (hQ0 : 1 - s * R0 ≠ 0) (hQ1 : 1 - s * R1 ≠ 0) (hQ2 : 1 - s * R2 ≠ 0)
    (e01 : (X0 - X1) * ((x0 - x1) * ((1 - s * R0) * g01) + (1 - s * R0) * x1) = X1 * (x0 - x1))
    (e02 : (X0 - X2) * ((x0 - x2) * ((1 - s * R0) * g02) + (1 - s * R0) * x2) = X2 * (x0 - x2))
    (e10 : (X1 - X0) * ((x1 - x0) * ((1 - s * R1) * g10) + (1 - s * R1) * x0) = X0 * (x1 - x0))
    (e12 : (X1 - X2) * ((x1 - x2) * ((1 - s * R1) * g12) + (1 - s * R1) * x2) = X2 * (x1 - x2))
    (e20 : (X2 - X0) * ((x2 - x0) * ((1 - s * R2) * g20) + (1 - s * R2) * x0) = X0 * (x2 - x0))
    (e21 : (X2 - X1) * ((x2 - x1) * ((1 - s * R2) * g21) + (1 - s * R2) * x1) = X1 * (x2 - x1))
    (k01 : (x0 - x1) * K01 = x1 * g02 - x0 * g12)
    (k02 : (x0 - x2) * K02 = x2 * g01 - x0 * g21)
    (k12 : (x1 - x2) * K12 = x2 * g10 - x1 * g20)
    (hW : W = K01 + K02 + K12 + g01 * g02 + g10 * g12 + g20 * g21) :
    W = X1 * X2 / ((X0 - X1) * (X0 - X2) * (1 - s * R0) ^ 2) +
      X0 * X2 / ((X1 - X0) * (X1 - X2) * (1 - s * R1) ^ 2) +
      X0 * X1 / ((X2 - X0) * (X2 - X1) * (1 - s * R2) ^ 2) - 1 := by
  have hX10 : X1 - X0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hX01
  have hX20 : X2 - X0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hX02
  have hX21 : X2 - X1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hX12
  have hx10 : x1 - x0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hx01
  have hx20 : x2 - x0 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hx02
  have hx21 : x2 - x1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hx12
  have solve : ∀ {A B a b Q g : F}, A - B ≠ 0 → a - b ≠ 0 → Q ≠ 0 →
      (A - B) * ((a - b) * (Q * g) + Q * b) = B * (a - b) →
      g = B / ((A - B) * Q) - b / (a - b) := by
    intro A B a b Q g h1 h2 h3 h
    field_simp
    linear_combination h
  have g1 := solve hX01 hx01 hQ0 e01
  have g2 := solve hX02 hx02 hQ0 e02
  have g3 := solve hX10 hx10 hQ1 e10
  have g4 := solve hX12 hx12 hQ1 e12
  have g5 := solve hX20 hx20 hQ2 e20
  have g6 := solve hX21 hx21 hQ2 e21
  have K1 : K01 = x1 / (x0 - x1) * g02 + x0 / (x1 - x0) * g12 := by
    have : x0 / (x1 - x0) = - (x0 / (x0 - x1)) := by rw [← neg_sub x0 x1, div_neg]
    rw [this]; field_simp; linear_combination k01
  have K2 : K02 = x2 / (x0 - x2) * g01 + x0 / (x2 - x0) * g21 := by
    have : x0 / (x2 - x0) = - (x0 / (x0 - x2)) := by rw [← neg_sub x0 x2, div_neg]
    rw [this]; field_simp; linear_combination k02
  have K3 : K12 = x2 / (x1 - x2) * g10 + x1 / (x2 - x1) * g20 := by
    have : x1 / (x2 - x1) = - (x1 / (x1 - x2)) := by rw [← neg_sub x1 x2, div_neg]
    rw [this]; field_simp; linear_combination k12
  have one : x1 / (x0 - x1) * (x2 / (x0 - x2)) + x0 / (x1 - x0) * (x2 / (x1 - x2)) +
      x0 / (x2 - x0) * (x1 / (x2 - x1)) = 1 := by
    rw [← neg_sub x0 x1, ← neg_sub x0 x2, ← neg_sub x1 x2]
    field_simp
    ring
  have t1 : X1 * X2 / ((X0 - X1) * (X0 - X2) * (1 - s * R0) ^ 2) =
      (X1 / ((X0 - X1) * (1 - s * R0))) * (X2 / ((X0 - X2) * (1 - s * R0))) := by
    field_simp
  have t2 : X0 * X2 / ((X1 - X0) * (X1 - X2) * (1 - s * R1) ^ 2) =
      (X0 / ((X1 - X0) * (1 - s * R1))) * (X2 / ((X1 - X2) * (1 - s * R1))) := by
    field_simp
  have t3 : X0 * X1 / ((X2 - X0) * (X2 - X1) * (1 - s * R2) ^ 2) =
      (X0 / ((X2 - X0) * (1 - s * R2))) * (X1 / ((X2 - X1) * (1 - s * R2))) := by
    field_simp
  rw [hW, K1, K2, K3, g1, g2, g3, g4, g5, g6, t1, t2, t3]
  linear_combination -one

lemma alg_wronskian {F : Type} [Field F] (X0 X1 X2 s R0 R1 R2 W : F)
    (hX01 : X0 - X1 ≠ 0) (hX02 : X0 - X2 ≠ 0) (hX12 : X1 - X2 ≠ 0)
    (hQ0 : 1 - s * R0 ≠ 0) (hQ1 : 1 - s * R1 ≠ 0) (hQ2 : 1 - s * R2 ≠ 0)
    (hW : W = X1 * X2 / ((X0 - X1) * (X0 - X2) * (1 - s * R0) ^ 2) +
      X0 * X2 / ((X1 - X0) * (X1 - X2) * (1 - s * R1) ^ 2) +
      X0 * X1 / ((X2 - X0) * (X2 - X1) * (1 - s * R2) ^ 2) - 1)
    (M M' N N' D0 : F) (hD : D0 = (X0 - X1) * (X1 - X2) * (X0 - X2))
    (hM : M = D0 * (1 - s * R0) * (1 - s * R1) * (1 - s * R2))
    (hM' : M' = D0 * (-R0 * (1 - s * R1) * (1 - s * R2) - R1 * (1 - s * R0) * (1 - s * R2)
      - R2 * (1 - s * R0) * (1 - s * R1)))
    (hN : N = s * (X1 * X2 * (X1 - X2) * (1 - s * R1) * (1 - s * R2)
      - X0 * X2 * (X0 - X2) * (1 - s * R0) * (1 - s * R2)
      + X0 * X1 * (X0 - X1) * (1 - s * R0) * (1 - s * R1) - M))
    (hN' : N' = (X1 * X2 * (X1 - X2) * (1 - s * R1) * (1 - s * R2)
      - X0 * X2 * (X0 - X2) * (1 - s * R0) * (1 - s * R2)
      + X0 * X1 * (X0 - X1) * (1 - s * R0) * (1 - s * R1) - M) +
      s * (X1 * X2 * (X1 - X2) * (- R1 * (1 - s * R2) - R2 * (1 - s * R1))
      - X0 * X2 * (X0 - X2) * (- R0 * (1 - s * R2) - R2 * (1 - s * R0))
      + X0 * X1 * (X0 - X1) * (- R0 * (1 - s * R1) - R1 * (1 - s * R0)) - M')) :
    M * (M * W) = M * N' - N * M' := by
  have e : D0 * W = X1 * X2 * (X1 - X2) / (1 - s * R0) ^ 2 - X0 * X2 * (X0 - X2) / (1 - s * R1) ^ 2
      + X0 * X1 * (X0 - X1) / (1 - s * R2) ^ 2 - D0 := by
    rw [hW, hD, ← neg_sub X0 X1, ← neg_sub X0 X2, ← neg_sub X1 X2]
    field_simp
    ring
  have e2 : M * (M * W) = D0 * ((1 - s * R0) * (1 - s * R1) * (1 - s * R2)) ^ 2 * (D0 * W) := by
    rw [hM]; ring
  rw [e2, e, hN', hN, hM', hM]
  field_simp
  ring

end Alg

section Assembly
open MvPowerSeries

variable {d : ℕ} (q : Fin d → ℂ)

noncomputable def Pi' (i : Fin 3) : BB := Polynomial.aeval (X i : BB) (P q)
noncomputable def uu (i : Fin 3) : BB := -(C Polynomial.X * Pi' q i)
noncomputable def xA (i : Fin 3) : BB := X i * (PowerSeries.exp AA).subst (uu q i)
noncomputable def Rr (i : Fin 3) : BB := th i (Pi' q i)
noncomputable def QQ (i : Fin 3) : BB := 1 - C Polynomial.X * Rr q i

lemma X_dvd_P : Polynomial.X ∣ P q := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact P_zero q

lemma X_dvd_Pi (i) : (X i : BB) ∣ Pi' q i := by
  obtain ⟨p, hp⟩ := X_dvd_P q
  refine ⟨Polynomial.aeval (X i : BB) p, ?_⟩
  unfold Pi'; rw [hp, map_mul, Polynomial.aeval_X]

lemma X_dvd_uu (i) : (X i : BB) ∣ uu q i := by
  unfold uu; exact (Dvd.dvd.mul_left (X_dvd_Pi q i) _).neg_right

lemma xA_dvd (i) : (X i : BB) ∣ xA q i := ⟨_, rfl⟩

lemma xA_hasSubst : HasSubst (xA q) := by
  apply hasSubst_of_constantCoeff_zero
  intro i; unfold xA; simp

lemma dS_Pi (i) : dS (Pi' q i) = 0 := by
  unfold Pi'; rw [Derivation.map_aeval, dS_X, smul_zero]

lemma th_Pi (i j : Fin 3) : th i (Pi' q j) = if i = j then Rr q j else 0 := by
  by_cases h : i = j
  · subst h; simp [Rr]
  · rw [if_neg h]; unfold Pi'; rw [Derivation.map_aeval, th_X, if_neg h, smul_zero]

lemma dS_Rr (i) : dS (Rr q i) = 0 := by
  unfold Rr Pi'
  rw [Derivation.map_aeval, th_X, if_pos rfl, smul_eq_mul, Derivation.leibniz, Derivation.map_aeval,
    dS_X, smul_zero, smul_zero, smul_zero, add_zero]

lemma dS_QQ (i) : dS (QQ q i) = - Rr q i := by
  unfold QQ
  rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, dS_Rr, dS_C]
  simp

lemma dS_xA (i) : dS (xA q i) = -Pi' q i * xA q i := by
  unfold xA
  rw [Derivation.leibniz, dS_X, deriv_exp dS (fun _ => (Polynomial.derivative : AA →ₗ[ℂ] AA).toAddMonoidHom)
    (fun ν F => coeff_dS F ν) (uu q i) i (X_dvd_uu q i)]
  have : dS (uu q i) = - Pi' q i := by
    unfold uu
    rw [map_neg, Derivation.leibniz, dS_Pi, dS_C]; simp
  rw [this]; simp only [smul_eq_mul, mul_zero, add_zero]; ring

lemma th_xA (i j) : th i (xA q j) = (if i = j then QQ q j else 0) * xA q j := by
  unfold xA
  rw [Derivation.leibniz, th_X, deriv_exp (th i) (fun ν => AddMonoidHom.mulLeft ((ν i : ℕ) : AA))
    (fun ν F => coeff_th i F ν) (uu q j) j (X_dvd_uu q j)]
  have : th i (uu q j) = if i = j then - (C Polynomial.X * Rr q j) else 0 := by
    unfold uu
    rw [map_neg, Derivation.leibniz, th_Pi, th_C]; split_ifs <;> simp
  rw [this]; unfold QQ
  split_ifs
  · simp only [smul_eq_mul]; ring
  · simp

lemma sb_mul (f g : BB) : sb (xA q) (f * g) = sb (xA q) f * sb (xA q) g := subst_mul (xA_hasSubst q) f g
lemma sb_add (f g : BB) : sb (xA q) (f + g) = sb (xA q) f + sb (xA q) g := subst_add (xA_hasSubst q) f g
lemma sb_sub (f g : BB) : sb (xA q) (f - g) = sb (xA q) f - sb (xA q) g := subst_sub (xA_hasSubst q) f g
lemma sb_X (i) : sb (xA q) (X i) = xA q i := subst_X (xA_hasSubst q) i
lemma sb_zero : sb (xA q) 0 = 0 := by
  have := sb_sub q 0 0; simpa using this

lemma dS_sb (f : BB) : dS (sb (xA q) f) = sb (xA q) (dS f) + (-Pi' q 0 * sb (xA q) (th 0 f) +
    -Pi' q 1 * sb (xA q) (th 1 f) + -Pi' q 2 * sb (xA q) (th 2 f)) :=
  deriv_subst dS (fun _ => (Polynomial.derivative : AA →ₗ[ℂ] AA).toAddMonoidHom)
    (fun ν F => coeff_dS F ν) Polynomial.derivative dS_C (xA q) (fun i => -Pi' q i) (xA_hasSubst q)
    (xA_dvd q) (dS_xA q) f (dS f) (fun ν => coeff_dS f ν)

lemma th_sb (i : Fin 3) (f : BB) : th i (sb (xA q) f) = QQ q i * sb (xA q) (th i f) := by
  have := deriv_subst (th i) (fun ν => AddMonoidHom.mulLeft ((ν i : ℕ) : AA))
    (fun ν F => coeff_th i F ν) (fun _ => 0) (fun r => by rw [th_C, map_zero]) (xA q)
    (fun j => if i = j then QQ q j else 0) (xA_hasSubst q)
    (xA_dvd q) (th_xA q i) f 0 (fun ν => by simp)
  rw [this, sb_zero]
  fin_cases i <;> simp

lemma ev_aeval (s : ℂ) (i : Fin 3) (p : Polynomial ℂ) :
    ev s (Polynomial.aeval (X i : BB) p) = Polynomial.aeval (X i : MvPowerSeries (Fin 3) ℂ) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have h1 : ev s (X i) = X i := by simp [ev]
  rw [h1]
  congr 1
  ext r : 1
  simp [ev, MvPowerSeries.algebraMap_apply]

lemma ev_C (s : ℂ) (p : AA) : ev s (C p) = C (p.eval s) := by simp [ev]
lemma ev_X (s : ℂ) (i) : ev s (X i) = X i := by simp [ev]

lemma ev_xA (s : ℂ) (i : Fin 3) : ev s (xA q i) = xSeries q s i := by
  unfold xA xSeries
  rw [map_mul, ev_X]
  congr 1
  have hs : PowerSeries.HasSubst (uu q i) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    obtain ⟨b, hb⟩ := X_dvd_uu q i
    rw [hb]; simp
  have := PowerSeries.map_subst hs (h := Polynomial.evalRingHom s) (PowerSeries.exp AA)
  refine this.trans ?_
  rw [PowerSeries.map_exp]
  congr 1
  change ev s (uu q i) = _
  unfold uu Pi'
  rw [map_neg, map_mul, ev_aeval, ev_C, Polynomial.eval_X]

lemma ev_sb (s : ℂ) (f : BB) : ev s (sb (xA q) f) = (ev s f).subst (xSeries q s) := by
  have := MvPowerSeries.map_subst (xA_hasSubst q) (h := Polynomial.evalRingHom s) f
  refine this.trans ?_
  congr 1
  funext i; exact ev_xA q s i

lemma xSeries_zero (i : Fin 3) : xSeries q 0 i = X i := by
  unfold xSeries
  rw [map_zero, zero_mul, neg_zero, PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

lemma ev0_sb (f : BB) : ev 0 (sb (xA q) f) = ev 0 f := by
  rw [ev_sb]
  have : xSeries q 0 = X := funext (xSeries_zero q)
  rw [this, subst_self]; rfl

lemma dS_th (i) (f : BB) : dS (th i f) = th i (dS f) := by
  ext1 ν
  rw [coeff_dS, coeff_th, coeff_th, coeff_dS, Polynomial.derivative_mul]; simp

/-- `x ∂F_{0,1}/∂x = P(z)`. -/
lemma phat (i : Fin 3) (p : BB) (h : dS p = p * th i p) (hj : ∀ j, j ≠ i → th j p = 0)
    (h0 : ev 0 p = Polynomial.aeval (X i : MvPowerSeries (Fin 3) ℂ) (P q)) :
    sb (xA q) p = Pi' q i := by
  rw [← sub_eq_zero]
  apply ode_unique 1 (sb (xA q) (th i p))
  · rw [map_one]; exact one_ne_zero
  · rw [map_sub, dS_Pi, dS_sb, h, sb_mul]
    fin_cases i
    · rw [hj 1 (by decide), hj 2 (by decide), sb_zero]; simp; ring
    · rw [hj 0 (by decide), hj 2 (by decide), sb_zero]; simp; ring
    · rw [hj 0 (by decide), hj 1 (by decide), sb_zero]; simp; ring
  · rw [map_sub, ev0_sb, h0]; unfold Pi'; rw [ev_aeval, sub_self]

lemma X_sub_ne {R : Type} [CommRing R] [Nontrivial R] {i j : Fin 3} (h : i ≠ j) :
    (X i - X j : MvPowerSeries (Fin 3) R) ≠ 0 := by
  classical
  intro h0
  have := congrArg (coeff (Finsupp.single i 1)) h0
  rw [map_sub, coeff_X, coeff_X, if_pos rfl, if_neg] at this
  · simp at this
  · intro h1
    have := DFunLike.congr_fun h1 i
    simp [Finsupp.single_apply, h.symm] at this

/-- The formula for `x₁ ∂F_{0,2}/∂x₁`. -/
lemma ghat (i j : Fin 3) (hij : i ≠ j) (G J pi pj : BB)
    (hpi : sb (xA q) pi = Pi' q i) (hpj : sb (xA q) pj = Pi' q j)
    (hJ : (X i - X j) * J = X j * pi - X i * pj) (hG : dS (sb (xA q) G) = sb (xA q) J)
    (hG0 : ev 0 G = 0) :
    (X i - X j) * ((xA q i - xA q j) * (QQ q i * sb (xA q) (th i G)) + QQ q i * xA q j) =
      X j * (xA q i - xA q j) := by
  rw [← th_sb]
  have hJ' := congrArg (sb (xA q)) hJ
  rw [sb_mul, sb_sub, sb_sub, sb_mul, sb_mul, hpi, hpj, sb_X, sb_X] at hJ'
  have hY : dS (th i (sb (xA q) G)) = th i (sb (xA q) J) := by rw [dS_th, hG]
  have hT := congrArg (th i) hJ'
  rw [Derivation.leibniz, map_sub, map_sub, Derivation.leibniz, Derivation.leibniz, th_xA, th_xA,
    th_Pi, th_Pi] at hT
  simp only [smul_eq_mul, zero_mul, sub_zero, mul_zero, add_zero, zero_add, if_true, if_neg hij] at hT
  rw [← sub_eq_zero]
  apply ode_unique (xA q i - xA q j) (dS (xA q i - xA q j))
  · rw [map_sub, ev_xA, ev_xA, xSeries_zero, xSeries_zero]; exact X_sub_ne hij
  · simp only [map_sub, map_add, Derivation.leibniz, dS_X, dS_QQ, dS_xA, hY, smul_eq_mul]
    linear_combination (X i - X j) * (xA q i - xA q j) * hT - (X i - X j) * QQ q i * xA q i * hJ'
  · have e0 : ev 0 (th i (sb (xA q) G)) = 0 := by
      have : ev 0 (sb (xA q) G) = 0 := by rw [ev0_sb, hG0]
      ext1 ν
      have h1 := congrArg (coeff ν) this
      rw [coeff_ev] at h1 ⊢
      rw [coeff_th, Polynomial.eval_mul, h1]; simp
    have eQ : ev 0 (QQ q i) = 1 := by
      unfold QQ; rw [map_sub, map_one, map_mul, ev_C, Polynomial.eval_X, map_zero, zero_mul, sub_zero]
    simp only [map_sub, map_mul, map_add, e0, eQ, ev_X, ev_xA, xSeries_zero]
    ring

end Assembly

section Roots
open MvPowerSeries

/-- Pole expansion of `1/Q` with simple roots. -/
lemma pole_expansion {K : Type} [Field K] [Algebra ℂ K] (Q : Polynomial ℂ)
    (hnd : Q.roots.Nodup) (hdeg : Q.natDegree ≠ 0) (ξ : K)
    (hξ : ∀ a ∈ Q.roots.toFinset, ξ ≠ algebraMap ℂ K a) :
    (Polynomial.aeval ξ Q)⁻¹ = ∑ a ∈ Q.roots.toFinset,
      algebraMap ℂ K ((Polynomial.derivative Q).eval a)⁻¹ * (ξ - algebraMap ℂ K a)⁻¹ := by
  classical
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hdeg
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
  have hsp : Q.Splits := IsAlgClosed.splits Q
  have hprod : Q = Polynomial.C Q.leadingCoeff * Lagrange.nodal Q.roots.toFinset id := by
    conv_lhs => rw [hsp.eq_prod_roots]
    rw [Lagrange.nodal, Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    rfl
  have hne : Q.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    have := hsp.natDegree_eq_card_roots
    rw [h] at this; exact hdeg (by simpa using this)
  have hinj : Set.InjOn (fun a : ℂ => algebraMap ℂ K a) Q.roots.toFinset :=
    (algebraMap ℂ K).injective.injOn
  have h1 := Lagrange.eval_interpolate_not_at_node (s := Q.roots.toFinset)
    (v := fun a : ℂ => algebraMap ℂ K a) 1 hξ
  rw [Lagrange.interpolate_one hinj hne, Polynomial.eval_one] at h1
  have h2 : Polynomial.aeval ξ Q = algebraMap ℂ K Q.leadingCoeff *
      Polynomial.eval ξ (Lagrange.nodal Q.roots.toFinset fun a : ℂ => algebraMap ℂ K a) := by
    conv_lhs => rw [hprod]
    rw [map_mul, Polynomial.aeval_C, Lagrange.eval_nodal, Lagrange.nodal, map_prod]
    simp
  have h3 : ∀ a ∈ Q.roots.toFinset, algebraMap ℂ K ((Polynomial.derivative Q).eval a)⁻¹ =
      (algebraMap ℂ K Q.leadingCoeff)⁻¹ *
        Lagrange.nodalWeight Q.roots.toFinset (fun a : ℂ => algebraMap ℂ K a) a := by
    intro a ha
    have e1 : (Polynomial.derivative Q).eval a = Q.leadingCoeff *
        ∏ b ∈ Q.roots.toFinset.erase a, (a - b) := by
      conv_lhs => rw [hprod]
      rw [Polynomial.derivative_C_mul, Polynomial.eval_C_mul]
      have := Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : ℂ → ℂ)) ha
      simp only [id] at this ⊢
      rw [this, Lagrange.eval_nodal]; rfl
    rw [e1, Lagrange.nodalWeight, mul_inv, map_mul, map_inv₀, map_inv₀, map_prod, Finset.prod_inv_distrib]
    simp
  rw [h2, mul_inv]
  have h4 : (Polynomial.eval ξ (Lagrange.nodal Q.roots.toFinset fun a : ℂ => algebraMap ℂ K a))⁻¹ =
      ∑ i ∈ Q.roots.toFinset, Lagrange.nodalWeight Q.roots.toFinset (fun a : ℂ => algebraMap ℂ K a) i *
        (ξ - algebraMap ℂ K i)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    simpa using h1.symm
  rw [h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h3 a ha, mul_assoc]

/-- the series `∏ z_i / (a - z_i)` -/
noncomputable def GB (a : ℂ) : BB := mk3 fun x y z =>
  if (1 ≤ x ∧ 1 ≤ y) ∧ 1 ≤ z then Polynomial.C (a⁻¹ ^ (x + y + z)) else 0

lemma C_mk3 (c : AA) (f) : C c * mk3 f = mk3 fun x y z => c * f x y z := by
  ext1 ν; rw [coeff_C_mul]; rfl

lemma canc (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    Polynomial.C a * Polynomial.C (a⁻¹ ^ (n + 1)) = Polynomial.C (a⁻¹ ^ n) := by
  rw [← Polynomial.C_mul, pow_succ]; congr 1; field_simp

lemma step (a : ℂ) (ha : a ≠ 0) (c : Prop) [Decidable c] (n z : ℕ) :
    Polynomial.C a * (if c ∧ 1 ≤ z then Polynomial.C (a⁻¹ ^ (n + z)) else 0) -
      (if z = 0 then 0 else if c ∧ 1 ≤ z - 1 then Polynomial.C (a⁻¹ ^ (n + (z - 1))) else 0) =
    if c ∧ z = 1 then Polynomial.C (a⁻¹ ^ n) else 0 := by
  by_cases hc : c
  · rcases z with _ | _ | z
    · simp
    · rw [if_pos ⟨hc, by omega⟩, if_neg (by omega), if_neg (by simp), if_pos ⟨hc, by omega⟩, canc a ha]
      simp
    · rw [if_pos ⟨hc, by omega⟩, if_neg (by omega), if_pos ⟨hc, by omega⟩, if_neg (by omega),
        ← add_assoc n (z + 1) 1, canc a ha]
      simp
  · simp [hc]

lemma GB_eq (a : ℂ) (ha : a ≠ 0) :
    (C (Polynomial.C a) - X 0) * ((C (Polynomial.C a) - X 1) * ((C (Polynomial.C a) - X 2) * GB a)) =
      (X 0 * (X 1 * X 2) : BB) := by
  have e2 : (C (Polynomial.C a) - X 2) * GB a = mk3 fun x y z =>
      if (1 ≤ x ∧ z = 1) ∧ 1 ≤ y then Polynomial.C (a⁻¹ ^ (x + y)) else 0 := by
    unfold GB
    rw [sub_mul, C_mk3, X2_mul, mk3_sub]
    congr 1; funext x y z
    refine (step a ha (1 ≤ x ∧ 1 ≤ y) (x + y) z).trans ?_
    exact if_congr (by tauto) rfl rfl
  have e1 : (C (Polynomial.C a) - X 1) * (mk3 fun x y z =>
      if (1 ≤ x ∧ z = 1) ∧ 1 ≤ y then Polynomial.C (a⁻¹ ^ (x + y)) else 0) = mk3 fun x y z =>
      if (y = 1 ∧ z = 1) ∧ 1 ≤ x then Polynomial.C (a⁻¹ ^ (0 + x)) else 0 := by
    rw [sub_mul, C_mk3, X1_mul, mk3_sub]
    congr 1; funext x y z
    refine (step a ha (1 ≤ x ∧ z = 1) x y).trans ?_
    rw [zero_add]
    exact if_congr (by tauto) rfl rfl
  have e0 : (C (Polynomial.C a) - X 0) * (mk3 fun x y z =>
      if (y = 1 ∧ z = 1) ∧ 1 ≤ x then Polynomial.C (a⁻¹ ^ (0 + x)) else 0) = mk3 fun x y z =>
      if (y = 1 ∧ z = 1) ∧ x = 1 then Polynomial.C (a⁻¹ ^ 0) else 0 := by
    rw [sub_mul, C_mk3, X0_mul, mk3_sub]
    congr 1; funext x y z
    exact step a ha (y = 1 ∧ z = 1) 0 x
  rw [e2, e1, e0, X2_eq]
  unfold u2
  rw [X1_mul, X0_mul]
  congr 1; funext x y z
  rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> simp

/-- The closed formula in terms of the branch points. -/
lemma root_form (Q : Polynomial ℂ) (hQ0 : Q.eval 0 = 1) (hnd : Q.roots.Nodup) (s : ℂ)
    (Fs : MvPowerSeries (Fin 3) ℂ) (Qs : Fin 3 → MvPowerSeries (Fin 3) ℂ)
    (hQs : ∀ i, Qs i = Polynomial.aeval (X i : MvPowerSeries (Fin 3) ℂ) Q)
    (hne : ∀ i j : Fin 3, i ≠ j → (X i - X j : MvPowerSeries (Fin 3) ℂ) ≠ 0)
    (hF : ((X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * Qs 0 * Qs 1 * Qs 2) * Fs =
      C s * (X 1 * X 2 * (X 1 - X 2) * Qs 1 * Qs 2 - X 0 * X 2 * (X 0 - X 2) * Qs 0 * Qs 2
        + X 0 * X 1 * (X 0 - X 1) * Qs 0 * Qs 1 -
        (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * Qs 0 * Qs 1 * Qs 2)) :
    Fs = ∑ a ∈ Q.roots.toFinset,
      C (-(s / (a * (Polynomial.derivative Q).eval a))) * ev 0 (GB a) := by
  have hX01 := hne 0 1 (by decide)
  have hX12 := hne 1 2 (by decide)
  have hX02 := hne 0 2 (by decide)
  have hQne : ∀ i, Qs i ≠ 0 := by
    intro i h
    have h1 := congrArg constantCoeff (hQs i)
    rw [h, map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    have h2 : (constantCoeff (σ := Fin 3) (R := ℂ)).comp (algebraMap ℂ (MvPowerSeries (Fin 3) ℂ)) =
        RingHom.id ℂ := by ext r; simp [MvPowerSeries.algebraMap_apply]
    rw [h2, constantCoeff_X] at h1
    have : Polynomial.eval₂ (RingHom.id ℂ) 0 Q = Q.eval 0 := rfl
    rw [this, hQ0] at h1
    exact zero_ne_one h1
  have hM : (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * Qs 0 * Qs 1 * Qs 2 ≠
      (0 : MvPowerSeries (Fin 3) ℂ) :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hX01 hX12) hX02) (hQne 0)) (hQne 1)) (hQne 2)
  by_cases hdeg : Q.natDegree = 0
  · have h1 : Q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hQ0 ⊢
      rw [Polynomial.eval_C] at hQ0; rw [hQ0]; rfl
    have h2 : Q.roots.toFinset = ∅ := by rw [h1]; simp
    rw [h2, Finset.sum_empty]
    have h3 : ∀ i, Qs i = 1 := fun i => by rw [hQs, h1, map_one]
    apply mul_left_cancel₀ hM
    rw [hF, h3, h3, h3]; ring
  apply mul_left_cancel₀ hM
  rw [hF]
  apply IsFractionRing.injective (MvPowerSeries (Fin 3) ℂ) (FractionRing (MvPowerSeries (Fin 3) ℂ))
  set ι := algebraMap (MvPowerSeries (Fin 3) ℂ) (FractionRing (MvPowerSeries (Fin 3) ℂ)) with hι
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hιne : ∀ x, x ≠ 0 → ι x ≠ 0 := fun x hx h => hx (hinj (by rw [h, map_zero]))
  have hCa : ∀ a : ℂ, algebraMap ℂ (FractionRing (MvPowerSeries (Fin 3) ℂ)) a = ι (C a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply ℂ (MvPowerSeries (Fin 3) ℂ), MvPowerSeries.algebraMap_apply]
    rfl
  have hXa : ∀ (i : Fin 3) (a : ℂ), ι (X i) - ι (C a) ≠ 0 := by
    intro i a
    rw [← map_sub]
    apply hιne
    classical
    intro h
    have := congrArg (coeff (Finsupp.single i 1)) h
    rw [map_sub, coeff_X, if_pos rfl, coeff_C, if_neg (by simp)] at this
    simp at this
  have hroot0 : ∀ a ∈ Q.roots.toFinset, a ≠ 0 := by
    rintro a ha rfl
    rw [Multiset.mem_toFinset] at ha
    have := Polynomial.isRoot_of_mem_roots ha
    rw [Polynomial.IsRoot, hQ0] at this; exact one_ne_zero this
  have hCne : ∀ a : ℂ, a ≠ 0 → ι (C a) ≠ 0 := by
    intro a ha; rw [← hCa]
    exact (map_ne_zero _).2 ha
  have pf : ∀ i, (ι (Qs i))⁻¹ = ∑ a ∈ Q.roots.toFinset,
      ι (C ((Polynomial.derivative Q).eval a)⁻¹) * (ι (X i) - ι (C a))⁻¹ := by
    intro i
    have := pole_expansion (K := FractionRing (MvPowerSeries (Fin 3) ℂ)) Q hnd hdeg (ι (X i))
      (fun a _ h => hXa i a (by rw [h, hCa, sub_self]))
    simp_rw [hCa] at this
    rw [← this, hQs, hι, Polynomial.aeval_algebraMap_apply]
  have pf0 : (1 : FractionRing (MvPowerSeries (Fin 3) ℂ)) = ∑ a ∈ Q.roots.toFinset,
      ι (C ((Polynomial.derivative Q).eval a)⁻¹) * (0 - ι (C a))⁻¹ := by
    have := pole_expansion (K := FractionRing (MvPowerSeries (Fin 3) ℂ)) Q hnd hdeg 0
      (fun a ha h => hroot0 a ha ((_root_.map_eq_zero _).1 h.symm))
    simp_rw [hCa] at this
    rw [← this]
    have h2 : Polynomial.aeval (0 : FractionRing (MvPowerSeries (Fin 3) ℂ)) Q =
        algebraMap ℂ _ (Q.eval 0) := by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero]
    rw [h2, hQ0, map_one, inv_one]
  have hG : ∀ a ∈ Q.roots.toFinset, ι (ev 0 (GB a)) = ι (X 0) * ι (X 1) * ι (X 2) /
      ((ι (C a) - ι (X 0)) * (ι (C a) - ι (X 1)) * (ι (C a) - ι (X 2))) := by
    intro a ha
    have h1 := congrArg (fun t => ι (ev 0 t)) (GB_eq a (hroot0 a ha))
    have eC : ev 0 (C (Polynomial.C a)) = C a := by simp [ev]
    have eX : ∀ i, ev 0 (X i) = X i := by intro i; simp [ev]
    simp only [map_mul, map_sub, eC, eX] at h1
    have n : ∀ i, ι (C a) - ι (X i) ≠ 0 := fun i => by
      rw [← neg_sub]; exact neg_ne_zero.2 (hXa i a)
    have n0 := n 0
    have n1 := n 1
    have n2 := n 2
    field_simp
    linear_combination h1
  have q0 := hιne _ (hQne 0)
  have q1 := hιne _ (hQne 1)
  have q2 := hιne _ (hQne 2)
  have key : (ι (X 0) - ι (X 1)) * (ι (X 1) - ι (X 2)) * (ι (X 0) - ι (X 2)) *
      ι (∑ a ∈ Q.roots.toFinset,
      C (-(s / (a * (Polynomial.derivative Q).eval a))) * ev 0 (GB a)) =
      ι (C s) * (ι (X 1) * ι (X 2) * (ι (X 1) - ι (X 2)) * (ι (Qs 0))⁻¹
        - ι (X 0) * ι (X 2) * (ι (X 0) - ι (X 2)) * (ι (Qs 1))⁻¹
        + ι (X 0) * ι (X 1) * (ι (X 0) - ι (X 1)) * (ι (Qs 2))⁻¹
        - (ι (X 0) - ι (X 1)) * (ι (X 1) - ι (X 2)) * (ι (X 0) - ι (X 2)) * 1) := by
    rw [pf 0, pf 1, pf 2, pf0, map_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_mul, hG a ha]
    have ha0 := hCne a (hroot0 a ha)
    have e1 : ι (C (-(s / (a * (Polynomial.derivative Q).eval a)))) =
        - (ι (C s) * (ι (C a))⁻¹ * ι (C ((Polynomial.derivative Q).eval a)⁻¹)) := by
      rw [← hCa, ← hCa, ← hCa, ← hCa, ← map_inv₀, ← map_mul, ← map_mul, ← map_neg]
      congr 1
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [e1]
    have n0 := hXa 0 a
    have n1 := hXa 1 a
    have n2 := hXa 2 a
    have n0' : ι (C a) - ι (X 0) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 n0
    have n1' : ι (C a) - ι (X 1) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 n1
    have n2' : ι (C a) - ι (X 2) ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 n2
    rw [← neg_sub (ι (C a)) (ι (X 0)), ← neg_sub (ι (C a)) (ι (X 1)), ← neg_sub (ι (C a)) (ι (X 2)),
      zero_sub]
    generalize ι (C ((Polynomial.derivative Q).eval a)⁻¹) = lam at *
    generalize ι (C a) = α at *
    generalize ι (C s) = σ at *
    generalize ι (X 0) = x0 at *
    generalize ι (X 1) = x1 at *
    generalize ι (X 2) = x2 at *
    field_simp
    ring
  simp only [map_mul, map_sub, map_add]
  have : ∀ D F : FractionRing (MvPowerSeries (Fin 3) ℂ), D * ι (Qs 0) * ι (Qs 1) * ι (Qs 2) * F =
      ι (Qs 0) * ι (Qs 1) * ι (Qs 2) * (D * F) := fun D F => by ring
  rw [this, key]
  field_simp

end Roots

section Key
open MvPowerSeries

variable {d : ℕ} (q : Fin d → ℂ)

lemma coeff_aeval_P (i : Fin 3) (ν : Fin 3 →₀ ℕ) :
    coeff ν (Polynomial.aeval (X i : MvPowerSeries (Fin 3) ℂ) (P q)) =
      if ν = Finsupp.single i (ν i) then weight q (ν i) else 0 := by
  classical
  unfold P
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  have h1 : ∀ k, coeff ν ((algebraMap ℂ (MvPowerSeries (Fin 3) ℂ)) (weight q k) * X i ^ k) =
      if ν = Finsupp.single i k then weight q k else 0 := by
    intro k
    rw [MvPowerSeries.algebraMap_apply]
    change coeff ν (C (weight q k) * X i ^ k) = _
    rw [coeff_C_mul, coeff_X_pow]; simp
  simp_rw [h1]
  by_cases h : ν = Finsupp.single i (ν i)
  · rw [if_pos h]
    by_cases hk : ν i ∈ Finset.Icc 1 d
    · rw [Finset.sum_eq_single (ν i)]
      · rw [if_pos h]
      · intro b _ hb
        rw [if_neg]; intro h'
        apply hb
        have := DFunLike.congr_fun h' i
        simpa using this.symm
      · intro h'; exact absurd hk h'
    · rw [Finset.sum_eq_zero]
      · unfold weight; rw [dif_neg]; simpa using hk
      · intro b hb
        rw [if_neg]; rintro h'
        apply hk
        have := DFunLike.congr_fun h' i
        rw [this]; simpa using hb
  · rw [if_neg h, Finset.sum_eq_zero]
    intro b _
    rw [if_neg]; intro h'
    apply h
    have := DFunLike.congr_fun h' i
    simp at this
    rw [this]; exact h'

lemma h1_eval0 (w : ℕ → ℂ) (hw : w 0 = 0) (a : ℕ) : (a : ℂ) * (h1 w a).eval 0 = w a := by
  unfold h1
  rw [dhPoly_eval_zero, if_pos (by simp), Multiset.sum_singleton]
  rcases a with _ | a
  · simp [hw]
  · have : ((a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast a.succ_ne_zero
    field_simp

lemma weight_zero : weight q 0 = 0 := by unfold weight; simp

lemma ev0_p0 : ev 0 (p0 (weight q)) = Polynomial.aeval (X 0 : MvPowerSeries (Fin 3) ℂ) (P q) := by
  ext1 ν
  rw [coeff_ev, coeff_aeval_P, p0_eq]; unfold u0; rw [coeff_mk3]
  have : ν = Finsupp.single 0 (ν 0) ↔ ν 1 = 0 ∧ ν 2 = 0 := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [h1, h2]
  simp only [this]
  by_cases h1 : ν 1 = 0 <;> by_cases h2 : ν 2 = 0 <;>
    simp [h1, h2, h1_eval0 (weight q) (weight_zero q)]
lemma ev0_p1 : ev 0 (p1 (weight q)) = Polynomial.aeval (X 1 : MvPowerSeries (Fin 3) ℂ) (P q) := by
  ext1 ν
  rw [coeff_ev, coeff_aeval_P, p1_eq]; unfold u1; rw [coeff_mk3]
  have : ν = Finsupp.single 1 (ν 1) ↔ ν 0 = 0 ∧ ν 2 = 0 := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [h1, h2]
  simp only [this]
  by_cases h1 : ν 0 = 0 <;> by_cases h2 : ν 2 = 0 <;>
    simp [h1, h2, h1_eval0 (weight q) (weight_zero q)]
lemma ev0_p2 : ev 0 (p2 (weight q)) = Polynomial.aeval (X 2 : MvPowerSeries (Fin 3) ℂ) (P q) := by
  ext1 ν
  rw [coeff_ev, coeff_aeval_P, p2_eq]; unfold u2; rw [coeff_mk3]
  have : ν = Finsupp.single 2 (ν 2) ↔ ν 0 = 0 ∧ ν 1 = 0 := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [h1, h2]
  simp only [this]
  by_cases h1 : ν 0 = 0 <;> by_cases h2 : ν 1 = 0 <;>
    simp [h1, h2, h1_eval0 (weight q) (weight_zero q)]

lemma th_mk3_zero (i : Fin 3) (f : ℕ → ℕ → ℕ → AA)
    (h : ∀ ν : Fin 3 →₀ ℕ, ν i ≠ 0 → f (ν 0) (ν 1) (ν 2) = 0) : th i (mk3 f) = 0 := by
  ext1 ν; rw [coeff_th, coeff_mk3]
  by_cases h0 : ν i = 0
  · simp [h0]
  · rw [h ν h0]; simp

lemma ev0_mk3 (f : ℕ → ℕ → ℕ → AA) (h : ∀ a b c, (f a b c).eval 0 = 0) : ev 0 (mk3 f) = 0 := by
  ext1 ν; rw [coeff_ev, coeff_mk3, h]; simp

lemma H2_eval0 (w : ℕ → ℂ) (a b : ℕ) : (H2 w a b).eval 0 = 0 := by
  unfold H2 h2; split_ifs
  · rw [dhPoly_eval_zero, if_neg (by simp)]
  · simp
lemma H3_eval0 (w : ℕ → ℂ) (a b c : ℕ) : (H3 w a b c).eval 0 = 0 := by
  unfold H3 h3; split_ifs
  · rw [dhPoly_eval_zero, if_neg (by simp)]
  · simp

lemma ev_F3 (w : ℕ → ℂ) (s : ℂ) : ev s (F3 w) = freeEnergy03 w s := by
  ext1 ν
  rw [coeff_ev]; unfold F3; rw [coeff_mk3]
  change _ = if 1 ≤ ν 0 ∧ 1 ≤ ν 1 ∧ 1 ≤ ν 2 then doubleHurwitz w s 0 {ν 0, ν 1, ν 2} else 0
  unfold H3 h3
  split_ifs
  · rw [dhPoly_eval]
  · simp

lemma dS_sG (G J pa pb : BB) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : dS G = J + pa * th i G + pb * th j G) (hk : th k G = 0)
    (ha : sb (xA q) pa = Pi' q i) (hb : sb (xA q) pb = Pi' q j) :
    dS (sb (xA q) G) = sb (xA q) J := by
  rw [dS_sb, h, sb_add, sb_add, sb_mul, sb_mul, ha, hb]
  have hk' : sb (xA q) (th k G) = 0 := by rw [hk, sb_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk hk' ⊢ <;> rw [hk'] <;> ring

/-- The free energy `F_{0,3}` in closed form. -/
theorem formal_key (s : ℂ) :
    ((X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * ev s (QQ q 0) * ev s (QQ q 1) * ev s (QQ q 2)) *
      (freeEnergy03 (weight q) s).subst (xSeries q s) =
      C s * (X 1 * X 2 * (X 1 - X 2) * ev s (QQ q 1) * ev s (QQ q 2)
        - X 0 * X 2 * (X 0 - X 2) * ev s (QQ q 0) * ev s (QQ q 2)
        + X 0 * X 1 * (X 0 - X 1) * ev s (QQ q 0) * ev s (QQ q 1) -
        (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * ev s (QQ q 0) * ev s (QQ q 1) * ev s (QQ q 2)) := by
  set w := weight q with hw
  -- F_{0,1}
  have P0 : sb (xA q) (p0 w) = Pi' q 0 := by
    apply phat q 0 _ (E1_0 w) _ (ev0_p0 q)
    intro j hj; rw [p0_eq]; unfold u0; apply th_mk3_zero; intro ν hν
    fin_cases j
    · exact absurd rfl hj
    · simp at hν; simp [hν]
    · simp at hν; simp [hν]
  have P1 : sb (xA q) (p1 w) = Pi' q 1 := by
    apply phat q 1 _ (E1_1 w) _ (ev0_p1 q)
    intro j hj; rw [p1_eq]; unfold u1; apply th_mk3_zero; intro ν hν
    fin_cases j
    · simp at hν; simp [hν]
    · exact absurd rfl hj
    · simp at hν; simp [hν]
  have P2 : sb (xA q) (p2 w) = Pi' q 2 := by
    apply phat q 2 _ (E1_2 w) _ (ev0_p2 q)
    intro j hj; rw [p2_eq]; unfold u2; apply th_mk3_zero; intro ν hν
    fin_cases j
    · simp at hν; simp [hν]
    · simp at hν; simp [hν]
    · exact absurd rfl hj
  -- F_{0,2}
  have t01 : th 2 (G01 w) = 0 := by
    unfold G01 v01; apply th_mk3_zero; intro ν hν; simp [hν]
  have t02 : th 1 (G02 w) = 0 := by
    unfold G02 v02; apply th_mk3_zero; intro ν hν; simp [hν]
  have t12 : th 0 (G12 w) = 0 := by
    unfold G12 v12; apply th_mk3_zero; intro ν hν; simp [hν]
  have D01 := dS_sG q (G01 w) (J01 w) _ _ 0 1 2 (by decide) (by decide) (by decide) (E2_01 w) t01 P0 P1
  have D02 := dS_sG q (G02 w) (J02 w) _ _ 0 2 1 (by decide) (by decide) (by decide) (E2_02 w) t02 P0 P2
  have D12 := dS_sG q (G12 w) (J12 w) _ _ 1 2 0 (by decide) (by decide) (by decide) (E2_12 w) t12 P1 P2
  have z01 : ev 0 (G01 w) = 0 := by
    unfold G01 v01; apply ev0_mk3; intro a b c; split_ifs <;> simp [H2_eval0]
  have z02 : ev 0 (G02 w) = 0 := by
    unfold G02 v02; apply ev0_mk3; intro a b c; split_ifs <;> simp [H2_eval0]
  have z12 : ev 0 (G12 w) = 0 := by
    unfold G12 v12; apply ev0_mk3; intro a b c; split_ifs <;> simp [H2_eval0]
  have g01 := ghat q 0 1 (by decide) _ _ _ _ P0 P1 (J01_eq w) D01 z01
  have g10 := ghat q 1 0 (by decide) _ _ _ _ P1 P0 (by linear_combination -(J01_eq w)) D01 z01
  have g02 := ghat q 0 2 (by decide) _ _ _ _ P0 P2 (J02_eq w) D02 z02
  have g20 := ghat q 2 0 (by decide) _ _ _ _ P2 P0 (by linear_combination -(J02_eq w)) D02 z02
  have g12 := ghat q 1 2 (by decide) _ _ _ _ P1 P2 (J12_eq w) D12 z12
  have g21 := ghat q 2 1 (by decide) _ _ _ _ P2 P1 (by linear_combination -(J12_eq w)) D12 z12
  -- F_{0,3}
  have k01 := congrArg (sb (xA q)) (K01_eq w)
  have k02 := congrArg (sb (xA q)) (K02_eq w)
  have k12 := congrArg (sb (xA q)) (K12_eq w)
  simp only [sb_mul, sb_sub, sb_X] at k01 k02 k12
  have hW : dS (sb (xA q) (F3 w)) = sb (xA q) (K01 w) + sb (xA q) (K02 w) + sb (xA q) (K12 w) +
      sb (xA q) (th 0 (G01 w)) * sb (xA q) (th 0 (G02 w)) +
      sb (xA q) (th 1 (G01 w)) * sb (xA q) (th 1 (G12 w)) +
      sb (xA q) (th 2 (G02 w)) * sb (xA q) (th 2 (G12 w)) := by
    rw [dS_sb, E3]
    simp only [sb_add, sb_mul, P0, P1, P2]
    ring
  have final : ((X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * QQ q 0 * QQ q 1 * QQ q 2) *
      sb (xA q) (F3 w) - C Polynomial.X * (X 1 * X 2 * (X 1 - X 2) * QQ q 1 * QQ q 2
        - X 0 * X 2 * (X 0 - X 2) * QQ q 0 * QQ q 2
        + X 0 * X 1 * (X 0 - X 1) * QQ q 0 * QQ q 1 -
        (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * QQ q 0 * QQ q 1 * QQ q 2) = 0 := by
    set M : BB := (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * QQ q 0 * QQ q 1 * QQ q 2 with hM
    set N : BB := C Polynomial.X * (X 1 * X 2 * (X 1 - X 2) * QQ q 1 * QQ q 2
        - X 0 * X 2 * (X 0 - X 2) * QQ q 0 * QQ q 2
        + X 0 * X 1 * (X 0 - X 1) * QQ q 0 * QQ q 1 - M) with hN
    have eQ : ∀ i, ev 0 (QQ q i) = 1 := by
      intro i
      unfold QQ; rw [map_sub, map_one, map_mul, ev_C, Polynomial.eval_X, map_zero, zero_mul, sub_zero]
    have hM' : dS M = (X 0 - X 1) * (X 1 - X 2) * (X 0 - X 2) * (-Rr q 0 * QQ q 1 * QQ q 2
        - Rr q 1 * QQ q 0 * QQ q 2 - Rr q 2 * QQ q 0 * QQ q 1) := by
      rw [hM]
      simp only [map_sub, Derivation.leibniz, dS_X, dS_QQ, smul_eq_mul]
      ring
    have hN' : dS N = (X 1 * X 2 * (X 1 - X 2) * QQ q 1 * QQ q 2
        - X 0 * X 2 * (X 0 - X 2) * QQ q 0 * QQ q 2
        + X 0 * X 1 * (X 0 - X 1) * QQ q 0 * QQ q 1 - M) + C Polynomial.X *
        (X 1 * X 2 * (X 1 - X 2) * (-Rr q 1 * QQ q 2 - Rr q 2 * QQ q 1)
        - X 0 * X 2 * (X 0 - X 2) * (-Rr q 0 * QQ q 2 - Rr q 2 * QQ q 0)
        + X 0 * X 1 * (X 0 - X 1) * (-Rr q 0 * QQ q 1 - Rr q 1 * QQ q 0) - dS M) := by
      rw [hN]
      simp only [map_sub, map_add, Derivation.leibniz, dS_X, dS_QQ, dS_C, Polynomial.derivative_X,
        map_one, smul_eq_mul]
      ring
    have wr : M * (M * dS (sb (xA q) (F3 w))) = M * dS N - N * dS M := by
      apply IsFractionRing.injective BB (FractionRing BB)
      set ι := algebraMap BB (FractionRing BB) with hι
      have hinj : Function.Injective ι := IsFractionRing.injective _ _
      have hne : ∀ x, x ≠ 0 → ι x ≠ 0 := fun x hx h => hx (hinj (by rw [h, map_zero]))
      have hXX : ∀ i j : Fin 3, i ≠ j → ι (X i) - ι (X j) ≠ 0 := by
        intro i j h; rw [← map_sub]; exact hne _ (X_sub_ne h)
      have hxx : ∀ i j : Fin 3, i ≠ j → ι (xA q i) - ι (xA q j) ≠ 0 := by
        intro i j h; rw [← map_sub]; apply hne; intro h0
        have := congrArg (ev 0) h0
        rw [map_sub, ev_xA, ev_xA, xSeries_zero, xSeries_zero, map_zero] at this
        exact X_sub_ne h this
      have hQ : ∀ i, ι (QQ q i) = 1 - ι (C Polynomial.X) * ι (Rr q i) := by
        intro i; unfold QQ; rw [map_sub, map_one, map_mul]
      have hQne : ∀ i, 1 - ι (C Polynomial.X) * ι (Rr q i) ≠ 0 := by
        intro i; rw [← hQ]; apply hne; intro h0
        have := congrArg (ev 0) h0
        rw [eQ, map_zero] at this; exact one_ne_zero this
      have c01 := congrArg ι g01
      have c10 := congrArg ι g10
      have c02 := congrArg ι g02
      have c20 := congrArg ι g20
      have c12 := congrArg ι g12
      have c21 := congrArg ι g21
      have l01 := congrArg ι k01
      have l02 := congrArg ι k02
      have l12 := congrArg ι k12
      have lW := congrArg ι hW
      simp only [map_mul, map_add, map_sub, hQ] at c01 c10 c02 c20 c12 c21 l01 l02 l12 lW
      have A := alg_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hXX 0 1 (by decide)) (hXX 0 2 (by decide)) (hXX 1 2 (by decide))
        (hxx 0 1 (by decide)) (hxx 0 2 (by decide)) (hxx 1 2 (by decide))
        (hQne 0) (hQne 1) (hQne 2) c01 c02 c10 c12 c20 c21 l01 l02 l12 lW
      have B := alg_wronskian _ _ _ _ _ _ _ _
        (hXX 0 1 (by decide)) (hXX 0 2 (by decide)) (hXX 1 2 (by decide))
        (hQne 0) (hQne 1) (hQne 2) A (ι M) (ι (dS M)) (ι N) (ι (dS N)) _ rfl
        (by rw [hM]; simp only [map_mul, map_sub, hQ])
        (by rw [hM']; simp only [map_mul, map_sub, map_neg, hQ])
        (by rw [hN]; simp only [map_mul, map_sub, map_add, hQ])
        (by rw [hN']; simp only [map_mul, map_sub, map_add, map_neg, hQ])
      simp only [map_mul, map_sub] at B ⊢
      exact B
    apply ode_unique M (dS M)
    · rw [hM]; simp only [map_mul, map_sub, ev_X, eQ, mul_one]
      exact mul_ne_zero (mul_ne_zero (X_sub_ne (by decide)) (X_sub_ne (by decide))) (X_sub_ne (by decide))
    · rw [map_sub, Derivation.leibniz]
      simp only [smul_eq_mul]
      linear_combination wr
    · rw [map_sub, map_mul, ev0_sb]
      have : ev 0 (F3 w) = 0 := by unfold F3; exact ev0_mk3 _ (H3_eval0 w)
      rw [this, hN]
      simp only [map_mul, ev_C, Polynomial.eval_X, map_zero, zero_mul, mul_zero, sub_zero]
  have := congrArg (ev s) (sub_eq_zero.1 final)
  simp only [map_mul, map_sub, map_add, ev_X, ev_C, Polynomial.eval_X, ev_sb, ev_F3] at this
  exact this

end Key

section FinalStep
open MvPowerSeries

lemma ev_QQ {d : ℕ} (q : Fin d → ℂ) (s : ℂ) (i : Fin 3) :
    ev s (QQ q i) = Polynomial.aeval (X i : MvPowerSeries (Fin 3) ℂ) (branchPoly q s) := by
  unfold QQ Rr Pi' branchPoly
  rw [Derivation.map_aeval, th_X, if_pos rfl]
  rw [map_sub, map_one, map_mul, ev_C, Polynomial.eval_X, smul_eq_mul, map_mul, ev_aeval, ev_X,
    map_sub, map_one, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPowerSeries.algebraMap_apply]
  change _ = 1 - C s * X i * _
  ring

lemma branchPoly_eval_zero {d : ℕ} (q : Fin d → ℂ) (s : ℂ) : (branchPoly q s).eval 0 = 1 := by
  simp [branchPoly]

lemma hasSum_one (a z : ℂ) (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * a⁻¹ ^ (n + 1) * z ^ n) (a / (z - a) ^ 2) := by
  have hr : ‖z / a‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]; exact hz
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) 1 hr).mul_left a⁻¹
  have hne : a - z ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hz; exact lt_irrefl _ hz
  have hne' : z - a ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hne
  have e1 : (fun n : ℕ => ((n : ℂ) + 1) * a⁻¹ ^ (n + 1) * z ^ n) =
      fun i : ℕ => a⁻¹ * (((i + 1).choose 1 : ℕ) * (z / a) ^ i) := by
    funext n
    rw [Nat.choose_one_right, div_pow, pow_succ, inv_pow]
    push_cast
    field_simp
  have e2 : a / (z - a) ^ 2 = a⁻¹ * (1 / (1 - z / a) ^ (1 + 1)) := by
    rw [one_sub_div ha, ← neg_sub a z, div_pow]
    field_simp
    ring
  rw [e1, e2]
  exact h

lemma hasSum_pair {α β : Type} (g : α → ℂ) (h : β → ℂ) (B D : ℂ) (hg : HasSum g B) (hh : HasSum h D) :
    HasSum (fun x : α × β => g x.1 * h x.2) (B * D) := by
  have n1 : Summable fun x => ‖g x‖ := hg.summable.norm
  have n2 : Summable fun x => ‖h x‖ := hh.summable.norm
  have hs : Summable fun x : α × β => g x.1 * h x.2 := summable_mul_of_summable_norm n1 n2
  have ht := tsum_mul_tsum_of_summable_norm n1 n2
  rw [hg.tsum_eq, hh.tsum_eq] at ht
  rw [ht]
  exact hs.hasSum

lemma hasSum_triple (f g h : ℕ → ℂ) (A B D : ℂ) (hf : HasSum f A) (hg : HasSum g B) (hh : HasSum h D) :
    HasSum (fun k : ℕ × ℕ × ℕ => f k.1 * (g k.2.1 * h k.2.2)) (A * (B * D)) :=
  hasSum_pair f (fun x : ℕ × ℕ => g x.1 * h x.2) A (B * D) hf (hasSum_pair g h B D hg hh)

lemma hasSum_three (a z₁ z₂ z₃ : ℂ) (ha : a ≠ 0) (h1 : ‖z₁‖ < ‖a‖) (h2 : ‖z₂‖ < ‖a‖) (h3 : ‖z₃‖ < ‖a‖) :
    HasSum (fun k : ℕ × ℕ × ℕ => (((k.1 : ℂ) + 1) * ((k.2.1 : ℂ) + 1) * ((k.2.2 : ℂ) + 1) *
      a⁻¹ ^ (k.1 + 1 + (k.2.1 + 1) + (k.2.2 + 1))) * (z₁ ^ k.1 * z₂ ^ k.2.1 * z₃ ^ k.2.2))
      (a / (z₁ - a) ^ 2 * (a / (z₂ - a) ^ 2 * (a / (z₃ - a) ^ 2))) := by
  have s := hasSum_triple _ _ _ _ _ _ (hasSum_one a z₁ ha h1) (hasSum_one a z₂ ha h2)
    (hasSum_one a z₃ ha h3)
  refine s.congr_fun ?_
  intro k
  rw [pow_add, pow_add]; ring

lemma coeff_GB (a : ℂ) (k : ℕ × ℕ × ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm ![k.1 + 1, k.2.1 + 1, k.2.2 + 1]) (ev 0 (GB a)) =
      a⁻¹ ^ (k.1 + 1 + (k.2.1 + 1) + (k.2.2 + 1)) := by
  rw [coeff_ev]; unfold GB; rw [coeff_mk3]
  have e0 : (Finsupp.equivFunOnFinite.symm ![k.1 + 1, k.2.1 + 1, k.2.2 + 1] : Fin 3 →₀ ℕ) 0 = k.1 + 1 := rfl
  have e1 : (Finsupp.equivFunOnFinite.symm ![k.1 + 1, k.2.1 + 1, k.2.2 + 1] : Fin 3 →₀ ℕ) 1 = k.2.1 + 1 := rfl
  have e2 : (Finsupp.equivFunOnFinite.symm ![k.1 + 1, k.2.1 + 1, k.2.2 + 1] : Fin 3 →₀ ℕ) 2 = k.2.2 + 1 := rfl
  rw [e0, e1, e2, if_pos ⟨⟨by omega, by omega⟩, by omega⟩, Polynomial.eval_C]

theorem main_proof (d : ℕ) (q : Fin d → ℂ) (s : ℂ) (hnd : (branchPoly q s).roots.Nodup)
    (σ : ℂ → ℂ → ℂ) (hσ : ∀ a ∈ (branchPoly q s).roots, IsLocalInvolution q s a (σ a)) :
    ∃ ε > 0, ∀ z₁ z₂ z₃ : ℂ, ‖z₁‖ < ε → ‖z₂‖ < ε → ‖z₃‖ < ε →
      HasSum (fun k : ℕ × ℕ × ℕ => expansionCoeff q s k * (z₁ ^ k.1 * z₂ ^ k.2.1 * z₃ ^ k.2.2))
        (omega03 q s σ z₁ z₂ z₃) := by
  set Q := branchPoly q s with hQ
  have hQ0 : Q.eval 0 = 1 := branchPoly_eval_zero q s
  have hroot0 : (0 : ℂ) ∉ (Q.roots.toFinset : Set ℂ) := by
    intro h
    rw [Finset.mem_coe, Multiset.mem_toFinset] at h
    have := Polynomial.isRoot_of_mem_roots h
    rw [Polynomial.IsRoot, hQ0] at this; exact one_ne_zero this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (Q.roots.toFinset.finite_toSet.isClosed.isOpen_compl) 0 hroot0
  have hεa : ∀ a ∈ Q.roots.toFinset, ε ≤ ‖a‖ := by
    intro a ha
    by_contra h
    exact hball (show a ∈ Metric.ball (0 : ℂ) ε by simpa using h) ha
  refine ⟨ε, hε, fun z₁ z₂ z₃ h1 h2 h3 => ?_⟩
  have key := root_form Q hQ0 hnd s ((freeEnergy03 (weight q) s).subst (xSeries q s))
    (fun i => ev s (QQ q i)) (ev_QQ q s) (fun i j h => X_sub_ne h) (formal_key q s)
  have hcoef : ∀ k : ℕ × ℕ × ℕ, expansionCoeff q s k * (z₁ ^ k.1 * z₂ ^ k.2.1 * z₃ ^ k.2.2) =
      ∑ a ∈ Q.roots.toFinset, -(s / (a * (Polynomial.derivative Q).eval a)) *
        ((((k.1 : ℂ) + 1) * ((k.2.1 : ℂ) + 1) * ((k.2.2 : ℂ) + 1) *
      a⁻¹ ^ (k.1 + 1 + (k.2.1 + 1) + (k.2.2 + 1))) * (z₁ ^ k.1 * z₂ ^ k.2.1 * z₃ ^ k.2.2)) := by
    intro k
    unfold expansionCoeff
    rw [key, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_C_mul, coeff_GB]; ring
  simp_rw [hcoef]
  unfold omega03
  apply hasSum_sum
  intro a ha
  have ha' : a ∈ Q.roots := Multiset.mem_toFinset.1 ha
  have hQne : Q ≠ 0 := by intro h; rw [h] at hQ0; simp at hQ0
  have hr : Q.eval a = 0 := Polynomial.isRoot_of_mem_roots ha'
  have ha0 : a ≠ 0 := by rintro rfl; rw [hQ0] at hr; exact one_ne_zero hr
  have hsimple : (Polynomial.derivative Q).eval a ≠ 0 := by
    intro h
    have h1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hQne).2 ⟨hr, h⟩
    rw [← Polynomial.count_roots] at h1
    have h2 := Multiset.nodup_iff_count_le_one.1 hnd a
    omega
  have n1 : z₁ ≠ a := by rintro rfl; exact absurd (hεa _ ha) (not_le.2 h1)
  have n2 : z₂ ≠ a := by rintro rfl; exact absurd (hεa _ ha) (not_le.2 h2)
  have n3 : z₃ ≠ a := by rintro rfl; exact absurd (hεa _ ha) (not_le.2 h3)
  rw [residue_formula q s a (σ a) hr hsimple (hσ a ha') z₁ z₂ z₃ n1 n2 n3]
  have := (hasSum_three a z₁ z₂ z₃ ha0 (h1.trans_le (hεa a ha)) (h2.trans_le (hεa a ha))
    (h3.trans_le (hεa a ha))).mul_left (-(s / (a * (Polynomial.derivative Q).eval a)))
  have m1 := sub_ne_zero.2 n1
  have m2 := sub_ne_zero.2 n2
  have m3 := sub_ne_zero.2 n3
  have e : -(s * a ^ 2 / (Polynomial.derivative Q).eval a) *
      (1 / (z₁ - a) ^ 2 * (1 / (z₂ - a) ^ 2) * (1 / (z₃ - a) ^ 2)) =
      -(s / (a * (Polynomial.derivative Q).eval a)) *
        (a / (z₁ - a) ^ 2 * (a / (z₂ - a) ^ 2 * (a / (z₃ - a) ^ 2))) := by
    field_simp
  rw [← hQ, e]
  exact this

end FinalStep


end DK

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107_c2.main := by
  intro d q s hnd σ hσ
  exact DK.main_proof d q s hnd σ hσ
