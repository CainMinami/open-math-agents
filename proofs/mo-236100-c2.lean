import OMAStatements.S_mo_236100_c2

open OMA.S_mo_236100_c2
open scoped ContDiff ComplexConjugate

noncomputable section
namespace PlaneExample

def prodCoord (p : X) : ℂ := p.1 * p.2
def twist (p : X) : ℂ := p.2 * (1 - prodCoord p)
def dp (p v : X) : ℂ := v.1 * p.2 + p.1 * v.2
def dt (p v : X) : ℂ := v.2 * (1 - prodCoord p) - p.2 * dp p v

def metric (p u v : X) : ℂ :=
  conj u.1 * v.1 + conj (dt p u) * dt p v + conj (dp p u) * dp p v

def moment (p : X) : ℝ :=
  (Complex.normSq p.1 - Complex.normSq (twist p)) / 2

/- 沿实直线的微分。三个分量 z、w(1−zw)、zw 给出到 ℂ³ 的全纯浸入。
   metric 是它拉回的 Hermitian 度量。 -/
lemma lineDer (x y : ℂ) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

lemma firstDer (p u : X) :
    HasDerivAt (fun t : ℝ => (p + t • u).1) u.1 0 :=
  lineDer p.1 u.1

lemma secondDer (p u : X) :
    HasDerivAt (fun t : ℝ => (p + t • u).2) u.2 0 :=
  lineDer p.2 u.2

lemma prodDer (p u : X) :
    HasDerivAt (fun t : ℝ => prodCoord (p + t • u)) (dp p u) 0 := by
  apply ((firstDer p u).mul (secondDer p u)).congr_deriv
  simp [dp]

lemma twistDer (p u : X) :
    HasDerivAt (fun t : ℝ => twist (p + t • u)) (dt p u) 0 := by
  apply ((secondDer p u).mul ((prodDer p u).const_sub 1)).congr_deriv
  simp [dt, sub_eq_add_neg]

def ddt (p u v : X) : ℂ :=
  -(v.2 * dp p u) - (u.2 * dp p v + p.2 * dp u v)

lemma dp_symm (u v : X) : dp u v = dp v u := by
  unfold dp
  ring

lemma ddt_symm (p u v : X) : ddt p u v = ddt p v u := by
  unfold ddt
  rw [dp_symm u v]
  ring

lemma dpDer (p u v : X) :
    HasDerivAt (fun t : ℝ => dp (p + t • u) v) (dp u v) 0 := by
  apply (((secondDer p u).const_mul v.1).add ((firstDer p u).mul_const v.2)).congr_deriv
  unfold dp
  ring

lemma dtDer (p u v : X) :
    HasDerivAt (fun t : ℝ => dt (p + t • u) v) (ddt p u v) 0 := by
  apply ((((prodDer p u).const_sub 1).const_mul v.2).sub
    ((secondDer p u).mul (dpDer p u v))).congr_deriv
  simp [ddt]

lemma barDer {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun t => conj (f t)) (conj d) 0 := h.star

lemma formDer (p u v w : X) : dOmega metric p u v w =
    (conj (ddt p u v) * dt p w + conj (dt p v) * ddt p u w +
     (conj (dp u v) * dp p w + conj (dp p v) * dp u w)).im := by
  have h : HasDerivAt (fun t : ℝ => metric (p + t • u) v w)
      (conj (ddt p u v) * dt p w + conj (dt p v) * ddt p u w +
       (conj (dp u v) * dp p w + conj (dp p v) * dp u w)) 0 := by
    apply ((((barDer (dtDer p u v)).mul (dtDer p u w)).const_add (conj v.1 * w.1)).add
      ((barDer (dpDer p u v)).mul (dpDer p u w))).congr_deriv
    simp
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h).deriv

lemma formClosed (p u v w : X) :
    dOmega metric p u v w + dOmega metric p v w u + dOmega metric p w u v = 0 := by
  rw [formDer, formDer, formDer, ddt_symm p v u, ddt_symm p w v, ddt_symm p w u,
      dp_symm v u, dp_symm w v, dp_symm w u]
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma metricSmooth (u v : X) : ContDiff ℝ ∞ (fun p => metric p u v) := by
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  have ht (w : X) : ContDiff ℝ ∞ (fun p => dt p w) := by
    unfold dt dp prodCoord
    fun_prop
  have hp (w : X) : ContDiff ℝ ∞ (fun p => dp p w) := by
    unfold dp
    fun_prop
  exact (contDiff_const.add ((hc.comp (ht u)).mul (ht v))).add ((hc.comp (hp u)).mul (hp v))

lemma momentSmooth : ContDiff ℝ ∞ moment := by
  have hn : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
    have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    exact (hr.mul hr).add (hi.mul hi)
  have ht : ContDiff ℝ ∞ twist := by
    unfold twist prodCoord
    fun_prop
  exact ((hn.comp contDiff_fst).sub (hn.comp ht)).div_const 2

lemma metricPositive (p v : X) (hv : v ≠ 0) : 0 < (metric p v v).re := by
  simp only [metric, ← Complex.normSq_eq_conj_mul_self, Complex.add_re, Complex.ofReal_re]
  have h₁ := Complex.normSq_nonneg v.1
  have h₂ := Complex.normSq_nonneg (dt p v)
  have h₃ := Complex.normSq_nonneg (dp p v)
  by_contra! h
  have hz : v.1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have ht : dt p v = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hp : dp p v = 0 := Complex.normSq_eq_zero.mp (by linarith)
  apply hv
  refine Prod.ext hz ?_
  change v.2 = 0
  rw [dt, hp, mul_zero, sub_zero] at ht
  simp only [dp, hz, zero_mul, zero_add] at hp
  rcases mul_eq_zero.mp hp with hzero | hzero
  · simpa [prodCoord, hzero] using ht
  · exact hzero

lemma prodAct (a : ℂˣ) (p : X) : prodCoord (act a p) = prodCoord p := by
  simp only [prodCoord, act]
  field_simp

lemma dpAct (a : ℂˣ) (p v : X) : dp (act a p) (act a v) = dp p v := by
  simp only [dp, act]
  field_simp

lemma twistAct (a : ℂˣ) (p : X) :
    twist (act a p) = (a : ℂ)⁻¹ * twist p := by
  rw [twist, prodAct, twist]
  simp [act, mul_assoc]

lemma dtAct (a : ℂˣ) (p v : X) :
    dt (act a p) (act a v) = (a : ℂ)⁻¹ * dt p v := by
  rw [dt, prodAct, dpAct, dt]
  simp only [act]
  ring

lemma unitPair (a : ℂ) (h : Complex.normSq a = 1) (x y : ℂ) :
    conj (a * x) * (a * y) = conj x * y := by
  rw [map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, h]
  simp

lemma metricKahler : InvariantKahler metric where
  smooth := metricSmooth
  add_right := by
    intro p u v w
    simp only [metric, dt, dp, Prod.fst_add, Prod.snd_add]
    ring
  smul_right := by
    intro p u c v
    simp only [metric, dt, dp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  hermitian := by
    intro p u v
    simp [metric, mul_comm]
  positive := metricPositive
  closed := formClosed
  invariant := by
    intro a ha p u v
    have hi : Complex.normSq (a : ℂ)⁻¹ = 1 := by rw [Complex.normSq_inv, ha, inv_one]
    simp only [metric, dtAct, dpAct]
    rw [unitPair _ hi]
    change conj ((a : ℂ) * u.1) * ((a : ℂ) * v.1) + _ + _ = _
    rw [unitPair _ ha]

lemma normSqDer {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) :
    HasDerivAt (fun t => Complex.normSq (f t)) (2 * (conj d * f 0).re) 0 := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((barDer h).mul h)
  have he (t : ℝ) : Complex.normSq (f t) = (conj (f t) * f t).re := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp_rw [he]
  apply hd.congr_deriv
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

lemma dpGenerator (p : X) : dp p (generator p) = 0 := by
  simp only [dp, generator]
  ring

lemma dtGenerator (p : X) : dt p (generator p) = -Complex.I * twist p := by
  rw [dt, dpGenerator, twist]
  simp [generator, mul_assoc]

lemma momentNormalized : NormalizedMoment metric moment where
  smooth := momentSmooth
  normalized := by simp [moment, twist]
  invariant := by
    intro a ha p
    rw [moment, twistAct, moment]
    simp [act, Complex.normSq_mul, ha]
  equation := by
    intro p v
    apply (((normSqDer (firstDer p v)).sub (normSqDer (twistDer p v))).div_const 2).congr_deriv
    rw [metric, dpGenerator, dtGenerator]
    simp only [zero_smul, add_zero, mul_zero, generator, Complex.add_im, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_re]
    ring

/-- 当 zw = 1 时第二个分量消失，第一个分量非零。 -/
lemma avoidsZero (q : X) (hq : prodCoord q = 1) : moment q ≠ 0 := by
  have hz : q.1 ≠ 0 := by
    intro h
    simp [prodCoord, h] at hq
  have ht : twist q = 0 := by simp [twist, hq]
  apply ne_of_gt
  rw [moment, ht, Complex.normSq_zero, sub_zero]
  exact div_pos (Complex.normSq_pos.mpr hz) (by norm_num)

lemma notSemistable :
    ∀ q ∈ closure (Set.range (fun a : ℂˣ => act a (1, 1))), moment q ≠ 0 := by
  have hsub : Set.range (fun a : ℂˣ => act a (1, 1)) ⊆ {q | prodCoord q = 1} := by
    rintro _ ⟨a, rfl⟩
    change prodCoord (act a (1, 1)) = 1
    rw [prodAct]
    simp [prodCoord]
  have hc : IsClosed {q | prodCoord q = 1} :=
    isClosed_eq (show Continuous prodCoord from continuous_fst.mul continuous_snd) continuous_const
  exact fun q hq => avoidsZero q (closure_minimal hsub hc hq)

/-- 只需用一个正则不变量就能分离遗漏的复点和整个零纤维。 -/
def productFunction : invAlg := by
  have hz : (fun p : X => p.1) ∈ coord := by
    unfold coord
    apply Algebra.subset_adjoin
    simp
  have hw : (fun p : X => p.2) ∈ coord := by
    unfold coord
    apply Algebra.subset_adjoin
    simp
  exact ⟨prodCoord, coord.mul_mem hz hw, prodAct⟩

lemma missedPoint : gitPoint (1, 1) ∉ Set.range (comparison moment) := by
  rintro ⟨x, hx⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  have he := congrArg (fun χ : GIT => χ productFunction) hx
  change prodCoord p.val = prodCoord (1, 1) at he
  exact avoidsZero p.val (he.trans (by simp [prodCoord])) p.property

lemma balanced : moment (1 / 2, 1) = 0 := by
  have ht : twist (1 / 2, 1) = 1 / 2 := by
    simp only [twist, prodCoord]
    ring
  rw [moment, ht]
  simp

end PlaneExample
open PlaneExample

theorem OMA.solution : type_of% @OMA.S_mo_236100_c2.main := by
  refine ⟨metric, moment, metricKahler, momentNormalized, ?_, ?_,
    ⟨(1, 1), notSemistable, missedPoint⟩, ?_⟩
  · refine ⟨(0, 0), (1, 0), (0, 1), ?_⟩
    norm_num [metric, dt, dp, prodCoord]
  · exact ⟨(1 / 2, 1), by norm_num, balanced⟩
  · rintro ⟨e, he⟩
    obtain ⟨x, hx⟩ := e.surjective (gitPoint (1, 1))
    exact missedPoint ⟨x, (he x).symm.trans hx⟩

end
