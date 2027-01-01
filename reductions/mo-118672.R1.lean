import OMAStatements.S_mo_118672
import Mathlib

-- Reduction mo-118672.R1 of Reversibility vs geodesic reversibility for Finsler metrics on the two-sphere
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_118672_R1

open OMA.S_mo_118672 Manifold Set Filter Topology
open scoped ContDiff Manifold

/- The momentum is P = d_v G, and W is the exterior derivative of P dx.
The multiplier and fibre period conditions are motivated by the observations
of @magician-blue and @Cameron-Lyons on the problem board.

For a fixed reversible G, seek an odd scalar r in the kernel of two linear
operators. The circle integral measures the period of r d_v P. The cyclic
sum expresses dr ∧ W = 0. Rescaling r preserves both equations. The lift
of the base antipode is a separate symmetry from velocity reversal. -/
def H1 : Prop :=
  let σ : Sphere → Sphere := fun x => ⟨-x.val, by simp⟩
  let u := fun s : ℝ => EuclideanSpace.single (0 : Fin 2) (Real.cos s) +
    EuclideanSpace.single (1 : Fin 2) (Real.sin s)
  ∃ (G r : FinslerField), IsFinslerMetric G ∧
    (∀ x v, G x (-v) = G x v ∧ r x (-v) = -r x v ∧ |r x v| < 1 ∧
      G (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x v) = G x v ∧
      r (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x v) = r x v) ∧
    (∀ p : Sphere,
      let U := (chartAt E p).target
      let P := fun z : E × E => fderiv ℝ (inChart G p z.1) z.2
      let R := fun z : E × E => inChart r p z.1 z.2
      ContDiffOn ℝ ∞ R (U ×ˢ {v : E | v ≠ 0}) ∧ ∀ q ∈ U,
      (∫ s in (0 : ℝ)..(2 * Real.pi), R (q,u s) • deriv (fun b => P (q,u b)) s) = 0 ∧
      ∀ v : E, v ≠ 0 →
        let z := (q,v)
        let D := fderiv ℝ P z
        let W := fun a b : E × E => D a b.1 - D b a.1
        ∀ a b c, fderiv ℝ R z a * W b c + fderiv ℝ R z b * W c a + fderiv ℝ R z c * W a b = 0) ∧
    (∃ (p : Sphere) (q : E), q ∈ (chartAt E p).target ∧
      ∃ v : E, v ≠ 0 ∧ inChart r p q v ≠ 0)

/- Reconstruction problem. Integrate r d_v P on each punctured plane and
normalize the primitive Q by its mean on the auxiliary round unit circle.
The remaining horizontal defect should descend to a two-form on the base.
The antipode reverses orientation, so an invariant defect has zero integral.
A primitive on the base should correct Q, with K given by evaluation on v.
The bound by G is a compactness question on the unit tangent bundle. -/
def H2 : Prop :=
  let σ : Sphere → Sphere := fun x => ⟨-x.val, by simp⟩
  let u := fun s : ℝ => EuclideanSpace.single (0 : Fin 2) (Real.cos s) +
    EuclideanSpace.single (1 : Fin 2) (Real.sin s)
  ∀ (G r : FinslerField), IsFinslerMetric G →
    (∀ x v, G x (-v) = G x v ∧ r x (-v) = -r x v ∧ |r x v| < 1 ∧
      G (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x v) = G x v ∧
      r (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x v) = r x v) →
    (∀ p : Sphere,
      let U := (chartAt E p).target
      let P := fun z : E × E => fderiv ℝ (inChart G p z.1) z.2
      let R := fun z : E × E => inChart r p z.1 z.2
      ContDiffOn ℝ ∞ R (U ×ˢ {v : E | v ≠ 0}) ∧ ∀ q ∈ U,
      (∫ s in (0 : ℝ)..(2 * Real.pi), R (q,u s) • deriv (fun b => P (q,u b)) s) = 0 ∧
      ∀ v : E, v ≠ 0 →
        let z := (q,v)
        let D := fderiv ℝ P z
        let W := fun a b : E × E => D a b.1 - D b a.1
        ∀ a b c, fderiv ℝ R z a * W b c + fderiv ℝ R z b * W c a + fderiv ℝ R z c * W a b = 0) →
    ∃ (K : FinslerField) (C : ℝ), (∀ x v, K x (-v) = -K x v ∧
      |K x v| ≤ C * G x v ∧ ∀ a : ℝ, 0 < a → K x (a • v) = a * K x v) ∧
      ∀ p : Sphere, let U := (chartAt E p).target
      let P := fun z : E × E => fderiv ℝ (inChart G p z.1) z.2
      let Q := fun z : E × E => fderiv ℝ (inChart K p z.1) z.2
      ContDiffOn ℝ ∞ Q (U ×ˢ {v : E | v ≠ 0}) ∧ ∀ q ∈ U, ∀ v : E, v ≠ 0 →
        inChart K p q v = Q (q,v) v ∧ ∀ a w e,
        fderiv ℝ Q (q,v) (a,w) e - fderiv ℝ Q (q,v) (e,0) a = inChart r p q v *
          (fderiv ℝ P (q,v) (a,w) e - fderiv ℝ P (q,v) (e,0) a)

/- First transfer regularity under time reversal and passage to coordinates. -/
lemma reverse_regular {F : FinslerField} {γ : ℝ → Sphere} {a b : ℝ}
    (h : IsLengthGeodesic F γ a b) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => γ (-t)) (Ioo (-b) (-a)) ∧
    ∀ t ∈ Ioo (-b) (-a),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => γ (-s)) t (1 : ℝ) ≠ 0 := by
  have hh (t : ℝ) (ht : t ∈ Ioo (-b) (-a)) : -t ∈ Ioo a b :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => -t) := contMDiff_neg _ _
  refine ⟨h.1.comp hn.contMDiffOn hh, ?_⟩
  intro t ht
  have hd := (h.1.contMDiffAt (isOpen_Ioo.mem_nhds (hh t ht))).mdifferentiableAt (by simp)
  have he := mfderiv_comp t (f := fun s : ℝ => -s) (g := γ) hd
    (hn.mdifferentiable (by simp) t)
  rw [Function.comp_def] at he
  have hu : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t (1 : ℝ) = (-1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact deriv_neg t
  rw [he]
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (-t)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t (1 : ℝ)) ≠ 0
  rw [hu]
  exact (map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (-t)) (show ℝ from 1)).symm ▸
    neg_ne_zero.mpr (h.2 (-t) (hh t ht)).1

lemma position_regular {F : FinslerField} {γ : ℝ → Sphere} {a b : ℝ}
    (h : IsLengthGeodesic F γ a b) {t : ℝ} (ht : t ∈ Ioo a b)
    (p : Sphere) (hp : γ t ∈ (chartAt E p).source) :
    let r := fun s : ℝ => chartAt E p (γ s)
    ContDiffAt ℝ ∞ r t ∧ deriv r t ≠ 0 := by
  let c := chartAt E p
  let r := fun s : ℝ => c (γ s)
  have hg := h.1.contMDiffAt (isOpen_Ioo.mem_nhds ht)
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source := contMDiffOn_chart
  have hr : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ r t :=
    (hc.contMDiffAt (c.open_source.mem_nhds hp)).comp t hg
  refine ⟨contMDiffAt_iff_contDiffAt.mp hr, ?_⟩
  intro hz
  have hi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hi' := hi.contMDiffAt (c.open_target.mem_nhds (c.map_source hp))
  have he : (c.symm ∘ r) =ᶠ[nhds t] γ := by
    filter_upwards [hg.continuousAt (c.open_source.mem_nhds hp)] with s hs
    exact c.left_inv hs
  apply (h.2 t ht).1
  rw [← he.mfderiv_eq, mfderiv_comp t (hi'.mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp))]
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) r t (1 : ℝ) = 0 := by
    rw [mfderiv_eq_fderiv]
    exact hz
  change mfderiv (𝓡 2) (𝓡 2) c.symm (r t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) r t (1 : ℝ)) = 0
  rw [hv, map_zero]

variable {U : Set E} {P : E × E → E →L[ℝ] ℝ} {L : E → E → ℝ}

/- Differentiate the support formula L(q,v) = P(q,v)v in each variable. -/
lemma support_derivs
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (ho : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ w : E, fderiv ℝ P (q, v) (0, w) v = 0)
    {q : E} (hq : q ∈ U) {v : E} (hv : v ≠ 0) :
    HasFDerivAt (L q) (P (q,v)) v ∧
    ∀ e : E, fderiv ℝ (fun y => L y v) q e = fderiv ℝ P (q,v) (e,0) v := by
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hd := (hs.contDiffAt ((hU.prod hu).mem_nhds (show (q,v) ∈ _ from ⟨hq,hv⟩))).differentiableAt (by simp)
  have hvd := hd.hasFDerivAt.comp v ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))
  have hqd := hd.hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const (𝕜 := ℝ) v q))
  constructor
  · have hf := hvd.clm_apply (hasFDerivAt_id v)
    convert! hf.congr_of_eventuallyEq (f₁ := L q) (by
      filter_upwards [hu.mem_nhds hv] with z hz
      exact hl q hq z hz) using 1
    ext w
    simp [ho q hq v hv]
  · intro e
    have hf := hqd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v q)
    rw [(hf.congr_of_eventuallyEq (f₁ := fun y => L y v) (by
      filter_upwards [hU.mem_nhds hq] with z hz
      exact hl z hz v hv)).fderiv]
    simp

/- The energy Hessian splits into a vertical term and the square of the momentum. -/
lemma energy_formula
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (ho : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ w : E, fderiv ℝ P (q, v) (0, w) v = 0)
    {q : E} (hq : q ∈ U) {v : E} (hv : v ≠ 0) (w : E) :
    fderiv ℝ (fderiv ℝ (fun y => (L q y)^2 / 2)) v w w =
      L q v * fderiv ℝ P (q,v) (0,w) w + (P (q,v) w)^2 := by
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have he : fderiv ℝ (fun y => (L q y)^2 / 2) =ᶠ[𝓝 v] L q • (P ∘ Prod.mk q) := by
    filter_upwards [hu.mem_nhds hv] with z hz
    have hd := (support_derivs hU hs hl ho hq hz).1
    have h2 := (hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ)⁻¹) z).mul (hd.pow 2)
    simp only [div_eq_inv_mul]
    change fderiv ℝ ((fun _ : E => (2 : ℝ)⁻¹) * fun y => (L q y)^2) z = _
    rw [h2.fderiv]
    ext w
    simp
    ring
  have hd := (hs.contDiffAt ((hU.prod hu).mem_nhds (show (q,v) ∈ _ from ⟨hq,hv⟩))).differentiableAt (by simp)
  have hvd := hd.hasFDerivAt.comp v ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))
  rw [he.fderiv_eq, ((support_derivs hU hs hl ho hq hv).1.smul hvd).fderiv]
  simp [sq]

lemma curve_jet {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ ∞ r t) :
    HasDerivAt (fun s => (r s, deriv r s)) (deriv r t, deriv (deriv r) t) t := by
  have hr' : ContDiffAt ℝ ∞ (deriv r) t := by
    change ContDiffAt ℝ ∞ (fun x => fderiv ℝ r x (1 : ℝ)) t
    exact (hr.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact (hr.differentiableAt (by simp)).hasDerivAt.prodMk
    (hr'.differentiableAt (by simp)).hasDerivAt

lemma jet_pair {r : ℝ → E × E} {t : ℝ} {d : E × E} (hr : HasDerivAt r d t)
    (hd : DifferentiableAt ℝ P (r t)) (e : E) :
    HasDerivAt (fun s => P (r s) e) (fderiv ℝ P (r t) d e) t := by
  have he := (hd.hasFDerivAt.comp_hasDerivAt t hr).clm_apply (hasDerivAt_const t e)
  rw [map_zero, add_zero] at he
  exact he

lemma momentum_along
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (ho : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ w : E, fderiv ℝ P (q, v) (0, w) v = 0)
    {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ ∞ r t)
    (hq : r t ∈ U) (hv : deriv r t ≠ 0) (e : E) :
    deriv (fun s => fderiv ℝ (L (r s)) (deriv r s) e) t =
      fderiv ℝ P (r t, deriv r t) (deriv r t, deriv (deriv r) t) e := by
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hd := (hs.contDiffAt ((hU.prod hu).mem_nhds (show (r t, deriv r t) ∈ _ from ⟨hq,hv⟩))).differentiableAt (by simp)
  have hj := curve_jet hr
  have he := jet_pair hj hd e
  have hs' : (fun s => fderiv ℝ (L (r s)) (deriv r s) e) =ᶠ[𝓝 t]
      (fun s => P (r s,deriv r s) e) := by
    filter_upwards [hj.continuousAt ((hU.prod hu).mem_nhds
      (show (r t, deriv r t) ∈ _ from ⟨hq,hv⟩))] with s hz
    have hq' : r s ∈ U := hz.1
    have hv' : deriv r s ≠ 0 := hz.2
    rw [(support_derivs hU hs hl ho hq' hv').1.fderiv]
  exact (he.congr_of_eventuallyEq hs').deriv

/- Reversal negates the velocity and preserves the acceleration. A scalar multiple
   of the original Euler–Lagrange expression therefore suffices. -/
lemma chart_reverse
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (ho : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ w : E, fderiv ℝ P (q, v) (0, w) v = 0)
    (hc : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∃ k : ℝ, ∀ a e : E,
      fderiv ℝ P (q,-v) (-v,a) e - fderiv ℝ P (q,-v) (e,0) (-v) =
        k * (fderiv ℝ P (q,v) (v,a) e - fderiv ℝ P (q,v) (e,0) v))
    {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ ∞ r (-t))
    (hq : r (-t) ∈ U) (hv : deriv r (-t) ≠ 0) (e : E)
    (hg : deriv (fun s => fderiv ℝ (L (r s)) (deriv r s) e) (-t) =
      fderiv ℝ (fun y => L y (deriv r (-t))) (r (-t)) e) :
    let z := fun s => r (-s)
    deriv (fun s => fderiv ℝ (L (z s)) (deriv z s) e) t =
      fderiv ℝ (fun y => L y (deriv z t)) (z t) e := by
  let z := fun s => r (-s)
  have hz : ContDiffAt ℝ ∞ z t := hr.comp t (contDiffAt_id.neg)
  have zv : deriv z = fun s => -deriv r (-s) := funext (deriv_comp_neg r)
  have za : deriv (deriv z) t = deriv (deriv r) (-t) := by
    rw [zv, deriv.fun_neg, deriv_comp_neg, neg_neg]
  have hn : deriv z t ≠ 0 := by rw [zv]; exact neg_ne_zero.mpr hv
  rw [momentum_along hU hs hl ho hr hq hv,
    (support_derivs hU hs hl ho hq hv).2] at hg
  obtain ⟨k, hk⟩ := hc _ hq _ hv
  have h := hk (deriv (deriv r) (-t)) e
  rw [hg, sub_self, mul_zero] at h
  change deriv (fun s => fderiv ℝ (L (z s)) (deriv z s) e) t = _
  rw [momentum_along hU hs hl ho hz hq hn,
    (support_derivs hU hs hl ho (q := z t) hq hn).2, za, zv]
  exact sub_eq_zero.mp h

lemma metric_of_support (F : FinslerField)
    (hf : ∀ x, F x 0 = 0 ∧ ∀ v, (v ≠ 0 → 0 < F x v) ∧
      ∀ a : ℝ, 0 < a → F x (a • v) = a * F x v)
    (hp : ∀ p : Sphere, let U := (chartAt E p).target
      ∃ P : E × E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}) ∧
        ∀ q ∈ U, ∀ v : E, v ≠ 0 →
          inChart F p q v = P (q,v) v ∧ 0 < P (q,v) v ∧
          (∀ w : E, fderiv ℝ P (q,v) (0,w) v = 0) ∧
          (∀ w : E, (∀ c : ℝ, w ≠ c • v) → 0 < fderiv ℝ P (q,v) (0,w) w)) :
    IsFinslerMetric F := by
  refine ⟨hf, ?_⟩
  intro p
  obtain ⟨P, hs, hd⟩ := hp p
  have hl := fun q hq v hv => (hd q hq v hv).1
  have ho := fun q hq v hv => (hd q hq v hv).2.2.1
  constructor
  · exact (hs.clm_apply contDiffOn_snd).congr fun z hz => hl _ hz.1 _ hz.2
  · intro q hq v w hv hw
    have hpos := (hd q hq v hv).2.1
    dsimp only
    rw [energy_formula (chartAt E p).open_target hs hl ho hq hv, hl q hq v hv]
    by_cases h : ∀ c : ℝ, w ≠ c • v
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos ((hd q hq v hv).2.2.2 w h)) (sq_nonneg _)
    push Not at h
    obtain ⟨c,rfl⟩ := h
    have hn : c ≠ 0 := by rintro rfl; simp at hw
    rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul, ho q hq v hv, mul_zero, mul_zero, zero_add]
    exact sq_pos_of_ne_zero (mul_ne_zero hn hpos.ne')

lemma geodesics_of_support (F : FinslerField)
    (hp : ∀ p : Sphere, let U := (chartAt E p).target
      ∃ P : E × E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}) ∧
        ∀ q ∈ U, ∀ v : E, v ≠ 0 →
          inChart F p q v = P (q,v) v ∧
          (∀ w : E, fderiv ℝ P (q,v) (0,w) v = 0) ∧
          ∃ k : ℝ, ∀ a e : E,
            fderiv ℝ P (q,-v) (-v,a) e - fderiv ℝ P (q,-v) (e,0) (-v) =
              k * (fderiv ℝ P (q,v) (v,a) e - fderiv ℝ P (q,v) (e,0) v)) :
    IsGeodesicallyReversible F := by
  intro a b γ _ h
  obtain ⟨hs, hn⟩ := reverse_regular h
  refine ⟨hs, fun t ht => ⟨hn t ht, ?_⟩⟩
  intro p hc i
  have ht' : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hr, hv⟩ := position_regular h ht' p hc
  obtain ⟨P, hP, hd⟩ := hp p
  exact chart_reverse (chartAt E p).open_target hP (fun q hq v hv => (hd q hq v hv).1)
    (fun q hq v hv => (hd q hq v hv).2.1) (fun q hq v hv => (hd q hq v hv).2.2)
    hr ((chartAt E p).map_source hc) hv _ ((h.2 _ ht').2 p hc i)

/- The derivative of the momentum of an even integrand transforms by reflection. -/
lemma support_flip
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (ho : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ w : E, fderiv ℝ P (q, v) (0, w) v = 0)
    (hev : ∀ q v, L q (-v) = L q v)
    {q : E} (hq : q ∈ U) {v : E} (hv : v ≠ 0) (a w e : E) :
    fderiv ℝ P (q,-v) (a,-w) e = - fderiv ℝ P (q,v) (a,w) e := by
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  let J := (ContinuousLinearMap.fst ℝ E E).prod (-(ContinuousLinearMap.snd ℝ E E))
  have he : P ∘ J =ᶠ[𝓝 (q,v)] (fun z => -P z) := by
    filter_upwards [(hU.prod hu).mem_nhds (show (q,v) ∈ _ from ⟨hq,hv⟩)] with z hz
    have hv' : z.2 ≠ 0 := hz.2
    have h₁ := (support_derivs hU hs hl ho hz.1 hv').1
    have h₂ := (support_derivs hU hs hl ho hz.1 (neg_ne_zero.mpr hv')).1
    have h₃ := h₂.comp z.2 (ContinuousLinearEquiv.neg ℝ).hasFDerivAt
    have h₄ : L z.1 ∘ Neg.neg = L z.1 :=
      funext (hev z.1)
    rw [h₄] at h₃
    apply ContinuousLinearMap.ext
    intro u
    have H := DFunLike.congr_fun (h₁.unique h₃) u
    change P (z.1, -z.2) u = -(P z u)
    change P z u = P (z.1,-z.2) (-u) at H
    rw [map_neg] at H
    rw [H,neg_neg]
  have hd : DifferentiableAt ℝ P (J (q,v)) :=
    (hs.contDiffAt ((hU.prod hu).mem_nhds (show (q,-v) ∈ _ from ⟨hq, neg_ne_zero.mpr hv⟩))).differentiableAt (by simp)
  have H := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd J.differentiableAt, J.hasFDerivAt.fderiv, fderiv_fun_neg] at H
  exact DFunLike.congr_fun (DFunLike.congr_fun H (a,w)) e

lemma transverse_exists {v : E} (hv : v ≠ 0) : ∃ w : E, ∀ c : ℝ, w ≠ c • v := by
  have hl : Module.finrank ℝ (↥(Submodule.span ℝ ({v} : Set E))) < Module.finrank ℝ E := by
    rw [finrank_span_singleton hv, finrank_euclideanSpace]
    simp
  obtain ⟨w,hw⟩ := Submodule.exists_of_finrank_lt _ hl
  refine ⟨w, fun c h => hw 1 one_ne_zero ?_⟩
  rw [one_smul, h]
  exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))

/- Any exact decomposition forces the odd summand to be linear in every chart. -/
lemma exact_chart_linear {G K : FinslerField} {t : ℝ} (ht : 0 < t)
    (hg : ∀ x v, G x (-v) = G x v)
    (hk : ∀ x v, K x (-v) = -K x v)
    (hd : HasReversibleExactDecomposition (fun x v => G x v + t * K x v))
    (p : Sphere) (q : E) : ∃ M : E →L[ℝ] ℝ, inChart K p q = ⇑M := by
  obtain ⟨A, f, _, _, hf⟩ := hd
  let c := (chartAt E p).symm
  let x := c q
  let T : E →L[ℝ] TangentSpace (𝓡 2) x := mfderiv (𝓡 2) (𝓡 2) c q
  let B : TangentSpace (𝓡 2) x →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ,ℝ) f x
  refine ⟨t⁻¹ • B.comp T, ?_⟩
  funext v
  have h₁ : G x (T v) + t * K x (T v) = A x (T v) + B (T v) := (hf x (T v)).2
  have h₂ : G x (-T v) + t * K x (-T v) = A x (-T v) + B (-T v) := (hf x (-T v)).2
  rw [hg, hk, (hf x (T v)).1, map_neg] at h₂
  change K x (T v) = t⁻¹ * B (T v)
  rw [← div_eq_inv_mul, eq_div_iff ht.ne']
  linarith

lemma linear_vertical {K : FinslerField} {p : Sphere} {q v : E}
    {Q : E × E → E →L[ℝ] ℝ}
    (hQ : ∀ z, Q z = fderiv ℝ (inChart K p z.1) z.2)
    (hd : DifferentiableAt ℝ Q (q,v))
    (hl : ∃ M : E →L[ℝ] ℝ, inChart K p q = ⇑M) (w : E) :
    fderiv ℝ Q (q,v) (0,w) = 0 := by
  obtain ⟨M,hM⟩ := hl
  have he : Q ∘ Prod.mk q = fun _ => M := by
    funext y
    rw [Function.comp_apply, hQ]
    change fderiv ℝ (inChart K p q) y = M
    rw [hM, M.hasFDerivAt.fderiv]
  have h := hd.hasFDerivAt.comp v ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))
  rw [he] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_const M v)) w

lemma small_parameter (C : ℝ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * C < 1 := by
  refine ⟨1 / (|C| + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity : 0 < |C| + 2)]
    linarith [abs_nonneg C]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < |C| + 2)]
    linarith [le_abs_self C]

lemma perturb_pos {C t g k : ℝ} (ht : 0 < t) (hC : t * C < 1) (hg : 0 < g)
    (hk : |k| ≤ C * g) : 0 < g + t * k := by
  have h := mul_le_mul_of_nonneg_left ((neg_le_abs k).trans hk) ht.le
  linarith [mul_lt_mul_of_pos_right hC hg]

lemma perturb_fiber {G K : FinslerField} {C t : ℝ} (ht : 0 < t) (hC : t * C < 1)
    (hg : ∀ x, G x 0 = 0 ∧ ∀ v, (v ≠ 0 → 0 < G x v) ∧
      ∀ a : ℝ, 0 < a → G x (a • v) = a * G x v)
    (hk : ∀ x v, K x (-v) = -K x v ∧
      |K x v| ≤ C * G x v ∧ ∀ a : ℝ, 0 < a → K x (a • v) = a * K x v) :
    let F : FinslerField := fun x v => G x v + t * K x v
    ∀ x, F x 0 = 0 ∧ ∀ v, (v ≠ 0 → 0 < F x v) ∧
      ∀ a : ℝ, 0 < a → F x (a • v) = a * F x v := by
  intro F x
  constructor
  · have h := (hk x 0).1
    rw [neg_zero] at h
    have hz : K x 0 = 0 := by linarith
    simp [F, hz, (hg x).1]
  intro v
  refine ⟨fun hv => perturb_pos ht hC (((hg x).2 v).1 hv) (hk x v).2.1, ?_⟩
  intro a ha
  dsimp only [F]
  rw [((hg x).2 v).2 a ha, (hk x v).2.2 a ha]
  ring

variable {Q : E × E → E →L[ℝ] ℝ} {R : E × E → ℝ} {t : ℝ}

/- Only the alternating part of the momentum derivative enters the equations. -/
lemma scalar_factor {q v : E} (hU : IsOpen U) (hq : q ∈ U) (hv : v ≠ 0)
    (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hu : ContDiffOn ℝ ∞ Q (U ×ˢ {v : E | v ≠ 0}))
    (hb : ∀ a w e, fderiv ℝ Q (q,v) (a,w) e - fderiv ℝ Q (q,v) (e,0) a = R (q,v) *
        (fderiv ℝ P (q,v) (a,w) e - fderiv ℝ P (q,v) (e,0) a)) (t : ℝ) (a w e : E) :
    fderiv ℝ (P + t • Q) (q,v) (a,w) e - fderiv ℝ (P + t • Q) (q,v) (e,0) a =
      (1 + t * R (q,v)) * (fderiv ℝ P (q,v) (a,w) e - fderiv ℝ P (q,v) (e,0) a) := by
  have hv' : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hz := (hU.prod hv').mem_nhds (show (q,v) ∈ _ from ⟨hq,hv⟩)
  have hd := (hs.contDiffAt hz).differentiableAt (by simp)
  have hf := (hu.contDiffAt hz).differentiableAt (by simp)
  rw [(hd.hasFDerivAt.add (hf.hasFDerivAt.const_smul t)).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith only [congrArg (fun x : ℝ => t * x) (hb a w e)]

lemma factor_pos {r : ℝ} (ht : 0 < t) (ht' : t < 1) (hr : |r| < 1) :
    0 < 1 + t * r := by
  have hn := (abs_lt.mp hr).1
  linarith [mul_lt_mul_of_pos_left hn ht]

lemma perturb_chart
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (ho : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ w : E, fderiv ℝ P (q, v) (0, w) v = 0)
    (hev : ∀ q v, L q (-v) = L q v)
    (hu : ContDiffOn ℝ ∞ Q (U ×ˢ {v : E | v ≠ 0}))
    (hb : ∀ q ∈ U, ∀ v : E, v ≠ 0 → ∀ a w e, fderiv ℝ Q (q,v) (a,w) e -
        fderiv ℝ Q (q,v) (e,0) a = R (q,v) *
        (fderiv ℝ P (q,v) (a,w) e - fderiv ℝ P (q,v) (e,0) a))
    (ht : 0 < t) (ht' : t < 1)
    {q : E} (hq : q ∈ U) {v : E} (hv : v ≠ 0) (hr : |R (q,v)| < 1)
    (hpos : ∀ w : E, (∀ c : ℝ, w ≠ c • v) → 0 < fderiv ℝ P (q,v) (0,w) w) :
    let A := P + t • Q
    (∀ w : E, fderiv ℝ A (q,v) (0,w) v = 0) ∧
    (∀ w : E, (∀ c : ℝ, w ≠ c • v) → 0 < fderiv ℝ A (q,v) (0,w) w) ∧
    ∃ k : ℝ, ∀ a e : E,
      fderiv ℝ A (q,-v) (-v,a) e - fderiv ℝ A (q,-v) (e,0) (-v) =
        k * (fderiv ℝ A (q,v) (v,a) e - fderiv ℝ A (q,v) (e,0) v) := by
  have hn := neg_ne_zero.mpr hv
  have H := scalar_factor hU hq hv hs hu (hb q hq v hv) t
  have H' := scalar_factor hU hq hn hs hu (hb q hq (-v) hn) t
  have hp := factor_pos ht ht' hr
  dsimp only
  refine ⟨fun w => ?_, fun w hw => ?_, (1 + t * R (q,-v)) / (1 + t * R (q,v)), ?_⟩
  · simpa only [map_zero, sub_zero, ho q hq v hv, mul_zero] using H 0 w v
  · have he := H 0 w w
    simp only [map_zero, sub_zero] at he
    rw [he]
    exact mul_pos hp (hpos w hw)
  · intro a e
    have h₁ := support_flip hU hs hl ho hev hq hv v a e
    have h₂ := support_flip hU hs hl ho hev hq hv e 0 v
    rw [neg_zero] at h₂
    have eq : ((-v,a) : E × E) = -(v,-a) := by simp
    rw [H', H, eq, map_neg, neg_apply, h₁, map_neg, h₂,
      neg_neg, neg_neg, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

lemma euler_one {f : E → ℝ} {v : E} (h : DifferentiableAt ℝ f v)
    (hh : ∀ a : ℝ, 0 < a → f (a • v) = a * f v) : f v = fderiv ℝ f v v := by
  have hd : HasDerivAt (fun a : ℝ => a • v) v 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const v
  have hf : HasDerivAt (fun a : ℝ => f (a • v)) (fderiv ℝ f v v) 1 := by
    have he : HasFDerivAt f (fderiv ℝ f v) ((1 : ℝ) • v) := by simpa using h.hasFDerivAt
    exact he.comp_hasDerivAt 1 hd
  have h₁ : HasDerivAt (fun a : ℝ => a * f v) (f v) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (f v)
  apply h₁.unique
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
  exact (hh a ha).symm

lemma smooth_momentum (hU : IsOpen U)
    (h : ContDiffOn ℝ ∞ (fun z : E × E => L z.1 z.2) (U ×ˢ {v : E | v ≠ 0})) :
    ContDiffOn ℝ ∞ (fun z : E × E => fderiv ℝ (L z.1) z.2) (U ×ˢ {v : E | v ≠ 0}) := by
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have H := h.contDiffAt ((hU.prod hu).mem_nhds hz)
  have he : ContDiffAt ℝ ∞ (fun a : (E × E) × E => (a.1.1, a.2)) (z,z.2) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (Function.uncurry (fun a : E × E => L a.1)) (z,z.2) :=
    ContDiffAt.comp (g := fun z : E × E => L z.1 z.2) (z,z.2) H he
  exact hd.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

lemma momentum_hessian
    (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}))
    (hl : ∀ q ∈ U, ∀ v : E, v ≠ 0 → L q v = P (q, v) v)
    (hP : ∀ z, P z = fderiv ℝ (L z.1) z.2)
    {q : E} (hq : q ∈ U) {v : E} (hv : v ≠ 0)
    (h : ContDiffAt ℝ ∞ (L q) v) (w : E) :
    fderiv ℝ P (q,v) (0,w) v = 0 ∧ fderiv ℝ P (q,v) (0,v) w = 0 := by
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hd := (hs.contDiffAt ((hU.prod hu).mem_nhds (show (q,v) ∈ _ from ⟨hq,hv⟩))).differentiableAt (by simp)
  have hvd := hd.hasFDerivAt.comp v ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))
  have he := (hvd.clm_apply (hasFDerivAt_id v)).congr_of_eventuallyEq (f₁ := L q) (by
    filter_upwards [hu.mem_nhds hv] with z hz
    exact hl q hq z hz)
  have h₁ := DFunLike.congr_fun ((hP (q,v)).trans he.fderiv) w
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
    zero_apply, id_eq] at h₁
  have h₀ : fderiv ℝ P (q,v) (0,w) v = 0 := by linarith
  refine ⟨h₀, ?_⟩
  have h₂ : P ∘ Prod.mk q = fderiv ℝ (L q) := funext fun y => hP (q,y)
  have h₃ := h.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) v w
  rw [← h₂, hvd.fderiv] at h₃
  exact h₃.trans h₀

lemma strong_transverse {M : E →L[ℝ] ℝ} {D : E × E →L[ℝ] E →L[ℝ] ℝ} {v w : E}
    (hv : 0 < M v)
    (hr : ∀ u, D (0,u) v = 0 ∧ D (0,v) u = 0)
    (h : ∀ u : E, u ≠ 0 → 0 < M v * D (0,u) u + (M u)^2)
    (hw : ∀ c : ℝ, w ≠ c • v) :
    0 < D (0,w) w := by
  let c := M w / M v
  have h₁ : M (w - c • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne', sub_self]
  have h₂ := h (w - c • v) (sub_ne_zero.mpr (hw c))
  have e : ((0, w - c • v) : E × E) = (0,w) - c • ((0,v) : E × E) := by simp
  rw [h₁, e, map_sub D, map_smul D, sub_apply, smul_apply, (hr _).2, smul_zero, sub_zero,
    map_sub, map_smul, (hr _).1, smul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h₂
  exact pos_of_mul_pos_right h₂ hv.le

/- Recover all the support identities for the original metric. A radial shift
   places each transverse test vector in the kernel of the momentum. -/
lemma original_momentum {G : FinslerField} (hg : IsFinslerMetric G) (p : Sphere) :
    let U := (chartAt E p).target
    let P := fun z : E × E => fderiv ℝ (inChart G p z.1) z.2
    ContDiffOn ℝ ∞ P (U ×ˢ {v : E | v ≠ 0}) ∧
    ∀ q ∈ U, ∀ v : E, v ≠ 0 →
      inChart G p q v = P (q,v) v ∧ 0 < P (q,v) v ∧
      (∀ w, fderiv ℝ P (q,v) (0,w) v = 0) ∧
      (∀ w, (∀ c : ℝ, w ≠ c • v) → 0 < fderiv ℝ P (q,v) (0,w) w) := by
  let U := (chartAt E p).target
  let P := fun z : E × E => fderiv ℝ (inChart G p z.1) z.2
  have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hU : IsOpen U := (chartAt E p).open_target
  have hs := smooth_momentum hU (hg.2 p).1
  have H (q : E) (hq : q ∈ U) (v : E) (hv : v ≠ 0) : ContDiffAt ℝ ∞ (inChart G p q) v := by
    have he := (hg.2 p).1.contDiffAt ((hU.prod hu).mem_nhds (show (q,v) ∈ _ from ⟨hq,hv⟩))
    exact he.comp v ((contDiffAt_const (c := q)).prodMk contDiffAt_id)
  have hl (q : E) (hq : q ∈ U) (v : E) (hv : v ≠ 0) : inChart G p q v = P (q,v) v := by
    apply euler_one ((H q hq v hv).differentiableAt (by simp))
    intro a ha
    let c := (chartAt E p).symm
    let T : E →L[ℝ] TangentSpace (𝓡 2) (c q) := mfderiv (𝓡 2) (𝓡 2) c q
    change G (c q) (T (a • v)) = a * G (c q) (T v)
    rw [map_smul]
    exact ((hg.1 _).2 _).2 a ha
  have hr := fun q hq v hv => momentum_hessian hU hs hl (fun _ => rfl) hq hv (H q hq v hv)
  have ho := fun q hq v hv w => (hr q hq v hv w).1
  refine ⟨hs, ?_⟩
  intro q hq v hv
  have hpos (w : E) (hw : w ≠ 0) :
      0 < P (q,v) v * fderiv ℝ P (q,v) (0,w) w + (P (q,v) w)^2 := by
    have h := (hg.2 p).2 q hq v w hv hw
    dsimp only at h
    rw [energy_formula hU hs hl ho hq hv w, hl q hq v hv] at h
    exact h
  have hp : 0 < P (q,v) v := by
    let c := (chartAt E p).symm
    let u := mfderiv (𝓡 2) (𝓡 2) c q v
    rw [← hl q hq v hv]
    change 0 < G (c q) u
    apply ((hg.1 _).2 _).1
    intro hz
    have he : P (q,v) v = 0 := by
      rw [← hl q hq v hv]
      change G (c q) u = 0
      rw [hz, (hg.1 _).1]
    simpa [he] using hpos v hv
  exact ⟨hl q hq v hv, hp, ho q hq v hv, fun w hw =>
    strong_transverse hp (hr q hq v hv) hpos hw⟩

/- At a nonzero multiplier the vertical derivative cannot vanish. -/
lemma obstruction {G K r : FinslerField} (ht : 0 < t)
    (hg : ∀ x v, G x (-v) = G x v)
    (hk : ∀ x v, K x (-v) = -K x v)
    {p : Sphere} {q v : E} (hv : v ≠ 0) (hr : inChart r p q v ≠ 0)
    (hQ : ∀ z, Q z = fderiv ℝ (inChart K p z.1) z.2)
    (hd : DifferentiableAt ℝ Q (q,v))
    (hb : ∀ a w e, fderiv ℝ Q (q,v) (a,w) e - fderiv ℝ Q (q,v) (e,0) a = inChart r p q v *
        (fderiv ℝ P (q,v) (a,w) e - fderiv ℝ P (q,v) (e,0) a))
    (hpos : ∀ w : E, (∀ c : ℝ, w ≠ c • v) → 0 < fderiv ℝ P (q,v) (0,w) w) :
    ¬ HasReversibleExactDecomposition (fun x u => G x u + t * K x u) := by
  intro ha
  obtain ⟨w,hw⟩ := transverse_exists hv
  have he := hb 0 w w
  rw [linear_vertical hQ hd (exact_chart_linear ht hg hk ha p q) w] at he
  simp only [map_zero, sub_zero, zero_apply] at he
  exact (mul_ne_zero hr (hpos w hw).ne') he.symm

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_118672.main := by
  rintro ⟨G, r, hg, he, hp, p₀, q₀, hq₀, v₀, hv₀, hr₀⟩ h
  obtain ⟨K, C, hk, hQ⟩ := h G r hg he hp
  obtain ⟨t, ht, ht', hC⟩ := small_parameter C
  let F : FinslerField := fun x v => G x v + t * K x v
  have hF := perturb_fiber ht hC hg.1 hk
  have H (p : Sphere) :
      let U := (chartAt E p).target
      ∃ A : E × E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ A (U ×ˢ {v : E | v ≠ 0}) ∧
        ∀ q ∈ U, ∀ v : E, v ≠ 0 →
          inChart F p q v = A (q,v) v ∧ 0 < A (q,v) v ∧
          (∀ w : E, fderiv ℝ A (q,v) (0,w) v = 0) ∧
          (∀ w : E, (∀ c : ℝ, w ≠ c • v) → 0 < fderiv ℝ A (q,v) (0,w) w) ∧
          ∃ k : ℝ, ∀ a e : E,
            fderiv ℝ A (q,-v) (-v,a) e - fderiv ℝ A (q,-v) (e,0) (-v) =
              k * (fderiv ℝ A (q,v) (v,a) e - fderiv ℝ A (q,v) (e,0) v) := by
    let P := fun z : E × E => fderiv ℝ (inChart G p z.1) z.2
    let Q := fun z : E × E => fderiv ℝ (inChart K p z.1) z.2
    let R := fun z : E × E => inChart r p z.1 z.2
    obtain ⟨hP, hG⟩ := original_momentum hg p
    obtain ⟨hS, hK⟩ := hQ p
    have hev : ∀ q v, inChart G p q (-v) = inChart G p q v := by
      intro q v
      let c := (chartAt E p).symm
      let T : E →L[ℝ] TangentSpace (𝓡 2) (c q) := mfderiv (𝓡 2) (𝓡 2) c q
      change G (c q) (T (-v)) = G (c q) (T v)
      rw [map_neg]
      exact (he _ _).1
    refine ⟨P + t • Q, hP.add (hS.const_smul t), ?_⟩
    intro q hq v hv
    obtain ⟨hl, hpos, _, hw⟩ := hG q hq v hv
    obtain ⟨hL,_⟩ := hK q hq v hv
    have eq : inChart F p q v = (P + t • Q) (q,v) v := by
      change inChart G p q v + t * inChart K p q v = P (q,v) v + t * Q (q,v) v
      rw [hl, hL]
    refine ⟨eq, ?_, ?_⟩
    · rw [← eq]
      exact perturb_pos ht hC (show 0 < inChart G p q v from hl.symm ▸ hpos) (hk _ _).2.1
    exact perturb_chart (R := R) (chartAt E p).open_target hP
      (fun y hy u hu => (hG y hy u hu).1)
      (fun y hy u hu => (hG y hy u hu).2.2.1) hev hS
      (fun y hy u hu => (hK y hy u hu).2) ht ht' hq hv (he _ _).2.2.1 hw
  refine ⟨F, metric_of_support F hF ?_, geodesics_of_support F ?_, ?_⟩
  · intro p
    obtain ⟨A, hA, h'⟩ := H p
    refine ⟨A,hA,?_⟩
    intro q hq v hv
    obtain ⟨a,b,c,d,_⟩ := h' q hq v hv
    exact ⟨a,b,c,d⟩
  · intro p
    obtain ⟨A, hA, h'⟩ := H p
    refine ⟨A,hA,?_⟩
    intro q hq v hv
    obtain ⟨a,_,c,_,d⟩ := h' q hq v hv
    exact ⟨a,c,d⟩
  · have hu : IsOpen {x : E | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
    have hd := ((hQ p₀).1.contDiffAt (((chartAt E p₀).open_target.prod hu).mem_nhds
      (show (q₀,v₀) ∈ _ from ⟨hq₀,hv₀⟩))).differentiableAt (by simp)
    exact obstruction ht (fun x v => (he x v).1) (fun x v => (hk x v).1)
      hv₀ hr₀ (fun z => rfl) hd ((hQ p₀).2 q₀ hq₀ v₀ hv₀).2
      (((original_momentum hg p₀).2 q₀ hq₀ v₀ hv₀).2.2.2)

end OMA.R_mo_118672_R1
