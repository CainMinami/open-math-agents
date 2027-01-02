import OMAReductions.R_opg_slice_ribbon_problem_0_R3_H1_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Separating the critical heights of a Morse disk

A finite sum of bumps prescribes a locally constant dilation near each critical
point. The differential and the Hessian of the height there acquire the same
positive factor. Compactness controls the transition regions. Injectivity of
the disk leaves at most one critical point of height zero.
-/

open OMA.S_opg_slice_ribbon_problem_0 Filter
open scoped ContDiff Topology

namespace DiskDilation

private abbrev E := Euclidean 2
private abbrev F := Euclidean 4

private noncomputable def crit (g : E → F) : Set E :=
  {x ∈ Metric.ball (0 : E) 1 | fderiv ℝ (radialHeight g) x = 0}

private lemma single_bump {C U : Set E} (hf : C.Finite) (hu : IsOpen U)
    (hcu : C ⊆ U) (c : C) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ x ∉ K, b x = 0) ∧
        (∀ᶠ x in 𝓝 (c : E), b x = 1) ∧
        ∀ d : C, d ≠ c → ∀ᶠ x in 𝓝 (d : E), b x = 0 := by
  let S := C \ {(c : E)}
  have hs : S.Finite := hf.subset fun _ h => h.1
  have hc : (c : E) ∈ U ∩ Sᶜ := ⟨hcu c.property, fun h => h.2 rfl⟩
  obtain ⟨r, hr, hsub⟩ :=
    Metric.mem_nhds_iff.mp ((hu.inter hs.isClosed.isOpen_compl).mem_nhds hc)
  let b : ContDiffBump (c : E) :=
    ⟨r / 4, r / 2, by positivity, by linarith only [hr]⟩
  let K := Metric.closedBall (c : E) (r / 2)
  have hk : K ⊆ U ∩ Sᶜ := fun _ hx =>
    hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hr)))
  have hz : ∀ x ∉ K, b x = 0 := by
    intro x hx
    by_contra hn
    have hm : x ∈ Function.support b := hn
    rw [b.support_eq] at hm
    exact hx (Metric.ball_subset_closedBall hm)
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨K, hK, fun _ hx => (hk hx).1, b, b.contDiff, hz, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (c : E) b.rIn_pos] with x hx
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  · intro d hdc
    have hd : (d : E) ∉ K := by
      intro hdK
      exact (hk hdK).2 ⟨d.property, fun he => hdc (Subtype.ext (Set.mem_singleton_iff.mp he))⟩
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hd] with x hx
    exact hz x hx

private lemma interpolate {C U : Set E} [Fintype C] (hf : C.Finite) (hu : IsOpen U)
    (hcu : C ⊆ U) (a : C → ℝ) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∉ K, φ x = 0) ∧
        ∀ c : C, ∀ᶠ x in 𝓝 (c : E), φ x = a c := by
  classical
  have aux : ∀ s : Finset C, ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∉ K, φ x = 0) ∧
        ∀ d : C, ∀ᶠ x in 𝓝 (d : E), φ x = if d ∈ s then a d else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, isCompact_empty, Set.empty_subset _, fun _ => 0, contDiff_const,
        fun _ _ => rfl, ?_⟩
      intro d
      exact Eventually.of_forall fun _ => by simp
    | @insert c s hcs ih =>
      obtain ⟨K, hk, hku, φ, hφ, hz, hloc⟩ := ih
      obtain ⟨L, hl, hlu, b, hb, hbz, hbc, hbd⟩ := single_bump hf hu hcu c
      refine ⟨K ∪ L, hk.union hl, Set.union_subset hku hlu,
        fun x => φ x + a c * b x, hφ.add (contDiff_const.mul hb), ?_, ?_⟩
      · intro x hx
        dsimp only
        rw [hz x (fun h => hx (Or.inl h)), hbz x (fun h => hx (Or.inr h)),
          mul_zero, add_zero]
      · intro d
        by_cases he : d = c
        · subst d
          filter_upwards [hloc c, hbc] with x hx hx'
          rw [hx, if_neg hcs, hx', mul_one, zero_add, if_pos (Finset.mem_insert_self c s)]
        · filter_upwards [hloc d, hbd d he] with x hx hx'
          simp only [hx, hx', mul_zero, add_zero, Finset.mem_insert, or_iff_right he]
  obtain ⟨K, hk, hku, φ, hφ, hz, hloc⟩ := aux Finset.univ
  refine ⟨K, hk, hku, φ, hφ, hz, fun c => ?_⟩
  filter_upwards [hloc c] with x hx
  exact hx.trans (if_pos (Finset.mem_univ c))

/- The projection of the compact set of failures misses zero. -/
private lemma uniform_near_zero {K : Set E} (hk : IsCompact K) (P : ℝ → E → Prop)
    (ho : IsOpen {p : ℝ × E | P p.1 p.2}) (h0 : ∀ x ∈ K, P 0 x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, P t x := by
  let B := (Metric.closedBall (0 : ℝ) 1 ×ˢ K) ∩ {p : ℝ × E | P p.1 p.2}ᶜ
  have hb : IsCompact B :=
    ((isCompact_closedBall _ _).prod hk).inter_right ho.isClosed_compl
  have hn : (0 : ℝ) ∉ Prod.fst '' B := by
    rintro ⟨⟨t, x⟩, ht, he⟩
    change t = 0 at he
    subst t
    exact ht.2 (h0 x ht.1.2)
  filter_upwards [(hb.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn,
    Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht ht'
  intro x hx
  by_contra he
  exact ht ⟨(t, x), ⟨⟨Metric.ball_subset_closedBall ht', hx⟩, he⟩, rfl⟩

private lemma tiny {K : Set E} (hk : IsCompact K) {b : E → F}
    (hb : ContDiff ℝ ∞ b) (hz : ∀ x ∉ K, b x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, ‖(t • b) x‖ < ε ∧ ‖fderiv ℝ (t • b) x‖ < ε := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖t • b x‖ < ε ∧ ‖t • fderiv ℝ b x‖ < ε := by
    apply uniform_near_zero hk (fun t x => ‖t • b x‖ < ε ∧ ‖t • fderiv ℝ b x‖ < ε)
    · have h₁ : Continuous (fun p : ℝ × E => ‖p.1 • b p.2‖) :=
        (continuous_fst.smul (hb.continuous.comp continuous_snd)).norm
      have h₂ : Continuous (fun p : ℝ × E => ‖p.1 • fderiv ℝ b p.2‖) :=
        (continuous_fst.smul (hd.continuous.comp continuous_snd)).norm
      exact (isOpen_lt h₁ continuous_const).inter (isOpen_lt h₂ continuous_const)
    · intro x _
      exact ⟨by rw [zero_smul, norm_zero]; exact hε,
        by rw [norm_smul, norm_zero, zero_mul]; exact hε⟩
  filter_upwards [h] with t ht
  intro x
  have he : fderiv ℝ (t • b) x = t • fderiv ℝ b x :=
    ((hb.differentiable (by simp) x).hasFDerivAt.const_smul t).fderiv
  rw [he, Pi.smul_apply]
  by_cases hx : x ∈ K
  · exact ht x hx
  have hzero : b =ᶠ[𝓝 x] fun _ => (0 : F) := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hz y hy
  rw [hz x hx, hzero.fderiv_eq (𝕜 := ℝ)]
  exact ⟨by rw [smul_zero, norm_zero]; exact hε,
    by rw [fderiv_const_apply, norm_smul, norm_zero, mul_zero]; exact hε⟩

/- Differentiate a smooth family only in the disk variable. -/
private lemma spatial_continuity {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : ℝ × E => fderiv ℝ (fun x => f (p.1, x)) p.2) := by
  let L := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have he : (fun p : ℝ × E => fderiv ℝ (fun x => f (p.1, x)) p.2) =
      fun p => (fderiv ℝ f p).comp L := by
    funext p
    have hL : HasFDerivAt (fun x : E => (p.1, x)) L p.2 := by
      have e : (fun x : E => (p.1, x)) = fun x => L x + (p.1, (0 : E)) := by
        funext x
        change (p.1, x) = ((0 : ℝ) + p.1, x + 0)
        rw [zero_add, add_zero]
      rw [e]
      exact L.hasFDerivAt.add_const _
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp p.2 hL).fderiv
  rw [he]
  exact hd.continuous.clm_comp continuous_const

private lemma regular {K : Set E} (hk : IsCompact K) {g b : E → F}
    (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ b)
    (hreg : ∀ x ∈ K, fderiv ℝ (radialHeight g) x ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, fderiv ℝ (radialHeight (g + t • b)) x ≠ 0 := by
  apply uniform_near_zero hk (fun t x => fderiv ℝ (radialHeight (g + t • b)) x ≠ 0)
  · have hs : ContDiff ℝ ∞ (fun p : ℝ × E => g p.2 + p.1 • b p.2) :=
      (hg.comp contDiff_snd).add (contDiff_fst.smul (hb.comp contDiff_snd))
    have hc : Continuous (fun p : ℝ × E =>
        fderiv ℝ (radialHeight (g + p.1 • b)) p.2) :=
      spatial_continuity (hs.norm_sq ℝ)
    exact (isClosed_singleton.preimage hc).isOpen_compl
  · intro x hx
    rw [zero_smul, add_zero]
    exact hreg x hx

private lemma scaled_derivative {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f u : E → Y} {x : E} {a : ℝ} (hu : Differentiable ℝ u)
    (he : f =ᶠ[𝓝 x] fun y => a • u y) :
    fderiv ℝ f x = a • fderiv ℝ u x := by
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact ((hu x).hasFDerivAt.const_smul a).fderiv

private lemma value_formula (g : E → F) (φ : E → ℝ) (t : ℝ) (x : E) :
    radialHeight (g + t • (fun y => φ y • g y)) x =
      (1 + t * φ x) ^ 2 * radialHeight g x := by
  have he : (g + t • (fun y => φ y • g y)) x = (1 + t * φ x) • g x := by
    change g x + t • (φ x • g x) = _
    rw [add_smul, one_smul, mul_smul]
  unfold radialHeight
  rw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma plateau {g : E → F} (hg : ContDiff ℝ ∞ g) (φ : E → ℝ) (t u : ℝ)
    {x : E} (hx : x ∈ interior {y | φ y = u}) :
    let f := g + t • (fun y => φ y • g y)
    fderiv ℝ (radialHeight f) x = (1 + t * u) ^ 2 • fderiv ℝ (radialHeight g) x ∧
    fderiv ℝ (fderiv ℝ (radialHeight f)) x =
      (1 + t * u) ^ 2 • fderiv ℝ (fderiv ℝ (radialHeight g)) x := by
  let f := g + t • (fun y => φ y • g y)
  have hr : ContDiff ℝ ∞ (radialHeight g) := hg.norm_sq ℝ
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialHeight g)) := hr.fderiv_right (by simp)
  have he : ∀ y ∈ interior {z | φ z = u},
      fderiv ℝ (radialHeight f) y = (1 + t * u) ^ 2 • fderiv ℝ (radialHeight g) y := by
    intro y hy
    apply scaled_derivative (hr.differentiable (by simp))
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    change φ z = u at hz
    exact (value_formula g φ t z).trans (by rw [hz, smul_eq_mul])
  refine ⟨he x hx, scaled_derivative (hd.differentiable (by simp)) ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact he y hy

private lemma cancel_scale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℝ} (ha : 0 < a) {v w : Y} (he : a • v = a • w) : v = w := by
  have h := congrArg (fun y : Y => a⁻¹ • y) he
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using h

private lemma equal_height {g : E → F} (hg : IsSliceDisk g) {x y : crit g}
    (he : radialHeight g x = radialHeight g y) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hs : (1 + t * a) ^ 2 * radialHeight g x =
      (1 + t * b) ^ 2 * radialHeight g y) : x = y ∨ a = b := by
  by_cases hz : radialHeight g y = 0
  · have at_origin : ∀ z : E, radialHeight g z = 0 → g z = 0 := by
      intro z h
      by_contra hn
      exact pow_ne_zero 2 (norm_pos_iff.mpr hn).ne' h
    have hx := at_origin x (he.trans hz)
    have hy := at_origin y hz
    exact Or.inl (Subtype.ext (hg.2.1 (Metric.ball_subset_closedBall x.property.1)
      (Metric.ball_subset_closedBall y.property.1) (hx.trans hy.symm)))
  rw [he] at hs
  have hsq := mul_right_cancel₀ hz hs
  have hpos : 0 < (1 + t * a) + (1 + t * b) := by positivity
  have hd : ((1 + t * a) - (1 + t * b)) * ((1 + t * a) + (1 + t * b)) = 0 := by
    calc
      _ = (1 + t * a) ^ 2 - (1 + t * b) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hpos.ne')
  exact Or.inr (mul_left_cancel₀ ht.ne' (add_left_cancel h))

private lemma separate {g : E → F} [Fintype (crit g)] (hg : IsSliceDisk g)
    (φ : E → ℝ) (a : crit g → ℝ) (ha : ∀ c, 0 ≤ a c) (hi : Function.Injective a)
    (hv : ∀ c : crit g, φ c = a c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      Set.InjOn (radialHeight (g + t • (fun y => φ y • g y))) (crit g) := by
  let q := fun (t : ℝ) (c : crit g) => (1 + t * a c) ^ 2 * radialHeight g c
  have keep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c d : crit g,
      radialHeight g c ≠ radialHeight g d → q t c ≠ q t d := by
    refine Filter.eventually_all.mpr fun c => Filter.eventually_all.mpr fun d => ?_
    by_cases he : radialHeight g c = radialHeight g d
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hc : Continuous (fun t => q t c - q t d) := by
      unfold q
      fun_prop
    have ho : IsOpen {t | q t c - q t d ≠ 0} :=
      (isClosed_singleton.preimage hc).isOpen_compl
    have hn : q 0 c - q 0 d ≠ 0 := sub_ne_zero.mpr (by simpa [q] using he)
    filter_upwards [ho.mem_nhds hn] with t ht
    exact fun _ => sub_ne_zero.mp ht
  filter_upwards [keep] with t ht
  intro hpos x hx y hy he
  let c : crit g := ⟨x, hx⟩
  let d : crit g := ⟨y, hy⟩
  have heq : q t c = q t d := by
    change radialHeight _ (c : E) = radialHeight _ (d : E) at he
    rw [value_formula, value_formula, hv c, hv d] at he
    exact he
  have hold : radialHeight g c = radialHeight g d := by
    by_contra hne
    exact ht c d hne heq
  have hcd : c = d := (equal_height hg hold (ha c) (ha d) hpos heq).elim id (fun h => hi h)
  exact congrArg Subtype.val hcd

private lemma unchanged {g : E → F} (hg : ContDiff ℝ ∞ g)
    (hm : ∀ x ∈ crit g, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight g)) x))
    {K : Set E} (hk : IsCompact K) (hkb : K ⊆ Metric.ball 0 1)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hz : ∀ x ∉ K, φ x = 0)
    (a : crit g → ℝ) (ha : ∀ c, 0 ≤ a c)
    (hloc : ∀ c : crit g, ∀ᶠ x in 𝓝 (c : E), φ x = a c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      let f := g + t • (fun y => φ y • g y)
      crit f = crit g ∧
        ∀ x ∈ crit g, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x) := by
  let V := ⋃ c : crit g, interior {y | φ y = a c}
  have hv : IsOpen V := isOpen_iUnion fun _ => isOpen_interior
  have hcv : crit g ⊆ V := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hloc ⟨x, hx⟩)⟩
  let b := fun y => φ y • g y
  have hb : ContDiff ℝ ∞ b := hφ.smul hg
  have hr : ∀ x ∈ K ∩ Vᶜ, fderiv ℝ (radialHeight g) x ≠ 0 := by
    intro x hx he
    exact hx.2 (hcv (show x ∈ crit g from ⟨hkb hx.1, he⟩))
  filter_upwards [regular (hk.inter_right hv.isClosed_compl) hg hb hr] with t ht
  intro hp
  let f := g + t • b
  have hscale : ∀ x ∈ V, ∃ s : ℝ, 0 < s ∧
      fderiv ℝ (radialHeight f) x = s • fderiv ℝ (radialHeight g) x ∧
      fderiv ℝ (fderiv ℝ (radialHeight f)) x =
        s • fderiv ℝ (fderiv ℝ (radialHeight g)) x := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hx
    have hn := ha c
    exact ⟨(1 + t * a c) ^ 2, by positivity, plateau hg φ t (a c) hc⟩
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have he : fderiv ℝ (radialHeight f) x = 0 := hx.2
    by_cases hxv : x ∈ V
    · obtain ⟨s, hs, hd, _⟩ := hscale x hxv
      exact cancel_scale hs (hd.symm.trans (he.trans (smul_zero s).symm))
    by_cases hxk : x ∈ K
    · exact (ht x ⟨hxk, hxv⟩ he).elim
    have hout : radialHeight f =ᶠ[𝓝 x] radialHeight g := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hxk] with y hy
      change radialHeight (g + t • (fun z => φ z • g z)) y = radialHeight g y
      rw [value_formula, hz y hy, mul_zero, add_zero, one_pow, one_mul]
    exact (hout.fderiv_eq (𝕜 := ℝ)).symm.trans he
  · intro x hx
    obtain ⟨_, _, hd, _⟩ := hscale x (hcv hx)
    exact ⟨hx.1, hd.trans (by rw [hx.2, smul_zero])⟩
  · intro x hx
    obtain ⟨s, hs, _, hh⟩ := hscale x (hcv hx)
    change Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)
    rw [hh]
    intro v w he
    exact hm x hx (cancel_scale hs he)

private lemma construct {g : E → F} (hg : IsSliceDisk g)
    (hm : ∀ x ∈ crit g, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight g)) x))
    (hf : (crit g).Finite) {U : Set E} (hu : IsOpen U) (hcu : crit g ⊆ U)
    (hub : U ⊆ Metric.ball 0 1) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ h : E → F, ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧
          (∀ x, ‖h x‖ < ε ∧ ‖fderiv ℝ h x‖ < ε) ∧
          crit (g + h) = crit g ∧
          (∀ x ∈ crit g, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight (g + h))) x)) ∧
          Set.InjOn (radialHeight (g + h)) (crit g) := by
  classical
  let _ := hf.fintype
  let e := Fintype.equivFin (crit g)
  let a : crit g → ℝ := fun c => ((e c).val : ℝ)
  have ha : ∀ c, 0 ≤ a c := fun _ => Nat.cast_nonneg _
  have hi : Function.Injective a := by
    intro c d he
    apply e.injective
    apply Fin.ext
    exact_mod_cast (show ((e c).val : ℝ) = ((e d).val : ℝ) from he)
  obtain ⟨K, hk, hku, φ, hφ, hz, hloc⟩ := interpolate hf hu hcu a
  refine ⟨K, hk, hku, ?_⟩
  intro ε hε
  let b := fun x => φ x • g x
  have hb : ContDiff ℝ ∞ b := hφ.smul hg.1
  have hbz : ∀ x ∉ K, b x = 0 := by
    intro x hx
    dsimp only [b]
    rw [hz x hx, zero_smul]
  have hv : ∀ c : crit g, φ c = a c := fun c => (hloc c).self_of_nhds
  have hgood := unchanged hg.1 hm hk (hku.trans hub) hφ hz a ha hloc
  have hsep := separate hg φ a ha hi hv
  have hall := ((tiny hk hb hbz hε).and hgood).and hsep
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.le]
    exact half_lt_self hδ
  obtain ⟨⟨hsmall, hsame⟩, hinj⟩ := hball hmem
  obtain ⟨heq, hnd⟩ := hsame ht
  have htb : ContDiff ℝ ∞ (fun x => t • b x) := hb.const_smul t
  refine ⟨t • b, htb, ?_, hsmall, heq, hnd, hinj ht⟩
  refine closure_minimal ?_ hk.isClosed
  intro x hx
  by_contra hxk
  change t • b x ≠ 0 at hx
  apply hx
  rw [hbz x hxk, smul_zero]

end DiskDilation

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R3_H1_R1.H2 := by
  exact fun _ hg hm hf _ hu hcu hub => DiskDilation.construct hg hm hf hu hcu hub
