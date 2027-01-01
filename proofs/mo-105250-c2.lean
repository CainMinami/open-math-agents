import OMAStatements.S_mo_105250_c2

open Filter Topology
open scoped ContDiff
open OMA.S_mo_105250_c2

namespace ContactProof

private theorem invert {f : Space → Space} (hz : f 0 = 0)
    (hs : ContDiffAt ℝ ∞ f 0) (hi : Function.Injective (fderiv ℝ f 0)) :
    ∃ g, InverseGerms f g := by
  let L := (fderiv ℝ f 0).toLinearMap
  have hL : Function.Injective L := hi
  let e := (LinearEquiv.ofBijective L
    ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : Space →L[ℝ] Space) 0 :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have ht := hs.hasStrictFDerivAt' hd hn
  refine ⟨hs.localInverse hd hn, hz, ?_, hs, ?_, ht.eventually_left_inverse, ?_⟩
  · simpa only [hz] using hs.localInverse_apply_image hd hn
  · simpa only [hz] using hs.to_localInverse hd hn
  · have h := ht.eventually_right_inverse
    rw [hz] at h
    exact h

private theorem straighten {F : Space → ℝ} (hf : Regular F) :
    ∃ u p, Chart F u p := by
  let L := fderiv ℝ F 0
  have hv : ∃ v : Plane, L (v, 1) ≠ 0 := by
    by_contra! h
    apply hf.2.2
    apply ContinuousLinearMap.ext
    intro x
    change L x = 0
    have hx : x = (x.1, (1 : ℝ)) + (x.2 - 1) • ((0, 1) : Space) := by
      ext <;> simp
    calc
      L x = L ((x.1, (1 : ℝ)) + (x.2 - 1) • ((0, 1) : Space)) := congrArg L hx
      _ = 0 := by rw [map_add, map_smul, h, h, smul_zero, add_zero]
  obtain ⟨v, hv⟩ := hv
  let w : Space →L[ℝ] Plane := ContinuousLinearMap.fst ℝ Plane ℝ -
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight v
  refine ⟨w, invert (f := fun x => (w x, F x)) (Prod.ext (map_zero w) hf.1)
    (w.contDiff.contDiffAt.prodMk hf.2.1) ?_⟩
  rw [(w.hasFDerivAt.prodMk (hf.2.1.differentiableAt (by simp)).hasFDerivAt).fderiv]
  have ker : ∀ x : Space, (w.prod L) x = 0 → x = 0 := by
    intro x hx
    have hw : x.1 - x.2 • v = 0 := congrArg Prod.fst hx
    have hl : L x = 0 := congrArg Prod.snd hx
    have he : x = x.2 • (v, (1 : ℝ)) := Prod.ext (sub_eq_zero.mp hw) (by simp)
    rw [he, map_smul, smul_eq_mul] at hl
    have h2 := (mul_eq_zero.mp hl).resolve_right hv
    rw [he, h2, zero_smul]
  intro x y h
  exact sub_eq_zero.mp (ker (x - y) (by rw [map_sub]; exact sub_eq_zero.mpr h))

private theorem injDeriv {f g : Space → Space} (h : InverseGerms f g) :
    Function.Injective (fderiv ℝ f 0) := by
  obtain ⟨hz, _, hs, ht, hl, _⟩ := h
  have hg := (ht.differentiableAt (by simp)).hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g 0) (f 0) := by rw [hz]; exact hg
  have hc := hg'.comp 0 (hs.differentiableAt (by simp)).hasFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := id) (EventuallyEq.symm hl)
  have he := hid.unique (hasFDerivAt_id (𝕜 := ℝ) (0 : Space))
  intro x y hxy
  have hx : fderiv ℝ g 0 (fderiv ℝ f 0 x) = x :=
    congrArg (fun m : Space →L[ℝ] Space => m x) he
  have hy : fderiv ℝ g 0 (fderiv ℝ f 0 y) = y :=
    congrArg (fun m : Space →L[ℝ] Space => m y) he
  exact hx.symm.trans ((congrArg _ hxy).trans hy)

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : Y → Z}

private theorem tend (hf : ContDiffAt ℝ ∞ f 0) (hz : f 0 = 0) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  simpa only [hz] using hf.continuousAt.tendsto

private theorem compose (hg : ContDiffAt ℝ ∞ g 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hz : f 0 = 0) : ContDiffAt ℝ ∞ (fun x => g (f x)) 0 :=
  ContDiffAt.comp 0 (g := g) (by rw [hz]; exact hg) hf
end

variable {F : Space → ℝ} {u w : Space → Plane} {p q : Space → Space}

private theorem extendChart (c : Chart F u p) {a ai : Plane → Plane}
    (ha : InverseGerms a ai) :
    Chart F (fun x => a (u x)) (fun y => p (ai y.1, y.2)) := by
  obtain ⟨cz, pz, cs, ps, cl, cr⟩ := c
  obtain ⟨az, iz, as', is', al, ar⟩ := ha
  have uz : u 0 = 0 := congrArg Prod.fst cz
  have fz : F 0 = 0 := congrArg Prod.snd cz
  have us : ContDiffAt ℝ ∞ u 0 := cs.fst
  have ts : ContDiffAt ℝ ∞ (fun y : Space => (ai y.1, y.2)) 0 :=
    (compose is' contDiffAt_fst rfl).prodMk contDiffAt_snd
  have tz : (ai (0 : Space).1, (0 : Space).2) = (0 : Space) := Prod.ext iz rfl
  refine ⟨Prod.ext (by exact (congrArg a uz).trans az) fz, (congrArg p tz).trans pz,
    (compose as' us uz).prodMk cs.snd, compose ps ts tz, ?_, ?_⟩
  · filter_upwards [cl, (tend us uz).eventually al] with x hx h
    change p (ai (a (u x)), F x) = x
    rw [h]
    exact hx
  · filter_upwards [(tend ts tz).eventually cr,
      (tend (show ContDiffAt ℝ ∞ (fun y : Space => y.1) 0 from contDiffAt_fst) rfl).eventually ar]
      with y hy h
    have hu : u (p (ai y.1, y.2)) = ai y.1 := congrArg Prod.fst hy
    have hF : F (p (ai y.1, y.2)) = y.2 := congrArg Prod.snd hy
    exact Prod.ext ((congrArg a hu).trans h) hF

private theorem slice (c : Chart F u p) :
    p (0, 0) = 0 ∧ ContDiffAt ℝ ∞ (fun s : Plane => p (s, 0)) 0 ∧
    ∀ᶠ s : Plane in 𝓝 0, u (p (s, 0)) = s ∧ F (p (s, 0)) = 0 := by
  obtain ⟨_, pz, _, ps, _, cr⟩ := c
  have hs : ContDiffAt ℝ ∞ (fun s : Plane => (s, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨pz, compose ps hs rfl, ?_⟩
  filter_upwards [(tend hs rfl).eventually cr] with s h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem transitionLeft (c : Chart F u p) (d : Chart F w q) :
    ∀ᶠ s : Plane in 𝓝 0, u (q (w (p (s, 0)), 0)) = s := by
  obtain ⟨pz, ps, pr⟩ := slice c
  filter_upwards [pr, (tend ps pz).eventually d.2.2.2.2.1] with s hs h
  change q (w (p (s, 0)), F (p (s, 0))) = p (s, 0) at h
  rw [hs.2] at h
  rw [h, hs.1]

private theorem transition (c : Chart F u p) (d : Chart F w q) :
    InverseGerms (fun s => w (p (s, 0))) (fun s => u (q (s, 0))) := by
  obtain ⟨pz, ps, _⟩ := slice c
  obtain ⟨qz, qs, _⟩ := slice d
  exact ⟨(congrArg w pz).trans (congrArg Prod.fst d.1),
    (congrArg u qz).trans (congrArg Prod.fst c.1),
    compose d.2.2.1.fst ps pz, compose c.2.2.1.fst qs qz,
    transitionLeft c d, transitionLeft d c⟩

end ContactProof

open ContactProof

theorem OMA.solution : type_of% @OMA.S_mo_105250_c2.main := by
  intro F G hf _hg
  refine ⟨straighten hf, ?_⟩
  intro u p c H _hz _hs
  constructor
  · rintro ⟨a, ai, b, bi, ha, hb, he⟩
    have d := extendChart c ha
    have uz : u 0 = 0 := congrArg Prod.fst c.1
    have us : ContDiffAt ℝ ∞ u 0 := c.2.2.1.fst
    refine ⟨fun x => a (u x), b, bi, congrArg Prod.fst d.1, d.2.2.1.fst,
      injDeriv d, hb, ?_⟩
    filter_upwards [c.2.2.2.2.1, (tend us uz).eventually he] with x hx h
    intro hF
    change p (u x, F x) = x at hx
    rw [hF] at hx
    change b (G (p (u x, 0))) = H (a (u x)) at h
    rw [hx] at h
    exact h
  · rintro ⟨w, b, bi, wz, ws, hi, hb, he⟩
    obtain ⟨q, hq⟩ := invert (f := fun x => (w x, F x))
      (Prod.ext wz hf.1) (ws.prodMk hf.2.1) hi
    have d : Chart F w q := hq
    refine ⟨_, _, b, bi, transition c d, hb, ?_⟩
    obtain ⟨pz, ps, pr⟩ := slice c
    filter_upwards [pr, (tend ps pz).eventually he] with s hs h
    exact h hs.2
