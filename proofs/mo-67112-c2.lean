import OMAStatements.S_mo_67112_c2

open MeasureTheory Set Filter Topology

namespace CharacterRecovery

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
private lemma sameLift {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, Circle.exp (f x) = Circle.exp (g x)) (h : f 1 = g 1) : f = g :=
  Circle.isCoveringMap_exp.eq_of_comp_eq hf hg (funext he) 1 h

omit [IsTopologicalGroup G] [T2Space G] in
/-- Lift a map trivial on both axes, without any local connectedness assumption. -/
private lemma liftAxes (d : G → G → Circle) (hd : Continuous (Function.uncurry d))
    (hl : ∀ y, d 1 y = 1) (hr : ∀ x, d x 1 = 1) :
    ∃ b : G → G → ℝ, Continuous (Function.uncurry b) ∧
      (∀ x, b x 1 = 0) ∧ ∀ x y, Circle.exp (b x y) = d x y := by
  let r (a : G) (p : G × G) : ℂ := ↑(d p.1 p.2 / d a p.2)
  have cr (a : G) : Continuous (r a) :=
    continuous_subtype_val.comp (hd.div' (hd.comp (continuous_const.prodMk continuous_snd)))
  let t (a x y : G) := Complex.arg (r a (x,y))
  have ht (a x y : G) : Circle.exp (t a x y) = d x y / d a y :=
    Circle.exp_arg _
  have tz (a x : G) : t a x 1 = 0 := by simp [t, r, hr]
  have near (a : G) : ∀ᶠ x in 𝓝 a, ∀ y, r a (x,y) ∈ Complex.slitPlane := by
    obtain ⟨u,v,hu,_,ha,hv,hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
      (isCompact_univ (X := G)) (Complex.isOpen_slitPlane.preimage (cr a)) (by
        rintro ⟨x,y⟩ ⟨hx,_⟩
        change x = a at hx
        subst x
        change r a (a,y) ∈ Complex.slitPlane
        simp [r])
    filter_upwards [hu.mem_nhds (ha (mem_singleton a))] with x hx
    exact fun y => hsub (show (x,y) ∈ u ×ˢ v from ⟨hx,hv (mem_univ y)⟩)
  have ct (a x : G) (hx : ∀ y, r a (x,y) ∈ Complex.slitPlane) :
      Continuous (t a x) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (Complex.continuousAt_arg (hx y)).comp (f := fun z => r a (x,z))
      ((cr a).comp (continuous_const.prodMk continuous_id)).continuousAt
  let s := {x : G | ∃ f : G → ℝ, Continuous f ∧ f 1 = 0 ∧ ∀ y, Circle.exp (f y) = d x y}
  have loc (a : G) : ∀ᶠ x in 𝓝 a, x ∈ s ↔ a ∈ s := by
    filter_upwards [near a] with x hx
    constructor
    · rintro ⟨f,hf,hz,he⟩
      refine ⟨fun y => f y - t a x y, hf.sub (ct a x hx), by simp [hz,tz], fun y => ?_⟩
      rw [Circle.exp_sub, he, ht]
      rw [div_eq_iff_eq_mul, mul_comm, div_mul_cancel]
    · rintro ⟨f,hf,hz,he⟩
      refine ⟨fun y => t a x y + f y, (ct a x hx).add hf, by simp [hz,tz], fun y => ?_⟩
      rw [Circle.exp_add, ht, he, div_mul_cancel]
  have hs : IsClopen s := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha => ?_),
      isOpen_iff_mem_nhds.mpr fun a ha => ?_⟩
    · exact (loc a).mono fun _ h => mt h.mp ha
    · exact (loc a).mono fun _ h => h.mpr ha
  have allx : ∀ x, x ∈ s := by
    rw [hs.eq_univ ⟨1, fun _ => 0, continuous_const, rfl, by simp [hl]⟩]
    exact fun _ => mem_univ _
  change ∀ x, ∃ f : G → ℝ, Continuous f ∧ f 1 = 0 ∧ ∀ y, Circle.exp (f y) = d x y at allx
  choose b hb hz he using allx
  refine ⟨b, continuous_iff_continuousAt.mpr ?_, hz, he⟩
  rintro ⟨a,y⟩
  have harg : ContinuousAt (fun p : G × G => Complex.arg (r a p)) (a,y) :=
    (Complex.continuousAt_arg ((near a).self_of_nhds y)).comp (cr a).continuousAt
  refine (harg.add ((hb a).comp continuous_snd).continuousAt).congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (near a)] with p hp
  have eq : (fun z => t a p.1 z + b a z) = b p.1 := by
    apply sameLift ((ct a p.1 hp).add (hb a)) (hb p.1)
    · intro z
      rw [Pi.add_apply, Circle.exp_add, ht, he, he, div_mul_cancel]
    · simp [tz,hz]
  exact congrFun eq p.2

omit [ConnectedSpace G] [T2Space G] in
private lemma average (b : G → G → ℝ) (hb : Continuous (Function.uncurry b))
    (hc : ∀ x y z, b x y + b (x*y) z = b x (y*z) + b y z) :
    ∃ u : G → ℝ, Continuous u ∧ ∀ x y, b x y + u (x*y) = u x + u y := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨univ, isCompact_univ⟩, by change (interior (univ : Set G)).Nonempty; simp⟩
  let μ : Measure G := Measure.haarMeasure K
  have hm : μ univ = 1 := Measure.haarMeasure_self (K₀ := K)
  let : IsProbabilityMeasure μ := ⟨hm⟩
  refine ⟨fun x => ∫ y, b x y ∂μ, continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (f := b) isCompact_univ hb.continuousOn
      (by simp)), ?_⟩
  intro x y
  have cb (a : G) : Continuous (b a) := hb.comp (continuous_const.prodMk continuous_id)
  have ib (a : G) : Integrable (b a) μ :=
    (cb a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have it : Integrable (fun z => b x (y*z)) μ :=
    ((cb x).comp (continuous_const_mul y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := congrArg (fun f : G → ℝ => ∫ z, f z ∂μ) (funext (hc x y))
  rw [integral_add (integrable_const _) (ib _), integral_add it (ib _),
    integral_mul_left_eq_self (b x) y, integral_const] at h
  simpa using h

omit [T2Space G] in
private lemma splitBased (f : G → Circle) (hf : Continuous f) (h1 : f 1 = 1) :
    ∃ χ : G →ₜ* Circle, ∃ u : C(G, ℝ), ∀ x, f x = χ x * Circle.exp (u x) := by
  let d (x y : G) := f x * f y / f (x*y)
  have hd : Continuous (Function.uncurry d) := by
    unfold Function.uncurry d
    fun_prop
  obtain ⟨b,hb,hz,he⟩ := liftAxes d hd (by simp [d,h1]) (by simp [d,h1])
  have cb (a : G) : Continuous (b a) := hb.comp (continuous_const.prodMk continuous_id)
  have hc (x y : G) : ∀ z, b x y + b (x*y) z = b x (y*z) + b y z := by
    apply congrFun
    refine sameLift (f := fun z => b x y + b (x*y) z) (g := fun z => b x (y*z) + b y z)
      (continuous_const.add (cb _)) (((cb x).comp (continuous_const_mul y)).add (cb y))
      (fun z => ?_) (by simp [hz])
    simp only [Circle.exp_add, he, d, mul_assoc]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    simp only [mul_comm, mul_left_comm]
  obtain ⟨u,hu,hu'⟩ := average b hb hc
  let g (x : G) := f x / Circle.exp (u x)
  have gm (x y : G) : g (x*y) = g x * g y := by
    have h := congrArg Circle.exp (hu' x y)
    rw [Circle.exp_add, Circle.exp_add, he] at h
    unfold g
    rw [div_mul_div_comm, ← h]
    unfold d
    rw [div_eq_div_iff_mul_eq_mul, ← mul_assoc, mul_comm (f (x*y)), div_mul_cancel]
  refine ⟨{ toFun := g
            map_one' := ?_
            map_mul' := gm
            continuous_toFun := hf.div' (Circle.exp.continuous.comp hu) },
          ⟨u,hu⟩, fun x => (div_mul_cancel _ _).symm⟩
  exact mul_left_cancel (show g 1 * g 1 = g 1 * 1 by rw [← gm, one_mul, mul_one])

omit [T2Space G] in
private lemma rigid (χ ψ : G →ₜ* Circle) (u : G → ℝ) (hu : Continuous u)
    (h : ∀ x, χ x = ψ x * Circle.exp (u x)) : χ = ψ := by
  have he (x : G) : Circle.exp (u x) = χ x / ψ x := by
    rw [h, mul_comm, mul_div_cancel_right]
  have h1 : Circle.exp (u 1) = 1 := by simp [he]
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuousOn
  apply ContinuousMonoidHom.ext
  intro x
  have ha : (fun y => u (x*y) + u 1) = (fun y => u x + u y) := by
    refine sameLift ((hu.comp (continuous_const_mul x)).add continuous_const)
      (continuous_const.add hu) (fun y => ?_) (by simp)
    rw [Circle.exp_add, h1, mul_one, Circle.exp_add, he, he, he, map_mul, map_mul,
      div_mul_div_comm]
  have hmax (y : G) : u y ≤ u m := hm (mem_univ y)
  have hle := congrFun ha m
  have hge := congrFun ha (x⁻¹*m)
  simp only [mul_inv_cancel_left] at hge
  have hx : u x = u 1 := by linarith [hmax (x*m), hmax (x⁻¹*m)]
  rw [h, hx, h1, mul_one]

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [ConnectedSpace H] [T2Space H]

omit [T2Space G] [IsTopologicalGroup H] [CompactSpace H] [ConnectedSpace H] [T2Space H] in
private lemma pull (e : G ≃ₜ H) (χ : H →ₜ* Circle) :
    ∃ ψ : G →ₜ* Circle, ∃ u : C(G, ℝ), ∀ x, χ (e x) = ψ x * Circle.exp (u x) := by
  obtain ⟨ψ,u,h⟩ := splitBased (fun x => χ (e x) / χ (e 1))
    ((χ.continuous.comp e.continuous).div' continuous_const) (div_self' _)
  refine ⟨ψ, ⟨fun x => u x + Complex.arg (χ (e 1)), u.continuous.add continuous_const⟩,
    fun x => ?_⟩
  change χ (e x) = ψ x * Circle.exp (u x + Complex.arg (χ (e 1)))
  rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← h, div_mul_cancel]

end CharacterRecovery

open CharacterRecovery

theorem OMA.solution : type_of% @OMA.S_mo_67112_c2.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ e
  choose Φ u hu using pull e
  choose Ψ v hv using pull e.symm
  refine ⟨{ toFun := Φ
            invFun := Ψ
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }, fun χ => ⟨u χ, hu χ⟩⟩
  · intro χ
    symm
    refine rigid χ (Ψ (Φ χ)) (fun y => v (Φ χ) y + u χ (e.symm y))
      ((v _).continuous.add ((u _).continuous.comp e.symm.continuous)) (fun y => ?_)
    rw [Circle.exp_add, ← mul_assoc, ← hv, ← hu, e.apply_symm_apply]
  · intro χ
    symm
    refine rigid χ (Φ (Ψ χ)) (fun x => u (Ψ χ) x + v χ (e x))
      ((u _).continuous.add ((v _).continuous.comp e.continuous)) (fun x => ?_)
    rw [Circle.exp_add, ← mul_assoc, ← hu, ← hv, e.symm_apply_apply]
  · intro χ ψ
    refine rigid (Φ (χ * ψ)) (Φ χ * Φ ψ)
      (fun x => (u χ x + u ψ x) - u (χ * ψ) x)
      (((u _).continuous.add (u _).continuous).sub (u _).continuous) (fun x => ?_)
    rw [Circle.exp_sub, Circle.exp_add, ← mul_div_assoc, eq_comm, div_eq_iff_eq_mul,
      ← hu, ContinuousMonoidHom.mul_apply χ ψ, hu χ, hu ψ, ContinuousMonoidHom.mul_apply,
      mul_mul_mul_comm]
