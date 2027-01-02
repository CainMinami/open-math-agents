import OMAStatements.S_mo_273827
import Mathlib

/-! New: the free boundary points are written as `proj 2` of a light vector `boost s (1, 0, ±1)`. The group law of the boosts, which the statement asks for, then
gives the action `s ↦ s + k` at once. The inverse chart is `arsinh (u 0 / |u 1|)`, continuous with no side condition, so the quotient by the integers comes from
two quotient maps. The limit points come from `tanh`, which is monotone with range `(-1, 1)`. -/

open OMA.S_mo_273827 Real Topology Set Filter

theorem L (u : idealSphere 2) : u.1 ∉ limitPts ↔ u.1 1 ≠ 0 := by
  have := u.2
  simp [limitPts, idealSphere, funext_iff, Fin.forall_fin_two] at *
  grind

theorem G {n} {x : Mink n} (h : inLight n x) : proj n x ∈ idealSphere n := by
  have := h.2.ne'
  simp_all [proj, idealSphere, inLight, minkForm, div_pow, ← Finset.sum_div, sub_eq_zero, ← sq]

theorem E t {x : Mink 2} (h : 0 < x.1) : boostDisk t (proj 2 x) = proj 2 (boost t x) := by
  ext i
  fin_cases i <;> simp [boost, boostDisk, proj] <;> field_simp

theorem Y s t x : boost (s + t) x = boost s (boost t x) := by
  simp [boost, cosh_add, sinh_add]
  grind

noncomputable def X (p : Bool × ℝ) : Mink 2 := boost p.2 (1, ![0, if p.1 then 1 else -1])

theorem V p : inLight 2 (X p) := by
  simp [inLight, minkForm, X, boost, cosh_pos]
  grind [cosh_sq p.2]

noncomputable def P (p : Bool × ℝ) : ordSet := ⟨⟨_, G (V p)⟩, (L _).2 (by simp [X, boost, proj, (cosh_pos _).ne']; grind)⟩

noncomputable def f (u : ordSet) : Bool × ℝ := (0 < u.1.1 1, arsinh (u.1.1 0 / |u.1.1 1|))

theorem W p : f (P p) = p := by
  have := cosh_pos p.2
  obtain ⟨_ | _, s⟩ := p <;> simp [f, P, X, boost, proj, abs_div, this, this.le, this.ne', abs_of_pos]

theorem Q u : ∃ p, P p = u := by
  have h := (L _).1 u.2
  have i := u.1.2
  simp [idealSphere] at i
  have k : 1 + (u.1.1 0 / |u.1.1 1|) ^ 2 = |u.1.1 1|⁻¹ ^ 2 := by
    field_simp
    simp [← i, add_comm]
  refine ⟨f u, Subtype.ext (Subtype.ext ?_)⟩
  ext i
  fin_cases i <;> simp [P, f, X, boost, proj, cosh_arsinh, k, h, sqrt_sq_eq_abs]
  grind

theorem C : Continuous f := by
  have g i : Continuous fun u : ordSet ↦ u.1.1 i := (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  have h (u : ordSet) := (L _).1 u.2
  exact .prodMk ((continuous_bool_rng true).2 ⟨by simpa [preimage, lt_iff_le_and_ne, (h _).symm] using isClosed_Ici.preimage (g 1), by simpa [preimage] using isOpen_Ioi.preimage (g 1)⟩) (continuous_arsinh.comp ((g 0).div (g 1).abs fun u ↦ by simp [h]))

theorem H : Nonempty (cylBoundary ≃ₜ Bool × AddCircle (1 : ℝ)) := by
  have c : Continuous P := .subtype_mk (.subtype_mk (continuous_prod_of_discrete_left.2 fun b ↦ continuous_pi fun i ↦ by
    cases b <;> fin_cases i <;> simp [X, boost, proj] <;> fun_prop (disch := exact fun _ ↦ (cosh_pos _).ne')) _) _
  have a : IsQuotientMap (Prod.map id ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ f) := .comp (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap (.of_comp c C ((funext W : f ∘ P = id) ▸ .id))
  refine ⟨(Homeomorph.Quotient.congrRight fun u v ↦ ?_).trans (IsQuotientMap.homeomorph (f := ⟨_, a.continuous⟩) a)⟩
  obtain ⟨p, rfl⟩ := Q u
  obtain ⟨q, rfl⟩ := Q v
  have a (k : ℤ) : boostDisk k (P p).1.1 = (P (p.1, k + p.2)).1.1 := (E k (V p).2).trans (by rw [X, ← Y]; rfl)
  change (∃ k : ℤ, _) ↔ Prod.map _ _ (f _) = Prod.map _ _ (f _)
  simp [a, W, Prod.ext_iff, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, h⟩ ↦ by have := congrArg f (Subtype.ext (Subtype.ext h)); simp_all [W], fun ⟨h, k, i⟩ ↦ ⟨k, by simp [h, i]⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_273827.main := by
  have c : ConnectedSpace (idealSphere 2) := isConnected_iff_connectedSpace.1 (by
    convert (PiLp.homeomorph 2 fun _ : Fin 2 ↦ ℝ).symm.isConnected_preimage.2 (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 one_pos.le)
    simp [idealSphere, EuclideanSpace.sphere_zero_eq]
    rfl)
  have d : ¬ConnectedSpace cylBoundary := fun h ↦ by
    have := (Prod.fst_surjective.comp H.some.surjective).connectedSpace (by fun_prop)
    exact not_subsingleton Bool PreconnectedSpace.trivial_of_discrete
  have N t x y : minkForm 2 (boost t x) (boost t y) = minkForm 2 x y := by
    simp [minkForm, boost]
    grind [cosh_sq t]
  have B t {x} (h : 0 < x.1) (i : minkForm 2 x x ≤ 0) : 0 < (boost t x).1 := neg_lt_iff_pos_add'.1 (abs_lt_of_sq_lt_sq' (by
    simp [minkForm] at i
    nlinarith [pow_pos h 2, sq_nonneg (sinh t), cosh_sq t]) (mul_pos (cosh_pos t) h).le).1
  refine ⟨fun n _ ↦ ⟨fun x h ↦ ?_, fun u h ↦ ⟨(1, u), ⟨?_, one_pos⟩, by ext; simp [proj]⟩, fun _ ↦ G, fun u h ↦ ⟨(1, u), ⟨?_, one_pos⟩, by ext; simp [proj]⟩, fun x y h i ↦ ⟨fun j ↦ ⟨y.1 / x.1, div_pos i h, ?_⟩, ?_⟩⟩, fun s t x y ↦ ⟨by simp [boost, Prod.ext_iff, funext_iff, Fin.forall_fin_two], Y s t x, N t x y, fun h ↦ ⟨(N t x x).trans_lt h.1, B t h.2 h.1.le⟩, fun h ↦ ⟨(N t x x).trans h.1, B t h.2 h.1.le⟩, E t⟩, fun k u h i ↦ ?_, ?_, L, H, c, d, fun ⟨e⟩ ↦ d (e.symm.surjective.connectedSpace (by fun_prop)), fun n ↦ ⟨.quotientBot⟩⟩
  · simpa [proj, kleinDisk, minkForm, div_pow, ← Finset.sum_div, div_lt_one, h.2, ← sq] using h.1
  iterate 2 simpa [minkForm, kleinDisk, idealSphere, sq, sub_eq_zero] using h
  · simp [Prod.ext_iff, funext_iff, proj, h.ne'] at *
    grind
  · rintro ⟨c, j, rfl⟩
    ext
    simp [proj, mul_div_mul_left _ _ j.ne']
  · have i := congrFun i 0
    simp [kleinDisk] at h
    simp [boostDisk] at i
    have : 1 - u 0 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 1)]
    have : sinh k = 0 := by grind [cosh_pos k]
    simpa using this
  · have o : Monotone tanh := fun x y h ↦ (artanh_le_artanh_iff (tanh_bijOn.1 trivial) (tanh_bijOn.1 trivial)).1 (by simpa [artanh_tanh])
    have r : range tanh = Ioo (-1) 1 := image_univ ▸ tanh_bijOn.image_eq
    have g {F : Filter ℤ} [F.NeBot] {a} (h : Tendsto (fun k : ℤ ↦ tanh k) F (𝓝 a)) : ![a, 0] ∈ closure {u | ∃ k : ℤ, u = boostDisk k 0} :=
      mem_closure_of_tendsto (Continuous.tendsto (f := fun x : ℝ ↦ ![x, 0]) (by fun_prop) a |>.comp h) (.of_forall fun k ↦ ⟨k, by simp [boostDisk, tanh_eq_sinh_div_cosh]⟩)
    ext u
    constructor
    · rintro ⟨h, i⟩
      have := closure_minimal (by rintro _ ⟨k, rfl⟩; simp [boostDisk]; rfl) (isClosed_singleton.preimage (continuous_apply (1 : Fin 2))) h
      exact by_contra fun n ↦ (L ⟨u, i⟩).1 n this
    · rintro (rfl | rfl)
      · exact ⟨g ((tendsto_atTop_isLUB o (r ▸ isLUB_Ioo (by simp))).comp tendsto_intCast_atTop_atTop), by simp [idealSphere]⟩
      · exact ⟨g ((tendsto_atBot_isGLB o (r ▸ isGLB_Ioo (by simp))).comp (tendsto_intCast_atBot_iff.2 tendsto_id)), by simp [idealSphere]⟩
