import OMAStatements.S_mo_381130_c2

open scoped Manifold ContDiff Topology
open Set Filter Function
open OMA.S_mo_381130_c2

noncomputable section
namespace OrbitReconstruction

section Descent
variable {E F M B G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B]
  [Monoid G] {a : MulAction G M} {p : M → B}

/- 在浸没的局部投影坐标里，固定第二分量即得到局部截面。 -/
lemma sectionAt (r : Regular E F a p) (z : B) :
    ∃ s : B → M, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s z ∧
      ∀ᶠ w in 𝓝 z, p (s w) = w := by
  obtain ⟨x, rfl⟩ := r.onto z
  let h := r.submersion.isSubmersionAt x
  let u := h.domChart
  let v := h.codChart
  have hx : x ∈ u.source := h.mem_domChart_source
  have hy : p x ∈ v.source := h.mem_codChart_source
  have proj : ∀ t ∈ u.target, v (p (u.symm t)) = (h.equiv t).1 := by
    intro t ht
    apply h.writtenInCharts
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨t, ht, rfl⟩
  let k := (h.equiv (u x)).2
  let j : B → E := fun w => h.equiv.symm (v w, k)
  have hj : j (p x) = u x := by
    have e := proj (u x) (u.map_source hx)
    rw [u.left_inv hx] at e
    change h.equiv.symm (v (p x), k) = u x
    rw [e]
    exact h.equiv.symm_apply_apply _
  have hv : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ v (p x) :=
    contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hy
  have hd : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ j (p x) :=
    h.equiv.symm.toContinuousLinearMap.contMDiffAt.comp _
      (hv.prodMk_space (contMDiffAt_const (c := k)))
  have ht : j (p x) ∈ u.target := hj.symm ▸ u.map_source hx
  have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u.symm (j (p x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas ht
  refine ⟨u.symm ∘ j, hu.comp _ hd, ?_⟩
  filter_upwards [hd.continuousAt (u.open_target.mem_nhds ht), v.open_source.mem_nhds hy]
    with w hw hw'
  have hwj : j w ∈ u.target := hw
  apply v.injOn (h.source_subset_preimage_source (u.map_target hwj)) hw'
  rw [proj _ hwj]
  exact congrArg Prod.fst (h.equiv.apply_symm_apply (v w, k))

def pull (r : Regular E F a p) : C^∞⟮𝓘(ℝ, F), B; ℝ⟯ →ₐ[ℝ] invariants E a where
  toFun f := ⟨⟨f ∘ p, f.contMDiff.comp r.submersion.contMDiff⟩,
    fun g x => congrArg f ((r.orbits x (a.smul g x)).mpr ⟨g, rfl⟩).symm⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma pull_bijective (r : Regular E F a p) : Bijective (pull r) := by
  constructor
  · intro f g e
    apply ContMDiffMap.ext
    intro z
    obtain ⟨x, rfl⟩ := r.onto z
    exact congrArg (fun t : invariants E a => t.val x) e
  · intro f
    choose s hs using r.onto
    let g : B → ℝ := fun z => f.val (s z)
    have hg (x : M) : g (p x) = f.val x := by
      obtain ⟨k, hk⟩ := (r.orbits x (s (p x))).mp (hs _).symm
      change f.val (s (p x)) = f.val x
      rw [← hk]
      exact f.property k x
    have hd : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g := by
      intro z
      obtain ⟨t, dt, ht⟩ := sectionAt r z
      apply ((f.val.contMDiff (t z)).comp z dt).congr_of_eventuallyEq
      filter_upwards [ht] with w hw
      exact (congrArg g hw).symm.trans (hg (t w))
    exact ⟨⟨g, hd⟩, Subtype.ext (ContMDiffMap.ext hg)⟩

def descend (r : Regular E F a p) : C^∞⟮𝓘(ℝ, F), B; ℝ⟯ ≃ₐ[ℝ] invariants E a :=
  AlgEquiv.ofBijective (pull r) (pull_bijective r)

end Descent

section Reconstruction
variable {m n : ℕ} {B C : Type}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace (Fin m → ℝ) B] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ B]
  [TopologicalSpace C] [T2Space C] [SecondCountableTopology C]
  [ChartedSpace (Fin n → ℝ) C] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ C]

abbrev Sm (k : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin k → ℝ) X] :=
  C^∞⟮𝓘(ℝ, Fin k → ℝ), X; ℝ⟯

lemma support_open {U : Set B} (h : IsOpen U) :
    ∃ f : Sm m B, support f = U := by
  let _ := ChartedSpace.locallyCompactSpace (Fin m → ℝ) B
  obtain ⟨f, hf, hd, _⟩ := h.exists_contMDiff_support_eq (n := ⊤) 𝓘(ℝ, Fin m → ℝ)
  exact ⟨⟨f, hd⟩, hf⟩

lemma point_zero (x : B) : ∃ f : Sm m B, ∀ z, f z = 0 ↔ z = x := by
  obtain ⟨f, hf⟩ := support_open (m := m) (isClosed_singleton (x := x)).isOpen_compl
  refine ⟨f, fun z => ?_⟩
  have h : f z ≠ 0 ↔ z ≠ x := Set.ext_iff.mp hf z
  exact not_iff_not.mp h

lemma separate {x y : B} (h : ∀ f : Sm m B, f x = f y) : x = y := by
  obtain ⟨f, hf⟩ := point_zero (m := m) y
  exact (hf x).mp ((h f).trans ((hf y).mpr rfl))

/- 无零点的函数有光滑倒数，因此同构保持“有零点”这一性质。 -/
omit [T2Space B] [SecondCountableTopology B] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ B]
  [T2Space C] [SecondCountableTopology C] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ C] in
lemma lift_zero (e : Sm m B ≃ₐ[ℝ] Sm n C) (f : Sm m B) (y : C)
    (h : e f y = 0) : ∃ x, f x = 0 := by
  by_contra! hn
  let g : Sm m B := ⟨fun x => (f x)⁻¹, f.contMDiff.inv₀ hn⟩
  have fg : f * g = 1 := ContMDiffMap.ext fun x => mul_inv_cancel₀ (hn x)
  have t := congrArg e fg
  rw [map_mul, map_one] at t
  have h1 : e f y * e g y = 1 := congrArg (fun a : Sm n C => a y) t
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/- 取在 x 处唯一消失的 f。若 e f 在 y 消失，考察 f² + (g - e(g)(y))²，
   它必须有零点，而这个零点只能是 x。 -/
omit [T2Space C] [SecondCountableTopology C] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ C] in
lemma transfer (e : Sm m B ≃ₐ[ℝ] Sm n C) (x : B) :
    ∃ y : C, ∀ g : Sm m B, e g y = g x := by
  obtain ⟨f, hf⟩ := point_zero (m := m) x
  obtain ⟨y, hy⟩ := lift_zero e.symm (e f) x (by rw [e.symm_apply_apply]; exact (hf x).2 rfl)
  refine ⟨y, fun g => ?_⟩
  let c := e g y
  let t := g - algebraMap ℝ (Sm m B) c
  have ht : e t y = 0 := by
    dsimp only [t]
    rw [map_sub, e.commutes]
    exact sub_self c
  have hsum : e (f * f + t * t) y = 0 := by
    rw [map_add, map_mul, map_mul]
    change e f y * e f y + e t y * e t y = 0
    rw [hy, ht, zero_mul, add_zero]
  obtain ⟨z, hz⟩ := lift_zero e _ y hsum
  change f z * f z + t z * t z = 0 at hz
  have hfz : f z = 0 := by nlinarith [sq_nonneg (t z)]
  have htz : t z = 0 := by nlinarith [sq_nonneg (f z)]
  rw [(hf z).mp hfz] at htz
  exact (sub_eq_zero.mp (show g x - c = 0 from htz)).symm

/- 在较小的闭邻域上保留原坐标，外部允许任意值，用光滑单位分解延拓。 -/
lemma extend_near (x : B) (U : Set B) (hu : IsOpen U) (hx : x ∈ U)
    (f : B → ℝ) (hf : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ f U) :
    ∃ g : Sm m B, f =ᶠ[𝓝 x] g := by
  let _ := ChartedSpace.locallyCompactSpace (Fin m → ℝ) B
  obtain ⟨K, hK, hc, hsub⟩ := exists_mem_nhds_isClosed_subset (hu.mem_nhds hx)
  let t : B → Set ℝ := fun y => {r | y ∈ K → r = f y}
  have convex : ∀ y, Convex ℝ (t y) := by
    intro y
    by_cases hy : y ∈ K
    · have he : t y = {f y} := by ext; simp [t, hy]
      rw [he]
      exact convex_singleton _
    · have he : t y = univ := by ext; simp [t, hy]
      rw [he]
      exact convex_univ
  have loc : ∀ y : B, ∃ W ∈ 𝓝 y, ∃ g : B → ℝ,
      ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ g W ∧ ∀ w ∈ W, g w ∈ t w := by
    intro y
    by_cases hy : y ∈ K
    · exact ⟨U, hu.mem_nhds (hsub hy), f, hf, fun _ _ _ => rfl⟩
    · exact ⟨Kᶜ, hc.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
        fun _ hw h => (hw h).elim⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, Fin m → ℝ) (n := ⊤) convex loc
  exact ⟨g, mem_of_superset hK fun y hy => (hg y hy).symm⟩

omit [T2Space B] [SecondCountableTopology B] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ B] in
lemma smooth_test (d : B → C)
    (test : ∀ f : Sm n C, ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ (f ∘ d)) :
    ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ d := by
  have hcont : Continuous d := by
    apply continuous_def.mpr
    intro U hU
    obtain ⟨f, rfl⟩ := support_open (m := n) hU
    exact (test f).continuous.isOpen_support
  intro x
  let v := chartAt (Fin n → ℝ) (d x)
  have hx : d x ∈ v.source := mem_chart_source _ _
  have hd : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ v v.source :=
    contMDiffOn_chart
  have hc : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (v ∘ d) x := by
    apply contMDiffAt_pi_space.mpr
    intro i
    obtain ⟨g, hg⟩ := extend_near _ _ v.open_source hx _ (contMDiffOn_pi_space.mp hd i)
    exact (test g x).congr_of_eventuallyEq (hg.comp_tendsto (hcont.tendsto x))
  have hi : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ v.symm v.target :=
    contMDiffOn_chart_symm
  have hv := hi.contMDiffAt (v.open_target.mem_nhds (v.map_source hx))
  apply (hv.comp x hc).congr_of_eventuallyEq
  filter_upwards [hcont.continuousAt (v.open_source.mem_nhds hx)] with w hw
  exact (v.left_inv hw).symm

lemma reconstruct (e : Sm m B ≃ₐ[ℝ] Sm n C) :
    ∃ d : Diffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) B C ∞,
      ∀ (f : Sm m B) x, e f (d x) = f x := by
  choose d hd using transfer e
  choose s hs using transfer e.symm
  have left : LeftInverse s d := by
    intro x
    apply separate (m := m)
    intro f
    have h := hs (d x) (e f)
    rw [e.symm_apply_apply] at h
    exact h.trans (hd x f)
  have right : RightInverse s d := by
    intro y
    apply separate (m := n)
    intro g
    have h := hd (s y) (e.symm g)
    rw [e.apply_symm_apply] at h
    exact h.trans (hs y g)
  have dd : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ d := by
    apply smooth_test
    intro g
    obtain ⟨f, rfl⟩ := e.surjective g
    have h : e f ∘ d = ⇑f := funext fun x => hd x f
    rw [h]
    exact f.contMDiff
  have ds : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ s := by
    apply smooth_test
    intro f
    obtain ⟨g, rfl⟩ := e.symm.surjective f
    have h : e.symm g ∘ s = ⇑g := funext fun y => hs y g
    rw [h]
    exact g.contMDiff
  exact ⟨⟨⟨d, s, left, right⟩, dd, ds⟩, fun f x => hd x f⟩

def transport (d : Diffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) B C ∞) :
    Sm m B ≃ₐ[ℝ] Sm n C where
  toFun f := ⟨f ∘ d.symm, f.contMDiff.comp d.symm.contMDiff⟩
  invFun g := ⟨g ∘ d, g.contMDiff.comp d.contMDiff⟩
  left_inv f := ContMDiffMap.ext fun x => congrArg f (d.symm_apply_apply x)
  right_inv g := ContMDiffMap.ext fun y => congrArg g (d.apply_symm_apply y)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable {G M E : Type} [Group G] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  {a b : MulAction G M} {p : M → B} {q : M → C}

lemma realize (r : Regular E (Fin m → ℝ) a p) (t : Regular E (Fin n → ℝ) b q)
    (e : invariants E a ≃ₐ[ℝ] invariants E b) :
    ∃! d : Diffeomorph 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) B C ∞,
      ∀ (f : invariants E a) (x y : M), d (p x) = q y → (e f).val y = f.val x := by
  let A := descend r
  let D := descend t
  let i := (A.trans e).trans D.symm
  obtain ⟨d, hd⟩ := reconstruct i
  have he (f : invariants E a) (x y : M) (h : d (p x) = q y) :
      (e f).val y = f.val x := by
    obtain ⟨g, rfl⟩ := A.surjective f
    have hi : D (i g) = e (A g) := D.apply_symm_apply _
    rw [← hi]
    change i g (q y) = g (p x)
    rw [← h]
    exact hd g _
  refine ⟨d, he, ?_⟩
  intro d' he'
  apply Diffeomorph.ext
  intro z
  obtain ⟨x, rfl⟩ := r.onto z
  obtain ⟨y, hy⟩ := t.onto (d (p x))
  obtain ⟨y', hy'⟩ := t.onto (d' (p x))
  apply separate (m := n)
  intro g
  obtain ⟨f, hf⟩ := e.surjective (D g)
  have h₁ := he' f x y' hy'.symm
  have h₂ := he f x y hy.symm
  rw [hf] at h₁ h₂
  rw [← hy, ← hy']
  exact h₁.trans h₂.symm

end Reconstruction
end OrbitReconstruction

open OrbitReconstruction

theorem OMA.solution : type_of% @OMA.S_mo_381130_c2.main := by
  intro G M L E _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ a b _ _
    B C m n _ _ _ _ _ _ _ _ _ _ p q r t
  refine ⟨⟨?_, ?_⟩, realize r t⟩
  · rintro ⟨d⟩
    exact ⟨((descend r).symm.trans (transport d)).trans (descend t)⟩
  · rintro ⟨e⟩
    exact ⟨(realize r t e).exists.choose⟩
