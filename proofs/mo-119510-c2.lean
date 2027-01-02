import OMAStatements.S_mo_119510_c2
import Mathlib

/-!
Proof of mo-119510-c2. Source of the argument: the reduction to the orientable case by a bundle over `M` with
orientable total space, Tom Goodwillie's comment at https://mathoverflow.net/questions/119510 .

Instead of the bundle of 1-disks (a manifold with boundary) we use the bundle of circles `π : T → M` obtained by
twisting `M × ℝ/ℤ` with the reflection `t ↦ -t` according to the orientation character of `M`. It is a closed manifold,
its atlas is oriented (the Jacobian of a change of charts is `J * sign J` up to a positive factor), and `0`, which is
fixed by the reflection, gives a smooth section `s`. For `g : M → M` the map `s ∘ g ∘ π` has the fixed points `s x`,
`x` a fixed point of `g`; by `det (1 - A B) = det (1 - B A)` and the chain rule the local intersection numbers agree,
and by `tr (A B) = tr (B A)` and functoriality of homology the Lefschetz numbers agree.
-/

namespace OMA.P_mo_119510_c2
open OMA.S_mo_119510_c2 CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

section Linear

lemma det_one_sub_comm {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (A : V →ₗ[ℝ] W) (B : W →ₗ[ℝ] V) :
    LinearMap.det (LinearMap.id - A ∘ₗ B) = LinearMap.det (LinearMap.id - B ∘ₗ A) := by
  classical
  let b := Module.finBasis ℝ V
  let c := Module.finBasis ℝ W
  rw [← LinearMap.det_toMatrix c, ← LinearMap.det_toMatrix b, map_sub, map_sub,
    LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_comp b c b, LinearMap.toMatrix_id,
    LinearMap.toMatrix_id, Matrix.det_one_sub_mul_comm]

lemma det_graph_diagonal {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) :
    LinearMap.det ((LinearMap.id.prod A).coprod (LinearMap.id.prod LinearMap.id) : V × V →ₗ[ℝ] V × V)
      = LinearMap.det (LinearMap.id - A) := by
  classical
  let b := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix (b.prod b) (b.prod b)
      ((LinearMap.id.prod A).coprod (LinearMap.id.prod LinearMap.id) : V × V →ₗ[ℝ] V × V)
      = Matrix.fromBlocks 1 1 (LinearMap.toMatrix b b A) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [this, Matrix.det_fromBlocks_one₁₁, map_sub, LinearMap.toMatrix_id, mul_one]

end Linear

section Retract

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {M X Y : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace X] [ChartedSpace E' X]
  [TopologicalSpace Y] [ChartedSpace E'' Y]

/-- The derivative, as a linear map between the model spaces. -/
noncomputable def dd (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M X : Type} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace E' X] (f : M → X) (x : M) : E →ₗ[ℝ] E' :=
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x
  A

lemma dd_comp {g : X → Y} {f : M → X} (x : M) (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) :
    dd E E'' (g ∘ f) x = dd E' E'' g (f x) ∘ₗ dd E E' f x := by
  have h := mfderiv_comp x (hg.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x)
  unfold dd
  rw [h]
  rfl

lemma dd_id (x : M) : dd E E (id : M → M) x = LinearMap.id := by
  unfold dd
  rw [mfderiv_id]
  rfl

lemma intersectionDet_eq [FiniteDimensional ℝ E] (g : M → M) (x : M) :
    intersectionDet E g x = LinearMap.det (LinearMap.id - dd E E g x) :=
  det_graph_diagonal _

lemma intersectionDet_retract [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {s : M → X} {π : X → M} {g : M → M} (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ s)
    (hπ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ π) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g)
    (hsπ : ∀ x, π (s x) = x) (x : M) (hx : g x = x) :
    intersectionDet E' (s ∘ g ∘ π) (s x) = intersectionDet E g x := by
  rw [intersectionDet_eq, intersectionDet_eq, dd_comp (E' := E) (s x) hs (hg.comp hπ), det_one_sub_comm]
  have h1 : (g ∘ π) (s x) = x := by simp [hsπ, hx]
  rw [h1, ← dd_comp (E' := E') x (hg.comp hπ) hs]
  have h2 : (g ∘ π) ∘ s = g := by funext y; simp [hsπ]
  rw [h2]

lemma hom_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (g : C(B, C)) (f : C(A, B)) (k : ℕ) :
    ((rationalHomology k).map (TopCat.ofHom (g.comp f))).hom =
      ((rationalHomology k).map (TopCat.ofHom g)).hom ∘ₗ
        ((rationalHomology k).map (TopCat.ofHom f)).hom := by
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]

lemma hom_id {A : Type} [TopologicalSpace A] (k : ℕ) :
    ((rationalHomology k).map (TopCat.ofHom (ContinuousMap.id A))).hom = LinearMap.id := by
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]

/-- The Lefschetz theorem passes from a manifold to its smooth retracts. -/
lemma retract_transfer [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (s : C(M, X)) (π : C(X, M)) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ s)
    (hπ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ π) (hsπ : ∀ x, π (s x) = x)
    (h : LefschetzTheoremFor E' X) : LefschetzTheoremFor E M := by
  obtain ⟨hfin, ⟨d, hd⟩, hL⟩ := h
  have hid : π.comp s = ContinuousMap.id M := by ext x; exact hsπ x
  have hcomp (k : ℕ) : ((rationalHomology k).map (TopCat.ofHom π)).hom ∘ₗ
      ((rationalHomology k).map (TopCat.ofHom s)).hom = LinearMap.id := by
    rw [← hom_comp, hid, hom_id]
  have hinj (k : ℕ) : Function.Injective ((rationalHomology k).map (TopCat.ofHom s)).hom := by
    intro a b hab
    have := congrArg ((rationalHomology k).map (TopCat.ofHom π)).hom hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hcomp] at this
    exact this
  have hfinM (k : ℕ) : FiniteDimensional ℚ ((rationalHomology k).obj (TopCat.of M)) := by
    have := hfin k
    exact FiniteDimensional.of_injective _ (hinj k)
  refine ⟨hfinM, ⟨d, fun k hk => ?_⟩, ?_⟩
  · have := hd k hk
    exact (hinj k).subsingleton
  rintro f hf m ⟨g, hg, hfg, htr, hm⟩
  have key := hL (s.comp (f.comp π)) (hs.comp (hf.comp hπ)) m ?_
  · rw [key]
    unfold lefschetzNumber
    refine finsum_congr fun k => ?_
    have := hfin k
    have := hfinM k
    congr 1
    unfold homologyMap
    rw [hom_comp, LinearMap.trace_comp_comm', hom_comp, LinearMap.comp_assoc, hcomp, LinearMap.comp_id]
  · have hfix (q : X) (hq : s (g (π q)) = q) : g (π q) = π q := by
      have := congrArg π hq
      rwa [hsπ] at this
    refine ⟨s.comp (g.comp π), hs.comp (hg.comp hπ), ?_, ?_, ?_⟩
    · exact ContinuousMap.Homotopic.comp (.refl s) (ContinuousMap.Homotopic.comp hfg (.refl π))
    · intro q hq
      have h1 := hfix q hq
      have h2 : s (π q) = q := by rw [← h1]; exact hq
      have h3 := intersectionDet_retract (E := E) (E' := E') hs hπ hg hsπ (π q) h1
      rw [h2] at h3
      have h4 := htr (π q) h1
      rw [← h3] at h4
      exact h4
    · rw [hm]
      refine finsum_mem_eq_of_bijOn s ⟨?_, ?_, ?_⟩ ?_
      · intro x hx
        change s (g (π (s x))) = s x
        rw [hsπ, show g x = x from hx]
      · intro a _ b _ hab
        have := congrArg π hab
        rwa [hsπ, hsπ] at this
      · intro q hq
        have h1 := hfix q hq
        refine ⟨π q, h1, ?_⟩
        rw [← h1]; exact hq
      · intro x hx
        have h3 := intersectionDet_retract (E := E) (E' := E') hs hπ hg hsπ x hx
        rw [← h3]
        rfl

end Retract

section Bundle

/-- The circle. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The identity or the reflection of the circle, according to the sign of a number. -/
noncomputable def tw (a : ℝ) (v : Circ) : Circ := if 0 < a then v else -v

lemma tw_zero (a : ℝ) : tw a 0 = 0 := by simp [tw]

lemma tw_one (v : Circ) : tw 1 v = v := by simp [tw]

lemma tw_tw {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v : Circ) : tw b (tw a v) = tw (b * a) v := by
  unfold tw
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · simp [h.not_gt, h'.not_gt, mul_pos_of_neg_of_neg h' h]
  · simp [h.not_gt, h', (mul_neg_of_pos_of_neg h' h).not_gt]
  · simp [h, h'.not_gt, (mul_neg_of_neg_of_pos h' h).not_gt]
  · simp [h, h', mul_pos h' h]

lemma tw_coe {a : ℝ} (ha : a ≠ 0) : ∃ ε : ℝ, 0 < ε * a ∧
    ∀ b : ℝ, 0 < b * a → ∀ t : ℝ, tw b (t : Circ) = ((ε * t : ℝ) : Circ) := by
  rcases lt_or_gt_of_ne ha with h | h
  · refine ⟨-1, by linarith, fun b hb t => ?_⟩
    have : ¬ 0 < b := fun h' => absurd hb (mul_neg_of_pos_of_neg h' h).not_gt
    simp [tw, this]
  · refine ⟨1, by linarith, fun b hb t => ?_⟩
    have : 0 < b := pos_of_mul_pos_left hb h.le
    simp [tw, this]

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

instance instOne : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)

variable {E M}

/-- The Jacobian determinant of a change of charts. -/
noncomputable def J (i j : atlas E M) (x : M) : ℝ :=
  LinearMap.det ((tangentBundleCore 𝓘(ℝ, E) M).coordChange i j x : E →ₗ[ℝ] E)

lemma J_eq (i j : atlas E M) (x : M) :
    J i j x = LinearMap.det (fderiv ℝ (j.1 ∘ i.1.symm) (i.1 x) : E →ₗ[ℝ] E) := by
  unfold J
  rw [tangentBundleCore_coordChange]
  simp [OpenPartialHomeomorph.extend, fderivWithin_univ]

lemma J_self (i : atlas E M) {x : M} (hx : x ∈ i.1.source) : J i i x = 1 := by
  unfold J
  have : ((tangentBundleCore 𝓘(ℝ, E) M).coordChange i i x : E →ₗ[ℝ] E) = LinearMap.id := by
    ext v
    exact (tangentBundleCore 𝓘(ℝ, E) M).coordChange_self i x hx v
  rw [this, LinearMap.det_id]

lemma J_comp (i j k : atlas E M) {x : M} (hi : x ∈ i.1.source) (hj : x ∈ j.1.source)
    (hk : x ∈ k.1.source) : J j k x * J i j x = J i k x := by
  unfold J
  rw [← LinearMap.det_comp]
  congr 1
  ext v
  exact (tangentBundleCore 𝓘(ℝ, E) M).coordChange_comp i j k x ⟨⟨hi, hj⟩, hk⟩ v

lemma J_ne (i j : atlas E M) {x : M} (hi : x ∈ i.1.source) (hj : x ∈ j.1.source) : J i j x ≠ 0 := by
  have h := J_comp i j i hi hj hi
  rw [J_self i hi] at h
  intro h0
  rw [h0, mul_zero] at h
  exact zero_ne_one h

lemma J_cont [FiniteDimensional ℝ E] (i j : atlas E M) : ContinuousOn (J i j) (i.1.source ∩ j.1.source) := by
  have h := (tangentBundleCore 𝓘(ℝ, E) M).continuousOn_coordChange i j
  exact ContinuousLinearMap.continuous_det.comp_continuousOn h

/-- Near a point the Jacobian determinant keeps its sign. -/
lemma J_sign [FiniteDimensional ℝ E] (i j : atlas E M) {x : M} (hi : x ∈ i.1.source) (hj : x ∈ j.1.source) :
    ∀ᶠ y in 𝓝 x, 0 < J i j y * J i j x := by
  have h1 : ContinuousAt (J i j) x := (J_cont i j).continuousAt
    ((i.1.open_source.inter j.1.open_source).mem_nhds ⟨hi, hj⟩)
  have h2 : ContinuousAt (fun y => J i j y * J i j x) x := h1.mul continuousAt_const
  exact h2.eventually (lt_mem_nhds (mul_self_pos.mpr (J_ne i j hi hj)))

lemma tw_congr {a b : ℝ} (h : 0 < a * b) : tw a = tw b := by
  funext v
  unfold tw
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1.not_gt, h2.not_gt]

lemma tw_continuous (a : ℝ) : Continuous (tw a) := by
  by_cases h : 0 < a
  · have : tw a = id := by funext v; simp [tw, h]
    rw [this]; exact continuous_id
  · have : tw a = fun v => -v := by funext v; simp [tw, h]
    rw [this]; exact continuous_neg

variable (E M)

/-- The circle bundle over `M` associated with the orientation character of `M`. -/
noncomputable def core [FiniteDimensional ℝ E] : FiberBundleCore (atlas E M) M Circ where
  baseSet i := i.1.source
  isOpen_baseSet i := i.1.open_source
  indexAt := achart E
  mem_baseSet_at := mem_chart_source E
  coordChange i j x := tw (J i j x)
  coordChange_self i x hx v := by rw [J_self i hx, tw_one]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
    apply ContinuousAt.continuousWithinAt
    have h1 : (fun p : M × Circ => tw (J i j p.1) p.2) =ᶠ[𝓝 (x, v)] fun p => tw (J i j x) p.2 := by
      have := (continuousAt_fst (p := (x, v))).eventually (J_sign i j hi hj)
      filter_upwards [this] with p hp
      rw [tw_congr hp]
    exact ((tw_continuous _).comp continuous_snd).continuousAt.congr h1.symm
  coordChange_comp i j k x hx v := by
    rw [tw_tw (J_ne i j hx.1.1 hx.1.2) (J_ne j k hx.1.2 hx.2), J_comp i j k hx.1.1 hx.1.2 hx.2]

variable [FiniteDimensional ℝ E]

/-- The total space of the circle bundle. -/
abbrev Tot := (core E M).TotalSpace

variable {E M}

/-- A chart of the circle. -/
noncomputable def fc (a : ℝ) : OpenPartialHomeomorph Circ ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

lemma fc_source (a : ℝ) : (fc a).source = {(a : Circ)}ᶜ := rfl
lemma fc_target (a : ℝ) : (fc a).target = Ioo a (a + 1) := rfl
lemma fc_symm (a t : ℝ) : (fc a).symm t = (t : Circ) := rfl
lemma fc_coe {a t : ℝ} (ht : t ∈ Ioo a (a + 1)) : fc a (t : Circ) = t := (fc a).right_inv ht

/-- A chart of the total space. -/
noncomputable def ch (i : atlas E M) (a : ℝ) : OpenPartialHomeomorph (Tot E M) (E × ℝ) :=
  ((core E M).localTriv i).toOpenPartialHomeomorph.trans (i.1.prod (fc a))

lemma ch_source (i : atlas E M) (a : ℝ) (p : Tot E M) :
    p ∈ (ch i a).source ↔ p.1 ∈ i.1.source ∧ tw (J (achart E p.1) i p.1) p.2 ≠ (a : Circ) := by
  unfold ch
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩

lemma ch_apply (i : atlas E M) (a : ℝ) (p : Tot E M) :
    ch i a p = (i.1 p.1, fc a (tw (J (achart E p.1) i p.1) p.2)) := rfl

lemma ch_symm_fst (i : atlas E M) (a : ℝ) (q : E × ℝ) :
    ((ch i a).symm q).1 = i.1.symm q.1 := rfl

lemma ch_symm_snd (i : atlas E M) (a : ℝ) (q : E × ℝ) :
    ((ch i a).symm q).2 = tw (J i (achart E (i.1.symm q.1)) (i.1.symm q.1)) (q.2 : Circ) := rfl

lemma ch_target (i : atlas E M) (a : ℝ) (q : E × ℝ) (hq : q ∈ (ch i a).target) :
    q.1 ∈ i.1.target ∧ q.2 ∈ Ioo a (a + 1) := by
  unfold ch at hq
  rw [OpenPartialHomeomorph.trans_target] at hq
  exact hq.1

/-- The local form of a change of charts of the total space. -/
lemma trans_ev (i j : atlas E M) (a b : ℝ) (p : Tot E M) (hp : p ∈ (ch i a).source)
    (hp' : p ∈ (ch j b).source) : ∃ ε c : ℝ, 0 < ε * J i j p.1 ∧
    (ch j b ∘ (ch i a).symm) =ᶠ[𝓝 (ch i a p)]
      Prod.map (j.1 ∘ i.1.symm) (fun t : ℝ => ε * t + c) := by
  have hi : p.1 ∈ i.1.source := ((ch_source i a p).1 hp).1
  have hj : p.1 ∈ j.1.source := ((ch_source j b p).1 hp').1
  set q := ch i a p with hq
  have hqt : q ∈ (ch i a).target := (ch i a).map_source hp
  have hqp : (ch i a).symm q = p := (ch i a).left_inv hp
  have hq1 : i.1.symm q.1 = p.1 := i.1.left_inv hi
  obtain ⟨ε, hε, htw⟩ := tw_coe (J_ne i j hi hj)
  have formula (r : E × ℝ) (hr : r ∈ (ch i a).target) (hr' : i.1.symm r.1 ∈ j.1.source) :
      ch j b ((ch i a).symm r) = (j.1 (i.1.symm r.1), fc b (tw (J i j (i.1.symm r.1)) (r.2 : Circ))) := by
    have hri : i.1.symm r.1 ∈ i.1.source := i.1.map_target (ch_target i a r hr).1
    have hrk : i.1.symm r.1 ∈ (achart E (i.1.symm r.1)).1.source := mem_chart_source E _
    rw [ch_apply, ch_symm_snd, ch_symm_fst, tw_tw (J_ne _ _ hri hrk) (J_ne _ _ hrk hr'),
      J_comp _ _ _ hri hrk hr']
  have hq0 : ch j b p = (j.1 p.1, fc b (((ε * q.2 : ℝ)) : Circ)) := by
    have := formula q hqt (by rw [hq1]; exact hj)
    rw [hqp, hq1, htw _ (mul_self_pos.mpr (J_ne i j hi hj))] at this
    exact this
  set u := fc b ((ε * q.2 : ℝ) : Circ) with hu
  have hut : (ch j b p) ∈ (ch j b).target := (ch j b).map_source hp'
  have hub : u ∈ Ioo b (b + 1) := by
    have := (ch_target j b _ hut).2
    rw [hq0] at this
    exact this
  have hus : ((ε * q.2 : ℝ) : Circ) ∈ (fc b).source := by
    have := ((ch_source j b p).1 hp').2
    have h2 : tw (J (achart E p.1) j p.1) p.2 = ((ε * q.2 : ℝ) : Circ) := by
      have h3 := ch_symm_snd i a q
      have hk : p.1 ∈ (achart E p.1).1.source := mem_chart_source E _
      have h4 : p.2 = tw (J i (achart E p.1) p.1) (q.2 : Circ) := by
        have h5 : tw (J (achart E p.1) i p.1) p.2 = (q.2 : Circ) := by
          have h6 : q.2 = fc a (tw (J (achart E p.1) i p.1) p.2) := rfl
          have h7 : tw (J (achart E p.1) i p.1) p.2 ∈ (fc a).source := ((ch_source i a p).1 hp).2
          rw [h6, ← fc_symm a, (fc a).left_inv h7]
        have key (v : Circ) : tw (J i (achart E p.1) p.1) (tw (J (achart E p.1) i p.1) v) = v := by
          rw [tw_tw (J_ne _ _ hk hi) (J_ne _ _ hi hk), J_comp _ _ _ hk hi hk, J_self _ hk, tw_one]
        rw [← h5]
        exact (key p.2).symm
      rw [h4, tw_tw (J_ne _ _ hi hk) (J_ne _ _ hk hj), J_comp _ _ _ hi hk hj,
        htw _ (mul_self_pos.mpr (J_ne i j hi hj))]
    rw [h2] at this
    exact this
  have hcu : (u : Circ) = ((ε * q.2 : ℝ) : Circ) := (fc b).left_inv hus
  refine ⟨ε, u - ε * q.2, hε, ?_⟩
  have hc0 : ((u - ε * q.2 : ℝ) : Circ) = 0 := by
    rw [AddCircle.coe_sub, hcu, sub_self]
  have hfst : ContinuousAt (fun r : E × ℝ => i.1.symm r.1) q :=
    ContinuousAt.comp (f := Prod.fst) (g := i.1.symm) (i.1.continuousAt_symm (ch_target i a q hqt).1) continuousAt_fst
  have e1 : ∀ᶠ r in 𝓝 q, r ∈ (ch i a).target := (ch i a).open_target.mem_nhds hqt
  have e2 : ∀ᶠ r : E × ℝ in 𝓝 q, i.1.symm r.1 ∈ j.1.source :=
    hfst.eventually (j.1.open_source.mem_nhds (by change i.1.symm q.1 ∈ _; rw [hq1]; exact hj))
  have e3 : ∀ᶠ r : E × ℝ in 𝓝 q, 0 < J i j (i.1.symm r.1) * J i j p.1 := by
    have := J_sign i j hi hj
    rw [← hq1] at this
    have h := hfst.eventually this
    rw [hq1] at h
    exact h
  have e4 : ∀ᶠ r : E × ℝ in 𝓝 q, ε * r.2 + (u - ε * q.2) ∈ Ioo b (b + 1) := by
    have hc : Continuous (fun r : E × ℝ => ε * r.2 + (u - ε * q.2)) := by fun_prop
    apply hc.continuousAt.eventually
    apply isOpen_Ioo.mem_nhds
    simpa using hub
  filter_upwards [e1, e2, e3, e4] with r h1 h2 h3 h4
  rw [Function.comp_apply, formula r h1 h2, htw _ h3]
  have : ((ε * r.2 : ℝ) : Circ) = ((ε * r.2 + (u - ε * q.2) : ℝ) : Circ) := by
    rw [AddCircle.coe_add, hc0, add_zero]
  rw [this, fc_coe h4]
  rfl

lemma exists_ne_coe (v : Circ) : ∃ a : ℝ, v ≠ (a : Circ) := by
  by_cases h : v = ((0 : ℝ) : Circ)
  · refine ⟨1 / 2, ?_⟩
    rw [h]
    intro h'
    have h1 := fc_coe (a := -1/4) (t := 0) (by constructor <;> norm_num)
    have h2 := fc_coe (a := -1/4) (t := 1/2) (by constructor <;> norm_num)
    rw [← h', h1] at h2
    norm_num at h2
  · exact ⟨0, h⟩

lemma mem_ch (p : Tot E M) : ∃ a : ℝ, p ∈ (ch (achart E p.1) a).source := by
  obtain ⟨a, ha⟩ := exists_ne_coe (tw (J (achart E p.1) (achart E p.1) p.1) p.2)
  exact ⟨a, (ch_source _ _ _).2 ⟨mem_chart_source E _, ha⟩⟩

noncomputable instance instCharted : ChartedSpace (E × ℝ) (Tot E M) where
  atlas := Set.range fun p : atlas E M × ℝ => ch p.1 p.2
  chartAt p := ch (achart E p.1) (mem_ch p).choose
  mem_chart_source p := (mem_ch p).choose_spec
  chart_mem_atlas p := ⟨(achart E p.1, (mem_ch p).choose), rfl⟩

lemma base_trans (i j : atlas E M) {x : M} (hi : x ∈ i.1.source) (hj : x ∈ j.1.source) :
    ContDiffAt ℝ ∞ (j.1 ∘ i.1.symm) (i.1 x) := by
  have h := 𝓘(ℝ, E).contDiffWithinAt_extendCoordChange' (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) i.2)
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) j.2) hi hj
  simpa [OpenPartialHomeomorph.extend, contDiffWithinAt_univ] using h

instance instManifold : IsManifold 𝓘(ℝ, E × ℝ) ∞ (Tot E M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨i, a⟩, rfl⟩ ⟨⟨j, b⟩, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    Set.preimage_id, Set.range_id, Set.inter_univ]
  intro q hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  apply ContDiffAt.contDiffWithinAt
  have hq1 : q ∈ (ch i a).target := hq.1
  have hq2 : (ch i a).symm q ∈ (ch j b).source := hq.2
  have hp : (ch i a).symm q ∈ (ch i a).source := (ch i a).map_target hq1
  obtain ⟨ε, c, -, h⟩ := trans_ev i j a b _ hp hq2
  have hb := base_trans i j ((ch_source _ _ _).1 hp).1 ((ch_source _ _ _).1 hq2).1
  have hq3 : ch i a ((ch i a).symm q) = q := (ch i a).right_inv hq1
  have hq4 : i.1 ((ch i a).symm q).1 = q.1 := by
    have := congrArg Prod.fst hq3
    exact this
  rw [hq3] at h
  rw [hq4] at hb
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => ε * t + c) q.2 := by fun_prop
  exact ContDiffAt.prodMap hb h2

lemma oriented : HasOrientedAtlas (E × ℝ) (Tot E M) := by
  rintro _ ⟨⟨i, a⟩, rfl⟩ _ ⟨⟨j, b⟩, rfl⟩ p ⟨hp, hp'⟩
  obtain ⟨ε, c, hε, h⟩ := trans_ev i j a b _ hp hp'
  have hi := ((ch_source _ _ _).1 hp).1
  have hj := ((ch_source _ _ _).1 hp').1
  have hb := (base_trans i j hi hj).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun t : ℝ => ε * t + c) (ε • ContinuousLinearMap.id ℝ ℝ) (ch i a p).2 := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) (ch i a p).2).const_mul ε).add_const c
  have h3 : HasFDerivAt (Prod.map (j.1 ∘ i.1.symm) (fun t : ℝ => ε * t + c))
      ((fderiv ℝ (j.1 ∘ i.1.symm) (i.1 p.1)).prodMap (ε • ContinuousLinearMap.id ℝ ℝ)) (ch i a p) :=
    HasFDerivAt.prodMap (ch i a p) hb.hasFDerivAt h2
  have h4 := (h3.congr_of_eventuallyEq h).fderiv
  change 0 < LinearMap.det (fderiv ℝ (ch j b ∘ (ch i a).symm) (ch i a p) : E × ℝ →ₗ[ℝ] E × ℝ)
  rw [h4]
  have h5 : (((fderiv ℝ (j.1 ∘ i.1.symm) (i.1 p.1)).prodMap (ε • ContinuousLinearMap.id ℝ ℝ) :
      E × ℝ →L[ℝ] E × ℝ) : E × ℝ →ₗ[ℝ] E × ℝ) =
      (fderiv ℝ (j.1 ∘ i.1.symm) (i.1 p.1) : E →ₗ[ℝ] E).prodMap (ε • LinearMap.id) := rfl
  rw [h5, LinearMap.det_prodMap, ← J_eq, LinearMap.det_smul, LinearMap.det_id]
  simpa [mul_comm] using hε

instance instT2 [T2Space M] : T2Space (Tot E M) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases h : p.1 = q.1
  · let T := (core E M).localTriv (achart E p.1)
    have hp : p ∈ T.source := mem_chart_source E p.1
    have hq : q ∈ T.source := by
      change q.1 ∈ (chartAt E p.1).source
      rw [← h]; exact mem_chart_source E p.1
    have hne : T p ≠ T q := fun h' => hpq (T.injOn hp hq h')
    obtain ⟨U, V, hU, hV, hpU, hqV, hd⟩ := t2_separation hne
    refine ⟨T.source ∩ T ⁻¹' U, T.source ∩ T ⁻¹' V, ?_, ?_, ⟨hp, hpU⟩, ⟨hq, hqV⟩, ?_⟩
    · exact T.continuousOn_toFun.isOpen_inter_preimage T.open_source hU
    · exact T.continuousOn_toFun.isOpen_inter_preimage T.open_source hV
    · exact (hd.preimage T).mono inter_subset_right inter_subset_right
  · obtain ⟨U, V, hU, hV, hpU, hqV, hd⟩ := t2_separation h
    exact ⟨_, _, hU.preimage (core E M).continuous_proj, hV.preimage (core E M).continuous_proj,
      hpU, hqV, hd.preimage _⟩

instance instCompact [CompactSpace M] [T2Space M] : CompactSpace (Tot E M) := by
  have loc (x : M) : ∃ K : Set M, K ∈ 𝓝 x ∧ IsCompact ((core E M).proj ⁻¹' K) := by
    let T := (core E M).localTriv (achart E x)
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
    refine ⟨K, hK, ?_⟩
    have h1 : IsCompact (K ×ˢ (univ : Set Circ)) := hKc.prod isCompact_univ
    have h2 : K ×ˢ (univ : Set Circ) ⊆ T.target := by
      rintro ⟨y, v⟩ ⟨hy, -⟩
      exact (T.mem_target).2 (hKs hy)
    have h3 := h1.image_of_continuousOn (T.continuousOn_invFun.mono h2)
    convert h3 using 1
    ext p
    constructor
    · intro hp
      have hpT : p ∈ T.source := hKs hp
      exact ⟨T p, ⟨hp, mem_univ _⟩, T.toPartialEquiv.left_inv hpT⟩
    · rintro ⟨r, hr, rfl⟩
      exact hr.1
  choose K hK hKc using loc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ => hK x)
  refine ⟨?_⟩
  have h4 : (univ : Set (Tot E M)) ⊆ ⋃ x ∈ t, (core E M).proj ⁻¹' K x := by
    intro p _
    have := ht.2 (mem_univ p.1)
    simpa using this
  exact (t.isCompact_biUnion fun x _ => hKc x).of_isClosed_subset isClosed_univ h4

/-- The projection of the circle bundle. -/
noncomputable def projC : C(Tot E M, M) := ⟨(core E M).proj, (core E M).continuous_proj⟩

/-- The section of the circle bundle given by the fixed point `0` of the reflection. -/
noncomputable def secC : C(M, Tot E M) :=
  ⟨fun x => ⟨x, (0 : Circ)⟩, (core E M).continuous_const_section (0 : Circ) fun _ _ _ _ => tw_zero _⟩

lemma ch_max (i : atlas E M) (a : ℝ) : ch i a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E × ℝ) ∞ (Tot E M) :=
  IsManifold.subset_maximalAtlas ⟨(i, a), rfl⟩

lemma projC_smooth : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (projC : C(Tot E M, M)) := by
  intro p
  obtain ⟨a, ha⟩ := mem_ch p
  set i := achart E p.1
  have hi := ((ch_source _ _ _).1 ha).1
  have h1 := contMDiffAt_of_mem_maximalAtlas (ch_max i a) ha
  have h2 : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (Prod.fst : E × ℝ → E) := contDiff_fst.contMDiff
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i.1.symm (i.1 p.1) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas i.2) (i.1.map_source hi)
  have h4 : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (i.1.symm ∘ Prod.fst ∘ ch i a) p :=
    ContMDiffAt.comp p (g := i.1.symm) h3 ((h2 _).comp p h1)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [(ch i a).open_source.mem_nhds ha] with r hr
  exact (i.1.left_inv ((ch_source _ _ _).1 hr).1).symm

lemma secC_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞ (secC : C(M, Tot E M)) := by
  intro x
  set i := achart E x
  have hi : x ∈ i.1.source := mem_chart_source E x
  have h0 : (0 : ℝ) ∈ Ioo (-1/2 : ℝ) (-1/2 + 1) := by constructor <;> norm_num
  have h0' : (0 : Circ) ∈ (fc (-1/2)).source := by
    have := (fc (-1/2)).map_target (x := 0) h0
    simpa [fc_symm] using this
  have h00 : fc (-1/2) (0 : Circ) = 0 := by
    have := fc_coe h0
    simpa using this
  have hsrc (y : M) (hy : y ∈ i.1.source) : secC y ∈ (ch i (-1/2)).source := by
    refine (ch_source _ _ _).2 ⟨hy, ?_⟩
    change tw _ 0 ≠ _
    rw [tw_zero]
    exact h0'
  have hval (y : M) : ch i (-1/2) (secC y) = (i.1 y, 0) := by
    rw [ch_apply]
    change (i.1 y, fc (-1/2) (tw _ 0)) = _
    rw [tw_zero, h00]
  have h1 := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (IsManifold.subset_maximalAtlas i.2) hi
  have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞ (fun y : E => (y, (0 : ℝ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have h3 : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ (ch i (-1/2)).symm (i.1 x, 0) := by
    rw [← hval x]
    exact contMDiffAt_symm_of_mem_maximalAtlas (ch_max i _) ((ch i _).map_source (hsrc x hi))
  have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞
      ((ch i (-1/2)).symm ∘ (fun y : E => (y, (0 : ℝ))) ∘ i.1) x :=
    ContMDiffAt.comp x (g := (ch i (-1/2)).symm) h3 ((h2 _).comp x h1)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [i.1.open_source.mem_nhds hi] with y hy
  rw [Function.comp_apply, Function.comp_apply, ← hval y, (ch i _).left_inv (hsrc y hy)]

end Bundle

end OMA.P_mo_119510_c2

theorem OMA.solution : type_of% @OMA.S_mo_119510_c2.main := by
  intro H E _ _ _ M _ _ _ _ _
  exact OMA.P_mo_119510_c2.retract_transfer (E := E) (E' := E × ℝ)
    (OMA.P_mo_119510_c2.secC : C(M, OMA.P_mo_119510_c2.Tot E M)) OMA.P_mo_119510_c2.projC
    OMA.P_mo_119510_c2.secC_smooth OMA.P_mo_119510_c2.projC_smooth (fun _ => rfl)
    (H (E × ℝ) (OMA.P_mo_119510_c2.Tot E M) OMA.P_mo_119510_c2.oriented)
