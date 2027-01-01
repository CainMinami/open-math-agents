import OMAStatements.S_mo_102080_c2
/-
# Proof sketch

Let `B` be a compact convex set in a real Hilbert space `H` and let `G` act on `B` by affine maps.

Necessity (`nec`). Let `φ : B → H'` be an embedding with `dist (φ (g x)) (φ (g y)) = dist (φ x) (φ y)`.
Since `B` is compact, `φ` is uniformly continuous, and so is its inverse on the compact set `φ(B)`.
Given `ε`, choose `η` so that `dist (φ p) (φ q) < η` forces `dist p q < ε`, then `δ` so that
`dist x y < δ` forces `dist (φ x) (φ y) < η`. For such `x, y` and every `g`, also
`dist (φ (g x)) (φ (g y)) < η`, so `dist (g x) (g y) < ε`: the family is equicontinuous.
This direction uses neither affineness nor the group structure.

Sufficiency (`suff`). Assume the maps `x ↦ g • x` are equicontinuous; in particular continuous.
1. Let `ρ g ∈ C(B, B)` be `x ↦ g • x`, and let `S` be the closure of `{(ρ g, ρ g⁻¹)}` in
   `C(B, B) × C(B, B)` with the compact-open topology. Composition is jointly continuous
   (`B` is locally compact), so closed conditions pass to the closure: every `p ∈ S` satisfies
   `p.1 ∘ p.2 = id = p.2 ∘ p.1`, `S` is closed under `(p, q) ↦ (p.1 ∘ q.1, q.2 ∘ p.2)` and under
   swapping, and contains `(id, id)`. So `Γ = S` is a group, and a topological group
   (`IsTopologicalGroup`), Hausdorff and second countable.
2. `Γ` is compact. The pointwise closure `P` of `{ρ g}` in `B → B` is compact (Tychonoff) and
   equicontinuous (equicontinuity passes to pointwise closures), so its members are continuous.
   By the Arzelà–Ascoli theorem (`ArzelaAscoli.isCompact_of_equicontinuous`) the set
   `K = {f ∈ C(B, B) | f ∈ P}` is compact, and `S ⊆ K × K` is closed.
3. Every `p ∈ S` has `p.2` affine on `B`: being affine is a closed condition and holds for each
   `ρ g⁻¹`.
4. Let `μ` be Haar measure on `Γ` (finite, positive on open sets, left invariant). Put
   `f_b(γ) = γ.2 b` (the inverse of `γ` applied to `b`), a continuous function `Γ → H`, and
   `φ b = [f_b] ∈ L²(Γ, μ; H)`, a real Hilbert space.
   * `φ` is continuous: `b ↦ f_b` is continuous into `C(Γ, H)` because evaluation is jointly
     continuous, and `C(Γ, H) → L²` is continuous linear.
   * `φ` is injective: continuous functions equal in `L²` are equal (Haar measure charges open
     sets); evaluate at `γ = 1`.
   * `φ` is affine by step 3; hence its image is convex, and it is compact as a continuous image.
   * `φ` is an embedding, being a continuous injection of a compact space into a Hausdorff one.
   * Isometry: writing `c = (g, g⁻¹)⁻¹ ∈ Γ`, one has `f_{g • x}(γ) = f_x(c * γ)`. Hence
     `‖φ (g • x) - φ (g • y)‖² = ∫ ‖f_x (c γ) - f_y (c γ)‖² dμ(γ) = ∫ ‖f_x γ - f_y γ‖² dμ(γ)
     = ‖φ x - φ y‖²` by left invariance of `μ` (`integral_mul_left_eq_self`).
Parts 2 and 3 of `main` apply part 1 to the subgroup of all affine bijections of `B` (the inverse
of an affine bijection of a convex set is affine) and to the subgroup of all affine homeomorphisms.

Prior work: the finite case (the map `b ↦ (g₁ b, …, gₙ b)`) and the idea of Haar averaging for
compact groups are due to the asker, David Feldman (https://mathoverflow.net/questions/102080).
The compact-group closure of an equicontinuous group and the Haar-measure averaging are standard.
No public answer to the question was found.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/
namespace OMA_mo_102080_c2_aux
open OMA.S_mo_102080_c2

/-- Closeness of images under a continuous injection of a compact metric space forces closeness. -/
lemma inv_uc {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] {φ : X → Y}
    (hc : Continuous φ) (hi : Function.Injective φ) :
    ∀ ε > 0, ∃ η > 0, ∀ x y, dist (φ x) (φ y) < η → dist x y < ε := by
  have hemb : Topology.IsEmbedding φ := (hc.isClosedEmbedding hi).isEmbedding
  have : CompactSpace (Set.range φ) := isCompact_iff_compactSpace.1 (isCompact_range hc)
  have huc := CompactSpace.uniformContinuous_of_continuous hemb.toHomeomorph.symm.continuous
  intro ε hε
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  refine ⟨η, hη, fun x y hxy => ?_⟩
  have := @h ⟨φ x, x, rfl⟩ ⟨φ y, y, rfl⟩ hxy
  simpa using this

/-- A family conjugated by a continuous injection to distance-preserving maps is equicontinuous. -/
lemma equicont_of_iso {X Y ι : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (F : ι → X → X) {φ : X → Y} (hc : Continuous φ) (hi : Function.Injective φ)
    (hiso : ∀ i x y, dist (φ (F i x)) (φ (F i y)) = dist (φ x) (φ y)) : Equicontinuous F := by
  intro x0
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := inv_uc hc hi ε hε
  obtain ⟨δ, hδ, h2⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hc) η hη
  refine ⟨δ, hδ, fun x hx i => h1 _ _ ?_⟩
  rw [hiso]
  exact h2 (by rwa [dist_comm])

section Gamma
variable (X : Type) [MetricSpace X] [CompactSpace X] (G : Type) [Group G] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The map `x ↦ g • x` as a continuous self-map. -/
def ρ (g : G) : C(X, X) := ⟨fun x => g • x, continuous_const_smul g⟩

/-- The pair `(g, g⁻¹)` of continuous self-maps. -/
def pr (g : G) : C(X, X) × C(X, X) := (ρ X G g, ρ X G g⁻¹)

/-- The closure of the image of `G` (pairs of a map and its inverse, compact-open topology). -/
def S : Set (C(X, X) × C(X, X)) := closure (Set.range (pr X G))

lemma cont12 : Continuous (fun p : C(X, X) × C(X, X) => p.1.comp p.2) :=
  ContinuousMap.continuous_comp'.comp continuous_swap

lemma cont21 : Continuous (fun p : C(X, X) × C(X, X) => p.2.comp p.1) :=
  ContinuousMap.continuous_comp'

lemma S_comp {p : C(X, X) × C(X, X)} (hp : p ∈ S X G) :
    p.1.comp p.2 = ContinuousMap.id X ∧ p.2.comp p.1 = ContinuousMap.id X := by
  have hcl : IsClosed {p : C(X, X) × C(X, X) |
      p.1.comp p.2 = ContinuousMap.id X ∧ p.2.comp p.1 = ContinuousMap.id X} :=
    (isClosed_eq (cont12 X) continuous_const).inter (isClosed_eq (cont21 X) continuous_const)
  refine closure_minimal ?_ hcl hp
  rintro _ ⟨g, rfl⟩
  constructor <;> ext x <;> simp [pr, ρ, smul_smul]

lemma cont_mulmap : Continuous (Function.uncurry fun (p q : C(X, X) × C(X, X)) =>
    (p.1.comp q.1, q.2.comp p.2)) := by
  refine Continuous.prodMk ?_ ?_
  · exact ContinuousMap.continuous_comp'.comp (continuous_snd.fst.prodMk continuous_fst.fst)
  · exact ContinuousMap.continuous_comp'.comp (continuous_fst.snd.prodMk continuous_snd.snd)

lemma S_mul {p q : C(X, X) × C(X, X)} (hp : p ∈ S X G) (hq : q ∈ S X G) :
    (p.1.comp q.1, q.2.comp p.2) ∈ S X G := by
  refine map_mem_closure₂ (f := fun (p q : C(X, X) × C(X, X)) => (p.1.comp q.1, q.2.comp p.2))
    (cont_mulmap X) hp hq ?_
  rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
  exact ⟨g * h, by ext x <;> simp [pr, ρ, mul_smul]⟩

omit [CompactSpace X] in
lemma S_inv {p : C(X, X) × C(X, X)} (hp : p ∈ S X G) : (p.2, p.1) ∈ S X G := by
  show Prod.swap p ∈ closure _
  refine map_mem_closure continuous_swap hp ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g⁻¹, by ext x <;> simp [pr, ρ]⟩

omit [CompactSpace X] in
lemma S_one : (ContinuousMap.id X, ContinuousMap.id X) ∈ S X G :=
  subset_closure ⟨1, by ext x <;> simp [pr, ρ]⟩

/-- The compact group: closure of `G` in the pairs `(map, inverse map)`. -/
abbrev Γ := ↥(S X G)

instance : Group (Γ X G) where
  mul a b := ⟨(a.1.1.comp b.1.1, b.1.2.comp a.1.2), S_mul X G a.2 b.2⟩
  one := ⟨(ContinuousMap.id X, ContinuousMap.id X), S_one X G⟩
  inv a := ⟨(a.1.2, a.1.1), S_inv X G a.2⟩
  mul_assoc a b c := rfl
  one_mul a := rfl
  mul_one a := rfl
  inv_mul_cancel a := Subtype.ext (Prod.ext (S_comp X G a.2).2 (S_comp X G a.2).2)

lemma mul_val (a b : Γ X G) : (a * b).1 = (a.1.1.comp b.1.1, b.1.2.comp a.1.2) := rfl
lemma inv_val (a : Γ X G) : (a⁻¹).1 = (a.1.2, a.1.1) := rfl
lemma one_val : (1 : Γ X G).1 = (ContinuousMap.id X, ContinuousMap.id X) := rfl

instance : IsTopologicalGroup (Γ X G) where
  continuous_mul := ((cont_mulmap X).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  continuous_inv := (continuous_swap.comp continuous_subtype_val).subtype_mk _


lemma isCompact_S (hEq : Equicontinuous (fun (g : G) (x : X) => g • x)) : IsCompact (S X G) := by
  set P : Set (X → X) := closure (Set.range (fun (g : G) (x : X) => g • x)) with hP
  have hPeq : Equicontinuous ((↑) : P → X → X) :=
    Equicontinuous.closure' (u := id) (equicontinuous_iff_range.1 hEq) continuous_id
  set K : Set C(X, X) := {f | ⇑f ∈ P} with hKdef
  have hKc : IsClosed K :=
    isClosed_closure.preimage (continuous_pi fun x => continuous_eval_const x)
  have hK : IsCompact K := by
    apply ArzelaAscoli.isCompact_of_equicontinuous
    · have : ContinuousMap.toFun '' K = P := by
        ext f; constructor
        · rintro ⟨f, hf, rfl⟩; exact hf
        · intro hf; exact ⟨⟨f, hPeq.continuous ⟨f, hf⟩⟩, hf, rfl⟩
      rw [this]; exact isClosed_closure.isCompact
    · exact hPeq.comp (fun f : K => (⟨⇑f.1, f.2⟩ : P))
  refine (hK.prod hK).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (hKc.prod hKc)
  rintro _ ⟨g, rfl⟩
  exact ⟨subset_closure ⟨g, rfl⟩, subset_closure ⟨g⁻¹, rfl⟩⟩

end Gamma

section L2
open MeasureTheory
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (B : Set H)
  [CompactSpace B] (G : Type) [Group G] [MulAction G B] [ContinuousConstSMul G B]

instance : MeasurableSpace (Γ B G) := borel _
instance : BorelSpace (Γ B G) := ⟨rfl⟩

omit [CompleteSpace H] [CompactSpace B] in
lemma S_aff (hAff : ∀ g : G, AffineOnSet B (fun x => ((g • x : B) : H)))
    {p : C(B, B) × C(B, B)} (hp : p ∈ S B G) : AffineOnSet B (fun x => ((p.2 x : B) : H)) := by
  have hcl : IsClosed {p : C(B, B) × C(B, B) | AffineOnSet B (fun x => ((p.2 x : B) : H))} := by
    simp only [AffineOnSet, Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hcl hp
  rintro _ ⟨g, rfl⟩
  exact hAff g⁻¹

variable [CompactSpace (Γ B G)]

/-- Haar measure on `Γ`. -/
noncomputable abbrev μ : Measure (Γ B G) := Measure.haar


/-- The inverse orbit map of a point, as a continuous function on `Γ`. -/
def fb (b : B) : C(Γ B G, H) :=
  ⟨fun γ => ((γ.1.2 b : B) : H), continuous_subtype_val.comp
    ((continuous_eval_const b).comp (continuous_snd.comp continuous_subtype_val))⟩

/-- The embedding into `L²(Γ; H)`. -/
noncomputable def φ (b : B) : Lp H 2 (μ B G) := ContinuousMap.toLp (E := H) 2 (μ B G) ℝ (fb B G b)

omit [CompleteSpace H] in
lemma φ_cont : Continuous (φ B G) := by
  refine (ContinuousMap.toLp (E := H) 2 (μ B G) ℝ).continuous.comp ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_subtype_val.comp (ContinuousEval.continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst))

omit [CompleteSpace H] in
lemma φ_inj : Function.Injective (φ B G) := by
  intro b b' h
  have h2 := ContinuousMap.toLp_injective (μ B G) (p := 2) (𝕜 := ℝ) h
  have h3 := congrArg (fun f : C(Γ B G, H) => f 1) h2
  exact Subtype.ext h3

omit [CompleteSpace H] in
lemma norm_sq_toLp (h : C(Γ B G, H)) :
    ‖ContinuousMap.toLp (E := H) 2 (μ B G) ℝ h‖ ^ 2 = ∫ γ, ‖h γ‖ ^ 2 ∂(μ B G) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ B G) h] with γ hγ
  rw [hγ, real_inner_self_eq_norm_sq]

omit [CompleteSpace H] in
lemma dist_sq_φ (x y : B) :
    dist (φ B G x) (φ B G y) ^ 2 = ∫ γ, ‖fb B G x γ - fb B G y γ‖ ^ 2 ∂(μ B G) := by
  rw [dist_eq_norm, φ, φ, ← map_sub, norm_sq_toLp]
  rfl

/-- The element of `Γ` given by `g`. -/
def ι (g : G) : Γ B G := ⟨pr B G g, subset_closure ⟨g, rfl⟩⟩

omit [CompleteSpace H] in
lemma φ_iso (g : G) (x y : B) : dist (φ B G (g • x)) (φ B G (g • y)) = dist (φ B G x) (φ B G y) := by
  have h : dist (φ B G (g • x)) (φ B G (g • y)) ^ 2 = dist (φ B G x) (φ B G y) ^ 2 := by
    rw [dist_sq_φ, dist_sq_φ]
    exact integral_mul_left_eq_self (fun γ => ‖fb B G x γ - fb B G y γ‖ ^ 2) (ι B G g)⁻¹
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

omit [CompleteSpace H] in
lemma φ_aff (hAff : ∀ g : G, AffineOnSet B (fun x => ((g • x : B) : H))) :
    AffineOnSet B (φ B G) := by
  intro x y z a b ha hb hab hz
  have : fb B G z = a • fb B G x + b • fb B G y := by
    ext γ
    exact S_aff B G hAff γ.2 x y z a b ha hb hab hz
  rw [φ, this, map_add, map_smul, map_smul]
  rfl

end L2

/-- Sufficiency of equicontinuity. -/
theorem suff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : Set H) (hconv : Convex ℝ B) (hcpt : IsCompact B) (G : Type) [Group G] [MulAction G B]
    (hAff : ∀ g : G, AffineOnSet B (fun x => ((g • x : B) : H)))
    (hEq : Equicontinuous (fun (g : G) (x : B) => g • x)) :
    AffinelyIsometrizable B (fun (g : G) (x : B) => g • x) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hcpt
  have : ContinuousConstSMul G B := ⟨hEq.continuous⟩
  have : CompactSpace (Γ B G) := isCompact_iff_compactSpace.1 (isCompact_S B G hEq)
  refine ⟨MeasureTheory.Lp H 2 (μ B G), inferInstance, inferInstance, inferInstance, φ B G,
    ((φ_cont B G).isClosedEmbedding (φ_inj B G)).isEmbedding, φ_aff B G hAff,
    isCompact_range (φ_cont B G), ?_, φ_iso B G⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  exact ⟨⟨a • (x : H) + b • (y : H), hconv x.2 y.2 ha hb hab⟩,
    (φ_aff B G hAff x y _ a b ha hb hab rfl)⟩

/-- Necessity of equicontinuity. -/
theorem nec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : Set H) (hcpt : IsCompact B) {ι : Type} (F : ι → B → B)
    (h : AffinelyIsometrizable B F) : Equicontinuous F := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨H', _, _, _, φ, hemb, -, -, -, hiso⟩ := h
  exact equicont_of_iso F hemb.continuous hemb.injective hiso

/-- The group of affine bijections of a convex set onto itself. -/
def affSub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (B : Set H)
    (hB : Convex ℝ B) : Subgroup (Equiv.Perm B) where
  carrier := {e | AffineOnSet B (fun x => (e x : H))}
  one_mem' := by
    intro x y z a b ha hb hab hz
    simpa using hz
  mul_mem' := by
    intro e f he hf x y z a b ha hb hab hz
    exact he (f x) (f y) (f z) a b ha hb hab (hf x y z a b ha hb hab hz)
  inv_mem' := by
    intro e he x y z a b ha hb hab hz
    let w : B := ⟨a • ((e⁻¹ x : B) : H) + b • ((e⁻¹ y : B) : H),
      hB (e⁻¹ x).2 (e⁻¹ y).2 ha hb hab⟩
    have hw : e w = z := by
      apply Subtype.ext
      have h1 := he (e⁻¹ x) (e⁻¹ y) w a b ha hb hab rfl
      beta_reduce at h1
      rw [h1, hz]
      simp
    have : e⁻¹ z = w := by rw [← hw]; simp
    show ((e⁻¹ z : B) : H) = _
    rw [this]

/-- The group of affine homeomorphisms of a convex set onto itself. -/
def affHomeoSub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (B : Set H)
    (hB : Convex ℝ B) : Subgroup (Equiv.Perm B) where
  carrier := {e | AffineOnSet B (fun x => (e x : H)) ∧ Continuous e ∧ Continuous ⇑e⁻¹}
  one_mem' := ⟨(affSub B hB).one_mem, continuous_id, continuous_id⟩
  mul_mem' := fun he hf =>
    ⟨(affSub B hB).mul_mem he.1 hf.1, he.2.1.comp hf.2.1, hf.2.2.comp he.2.2⟩
  inv_mem' := fun he => ⟨(affSub B hB).inv_mem he.1, he.2.2, by simpa using he.2.1⟩

end OMA_mo_102080_c2_aux

open OMA_mo_102080_c2_aux OMA.S_mo_102080_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_102080_c2.main := by
  refine ⟨fun H _ _ _ B hconv hcpt G _ _ hAff => ⟨nec B hcpt _, suff B hconv hcpt G hAff⟩,
    fun H _ _ _ B hconv hcpt => ⟨nec B hcpt _, suff B hconv hcpt (affSub B hconv) (fun g => g.2)⟩,
    ?_⟩
  intro H _ _ _ B hconv hcpt
  refine ⟨nec B hcpt _, fun hEq => ?_⟩
  let v : ↥(affHomeoSub B hconv) → {e : B ≃ₜ B // AffineOnSet B (fun x => (e x : H))} :=
    fun g => ⟨⟨g.1, g.2.2.1, g.2.2.2⟩, g.2.1⟩
  have hEq' : Equicontinuous (fun (g : ↥(affHomeoSub B hconv)) (x : B) => g • x) := hEq.comp v
  obtain ⟨H', i1, i2, i3, φ, h1, h2, h3, h4, h5⟩ :=
    suff B hconv hcpt _ (fun g => g.2.1) hEq'
  refine ⟨H', i1, i2, i3, φ, h1, h2, h3, h4, fun e x y => ?_⟩
  exact h5 ⟨e.1.toEquiv, e.2, e.1.continuous, e.1.symm.continuous⟩ x y
