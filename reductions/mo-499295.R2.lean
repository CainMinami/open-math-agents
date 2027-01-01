import OMAStatements.S_mo_499295

/-!
# Topological immersion bounds via tangent disks

Source: https://mathoverflow.net/questions/499295
-- Credit: @winsid96

Work with connected sources for existence. For sharpness use a zero
problem on sphere representatives and bounded orthogonal velocities.
No normal bundle for a topological local embedding is assumed.
-/

namespace OMA.R_mo_499295_R2

open OMA.S_mo_499295 Topology Set Metric NormedSpace
open scoped RealInnerProductSpace

universe u
section

theorem disk_compact (d : ℕ) : CompactSpace ({p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply isCompact_iff_compactSpace.mp
  have h : Continuous (fun p : sphere (0 : E) 1 × closedBall (0 : E) 1 =>
      inner ℝ p.2.val p.1.val) := by fun_prop
  exact (isClosed_eq h continuous_const).isCompact

variable {d : ℕ}

theorem equal_norms (p : {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}) (t : ℝ) :
    ‖p.val.1.val - t • p.val.2.val‖ = ‖p.val.1.val + t • p.val.2.val‖ := by
  apply norm_sub_eq_norm_add (𝕜 := ℝ)
  rw [real_inner_smul_left, p.property, mul_zero]

theorem shift_ne (p : {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}) (t : ℝ) : p.val.1.val + t • p.val.2.val ≠ 0 := by
  intro h
  have h' := equal_norms p t
  rw [h, norm_zero, norm_eq_zero] at h'
  have e : p.val.1.val + p.val.1.val = 0 := by
    calc
      _ = (p.val.1.val + t • p.val.2.val) + (p.val.1.val - t • p.val.2.val) := by abel
      _ = 0 := by rw [h, h', add_zero]
  have hx : p.val.1.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp p.val.1.property]
    exact one_ne_zero)
  rw [← two_smul ℝ] at e
  exact hx ((smul_eq_zero.mp e).resolve_left two_ne_zero)

/-- Equality in the quotient loses only one sign. -/
theorem same_line (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (h : (Quot.mk _ x : RealProjective d) = Quot.mk _ y) :
    x.val = y.val ∨ x.val = -y.val := by
  let support : RealProjective d → Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    Quot.lift (fun a => {a.val, -a.val}) (by
      intro a b e
      change a.val = -b.val at e
      ext z
      simp only [mem_insert_iff, mem_singleton_iff, e, neg_neg, or_comm])
  have hm : x.val ∈ support (Quot.mk _ x) := Or.inl rfl
  rw [h] at hm
  exact hm

theorem no_self_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (h : x = -x) : x = 0 := by
  have h' : (2 : ℝ) • x = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp h').resolve_left two_ne_zero

/-- The two rays separate at every nonzero time in every moving factor. -/
theorem rays_separate (p : {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}) {t : ℝ} (ht : t ≠ 0) :
  let point (t : ℝ) (p : {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨NormedSpace.normalize (p.val.1.val + t • p.val.2.val),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (shift_ne p t))⟩
  ((Quot.mk _ (point t p) : RealProjective d) = Quot.mk _ (point (-t) p)) →
    p.val.2.val = 0 := by
  intro point h
  have recover : ∀ r : ℝ, ‖p.val.1.val + r • p.val.2.val‖ • (point r p).val =
      p.val.1.val + r • p.val.2.val := fun _ => norm_smul_normalize _
  have he := recover (-t)
  rw [neg_smul, ← sub_eq_add_neg, equal_norms] at he
  rcases same_line _ _ h with e | e
  · have e' := recover t
    rw [e, he, sub_eq_add_neg] at e'
    have hz := no_self_neg (add_left_cancel e'.symm)
    exact (smul_eq_zero.mp hz).resolve_left ht
  · have e' := recover t
    rw [e, smul_neg, he, neg_sub, sub_eq_add_neg, add_comm (t • _)] at e'
    have hz := no_self_neg (add_right_cancel e'.symm)
    have hx := mem_sphere_zero_iff_norm.mp p.val.1.property
    rw [hz, norm_zero] at hx
    exact (zero_ne_one hx).elim

end

section

/-- The time can be chosen before the direction is known. No uniform
injectivity of the original map on the whole space is required. -/
theorem uniform_time {X M Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace M] (f : M → Y)
    (hf : ∀ m, ∃ U : Set M, IsOpen U ∧ m ∈ U ∧ InjOn f U)
    (A : ℝ → X → M) (hA : Continuous (fun p : ℝ × X => A p.1 p.2)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, f (A t x) = f (A (-t) x) → A t x = A (-t) x := by
  let W : Set (ℝ × X) := {p | f (A p.1 p.2) = f (A (-p.1) p.2) → A p.1 p.2 = A (-p.1) p.2}
  have hB : Continuous (fun p : ℝ × X => A (-p.1) p.2) :=
    hA.comp (continuous_fst.neg.prodMk continuous_snd)
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set X) ⊆ interior W := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    change t = 0 at ht
    subst t
    obtain ⟨U, hU, hx, hi⟩ := hf (A 0 x)
    apply mem_interior_iff_mem_nhds.mpr
    have h1 : ∀ᶠ p : ℝ × X in 𝓝 (0, x), A p.1 p.2 ∈ U :=
      hA.continuousAt (hU.mem_nhds hx)
    have h2 : ∀ᶠ p : ℝ × X in 𝓝 (0, x), A (-p.1) p.2 ∈ U :=
      hB.continuousAt (hU.mem_nhds (by simpa using hx : A (-(0 : ℝ)) x ∈ U))
    exact Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun p hp e => hi hp.1 hp.2 e)
  obtain ⟨u, v, hu, _, h0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hsub
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hu 0 (h0 rfl)
  refine ⟨r / 2, half_pos hr, fun x => interior_subset (huv (a := (r / 2, x)) ⟨hr' ?_, hv trivial⟩)⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

/-- Local embeddings on clopen connected components glue without any
compatibility on their images. This works also when the source is empty. -/
theorem glue_components {M : Type u} [TopologicalSpace M] [LocallyConnectedSpace M]
    {k : ℕ} (h : ∀ S : Set M, IsClopen S → IsConnected S → AdmitsTopologicalImmersion S k) :
    AdmitsTopologicalImmersion M k := by
  classical
  unfold AdmitsTopologicalImmersion at h
  choose g hg eg using h
  let f (x : M) := g (connectedComponent x) isClopen_connectedComponent
    isConnected_connectedComponent ⟨x, mem_connectedComponent⟩
  have agrees (x : M) (y : connectedComponent x) :
      f y.val = g (connectedComponent x) isClopen_connectedComponent
        isConnected_connectedComponent y := by
    have same : ∀ (S : Set M) (ho : IsClopen S) (hc : IsConnected S) (hy : y.val ∈ S),
        connectedComponent y.val = S → f y.val = g S ho hc ⟨y.val, hy⟩ := by
      intro S ho hc hy he
      subst S
      rfl
    exact same _ _ _ y.property (connectedComponent_eq y.property).symm
  refine ⟨f, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro x
    have hr : ContinuousOn f (connectedComponent x) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (connectedComponent x).domRestrict f =
          g (connectedComponent x) isClopen_connectedComponent isConnected_connectedComponent :=
        funext (agrees x)
      rw [he]
      exact hg _ _ _
    exact hr.continuousAt (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  · intro x
    obtain ⟨U, ho, hx, hu⟩ := eg (connectedComponent x) isClopen_connectedComponent
      isConnected_connectedComponent ⟨x, mem_connectedComponent⟩
    let V : Set M := Subtype.val '' U
    refine ⟨V, isOpen_connectedComponent.isOpenMap_subtype_val U ho, ⟨_, hx, rfl⟩, ?_⟩
    have hm (z : V) : z.val ∈ connectedComponent x := by
      obtain ⟨a, _, ha⟩ := z.property
      exact ha ▸ a.property
    let j (z : V) : connectedComponent x := ⟨z.val, hm z⟩
    have hj : IsEmbedding j := IsEmbedding.subtypeVal.codRestrict _ _
    have hj' (z : V) : j z ∈ U := by
      obtain ⟨a, ha, he⟩ := z.property
      exact (show a = j z from Subtype.ext he) ▸ ha
    have he : (fun z : V => f z.val) =
        (fun y : U => g (connectedComponent x) isClopen_connectedComponent
          isConnected_connectedComponent y.val) ∘ (fun z : V => (⟨j z, hj' z⟩ : U)) :=
      funext fun z => agrees x (j z)
    rw [he]
    exact hu.comp (hj.codRestrict _ _)

end

section

/-- Forward and backward displacements descend through every choice of
representative. Reversing only the velocity reverses time. -/
theorem projective_motion (d : ℕ) :
    let D (d : ℕ) := {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}
    ∃ P : ℝ → D d → RealProjective d,
      Continuous (fun z : ℝ × D d => P z.1 z.2) ∧
      (∀ t (p q : D d), q.val.1.val = -p.val.1.val → q.val.2.val = -p.val.2.val →
        P t q = P t p) ∧
      (∀ t (p q : D d), q.val.1.val = p.val.1.val → q.val.2.val = -p.val.2.val →
        P t q = P (-t) p) ∧
      (∀ t, t ≠ 0 → ∀ p, P t p = P (-t) p → p.val.2.val = 0) := by
  intro D
  let point (t : ℝ) (p : D d) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨NormedSpace.normalize (p.val.1.val + t • p.val.2.val),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (shift_ne p t))⟩
  refine ⟨fun t p => Quot.mk _ (point t p), ?_, ?_, ?_, ?_⟩
  · have h : Continuous (fun z : ℝ × D d => z.2.val.1.val + z.1 • z.2.val.2.val) := by
      dsimp only [D]
      fun_prop
    have hp : Continuous (fun z : ℝ × D d => point z.1 z.2) :=
      ((h.norm.inv₀ fun z => norm_ne_zero_iff.mpr (shift_ne z.2 z.1)).smul h).subtype_mk _
    exact continuous_quot_mk.comp hp
  · intro t p q hx hv
    apply Quot.sound
    dsimp only [point]
    rw [hx, hv, smul_neg, ← neg_add, NormedSpace.normalize_neg]
  · intro t p q hx hv
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    dsimp only [point]
    rw [hx, hv, smul_neg, neg_smul]
  · exact fun _ ht p => rays_separate p ht

end

/-- Existence for connected closed manifolds. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      AdmitsTopologicalImmersion M (2 * n - (Nat.digits 2 n).count 1)

/-- A fiberwise Borsuk–Ulam problem. The first symmetry permits independent
changes of representative in each factor. The second reverses all velocities.
The zero must occur away from the zero section. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let D (d : ℕ) := {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}
    let X := (i : {j : ℕ // n.testBit j = true}) → D (2 ^ i.val)
    let k := 2 * n - (Nat.digits 2 n).count 1 - 1
    ∀ F : X → EuclideanSpace ℝ (Fin k), Continuous F →
      (∀ x y : X, (∀ i, y i = x i ∨
        ((y i).val.1.val = -(x i).val.1.val ∧ (y i).val.2.val = -(x i).val.2.val)) →
        F y = F x) →
      (∀ x y : X, (∀ i, (y i).val.1.val = (x i).val.1.val ∧
        (y i).val.2.val = -(x i).val.2.val) → F y = -F x) →
      ∃ x, F x = 0 ∧ ∃ i, (x i).val.2.val ≠ 0

/-- A countable base codes a Hausdorff space in the small universe.
Transport the charted space, apply existence there and pull the maps back. -/
theorem transport_upper (n : ℕ) (hn : 2 ≤ n) (h : H1)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    AdmitsTopologicalImmersion M (2 * n - (Nat.digits 2 n).count 1) := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis M
  let code (x : M) : Set ℕ := {i | x ∈ b i}
  have hi : Function.Injective code := by
    intro x y hxy
    by_contra hne
    obtain ⟨V, ⟨i, rfl⟩, hx, hv⟩ := hb.exists_subset_of_mem_open
      (show x ∈ ({y} : Set M)ᶜ from hne) isClosed_singleton.isOpen_compl
    have hy : i ∈ code y := hxy ▸ (show i ∈ code x from hx)
    exact hv hy rfl
  let e := Equiv.ofInjective code hi
  let : TopologicalSpace (range code) := e.symm.topologicalSpace
  let g : M ≃ₜ range code := e.symm.homeomorph.symm
  have : T2Space (range code) := g.t2Space
  have : SecondCountableTopology (range code) := g.symm.secondCountableTopology
  have : CompactSpace (range code) := g.compactSpace
  have : ConnectedSpace (range code) := g.connectedSpace_iff.mp inferInstance
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (range code) := g.chartedSpace
  obtain ⟨f, hf, he⟩ := h n hn (range code)
  refine ⟨f ∘ g, hf.comp g.continuous, fun x => ?_⟩
  obtain ⟨U, ho, hx, hu⟩ := he (g x)
  refine ⟨g ⁻¹' U, ho.preimage g.continuous, hx, ?_⟩
  exact hu.comp ((g.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict U
    (fun z : g ⁻¹' U => z.property))

theorem main : H1 → H2 → type_of% @OMA.S_mo_499295.main := by
  intro hup hzero n hn
  constructor
  · intro M _ _ _ _ _
    have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace
      (EuclideanSpace ℝ (Fin n)) M
    apply glue_components
    intro S hs hc
    have : CompactSpace S := isCompact_iff_compactSpace.mp hs.1.isCompact
    have : ConnectedSpace S := Subtype.connectedSpace hc
    let U : TopologicalSpace.Opens M := ⟨S, hs.2⟩
    let : ChartedSpace (EuclideanSpace ℝ (Fin n)) S :=
      inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) U)
    exact transport_upper n hn hup S
  · rintro ⟨f, hf, he⟩
    let D (d : ℕ) := {p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 //
    inner ℝ p.2.val p.1.val = 0}
    let I := {j : ℕ // n.testBit j = true}
    let X := (i : I) → D (2 ^ i.val)
    have : ∀ i : I, CompactSpace (D (2 ^ i.val)) := fun i => disk_compact _
    have : CompactSpace X := inferInstanceAs (CompactSpace ((i : I) → D (2 ^ i.val)))
    choose P hp hs hr hsep using projective_motion
    let A (t : ℝ) (x : X) : ProjectiveProduct n := fun i => P _ t (x i)
    have ha : Continuous (fun p : ℝ × X => A p.1 p.2) := by
      apply continuous_pi
      intro i
      exact (hp (2 ^ i.val)).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hinj : ∀ m, ∃ U, IsOpen U ∧ m ∈ U ∧ InjOn f U := by
      intro m
      obtain ⟨U, hu, hm, hem⟩ := he m
      refine ⟨U, hu, hm, fun a ha' b hb' hab => ?_⟩
      exact congrArg Subtype.val (show (⟨a, ha'⟩ : U) = ⟨b, hb'⟩ from hem.injective hab)
    obtain ⟨t, ht, ht'⟩ := uniform_time f hinj A ha
    let F (x : X) := f (A t x) - f (A (-t) x)
    have hcont (r : ℝ) : Continuous (fun x => f (A r x)) :=
      hf.comp (ha.comp (continuous_const.prodMk continuous_id))
    have hz := hzero n hn F ((hcont t).sub (hcont (-t)))
    have hsym : ∀ x y : X, (∀ i, y i = x i ∨
        ((y i).val.1.val = -(x i).val.1.val ∧ (y i).val.2.val = -(x i).val.2.val)) →
        F y = F x := by
      intro x y hy
      have e : ∀ r, A r y = A r x := by
        intro r
        funext i
        change P _ r (y i) = P _ r (x i)
        rcases hy i with h | ⟨h₁, h₂⟩
        · rw [h]
        · exact hs _ r _ _ h₁ h₂
      dsimp only [F]
      rw [e, e]
    have hodd : ∀ x y : X, (∀ i, (y i).val.1.val = (x i).val.1.val ∧
        (y i).val.2.val = -(x i).val.2.val) → F y = -F x := by
      intro x y hy
      have e : ∀ r, A r y = A (-r) x := fun r =>
        funext fun i => hr _ r (x i) (y i) (hy i).1 (hy i).2
      dsimp only [F]
      rw [e, e, neg_neg, neg_sub]
    obtain ⟨x, hx, i, hi⟩ := hz hsym hodd
    exact hi (hsep _ t ht.ne' (x i) (congrFun (ht' x (sub_eq_zero.mp hx)) i))

end OMA.R_mo_499295_R2
