import OMAStatements.S_mo_69819

-- Reduction mo-69819.R1 of What is the three-dimensional hyperbolic volume of a four-manifold?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_69819_R1

open OMA.S_mo_69819
open scoped Manifold ContDiff ENNReal

/-- The witness is the standard four-torus. For the upper bound it suffices to
find a summable representative for just one decomposition. A candidate Morse
function is the sum of the four squared sines of pi times each coordinate. -/
def H1 : Prop :=
    let T := ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))))
    ∃ (_ : ChartedSpace E4 T) (_ : IsManifold (𝓡 4) ∞ T),
      (∃ z : Chain T 4, IsFundamental z) ∧
      ∃ (f : T → ℝ) (_ : SelfIndexingMorse f)
        (z c : Chain (middleLevel f) 3),
        IsFundamental z ∧ IsLocallyFinite c ∧ IsBoundary (c - z) ∧
        Summable (fun τ => |c τ|)

/-- Morse topology at height two. Coning each boundary torus of the link
exterior kills both peripheral generators. This is the same effect on the
fundamental group as filling the meridians and attaching the two-handles.
The comparison here uses the full singular level C. -/
def H2 : Prop :=
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
    (x : M) (f : M → ℝ), SelfIndexingMorse f →
    let Y := ↥(middleLevel f)
    let C := {p : M // f p = 2}
    ConnectedSpace Y ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) ∧
    {p : C | mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f p.val = 0}.Finite ∧
    ∃ c : C, Nonempty (FundamentalGroup C c ≃* FundamentalGroup M x)

/-- Zero-norm case of the three-dimensional decomposition theorem, expressed
through van Kampen. Cut at spheres and tori and subdivide Seifert blocks
into pieces such as a pair of pants times a circle or a circle bundle over
a Moebius band. Pad generator lists with identities.
Order a spanning tree with parents first. The a are vertex generators, d
the tree-edge generators and s the stable letters for the remaining edges.
The last clause only asks to glue restrictions of maps from the whole group
that respect the edge relations. Coning the outer tori is local to the pieces. -/
def H3 : Prop :=
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (C : Type) [TopologicalSpace C] [T2Space C] [SecondCountableTopology C] [CompactSpace C]
    (j : Y → C), Topology.IsOpenEmbedding j → ((Set.range j)ᶜ).Finite →
    (∀ p ∉ Set.range j, ∃ (V : Set C) (_ : IsOpen V) (h : p ∈ V)
      (W : Set E4) (_ : IsOpen W)
      (e : V ≃ₜ {q : W // (q.val 0)^2 + (q.val 1)^2 = (q.val 2)^2 + (q.val 3)^2}),
      (e ⟨p, h⟩).val.val = 0) →
    simplicialVolume₃ Y = 0 → ∀ c : C, let G := FundamentalGroup C c
    ∃ (n m : ℕ) (a : Fin n → Fin 3 → G) (s : Fin m → G) (p : Fin n → Fin n)
      (d : Fin n → Fin 2 → G) (l r : Fin m → Fin n) (b : Fin m → Fin 2 → G),
      Subgroup.closure (Set.range (Function.uncurry a) ∪ Set.range s) = ⊤ ∧
      (∀ i, p i ≤ i) ∧
      (∀ i k, d i k ∈ Subgroup.closure (Set.range (a i)) ∧
        d i k ∈ Subgroup.closure (Set.range (a (p i)))) ∧
      ∀ (K : Type) [Group K] (u : Fin n → G →* K) (t : Fin m → K),
        (∀ i k, u i (d i k) = u (p i) (d i k)) →
        (∀ j k, u (l j) (s j * b j k * (s j)⁻¹) = t j * u (r j) (b j k) * (t j)⁻¹) →
        ∃ φ : G →* K, (∀ i k, φ (a i k) = u i (a i k)) ∧ ∀ j, φ (s j) = t j

/-- Uniform three-dimensional gap in dual form, for one choice of orientation.
The intended inputs are the volume gap for hyperbolic pieces and relative
bounded cohomology of the compact core with torus boundary. See Kim and
Kuessner, arXiv:1205.1375, Lemma 3.3 and Corollary 1.4. -/
def H4 : Prop :=
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (C : Type) [TopologicalSpace C] [T2Space C] [SecondCountableTopology C] [CompactSpace C]
    (j : Y → C), Topology.IsOpenEmbedding j → ((Set.range j)ᶜ).Finite →
    (∀ p ∉ Set.range j, ∃ (V : Set C) (_ : IsOpen V) (h : p ∈ V)
      (W : Set E4) (_ : IsOpen W)
      (e : V ≃ₜ {q : W // (q.val 0)^2 + (q.val 1)^2 = (q.val 2)^2 + (q.val 3)^2}),
      (e ⟨p, h⟩).val.val = 0) →
    simplicialVolume₃ Y ≠ 0 →
    (∃ z : Chain Y 3, IsFundamental z) →
    ∃ z : Chain Y 3, IsFundamental z ∧
    ∃ (K : Set Y) (w : Chain Y 3), IsCompact K ∧
      (∀ τ, w τ ≠ 0 → ∃ t, τ t ∈ K) ∧
      (∀ σ : Simplex Y 4, ∑ i : Fin 5, (-1 : ℝ)^i.val * w (face σ i) = 0) ∧
      (∀ τ, |w τ| ≤ 1) ∧ δ ≤ |∑' τ, z τ * w τ|

lemma lattice_discrete : IsDiscrete (↑(AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))) : Set (Fin 4 → ℝ)) := by
  let Z := AddSubgroup.zmultiples (1 : ℝ)
  have hd : IsDiscrete (Z : Set ℝ) := by
    rw [SetLike.isDiscrete_iff_discreteTopology]
    dsimp [Z]
    infer_instance
  rw [isDiscrete_iff_forall_mem_exists_isOpen] at hd ⊢
  intro y hy
  have h (i : Fin 4) := hd (y i) ((AddSubgroup.mem_pi _).mp hy i (Set.mem_univ _))
  choose U ho hu using h
  refine ⟨⋂ i, (fun x : Fin 4 → ℝ => x i) ⁻¹' U i,
    isOpen_iInter_of_finite fun i => (ho i).preimage (continuous_apply i), ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxl⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    have ha : x i ∈ U i ∩ (Z : Set ℝ) :=
      ⟨Set.mem_iInter.mp hx i, (AddSubgroup.mem_pi _).mp hxl i (Set.mem_univ _)⟩
    rwa [hu i, Set.mem_singleton_iff] at ha
  · intro he
    rw [Set.mem_singleton_iff] at he
    subst x
    refine ⟨Set.mem_iInter.mpr fun i => ?_, hy⟩
    have hh : y i ∈ U i ∩ (Z : Set ℝ) := by rw [hu]; rfl
    exact hh.1

lemma lattice_iso : Nonempty ((Fin 4 → ℤ) ≃+ ↥(AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) := by
  let f : (Fin 4 → ℤ) →+ ↥(AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))) :=
    { toFun := fun x => ⟨fun i => (x i : ℝ), (AddSubgroup.mem_pi _).mpr
        (fun i _ => AddSubgroup.mem_zmultiples_iff.mpr ⟨x i, by simp⟩)⟩
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y h
    funext i
    have he : (x i : ℝ) = (y i : ℝ) := congrArg (fun z => z.val i) h
    exact_mod_cast he
  · intro y
    have h (i : Fin 4) := AddSubgroup.mem_zmultiples_iff.mp
      ((AddSubgroup.mem_pi _).mp y.property i (Set.mem_univ _))
    choose x hx using h
    refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
    change (x i : ℝ) = y.val i
    simpa using hx i

lemma torus_cover :
    Nonempty (FundamentalGroup ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) 0 ≃*
      Multiplicative (Fin 4 → ℤ)) := by
  obtain ⟨f⟩ := lattice_iso
  have h := AddSubgroup.isAddQuotientCoveringMap_of_comm _ lattice_discrete
  let e : FundamentalGroup ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) 0 ≃* _ :=
    h.fundamentalGroupEquiv (x := 0) ⟨0, rfl⟩
  let u : (Multiplicative ↥(AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))))ᵐᵒᵖ ≃* Multiplicative ↥(AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))) :=
    { MulOpposite.opEquiv.symm with
      map_mul' := by intro x y; exact mul_comm _ _ }
  exact ⟨(e.trans u).trans (AddEquiv.toMultiplicative f.symm)⟩

lemma sixteen :
    ∃ c : Fin 16 → Multiplicative (Fin 4 → ℤ) →* Multiplicative (ZMod 2),
      Function.Injective c := by
  let v := Fintype.equivOfCardEq (α := Fin 16) (β := Fin 4 → ZMod 2) (by simp [ZMod.card])
  let r (i : Fin 16) : (Fin 4 → ℤ) →+ ZMod 2 :=
    { toFun := fun x => ∑ k, (x k : ZMod 2) * v i k
      map_zero' := by simp
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨fun i => AddMonoidHom.toMultiplicative (r i), ?_⟩
  intro i j eq
  have hr : r i = r j := AddMonoidHom.toMultiplicative.injective eq
  apply v.injective
  funext k
  have h := DFunLike.congr_fun hr (fun l => if l = k then 1 else 0)
  simpa [r, ite_mul] using h

lemma torus_basics : T2Space ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) ∧
    ConnectedSpace ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) ∧
    CompactSpace ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) := by
  let : DiscreteTopology ↥(AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))) :=
    SetLike.isDiscrete_iff_discreteTopology.mp lattice_discrete
  let q : (Fin 4 → ℝ) → ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ)))) := QuotientAddGroup.mk
  have hq : Continuous q := continuous_quotient_mk'
  have hs : Function.Surjective q := QuotientAddGroup.mk_surjective
  refine ⟨inferInstance, hs.connectedSpace hq, ⟨?_⟩⟩
  have he : q '' Set.Icc 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨fun i => Int.fract (x i), ⟨fun i => Int.fract_nonneg _,
      fun i => (Int.fract_lt_one _).le⟩, ?_⟩
    apply QuotientAddGroup.eq.mpr
    rw [AddSubgroup.mem_pi]
    intro i _
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨⌊x i⌋, ?_⟩
    change ⌊x i⌋ • (1 : ℝ) = -Int.fract (x i) + x i
    rw [zsmul_eq_mul, mul_one, Int.fract]
    ring
  rw [← he]
  exact isCompact_Icc.image hq

section

variable {G : Type} [Group G]

/- Any three elements are invisible to some nontrivial mod-two character.
Two such characters can be sent to different transpositions. -/
lemma kill_triple
    (chars : Fin 16 → G →* Multiplicative (ZMod 2)) (hinj : Function.Injective chars)
    (a : Fin 3 → G) :
    ∃ χ : G →* Multiplicative (ZMod 2), χ ≠ 1 ∧ ∀ k, χ (a k) = 1 := by
  have h : Fintype.card (Fin 3 → Multiplicative (ZMod 2)) < Fintype.card (Fin 16) := by
    simp [ZMod.card]
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i k => chars i (a k)) h
  exact ⟨chars i / chars j, fun he => ne (hinj (div_eq_one.mp he)),
    fun k => div_eq_one.mpr (congrFun eq k)⟩

lemma swaps :
    ∃ u v : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3),
      ∀ x y, x ≠ 1 → y ≠ 1 → u x * v y ≠ v y * u x := by
  let a : Multiplicative (ZMod 2) → Equiv.Perm (Fin 3) :=
    fun x => if x = 1 then 1 else Equiv.swap 0 1
  let b : Multiplicative (ZMod 2) → Equiv.Perm (Fin 3) :=
    fun x => if x = 1 then 1 else Equiv.swap 1 2
  have ha : ∀ x y, a (x*y) = a x * a y := by decide +revert
  have hb : ∀ x y, b (x*y) = b x * b y := by decide +revert
  refine ⟨⟨⟨a, by simp [a]⟩, ha⟩, ⟨⟨b, by simp [b]⟩, hb⟩, ?_⟩
  intro x y hx hy
  change a x * b y ≠ b y * a x
  simp only [a,b,if_neg hx,if_neg hy]
  decide

end

section

variable {G : Type} [Group G]

lemma cut {n : ℕ} (p : Fin n → Fin n) (m : Fin n) :
    ∃ b : Fin n → Bool, b m = true ∧ (∀ i, i < m → b i = false) ∧
      ∀ i, p i < i → i ≠ m → b i = b (p i) := by
  let step (i : Fin n) (ih : (j : Fin n) → j < i → Bool) : Bool :=
    if i = m then true else if h : p i < i then ih (p i) h else false
  let b : Fin n → Bool := wellFounded_lt.fix (C := fun _ => Bool) step
  have hb (i : Fin n) : b i = if i = m then true else
      if p i < i then b (p i) else false := by
    unfold b
    rw [wellFounded_lt.fix_eq]
    simp only [step, dite_eq_ite]
  refine ⟨b, by simp [hb m], ?_, fun i h ne => by rw [hb i, if_neg ne, if_pos h]⟩
  intro i
  refine wellFounded_lt.induction (C := fun t : Fin n => t < m → b t = false) i ?_
  · intro i ih hi
    rw [hb i, if_neg hi.ne]
    split
    · next h => exact ih (p i) h (lt_trans h hi)
    · rfl

/- Order the vertices with parents first. Maximize the first vertex m
where a nontrivial character is detected. A second character killing m
must be detected strictly earlier. They can be used on the subtree of m
and its complement respectively, with both trivial on the cut edge. -/
lemma last_support {n : ℕ} (a : Fin n → Fin 3 → G)
    (chars : Fin 16 → G →* Multiplicative (ZMod 2)) (hinj : Function.Injective chars)
    (det : ∀ χ : G →* Multiplicative (ZMod 2), χ ≠ 1 → ∃ i k, χ (a i k) ≠ 1) :
    ∃ (m j : Fin n) (x y : G →* Multiplicative (ZMod 2)) (u v : Fin 3),
      j < m ∧ x (a m u) ≠ 1 ∧ y (a j v) ≠ 1 ∧
      (∀ i, i < m → ∀ k, x (a i k) = 1) ∧ ∀ k, y (a m k) = 1 := by
  classical
  let S : Set (Fin n) := {i | ∃ (χ : G →* Multiplicative (ZMod 2)) (k : Fin 3),
    χ (a i k) ≠ 1 ∧ ∀ j, j < i → ∀ t, χ (a j t) = 1}
  have first (χ : G →* Multiplicative (ZMod 2)) (hne : χ ≠ 1) :
      ∃ i ∈ S, ∃ k, χ (a i k) ≠ 1 := by
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | ∃ k, χ (a i k) ≠ 1} (det χ hne)
    obtain ⟨k, hk⟩ := hi
    exact ⟨i, ⟨χ, k, hk, fun j hj t => by
      by_contra hh
      exact hmin j ⟨t, hh⟩ hj⟩, k, hk⟩
  obtain ⟨χ, hχ, _⟩ := kill_triple chars hinj (fun _ => 1)
  obtain ⟨i, hi, _⟩ := first χ hχ
  obtain ⟨m, ⟨x, u, hu, hz⟩, hmax⟩ := wellFounded_gt.has_min S ⟨i, hi⟩
  obtain ⟨y, hy, hm⟩ := kill_triple chars hinj (a m)
  obtain ⟨j, hj, v, hv⟩ := first y hy
  refine ⟨m, j, x, y, u, v, lt_of_le_of_ne (le_of_not_gt (hmax j hj)) ?_, hu, hv, hz, hm⟩
  rintro rfl
  exact hv (hm v)

end

/- The two elementary van Kampen alternatives. A chord provides a stable
letter. On a tree we only need the gluing law when adjacent maps agree,
or when each kills all generators at the opposite end of the edge. -/
lemma no_graph {G : Type} [Group G] (comm : ∀ g h : G, g * h = h * g)
    (chars : Fin 16 → G →* Multiplicative (ZMod 2)) (hinj : Function.Injective chars)
    (graph : (∃ (s : G) (d : Fin 2 → G),
      ∀ (K : Type) [Group K] (u : G →* K) (t : K), u s = 1 →
        (∀ k, u (d k) = 1) → ∃ v : G →* K, v s = t ∧ u.range ≤ v.range) ∨
    (∃ (n : ℕ) (p : Fin n → Fin n) (a : Fin n → Fin 3 → G),
      (∀ i, p i ≤ i) ∧ Subgroup.closure (Set.range (Function.uncurry a)) = ⊤ ∧
      ∀ (K : Type) [Group K] (r : Fin n → G →* K),
        (∀ i, r i = r (p i) ∨
          ((∀ k, r i (a (p i) k) = 1) ∧ ∀ k, r (p i) (a i k) = 1)) →
        ∃ φ : G →* K, ∀ i k, φ (a i k) = r i (a i k))) : False := by
  obtain ⟨u, v, huv⟩ := swaps
  have hc (φ : G →* Equiv.Perm (Fin 3)) (g h : G) : φ g * φ h = φ h * φ g := by
    rw [← map_mul, ← map_mul, comm]
  rcases graph with ⟨s, d, glue⟩ | ⟨n, p, a, hp, gen, glue⟩
  · obtain ⟨x, hx, hz⟩ := kill_triple chars hinj (Fin.cons s d)
    obtain ⟨g, hg⟩ : ∃ g, x g ≠ 1 := by
      by_contra! h
      exact hx (MonoidHom.ext h)
    let z := Multiplicative.ofAdd (1 : ZMod 2)
    have h1 : x s = 1 := by simpa using hz 0
    have h2 (k : Fin 2) : x (d k) = 1 := by simpa using hz k.succ
    obtain ⟨φ, hs, hr⟩ := glue (Equiv.Perm (Fin 3)) (u.comp x) (v z)
      (by simp [h1]) (by intro k; simp [h2])
    obtain ⟨q, hq⟩ := hr (MonoidHom.mem_range.mpr ⟨g, rfl⟩)
    exact huv (x g) z hg (by decide) (by rw [← MonoidHom.comp_apply, ← hq, ← hs]; exact hc φ q s)
  · have det (χ : G →* Multiplicative (ZMod 2)) (hne : χ ≠ 1) : ∃ i k, χ (a i k) ≠ 1 := by
      by_contra! h
      have ht : ⊤ ≤ χ.ker := by
        rw [← gen, Subgroup.closure_le]
        rintro _ ⟨⟨i, k⟩, rfl⟩
        exact h i k
      exact hne (MonoidHom.ext fun g => ht (Subgroup.mem_top g))
    obtain ⟨m, j, x, y, k, l, hj, hx, hy, ha, hm⟩ := last_support a chars hinj det
    obtain ⟨b, hb, hdel, hconst⟩ := cut p m
    let r (i : Fin n) := if b i then u.comp x else v.comp y
    have seam (i) : r i = r (p i) ∨
        ((∀ k, r i (a (p i) k) = 1) ∧ ∀ k, r (p i) (a i k) = 1) := by
      rcases (hp i).eq_or_lt with he | hi
      · left; rw [he]
      by_cases h : i = m
      · subst i
        right
        simp [r, hb, hdel _ hi, ha _ hi, hm]
      · left; simp only [r, hconst i hi h]
    obtain ⟨φ, hφ⟩ := glue (Equiv.Perm (Fin 3)) r seam
    apply huv _ _ hx hy
    simpa only [hφ, r, hb, hdel j hj, if_true, Bool.false_eq_true, if_false,
      MonoidHom.comp_apply] using hc φ (a m k) (a j l)

lemma kill_closure {G K : Type} [Group G] [Group K] (φ : G →* K)
    {a : Fin 3 → G} (h : ∀ k, φ (a k) = 1) {x : G}
    (hx : x ∈ Subgroup.closure (Set.range a)) : φ x = 1 := by
  have hk : Subgroup.closure (Set.range a) ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact h k
  exact hk hx

lemma graph_obstruction {G : Type} [Group G]
    (e : G ≃* Multiplicative (Fin 4 → ℤ))
    (graph : ∃ (n m : ℕ) (a : Fin n → Fin 3 → G) (s : Fin m → G) (p : Fin n → Fin n)
      (d : Fin n → Fin 2 → G) (l r : Fin m → Fin n) (b : Fin m → Fin 2 → G),
      Subgroup.closure (Set.range (Function.uncurry a) ∪ Set.range s) = ⊤ ∧
      (∀ i, p i ≤ i) ∧
      (∀ i k, d i k ∈ Subgroup.closure (Set.range (a i)) ∧
        d i k ∈ Subgroup.closure (Set.range (a (p i)))) ∧
      ∀ (K : Type) [Group K] (u : Fin n → G →* K) (t : Fin m → K),
        (∀ i k, u i (d i k) = u (p i) (d i k)) →
        (∀ j k, u (l j) (s j * b j k * (s j)⁻¹) = t j * u (r j) (b j k) * (t j)⁻¹) →
        ∃ φ : G →* K, (∀ i k, φ (a i k) = u i (a i k)) ∧ ∀ j, φ (s j) = t j) : False := by
  obtain ⟨c, hc⟩ := sixteen
  have comm (g h : G) : g * h = h * g := by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  apply no_graph comm (fun i => (c i).comp e.toMonoidHom)
  · intro i j h
    apply hc
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun h y
  obtain ⟨n, m, a, s, p, d, l, r, b, gen, hp, hd, glue⟩ := graph
  by_cases hh : Nonempty (Fin m)
  · obtain ⟨j⟩ := hh
    left
    refine ⟨s j, b j, ?_⟩
    intro K inst u t hus hub
    let t' (k : Fin m) := if k = j then t else u (s k)
    have rel (k : Fin m) (i : Fin 2) :
        u (s k * b k i * (s k)⁻¹) = t' k * u (b k i) * (t' k)⁻¹ := by
      by_cases hk : k = j
      · subst k
        simp [t', hus, hub]
      · simp [t', hk]
    obtain ⟨φ, ha, hs⟩ := glue K (fun _ => u) t' (fun _ _ => rfl) rel
    refine ⟨φ, by simp [hs, t'], ?_⟩
    have le : ⊤ ≤ φ.range.comap u := by
      rw [← gen, Subgroup.closure_le]
      rintro z (⟨⟨i, k⟩, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨a i k, ha i k⟩
      · by_cases hk : k = j
        · subst k
          exact ⟨1, by rw [map_one, hus]⟩
        · exact ⟨s k, by simp [hs, t', hk]⟩
    rintro _ ⟨x, rfl⟩
    exact le (Subgroup.mem_top x)
  · have : IsEmpty (Fin m) := not_nonempty_iff.mp hh
    right
    refine ⟨n, p, a, hp, ?_, ?_⟩
    · have hs : Set.range s = ∅ := by
        ext z
        constructor
        · rintro ⟨i, _⟩
          exact isEmptyElim i
        · simp
      simpa [hs] using gen
    intro K inst u hu
    have rel (i : Fin n) (k : Fin 2) : u i (d i k) = u (p i) (d i k) := by
      rcases hu i with h | ⟨h, h'⟩
      · rw [h]
      exact (kill_closure _ h (hd i k).2).trans (kill_closure _ h' (hd i k).1).symm
    obtain ⟨φ, ha, _⟩ := glue K u (fun _ => 1) rel (fun j => isEmptyElim j)
    exact ⟨φ, ha⟩

lemma middle_critical_model {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
    {f : M → ℝ} (hf : SelfIndexingMorse f) {p : M} (h : f p = 2)
    (hd : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f p = 0) :
    ∃ e : OpenPartialHomeomorph M E4, p ∈ e.source ∧ e p = 0 ∧
      ∀ x ∈ e.source, f x = 2 ↔
        (e x 0)^2 + (e x 1)^2 = (e x 2)^2 + (e x 3)^2 := by
  obtain ⟨k,e,_,hp,he,form⟩ := hf.2 p hd
  have hk := form p hp
  rw [h, he] at hk
  have kv : k.val = 2 := by
    simp at hk
    exact_mod_cast hk.symm
  refine ⟨e, hp, he, ?_⟩
  intro x hx
  rw [form x hx, kv]
  norm_num [Fin.sum_univ_succ]
  change -(e x 0)^2 + (-(e x 1)^2 + ((e x 2)^2 + (e x 3)^2)) = 0 ↔ _
  constructor <;> intro hy <;> linarith only [hy]

/- The singular level itself supplies a compactification. At a missing point
the two pairs of coordinates have equal squared radii, giving a torus link. -/
lemma level_cones {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E4 M] {f : M → ℝ} (hf : SelfIndexingMorse f)
    (hfin : {p : {x : M // f x = 2} |
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f p.val = 0}.Finite) :
    let C := {x : M // f x = 2}
    CompactSpace C ∧ ∃ j : ↥(middleLevel f) → C,
      Topology.IsOpenEmbedding j ∧ ((Set.range j)ᶜ).Finite ∧
      ∀ p ∉ Set.range j, ∃ (V : Set C) (_ : IsOpen V) (h : p ∈ V)
      (W : Set E4) (_ : IsOpen W)
      (e : V ≃ₜ {q : W // (q.val 0)^2 + (q.val 1)^2 = (q.val 2)^2 + (q.val 3)^2}),
      (e ⟨p, h⟩).val.val = 0 := by
  intro C
  let j : ↥(middleLevel f) → C := fun y => ⟨y.val, y.property.1⟩
  have eq : (Set.range j)ᶜ = {p : C | mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f p.val = 0} := by
    ext p
    constructor
    · intro hp
      by_contra h
      exact hp ⟨⟨p.val, p.property, h⟩, rfl⟩
    · intro hp
      rintro ⟨y, rfl⟩
      exact y.property.2 hp
  have hc : IsClosed {x : M | f x = 2} := isClosed_eq hf.1.continuous continuous_const
  have ht : ((Set.range j)ᶜ).Finite := eq.symm ▸ hfin
  refine ⟨isCompact_iff_compactSpace.mp hc.isCompact, j, ⟨?_, isClosed_compl_iff.mp ht.isClosed⟩, ht, ?_⟩
  · exact (Topology.IsEmbedding.subtypeVal (p := fun x : M => f x = 2)).of_comp_iff.mp
      (Topology.IsEmbedding.subtypeVal (p := fun x : M => x ∈ middleLevel f))
  intro p hp
  have hcrit : p ∈ (Set.range j)ᶜ := hp
  rw [eq] at hcrit
  obtain ⟨e, hsource, he, heq⟩ := middle_critical_model hf p.property hcrit
  let V : Set C := {q | q.val ∈ e.source}
  let swap : V ≃ₜ {q : e.source // f q.val = 2} :=
    { toFun := fun q => ⟨⟨q.val.val, q.property⟩, q.val.property⟩
      invFun := fun q => ⟨⟨q.val.val, q.property⟩, q.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  let e' := e.toHomeomorphSourceTarget.subtype
    (p := fun q => f q.val = 2)
    (q := fun q => (q.val 0)^2 + (q.val 1)^2 = (q.val 2)^2 + (q.val 3)^2)
    (fun q => heq q.val q.property)
  exact ⟨V, e.open_source.preimage continuous_subtype_val, hsource,
    e.target, e.open_target, swap.trans e', he⟩

section

variable {X : Type} [TopologicalSpace X]

lemma support_sum {K : Set X} (hK : IsCompact K) {w : Chain X 3}
    (hw : ∀ τ, w τ ≠ 0 → ∃ t, τ t ∈ K) (c : Chain X 3) (hc : IsLocallyFinite c) :
    Summable (fun τ => c τ * w τ) := by
  apply summable_of_hasFiniteSupport
  apply (hc K hK).subset
  intro τ h
  exact ⟨left_ne_zero_of_mul h, hw τ (right_ne_zero_of_mul h)⟩

/- Regroup by the i-th face. Local finiteness is used only over the
compact support of the cochain, so the bounding chain need not be summable. -/
lemma face_integral {K : Set X} (hK : IsCompact K) {w : Chain X 3}
    (hw : ∀ τ, w τ ≠ 0 → ∃ t, τ t ∈ K) (b : Chain X 4) (hb : IsLocallyFinite b)
    (i : Fin 5) :
    Summable (fun τ : Simplex X 3 =>
        (∑' σ : {σ : Simplex X 4 // face σ i = τ}, b σ.val) * w τ) ∧
    (∑' τ : Simplex X 3, (∑' σ : {σ : Simplex X 4 // face σ i = τ}, b σ.val) * w τ) =
      ∑' σ, b σ * w (face σ i) := by
  let g : Simplex X 4 → Simplex X 3 := fun σ => face σ i
  let f (σ : Simplex X 4) := b σ * w (g σ)
  have h : Summable f := by
    apply summable_of_hasFiniteSupport
    apply (hb K hK).subset
    intro σ h
    obtain ⟨t, ht⟩ := hw (g σ) (right_ne_zero_of_mul h)
    exact ⟨left_ne_zero_of_mul h, stdSimplex.map i.succAbove t, ht⟩
  have hs := (Equiv.sigmaFiberEquiv g).summable_iff.mpr h
  have he (τ : Simplex X 3) :
      (∑' σ : {σ : Simplex X 4 // face σ i = τ}, b σ.val) * w τ =
      ∑' σ : {σ // g σ = τ}, (f ∘ (Equiv.sigmaFiberEquiv g)) ⟨τ, σ⟩ := by
    rw [← tsum_mul_right]
    apply tsum_congr
    intro σ
    change b σ.val * w τ = b σ.val * w (g σ.val)
    rw [show g σ.val = τ from σ.property]
  refine ⟨hs.sigma.congr fun τ => (he τ).symm, ?_⟩
  exact (tsum_congr he).trans (hs.tsum_sigma.symm.trans ((Equiv.sigmaFiberEquiv g).tsum_eq f))

end

section

variable {X : Type} [TopologicalSpace X]

lemma stokes {K : Set X} (hK : IsCompact K) {w : Chain X 3}
    (hw : ∀ τ, w τ ≠ 0 → ∃ t, τ t ∈ K)
    (coc : ∀ σ : Simplex X 4, ∑ i : Fin 5, (-1 : ℝ)^i.val * w (face σ i) = 0)
    {c : Chain X 3} (hc : IsBoundary c) : (∑' τ, c τ * w τ) = 0 := by
  obtain ⟨b, hb, rfl⟩ := hc
  let f (i : Fin 5) (τ : Simplex X 3) :=
    (-1 : ℝ)^i.val * ((∑' σ : {σ : Simplex X 4 // face σ i = τ}, b σ.val) * w τ)
  let g (i : Fin 5) (σ : Simplex X 4) :=
    (-1 : ℝ)^i.val * (b σ * w (face σ i))
  have hf (i : Fin 5) : Summable (f i) := (face_integral hK hw b hb i).1.mul_left _
  have hg (i : Fin 5) : Summable (g i) := by
    apply Summable.mul_left
    apply summable_of_hasFiniteSupport
    apply (hb K hK).subset
    intro σ h
    obtain ⟨t, ht⟩ := hw (face σ i) (right_ne_zero_of_mul h)
    exact ⟨left_ne_zero_of_mul h, stdSimplex.map i.succAbove t, ht⟩
  calc
    _ = ∑' τ, ∑ i, f i τ := by
      apply tsum_congr
      intro τ
      simp only [boundary, Finset.sum_mul, mul_assoc, f]
    _ = ∑ i, ∑' τ, f i τ := Summable.tsum_finsetSum (fun i _ => hf i)
    _ = ∑ i, ∑' σ, g i σ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold f g
      rw [tsum_mul_left, tsum_mul_left, (face_integral hK hw b hb i).2]
    _ = ∑' σ, ∑ i, g i σ := (Summable.tsum_finsetSum (fun i _ => hg i)).symm
    _ = ∑' _σ : Simplex X 4, (0 : ℝ) := by
      apply tsum_congr
      intro σ
      calc
        _ = b σ * ∑ i : Fin 5, (-1 : ℝ)^i.val * w (face σ i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
        _ = 0 := by rw [coc, mul_zero]
    _ = 0 := tsum_zero

lemma norm_bound {K : Set X} (hK : IsCompact K) {w : Chain X 3}
    (hw : ∀ τ, w τ ≠ 0 → ∃ t, τ t ∈ K)
    (coc : ∀ σ : Simplex X 4, ∑ i : Fin 5, (-1 : ℝ)^i.val * w (face σ i) = 0)
    (unit : ∀ τ, |w τ| ≤ 1)
    {z c : Chain X 3} (hz : IsLocallyFinite z) (hc : IsLocallyFinite c)
    (h : IsBoundary (c - z)) :
    ENNReal.ofReal |∑' τ, z τ * w τ| ≤ ∑' τ, ENNReal.ofReal |c τ| := by
  have he := stokes hK hw coc h
  simp only [Pi.sub_apply, sub_mul] at he
  rw [(support_sum hK hw _ hc).tsum_sub (support_sum hK hw _ hz), sub_eq_zero] at he
  rw [← he, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun τ => ?_)
  rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg _) (unit _))

end

/- Each integral generator is an integer multiple of the other modulo a
boundary. A nonzero pairing therefore cannot shrink on changing generator. -/
lemma orientation_bound {X : Type} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {w : Chain X 3}
    (hw : ∀ τ, w τ ≠ 0 → ∃ t, τ t ∈ K)
    (coc : ∀ σ : Simplex X 4, ∑ i : Fin 5, (-1 : ℝ)^i.val * w (face σ i) = 0)
    {z z' : Chain X 3} (hz : IsFundamental z) (hz' : IsFundamental z')
    (hne : 0 < |∑' τ, z τ * w τ|) :
    |∑' τ, z τ * w τ| ≤ |∑' τ, z' τ * w τ| := by
  have mul (x y : Chain X 3) (h : IsFundamental x) (h' : IsFundamental y) :
      ∃ k : ℤ, (∑' τ, y τ * w τ) = (k : ℝ) * ∑' τ, x τ * w τ := by
    obtain ⟨k, hk⟩ := h.2.2 y h'.1
    have he := stokes hK hw coc hk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc] at he
    rw [(support_sum hK hw _ h'.1.1).tsum_sub
      ((support_sum hK hw _ h.1.1).mul_left _), sub_eq_zero, tsum_mul_left] at he
    exact ⟨k, he⟩
  obtain ⟨k, hk⟩ := mul z z' hz hz'
  obtain ⟨l, hl⟩ := mul z' z hz' hz
  have nk : k ≠ 0 := by
    intro h
    rw [hl, hk, h] at hne
    simp at hne
  rw [hk, abs_mul]
  have h1 : 1 ≤ |(k : ℝ)| := by
    have hk1 : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr nk; omega
    exact_mod_cast hk1
  exact le_mul_of_one_le_left (abs_nonneg _) h1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_69819.main := by
  intro h1 h2 h3 h4
  let T := ((Fin 4 → ℝ) ⧸ (AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))))
  obtain ⟨ht, hn, hk⟩ := torus_basics
  obtain ⟨e⟩ := torus_cover
  obtain ⟨a, ha, hz, f, hf, z, c, hfund, hlf, hbd, hs⟩ := h1
  refine ⟨T, inferInstance, ht, inferInstance, hk, hn, a, ha, hz, ?_, ?_⟩
  · obtain ⟨δ, hδ, gap⟩ := h4
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) ?_
    unfold hyperbolicVolume₃
    refine le_iInf fun g => le_iInf fun hg => ?_
    let C := {x : T // g x = 2}
    obtain ⟨yc, ⟨ya⟩, hcrit, p, ⟨eqv⟩⟩ := h2 T 0 g hg
    obtain ⟨cc, j, hj, hfin, hcone⟩ := level_cones hg hcrit
    have hnz : simplicialVolume₃ (middleLevel g) ≠ 0 := fun h =>
      graph_obstruction (eqv.trans e) (h3 _ C j hj hfin hcone h p)
    unfold simplicialVolume₃
    refine le_iInf fun w => le_iInf fun hw => ?_
    obtain ⟨w₀, hw₀, K, u, hK, hu, coc, unit, val⟩ := gap _ C j hj hfin hcone hnz ⟨w, hw⟩
    have lower := val.trans (orientation_bound hK hu coc hw₀ hw (hδ.trans_le val))
    refine le_iInf fun r => le_iInf fun hr => ?_
    exact (ENNReal.ofReal_le_ofReal lower).trans (norm_bound hK hu coc unit hw.1.1 hr.1 hr.2)
  · unfold hyperbolicVolume₃
    refine lt_of_le_of_lt (iInf_le_of_le f (iInf_le _ hf)) ?_
    unfold simplicialVolume₃
    refine lt_of_le_of_lt (iInf_le_of_le z (iInf_le_of_le hfund
      (iInf_le_of_le c (iInf_le _ ⟨hlf, hbd⟩)))) ?_
    exact hs.tsum_ofReal_lt_top

end OMA.R_mo_69819_R1
