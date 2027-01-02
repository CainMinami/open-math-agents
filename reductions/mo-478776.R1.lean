import OMAStatements.S_mo_478776

-- Reduction mo-478776.R1 of Finiteness of non-orientable 3-manifolds with the same orientable two-fold cover
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_478776_R1

open OMA.S_mo_478776 Topology CategoryTheory

universe u v

/- The cutting approach follows Moishe Kohan on MathOverflow 478776 and
@Cameron-Lyons in board notes 3290279 to 3290281. The argument here uses
all free involutions. It never needs a comparison of orientation characters.

H1 asks for bounded equivariant cutting, without classifying any actions.
Think of the Y i as cut spaces, S i as their spherical boundaries, c as
component labels and p as the regluing map. The two preimages of a seam
point are interchanged by v. The map k gives collars. To obtain the Boolean
coloring, cut along both ends of a small product neighborhood of each
sphere, retaining its middle cylinder as a separate piece of the other
color. This works even for an involution exchanging the ends.

A route to H1 starts with Dunwoody, An Equivariant Sphere Theorem, Thm 4.1.
For a minimal system, in the dual graph a moved three-sphere vertex could
only meet its mate or itself. An edge to any other vertex and its translate
would form a removable forest. With more than two vertices, each fixed
three-sphere vertex needs a parallel pair to a fixed neighbor, since a
single fixed edge or a forest to exchanged neighbors could be removed.
Each pair consumes cycle rank and accounts for at most two such vertices.
Prime decomposition controls the other vertices and the cycle rank. -/
def H1 : Prop :=
  let S₂ := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  ∀ M : TopCat.{0}, IsManifold3 M → IsOrientable M → HasIncompressibleTorusBoundary M →
  ∃ (k : ℕ) (Y : Fin k → TopCat.{0}) (S : ∀ i, Set (Y i)),
    (∀ i, T2Space (Y i) ∧ CompactSpace (Y i) ∧
      (∃ n : ℕ, Nonempty (↥(S i) ≃ₜ Fin n × S₂)) ∧
      (∀ e : Y i ≃ₜ Y i, ∀ x, x ∈ S i ↔ e x ∈ S i) ∧
      ∃ (m : ℕ) (c : C(Y i, Fin m)), ∀ j,
        let K := TopCat.of (c ⁻¹' {j})
        IsManifold3 K ∧ IsOrientable K ∧
        (∀ b : manifoldBoundary K, Nonempty (↥(connectedComponent b) ≃ₜ S₂) ∨
          Nonempty (↥(connectedComponent b) ≃ₜ Circle × Circle)) ∧
        ∀ x : K, ¬ Nonempty (FundamentalGroup K x ≃* Multiplicative ℤ) ∧
          ∀ (A B : Type) [Group A] [Group B],
            Nonempty (FundamentalGroup K x ≃* Monoid.Coprod A B) → Subsingleton A ∨ Subsingleton B) ∧
    ∀ t : M ≃ₜ M, (∀ x, t (t x) = x) → (∀ x, t x ≠ x) →
      ∃ (i : Fin k) (p : C(Y i, M)) (a : Y i ≃ₜ Y i) (v : ↥(S i) ≃ₜ ↥(S i)),
        IsQuotientMap p ∧ (∀ x, a (a x) = x) ∧ (∀ x, p (a x) = t (p x)) ∧
        (∃ l : C(Y i, Bool), (∀ x, l (a x) = l x) ∧ ∀ z : S i, l (v z) = !(l z)) ∧
        (∃ k : C(↥(S i) × unitInterval, Y i), Function.Injective k ∧
          (∀ z, k (z, 0) = z.val) ∧ IsOpen (k '' {p | p.2 ≠ 1}) ∧
          ∀ z w : S i, a z = w.val → ∀ r, a (k (z, r)) = k (w, r)) ∧
        ∀ x y, p y = p x ↔ y = x ∨ ∃ z : S i, x = z.val ∧ y = (v z).val

/- H2 is local. Spherical punctures are allowed, while the group condition
excludes nontrivial free products and the infinite cyclic group. A possible
route caps exchanged boundary spheres in pairs and invariant ones by cones.
The latter can introduce isolated fixed points. For the capped case with
incompressible tori see Flapan, Topology Appl. 24 (1986), Thms 1 and 2. -/
def H2 : Prop :=
  let S₂ := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  ∀ K : TopCat.{0}, (IsManifold3 K ∧ IsOrientable K ∧
  (∀ b : manifoldBoundary K, Nonempty (↥(connectedComponent b) ≃ₜ S₂) ∨
    Nonempty (↥(connectedComponent b) ≃ₜ Circle × Circle)) ∧
  ∀ x : K, ¬ Nonempty (FundamentalGroup K x ≃* Multiplicative ℤ) ∧
    ∀ (A B : Type) [Group A] [Group B],
      Nonempty (FundamentalGroup K x ≃* Monoid.Coprod A B) → Subsingleton A ∨ Subsingleton B) →
    ∃ D : Set (K ≃ₜ K), D.Finite ∧ ∀ a : K ≃ₜ K,
      (∀ x, a (a x) = x) → (∀ x, a x ≠ x) →
      ∃ b ∈ D, ∃ e : K ≃ₜ K, ∀ x, e (a x) = b (e x)

/- H3 concerns just one standard two-sphere, either unmarked or with a
free involution. Homeomorphisms commuting with s have finitely many
equivariant isotopy classes. In the free case one can study isotopies
on the projective plane and their two lifts. -/
def H3 : Prop :=
  let S := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  ∀ s : S ≃ₜ S, (∀ z, s (s z) = z) → ((∀ z, s z = z) ∨ (∀ z, s z ≠ z)) →
  ∃ (m : ℕ) (d : (S ≃ₜ S) → Fin m), ∀ g h : S ≃ₜ S,
    (∀ z, g (s z) = s (g z)) → (∀ z, h (s z) = s (h z)) → d g = d h →
    ∃ F : C(S × unitInterval, S), (∀ z, F (g z, 0) = h z) ∧ (∀ z, F (z, 1) = z) ∧
      (∀ r, Function.Bijective (fun z => F (z, r))) ∧ ∀ z r, F (s z, r) = s (F (z, r))

-- Transport the entire base predicate, including homology of the collapsed boundary.
lemma bd_map {X : TopCat.{v}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (x : X) (hx : x ∈ manifoldBoundary X) :
    e x ∈ manifoldBoundary Y := by
  rintro ⟨a, ha⟩
  exact hx ⟨e.toOpenPartialHomeomorph.trans a, Set.mem_univ x, ha⟩

lemma ori_map {X Y : TopCat.{u}} (e : X ≃ₜ Y) (h : IsOrientable X) :
    IsOrientable Y := by
  have hb (x : X) : x ∈ manifoldBoundary X ↔ e x ∈ manifoldBoundary Y :=
    ⟨bd_map e x, fun hy => by simpa using bd_map e.symm (e x) hy⟩
  let b : BoundaryQuotient X ≃ₜ BoundaryQuotient Y :=
    Homeomorph.Quot.congr e (fun x y => and_congr (hb x) (hb y))
  let F := (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} 3).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let i : TopCat.of (BoundaryQuotient X) ≅ TopCat.of (BoundaryQuotient Y) :=
    TopCat.isoOfHomeo b
  obtain ⟨o⟩ := h
  exact ⟨(F.mapIso i.symm).trans o⟩

lemma base_map {M X Y : TopCat.{u}} (e : X ≃ₜ Y) (h : IsNonorientableBaseOf M X) :
    IsNonorientableBaseOf M Y := by
  rcases h with ⟨⟨ht, hc, hk, hn, ⟨ha⟩⟩, ho, p, hp, htwo⟩
  refine ⟨⟨e.t2Space, e.symm.secondCountableTopology, e.compactSpace,
    e.connectedSpace_iff.mp hn, ⟨e.chartedSpace⟩⟩, fun hy => ho (ori_map e.symm hy),
    ⟨e ∘ p, e.continuous.comp p.continuous⟩, hp.homeomorph_comp e, ?_⟩
  intro y
  change Nonempty (↥((e ∘ p) ⁻¹' {y}) ≃ Fin 2)
  have he : (e ∘ p) ⁻¹' {y} = p ⁻¹' {e.symm y} := by
    ext z
    exact e.toEquiv.eq_symm_apply.symm
  rw [he]
  exact htwo (e.symm y)


-- A continuous open map with two points per fiber admits continuous sheet exchange.
lemma twin {M : Type v} {X : Type u} (p : M → X)
    (h : ∀ n : X, Nonempty (↥(p ⁻¹' {n}) ≃ Fin 2)) (x : M) :
    ∃! y : M, p y = p x ∧ y ≠ x := by
  obtain ⟨e⟩ := h (p x)
  let a : ↥(p ⁻¹' {p x}) := ⟨x, rfl⟩
  obtain ⟨b, hb, uniq⟩ : ∃! b : Fin 2, b ≠ e a := by
    generalize e a = i
    unfold ExistsUnique
    fin_cases i <;> decide
  refine ⟨(e.symm b).val, ⟨(e.symm b).property, ?_⟩, ?_⟩
  · intro he
    exact hb ((e.symm_apply_eq).mp (Subtype.ext he))
  · rintro y ⟨he, hn⟩
    let c : ↥(p ⁻¹' {p x}) := ⟨y, he⟩
    have eq : e c = b := uniq (e c) (fun hh => hn (congrArg Subtype.val (e.injective hh)))
    exact congrArg Subtype.val (e.eq_symm_apply.mpr eq)


lemma exchange {M : Type v} {X : Type u} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (p : M → X) (hc₀ : Continuous p) (hp : IsOpenMap p)
    (h : ∀ n : X, Nonempty (↥(p ⁻¹' {n}) ≃ Fin 2)) :
    ∃ t : M ≃ₜ M, (∀ x, t (t x) = x) ∧ (∀ x, t x ≠ x) ∧
      ∀ x y, p y = p x ↔ y = x ∨ y = t x := by
  choose t ht hu using fun x => (show ∃ y, (p y = p x ∧ y ≠ x) ∧ ∀ z, (p z = p x ∧ z ≠ x) → z = y from twin p h x)
  have hs (x : M) : t (t x) = x := (hu (t x) x ⟨(ht x).1.symm, (ht x).2.symm⟩).symm
  have hc : Continuous t := by
    rw [continuous_def]
    intro s hs'
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro x hx
    obtain ⟨u, v, ou, ov, hxu, hxv, huv⟩ := t2_separation (ht x).2.symm
    refine ⟨u ∩ p ⁻¹' (p '' (v ∩ s)), ?_, ou.inter ((hp _ (ov.inter hs')).preimage hc₀), hxu,
      t x, ⟨hxv, hx⟩, (ht x).1⟩
    rintro z ⟨hzu, y, ⟨hyv, hys⟩, he⟩
    have hy := hu z y ⟨he, fun h' => Set.disjoint_left.mp huv (h' ▸ hzu) hyv⟩
    change t z ∈ s
    rwa [← hy]
  refine ⟨⟨⟨t, t, hs, hs⟩, hc, hc⟩, hs, fun x => (ht x).2, ?_⟩
  intro x y
  constructor
  · intro he
    by_cases e : y = x
    · exact .inl e
    · exact .inr (hu x y ⟨he, e⟩)
  · rintro (rfl | rfl)
    · rfl
    · exact (ht x).1


lemma descend {U V : Type v} {X Y : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace X] [TopologicalSpace Y] (p : C(U, X)) (q : C(V, Y))
    (hp : IsQuotientMap p) (hq : IsQuotientMap q) (e : U ≃ₜ V)
    (he : ∀ x y, p x = p y ↔ q (e x) = q (e y)) : Nonempty (X ≃ₜ Y) := by
  exact ⟨(hp.homeomorph.symm.trans (Homeomorph.Quotient.congr e he)).trans hq.homeomorph⟩

-- Finite labels may have repetitions, and some need not be realized.
lemma finite_labels {α β : Type*} [Finite β] (P : α → Prop) (L : β → α → Prop)
    (R : α → α → Prop) (exists_label : ∀ x, P x → ∃ i, L i x)
    (same : ∀ x y i, P x → P y → L i x → L i y → R x y) :
    ∃ D : Set α, D.Finite ∧ (∀ y ∈ D, P y) ∧ ∀ x, P x → ∃ y ∈ D, R x y := by
  let B := {i : β // ∃ x, P x ∧ L i x}
  choose f hf hl using fun i : B => i.property
  refine ⟨Set.range f, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hf i
  · intro x hx
    obtain ⟨i, hi⟩ := exists_label x hx
    let j : B := ⟨i, x, hx, hi⟩
    exact ⟨f j, ⟨j, rfl⟩, same x (f j) i hx (hf j) hi (hl j)⟩

lemma list_of_finite {M : TopCat.{u}}
    (hf : Set.Finite {a : Set TopCat.{u} | ∃ X, IsNonorientableBaseOf M X ∧
      a = {Y : TopCat.{u} | Nonempty (Y ≃ₜ X)}}) :
    ∃ (k : ℕ) (N : Fin k → TopCat.{u}),
      (∀ i j, Nonempty (N i ≃ₜ N j) → i = j) ∧
      ∀ X : TopCat.{u}, IsNonorientableBaseOf M X ↔ ∃ i, Nonempty (X ≃ₜ N i) := by
  let A := {a : Set TopCat.{u} // ∃ X, IsNonorientableBaseOf M X ∧
    a = {Y : TopCat.{u} | Nonempty (Y ≃ₜ X)}}
  have : Finite A := hf.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  choose N hN he using fun i : Fin k => (e.symm i).property
  refine ⟨k, N, ?_, ?_⟩
  · rintro i j ⟨g⟩
    apply e.symm.injective
    apply Subtype.ext
    rw [he i, he j]
    exact Set.ext fun _ => ⟨fun ⟨f⟩ => ⟨f.trans g⟩, fun ⟨f⟩ => ⟨f.trans g.symm⟩⟩
  · intro X
    constructor
    · intro h
      let a : A := ⟨{Y : TopCat.{u} | Nonempty (Y ≃ₜ X)}, X, h, rfl⟩
      refine ⟨e a, ?_⟩
      change X ∈ {Y : TopCat.{u} | Nonempty (Y ≃ₜ N (e a))}
      rw [← he, e.symm_apply_apply]
      exact ⟨Homeomorph.refl X⟩
    · rintro ⟨i, ⟨g⟩⟩
      exact base_map g.symm (hN i)

lemma finite_labels_forget {α β : Type*} [Finite β] (P : α → Prop) (L : β → α → Prop)
    (R : α → α → Prop) (exists_label : ∀ x, P x → ∃ i, L i x)
    (same : ∀ x y i, P x → P y → L i x → L i y → R x y) :
    ∃ D : Set α, D.Finite ∧ ∀ x, P x → ∃ y ∈ D, R x y := by
  obtain ⟨D, hD, _, h⟩ := finite_labels P L R exists_label same
  exact ⟨D, hD, h⟩

-- Assemble homeomorphisms on finitely many clopen components.
lemma piece_map {Y : Type u} [TopologicalSpace Y] {m : ℕ} (c : C(Y, Fin m))
    (hc : ∀ i, ConnectedSpace (↥(c ⁻¹' {i}))) (a : Y ≃ₜ Y) :
    ∃ σ : Fin m → Fin m, ∀ x, c (a x) = σ (c x) := by
  have hn (i : Fin m) : Nonempty (↥(c ⁻¹' {i})) := (hc i).toNonempty
  let f (i : Fin m) := Classical.choice (hn i)
  refine ⟨fun i => c (a (f i).val), fun x => ?_⟩
  let g : ↥(c ⁻¹' {c x}) → Fin m := fun z => c (a z.val)
  have hg : Continuous g := c.continuous.comp (a.continuous.comp continuous_subtype_val)
  exact (hc (c x)).toPreconnectedSpace.constant hg (x := ⟨x, rfl⟩) (y := f (c x))

lemma join_pieces {Y : Type u} [TopologicalSpace Y] {m : ℕ} (c : C(Y, Fin m))
    (f : ∀ i, ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i})) :
    ∃ e : Y ≃ₜ Y, ∀ i (x : ↥(c ⁻¹' {i})), e x = (f i x).val := by
  let F (g : ∀ i, ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i})) (x : Y) := (g (c x) ⟨x, rfl⟩).val
  have eq (g : ∀ i, ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i})) (i) (x : ↥(c ⁻¹' {i})) :
      F g x = (g i x).val := by
    rcases x with ⟨x, h⟩
    change c x = i at h
    subst i
    rfl
  have co (g : ∀ i, ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i})) : Continuous (F g) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ho : IsOpen (c ⁻¹' {c x}) := (isOpen_discrete _).preimage c.continuous
    apply (ho.continuousOn_iff.mp _ (show x ∈ c ⁻¹' {c x} from rfl))
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (c ⁻¹' {c x}).domRestrict (F g) = Subtype.val ∘ g (c x) :=
      funext (eq g (c x))
    rw [he]
    exact continuous_subtype_val.comp (g _).continuous
  let h := fun i => (f i).symm
  refine ⟨⟨⟨F f, F h, ?_, ?_⟩, co f, co h⟩, eq f⟩
  · intro x
    exact (eq h (c x) (f (c x) ⟨x, rfl⟩)).trans
      (congrArg Subtype.val ((f (c x)).symm_apply_apply _))
  · intro x
    exact (eq f (c x) (h (c x) ⟨x, rfl⟩)).trans
      (congrArg Subtype.val ((f (c x)).apply_symm_apply _))

-- On a pair of exchanged pieces choose the identity on the smaller label.
-- Equivariance then forces the homeomorphism on the partner.
lemma combine_actions {Y : Type u} [TopologicalSpace Y] {m : ℕ} (c : C(Y, Fin m))
    (a b : Y ≃ₜ Y) (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
    (σ : Fin m → Fin m) (pa : ∀ x, c (a x) = σ (c x)) (pb : ∀ x, c (b x) = σ (c x))
    (fixed : ∀ i, σ i = i → ∃ f : ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i}),
      ∀ x y : ↥(c ⁻¹' {i}), a x = y.val → b (f x) = (f y).val) :
    ∃ e : Y ≃ₜ Y, ∀ x, e (a x) = b (e x) := by
  have hba (x) : c (b (a x)) = c x := by rw [pb, ← pa, ha]
  have local_maps (i) : ∃ f : ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i}),
      (σ i = i → ∀ x y : ↥(c ⁻¹' {i}), a x = y.val → b (f x) = (f y).val) ∧
      (i < σ i → ∀ x, (f x).val = x.val) ∧
      (σ i < i → ∀ x, (f x).val = b (a x)) := by
    rcases lt_trichotomy i (σ i) with h | h | h
    · exact ⟨Homeomorph.refl _, fun eq => (h.ne' eq).elim, fun _ _ => rfl,
        fun h' => (h.not_gt h').elim⟩
    · obtain ⟨f,hf⟩ := fixed i h.symm
      exact ⟨f, fun _ => hf, fun l => (l.ne h).elim, fun l => (l.ne' h).elim⟩
    · let f : ↥(c ⁻¹' {i}) ≃ₜ ↥(c ⁻¹' {i}) :=
        (a.trans b).subtype (fun x => show c x = i ↔ c (b (a x)) = i by rw [hba])
      exact ⟨f, fun eq => (h.ne eq).elim, fun h' => (h.not_gt h').elim, fun _ _ => rfl⟩
  choose f hf using local_maps
  obtain ⟨e,he⟩ := join_pieces c f
  have lo (x) (h : c x < c (a x)) : e x = x := by
    exact (he (c x) ⟨x, rfl⟩).trans ((hf (c x)).2.1 (by rwa [pa] at h) _)
  have hi (x) (h : c (a x) < c x) : e x = b (a x) := by
    exact (he (c x) ⟨x, rfl⟩).trans ((hf (c x)).2.2 (by rwa [pa] at h) _)
  refine ⟨e, fun x => ?_⟩
  rcases lt_trichotomy (c x) (c (a x)) with lt | eq | gt
  · rw [lo x lt, hi (a x) (by rwa [ha]), ha]
  · have h := (hf (c x)).1 ((pa x).symm.trans eq.symm)
      ⟨x, rfl⟩ ⟨a x, eq.symm⟩ rfl
    exact (he _ ⟨a x, eq.symm⟩).trans (h.symm.trans
      (congrArg b (he (c x) ⟨x, rfl⟩).symm))
  · rw [hi x gt, lo (a x) (by rwa [ha]), hb]

-- Record the permutation and a local class only at each fixed component.
lemma finite_on_pieces {Y : Type u} [TopologicalSpace Y] {m : ℕ} (c : C(Y, Fin m))
    (hc : ∀ i, ConnectedSpace (↥(c ⁻¹' {i})))
    (loc : ∀ i, let K := ↥(c ⁻¹' {i})
      ∃ D : Set (K ≃ₜ K), D.Finite ∧ ∀ a : K ≃ₜ K,
        (∀ x, a (a x) = x) → (∀ x, a x ≠ x) →
        ∃ b ∈ D, ∃ e : K ≃ₜ K, ∀ x, e (a x) = b (e x)) :
    ∃ D : Set (Y ≃ₜ Y), D.Finite ∧
      (∀ b ∈ D, (∀ x, b (b x) = x) ∧ ∀ x, b x ≠ x) ∧
      ∀ a : Y ≃ₜ Y, ((∀ x, a (a x) = x) ∧ ∀ x, a x ≠ x) →
        ∃ b ∈ D, ∃ e : Y ≃ₜ Y, ∀ x, e (a x) = b (e x) := by
  let K (i : Fin m) := ↥(c ⁻¹' {i})
  dsimp only at loc
  choose D hD hloc using loc
  have : ∀ i, Finite ↥(D i) := fun i => (hD i).to_subtype
  let Label := (Fin m → Fin m) × (∀ i, Option ↥(D i))
  let marks (i : Fin m) (a : Y ≃ₜ Y) (d : Option ↥(D i)) :=
    ∃ b : D i, d = some b ∧ ∃ e : K i ≃ₜ K i,
      ∀ x : K i, a (e x) = (e (b.val x)).val
  let L (l : Label) (a : Y ≃ₜ Y) := (∀ x, c (a x) = l.1 (c x)) ∧
    ∀ i, l.1 i = i → marks i a (l.2 i)
  apply finite_labels _ L
  · rintro a ⟨ha, na⟩
    obtain ⟨σ, pa⟩ := piece_map c hc a
    have choose_mark (i : Fin m) : ∃ d, σ i = i → marks i a d := by
      by_cases hi : σ i = i
      · have keep (x : Y) (hx : c x = i) : c (a x) = i := by rw [pa, hx, hi]
        let t : K i ≃ₜ K i := a.subtype (fun x => show c x = i ↔ c (a x) = i from
          ⟨keep x, fun h => by simpa only [ha] using keep (a x) h⟩)
        obtain ⟨b, hb, e, he⟩ := hloc i t (fun x => Subtype.ext (ha x))
          (fun x h => na x (congrArg Subtype.val h))
        refine ⟨some ⟨b, hb⟩, fun _ => ⟨⟨b, hb⟩, rfl, e.symm, fun x => ?_⟩⟩
        have hx := he (e.symm x)
        rw [e.apply_symm_apply] at hx
        exact congrArg Subtype.val (e.toEquiv.eq_symm_apply.mpr hx)
      · exact ⟨none, fun he => (hi he).elim⟩
    choose d hd using choose_mark
    exact ⟨(σ, d), pa, hd⟩
  · rintro a b l ha hb ⟨pa, qa⟩ ⟨pb, qb⟩
    apply combine_actions c a b ha.1 hb.1 l.1 pa pb
    intro i hi
    obtain ⟨r, hr, f, hf⟩ := qa i hi
    obtain ⟨s, hs, g, hg⟩ := qb i hi
    have h : r = s := Option.some.inj (hr.symm.trans hs)
    subst s
    refine ⟨f.symm.trans g, ?_⟩
    intro x y hxy
    have h := hf (f.symm x)
    rw [f.apply_symm_apply, hxy] at h
    have hy : f.symm y = r.val (f.symm x) := f.symm_apply_eq.mpr (Subtype.ext h)
    change b (g (f.symm x)) = (g (f.symm y)).val
    rw [hg, hy]

-- Two pairings respecting the same coloring are conjugate on the boundary.
-- On one color use the identity, on the other the composite of the pairings.
lemma finite_colors {Y : Type u} [TopologicalSpace Y] {m : ℕ} (c : C(Y, Fin m))
    (hc : ∀ i, ConnectedSpace (↥(c ⁻¹' {i}))) : Finite C(Y, Bool) := by
  have hn (i : Fin m) : Nonempty (↥(c ⁻¹' {i})) := (hc i).toNonempty
  let f (i : Fin m) := Classical.choice (hn i)
  let F (a : Fin m → Bool) : C(Y, Bool) :=
    ⟨a ∘ c, continuous_of_discreteTopology.comp c.continuous⟩
  apply Finite.of_surjective F
  intro l
  refine ⟨fun i => l (f i).val, ?_⟩
  ext x
  let g : ↥(c ⁻¹' {c x}) → Bool := fun z => l z.val
  have hg : Continuous g := l.continuous.comp continuous_subtype_val
  exact (hc (c x)).toPreconnectedSpace.constant hg (x := f (c x)) (y := ⟨x, rfl⟩)

lemma switch_map {X : Type u} [TopologicalSpace X] (l : C(X, Bool)) (f : X ≃ₜ X) :
    Continuous (fun x => if l x then f x else x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ho : IsOpen (l ⁻¹' {l x}) := (isOpen_discrete _).preimage l.continuous
  apply (ho.continuousOn_iff.mp _ (show x ∈ l ⁻¹' {l x} from rfl))
  cases h : l x with
  | true =>
    refine f.continuous.continuousOn.congr ?_
    intro y hy
    change l y = true at hy
    simp [hy]
  | false =>
    refine continuous_id.continuousOn.congr ?_
    intro y hy
    change l y = false at hy
    simp [hy]

lemma compare_matchings {X : Type u} [TopologicalSpace X] (l : C(X, Bool))
    (s v w : X ≃ₜ X) (ls : ∀ x, l (s x) = l x)
    (hv : ∀ x, v (v x) = x) (hw : ∀ x, w (w x) = x)
    (cv : ∀ x, v (s x) = s (v x)) (cw : ∀ x, w (s x) = s (w x))
    (lv : ∀ x, l (v x) = !(l x)) (lw : ∀ x, l (w x) = !(l x)) :
    ∃ g : X ≃ₜ X, (∀ x, g (s x) = s (g x)) ∧ ∀ x, g (w x) = v (g x) := by
  let f (x : X) := if l x then v (w x) else x
  let k (x : X) := if l x then w (v x) else x
  have left (x) : k (f x) = x := by
    cases h : l x <;> simp [k, f, lv, lw, hv, hw, h]
  have right (x) : f (k x) = x := by
    cases h : l x <;> simp [k, f, lv, lw, hv, hw, h]
  refine ⟨⟨⟨f, k, left, right⟩, switch_map l (w.trans v), switch_map l (v.trans w)⟩, ?_, ?_⟩
  · intro x
    change f (s x) = s (f x)
    cases h : l x <;> simp [f, ls, h, cv, cw]
  · intro x
    change f (w x) = v (f x)
    cases h : l x <;> simp [f, lw, hw, hv, h]

-- Change coordinates on the cut space and recover the relations on the seams.
lemma relabel {Y : Type u} [TopologicalSpace Y] {S : Set Y} (e : Y ≃ₜ Y)
    (g v w : ↥S ≃ₜ ↥S) (he : ∀ z : S, e z = (g z).val) (hg : ∀ z, g (v z) = w (g z))
    (x y : Y) :
    (y = x ∨ ∃ z : S, x = z.val ∧ y = (v z).val) ↔
    (e y = e x ∨ ∃ z : S, e x = z.val ∧ e y = (w z).val) := by
  constructor
  · rintro (rfl | ⟨z, rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨g z, he z, by rw [he, hg]⟩
  · rintro (h | ⟨z, h, k⟩)
    · exact .inl (e.injective h)
    · obtain ⟨u, rfl⟩ := g.surjective z
      exact .inr ⟨u, e.injective (h.trans (he u).symm),
        e.injective (by rw [he, hg, k])⟩

lemma change_cut {Y M : Type u} [TopologicalSpace Y] [TopologicalSpace M] {S : Set Y}
    (p : C(Y,M)) (a b : Y ≃ₜ Y) (t : M ≃ₜ M) (v : ↥S ≃ₜ ↥S)
    (hp : IsQuotientMap p) (ht : ∀ x, p (a x) = t (p x))
    (hl : ∃ l : C(Y, Bool), (∀ x, l (a x) = l x) ∧ ∀ z : S, l (v z) = !(l z))
    (hv : ∀ x y, p y = p x ↔ y = x ∨ ∃ z : S, x = z.val ∧ y = (v z).val)
    (e : Y ≃ₜ Y) (he : ∀ x, e (a x) = b (e x)) (hs : ∀ x, x ∈ S ↔ e x ∈ S) :
    ∃ (q : C(Y,M)) (w : ↥S ≃ₜ ↥S), IsQuotientMap q ∧ (∀ x, q (b x) = t (q x)) ∧
      (∃ l : C(Y, Bool), (∀ x, l (b x) = l x) ∧ ∀ z : S, l (w z) = !(l z)) ∧
      ∀ x y, q y = q x ↔ y = x ∨ ∃ z : S, x = z.val ∧ y = (w z).val := by
  let q : C(Y,M) := ⟨p ∘ e.symm, p.continuous.comp e.symm.continuous⟩
  let g : ↥S ≃ₜ ↥S := e.subtype hs
  let w := (g.symm.trans v).trans g
  have hw (z) : g (v z) = w (g z) := by simp [w]
  refine ⟨q, w, hp.comp e.symm.isQuotientMap, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he]
    simpa [q] using ht y
  · obtain ⟨l, la, lv⟩ := hl
    let L : C(Y, Bool) := ⟨l ∘ e.symm, l.continuous.comp e.symm.continuous⟩
    have hL (z : S) : L (g z) = l z := by
      change l (e.symm (e z)) = l z
      rw [e.symm_apply_apply]
    refine ⟨L, ?_, ?_⟩
    · intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← he]
      simpa [L] using la y
    · intro z
      obtain ⟨y, rfl⟩ := g.surjective z
      rw [← hw, hL, hL, lv]
  · intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simpa [q] using (hv x y).trans (relabel e g v w (fun _ => rfl) hw x y)

lemma seam_action {Y M : Type u} [TopologicalSpace Y] [TopologicalSpace M] {S : Set Y}
    (p : C(Y,M)) (a : Y ≃ₜ Y) (s v : ↥S ≃ₜ ↥S) (t : M ≃ₜ M)
    (hs : ∀ z : S, a z = (s z).val) (ht : ∀ x, p (a x) = t (p x))
    (nv : ∀ z, v z ≠ z)
    (hv : ∀ x y, p y = p x ↔ y = x ∨ ∃ z : S, x = z.val ∧ y = (v z).val) :
    (∀ z, v (v z) = z) ∧ ∀ z, v (s z) = s (v z) := by
  have pair (z : S) : p (v z) = p z := (hv _ _).mpr (.inr ⟨z, rfl, rfl⟩)
  have unique (z y : S) (h : p y = p z) (hn : y ≠ z) : v z = y := by
    rcases (hv _ _).mp h with he | ⟨u, hu, e⟩
    · exact (hn (Subtype.ext he)).elim
    · have : z = u := Subtype.ext hu
      subst u
      exact Subtype.ext e.symm
  have ps (z : S) : p (s z) = t (p z) := by rw [← hs, ht]
  refine ⟨fun z => unique (v z) z (pair z).symm (nv z).symm, ?_⟩
  · intro z
    exact unique _ _ (by rw [ps, ps, pair]) (fun h => nv z (s.injective h))

-- From a single sphere to a finite family. On exchanged components a
-- motion on the lower label determines the motion on its partner.
lemma component_action {T : Type} [TopologicalSpace T] [ConnectedSpace T] {n : ℕ}
    (s : (Fin n × T) ≃ₜ (Fin n × T)) :
    ∃ (σ : Fin n → Fin n) (a : Fin n → T ≃ₜ T),
      ∀ i z, s (i,z) = (σ i,a i z) := by
  let z₀ := Classical.arbitrary T
  let σ (i : Fin n) := (s (i,z₀)).1
  have eq (f : (Fin n × T) ≃ₜ (Fin n × T)) (i : Fin n) (x y : T) :
      (f (i,x)).1 = (f (i,y)).1 :=
    (inferInstance : PreconnectedSpace T).constant
      (f := fun z => (f (i,z)).1) (f.continuous.comp (continuous_const.prodMk continuous_id)).fst
  have mk (i : Fin n) : ∃ a : T ≃ₜ T, ∀ z, s (i,z) = (σ i,a z) := by
    let f (z : T) := (s (i,z)).2
    let g (z : T) := (s.symm (σ i,z)).2
    have e (z : T) : s (i,z) = (σ i, f z) := Prod.ext (eq s i z z₀) rfl
    have r (z : T) : s.symm (σ i,z) = (i, g z) := by
      refine Prod.ext ?_ rfl
      rw [eq s.symm (σ i) z (f z₀), ← e, s.symm_apply_apply]
    have lf (z) : g (f z) = z := by
      unfold g
      rw [← e, s.symm_apply_apply]
    have rg (z) : f (g z) = z := by
      unfold f
      rw [← r, s.apply_symm_apply]
    exact ⟨⟨⟨f,g,lf,rg⟩, (s.continuous.comp (continuous_const.prodMk continuous_id)).snd,
      (s.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd⟩, e⟩
  choose a ha using mk
  exact ⟨σ,a,ha⟩

lemma component_isotopy {T : Type} [TopologicalSpace T] {n : ℕ}
    (s g h : (Fin n × T) ≃ₜ (Fin n × T)) (σ : Fin n → Fin n)
    (a b c : Fin n → T ≃ₜ T) (ss : ∀ x, s (s x) = x)
    (gs : ∀ x, g (s x) = s (g x)) (hs : ∀ x, h (s x) = s (h x))
    (sa : ∀ i z, s (i,z) = (σ i,a i z)) (gb : ∀ i z, g (i,z) = (i,b i z))
    (hc : ∀ i z, h (i,z) = (i,c i z)) (sq : ∀ i, σ (σ i) = i)
    (G : Fin n → C(T × unitInterval,T))
    (G0 : ∀ i z, G i (b i z,0) = c i z) (G1 : ∀ i z, G i (z,1) = z)
    (bij : ∀ i r, Function.Bijective (fun z => G i (z,r)))
    (fixed : ∀ i, σ i = i → ∀ z r, G i (a i z,r) = a i (G i (z,r))) :
    ∃ F : C((Fin n × T) × unitInterval, Fin n × T),
      (∀ z, F (g z,0) = h z) ∧ (∀ z, F (z,1) = z) ∧
      (∀ r, Function.Bijective (fun z => F (z,r))) ∧ ∀ z r, F (s z,r) = s (F (z,r)) := by
  have aa (i z) : a (σ i) (a i z) = z := by
    have e := ss (i,z)
    rw [sa,sa] at e
    exact congrArg Prod.snd e
  have ab (i z) : a i (b i z) = b (σ i) (a i z) := by
    have e := gs (i,z)
    rw [sa,gb,gb,sa] at e
    exact congrArg Prod.snd e.symm
  have ac (i z) : a i (c i z) = c (σ i) (a i z) := by
    have e := hs (i,z)
    rw [sa,hc,hc,sa] at e
    exact congrArg Prod.snd e.symm
  let L (i : Fin n) (p : T × unitInterval) :=
    if σ i < i then a (σ i) (G (σ i) (a i p.1,p.2)) else G i p
  have cl (i) : Continuous (L i) := by
    by_cases lt : σ i < i
    · simp only [L, if_pos lt]
      exact (a _).continuous.comp ((G _).continuous.comp
        (((a i).continuous.comp continuous_fst).prodMk continuous_snd))
    · simpa only [L, if_neg lt] using (G i).continuous
  let F (p : (Fin n × T) × unitInterval) := (p.1.1,L p.1.1 (p.1.2,p.2))
  have cf : Continuous F := by
    let B (p : Fin n × T × unitInterval) := (p.1,L p.1 p.2)
    have cb : Continuous B := continuous_prod_of_discrete_left.mpr
      (fun i => continuous_const.prodMk (cl i))
    exact cb.comp (Homeomorph.prodAssoc _ _ _).continuous
  have bl (i r) : Function.Bijective (fun z => L i (z,r)) := by
    by_cases lt : σ i < i
    · simp only [L, if_pos lt]
      exact (a _).bijective.comp ((bij _ r).comp (a i).bijective)
    · simpa only [L, if_neg lt] using bij i r
  refine ⟨⟨F,cf⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,z⟩
    rw [gb,hc]
    change (i,L i (b i z,0)) = (i,c i z)
    by_cases lt : σ i < i <;> simp [L,lt,ab,G0,← ac,aa]
  · rintro ⟨i,z⟩
    change (i,L i (z,1)) = (i,z)
    by_cases lt : σ i < i <;> simp [L,lt,G1,aa]
  · intro r
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have h : i = j := congrArg Prod.fst eq
      subst j
      exact Prod.ext rfl ((bl i r).1 (congrArg Prod.snd eq))
    · rintro ⟨i,x⟩
      obtain ⟨y,hy⟩ := (bl i r).2 x
      exact ⟨(i,y),Prod.ext rfl hy⟩
  · rintro ⟨i,z⟩ r
    rw [sa]
    change (σ i,L (σ i) (a i z,r)) = s (i,L i (z,r))
    rw [sa]
    rcases lt_trichotomy i (σ i) with l|e|l
    · simp [L, sq, l, l.not_gt, aa]
    · simp [L, ← e, fixed i e.symm]
    · simp only [L, sq, if_neg l.not_gt, if_pos l]
      have h := aa (σ i) (G (σ i) (a i z,r))
      rw [sq] at h
      rw [h]

-- First compare maps inducing the identity on components.
lemma fixed_permutation (h₃ : H3) (n : ℕ) :
  let T := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let X := Fin n × T
  ∀ s : X ≃ₜ X, (∀ z, s (s z) = z) → (∀ z, s z ≠ z) →
    ∃ (m : ℕ) (d : (X ≃ₜ X) → Fin m), ∀ g h : X ≃ₜ X,
      (∀ z, g (s z) = s (g z)) → (∀ z, h (s z) = s (h z)) →
      (∀ z, (g z).1 = z.1) → (∀ z, (h z).1 = z.1) → d g = d h →
      ∃ F : C(X × unitInterval, X), (∀ z, F (g z, 0) = h z) ∧ (∀ z, F (z, 1) = z) ∧
        (∀ r, Function.Bijective (fun z => F (z, r))) ∧ ∀ z r, F (s z, r) = s (F (z, r)) := by
  intro T X s ss ns
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [finrank_euclideanSpace])) (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0:ℝ) ≤ 1))
  obtain ⟨σ,a,sa⟩ := component_action s
  have sq (i) : σ (σ i) = i := by
    have e := ss (i, Classical.arbitrary T)
    rw [sa,sa] at e
    exact congrArg Prod.fst e
  let t (i) := if σ i = i then a i else Homeomorph.refl T
  have good (i) : (∀ z, t i (t i z) = z) ∧ ((∀ z, t i z = z) ∨ (∀ z, t i z ≠ z)) := by
    by_cases e : σ i = i
    · simp only [t, if_pos e]
      constructor
      · intro z
        have h := ss (i,z)
        rw [sa i z,e,sa] at h
        exact congrArg Prod.snd h
      · exact .inr fun z h => ns (i,z) (by rw [sa,e,h])
    · simp [t,e]
  choose m d hd using fun i => h₃ (t i) (good i).1 (good i).2
  choose τ b act using fun g : X ≃ₜ X => component_action g
  have restrict (g : X ≃ₜ X) (p : ∀ z, (g z).1 = z.1) (i z) :
      g (i,z) = (i,b g i z) := by
    have e := p (i,z)
    rw [act] at e
    exact (act g i z).trans (Prod.ext e rfl)
  have comm (g : X ≃ₜ X) (gs : ∀ z, g (s z) = s (g z))
      (p : ∀ z, (g z).1 = z.1) (i z) : b g i (t i z) = t i (b g i z) := by
    by_cases e : σ i = i
    · simp only [t, if_pos e]
      have h := gs (i,z)
      rw [sa,e,restrict g p,restrict g p,sa] at h
      exact congrArg Prod.snd h
    · simp [t,e]
  obtain ⟨k,⟨E⟩⟩ := Finite.exists_equiv_fin (∀ i, Fin (m i))
  refine ⟨k, fun g => E (fun i => d i (b g i)), ?_⟩
  intro g h gs hs gp hp H
  have eq (i) : d i (b g i) = d i (b h i) := congrFun (E.injective H) i
  choose G G0 G1 bij fix using fun i =>
    hd i (b g i) (b h i) (comm g gs gp i) (comm h hs hp i) (eq i)
  apply component_isotopy s g h σ a (b g) (b h) ss gs hs sa
    (restrict g gp) (restrict h hp) sq G G0 G1 bij
  intro i hi
  simpa only [t, if_pos hi] using fix i

-- Choose one commuting map realizing each occurring permutation and divide it out.
lemma all_permutations (h₃ : H3) (n : ℕ) :
  let T := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let X := Fin n × T
  ∀ s : X ≃ₜ X, (∀ z, s (s z) = z) → (∀ z, s z ≠ z) →
    ∃ (m : ℕ) (d : (X ≃ₜ X) → Fin m), ∀ g h : X ≃ₜ X,
      (∀ z, g (s z) = s (g z)) → (∀ z, h (s z) = s (h z)) → d g = d h →
      ∃ F : C(X × unitInterval, X), (∀ z, F (g z, 0) = h z) ∧ (∀ z, F (z, 1) = z) ∧
        (∀ r, Function.Bijective (fun z => F (z, r))) ∧ ∀ z r, F (s z, r) = s (F (z, r)) := by
  classical
  intro T X s ss ns
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [finrank_euclideanSpace])) (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0:ℝ) ≤ 1))
  obtain ⟨m,d,hd⟩ := fixed_permutation h₃ n s ss ns
  choose τ b act using fun g : X ≃ₜ X => component_action g
  let P (g : X ≃ₜ X) := ∀ z, g (s z) = s (g z)
  have ex (p : Fin n → Fin n) : ∃ r : X ≃ₜ X, ∀ g, P g → τ g = p → P r ∧ τ r = p := by
    by_cases e : ∃ g, P g ∧ τ g = p
    · obtain ⟨r,hr⟩ := e
      exact ⟨r,fun _ _ _ => hr⟩
    · exact ⟨Homeomorph.refl _,fun g h eq => (e ⟨g,h,eq⟩).elim⟩
  choose R hR using ex
  let N (g : X ≃ₜ X) := (R (τ g)).symm.trans g
  have ne (g : X ≃ₜ X) (z : X) : N g (R (τ g) z) = g z := by simp [N]
  have good (g) (pg : P g) : P (N g) ∧ ∀ z, (N g z).1 = z.1 := by
    obtain ⟨pr,er⟩ := hR (τ g) g pg rfl
    constructor
    · intro z
      obtain ⟨y,rfl⟩ := (R (τ g)).surjective z
      rw [← pr,ne,ne,pg]
    · intro z
      obtain ⟨⟨i,y⟩,rfl⟩ := (R (τ g)).surjective z
      rw [ne,act g,act (R (τ g)),er]
  obtain ⟨k,⟨E⟩⟩ := Finite.exists_equiv_fin ((Fin n → Fin n) × Fin m)
  refine ⟨k,fun g => E (τ g,d (N g)),?_⟩
  intro g h pg ph eq
  have e : τ g = τ h := congrArg Prod.fst (E.injective eq)
  have f : d (N g) = d (N h) := congrArg Prod.snd (E.injective eq)
  obtain ⟨F,h0,rest⟩ := hd (N g) (N h) (good g pg).1 (good h ph).1
    (good g pg).2 (good h ph).2 f
  refine ⟨F,fun z => ?_,rest⟩
  have he := h0 (R (τ g) z)
  rw [ne,e,ne] at he
  exact he

lemma sphere_family (h₃ : H3) :
  let S₂ := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  ∀ (S : Type u) [TopologicalSpace S], (∃ n : ℕ, Nonempty (S ≃ₜ Fin n × S₂)) →
    ∀ s : S ≃ₜ S, (∀ z, s (s z) = z) → (∀ z, s z ≠ z) →
    ∃ (m : ℕ) (d : (S ≃ₜ S) → Fin m), ∀ g h : S ≃ₜ S,
      (∀ z, g (s z) = s (g z)) → (∀ z, h (s z) = s (h z)) → d g = d h →
      ∃ F : C(S × unitInterval, S), (∀ z, F (g z, 0) = h z) ∧ (∀ z, F (z, 1) = z) ∧
        (∀ r, Function.Bijective (fun z => F (z, r))) ∧ ∀ z r, F (s z, r) = s (F (z, r)) := by
  intro T S _ hS s ss ns
  obtain ⟨n,⟨e⟩⟩ := hS
  let Cj (a : S ≃ₜ S) := (e.symm.trans a).trans e
  have eq (a : S ≃ₜ S) (z : S) : Cj a (e z) = e (a z) := by simp [Cj]
  have sq (x) : Cj s (Cj s x) = x := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [eq,eq,ss]
  have free (x) : Cj s x ≠ x := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [eq]
    exact fun h => ns z (e.injective h)
  have comm (g : S ≃ₜ S) (p : ∀ z, g (s z) = s (g z)) (x) :
      Cj g (Cj s x) = Cj s (Cj g x) := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [eq,eq,eq,eq,p]
  obtain ⟨m,d,hd⟩ := all_permutations h₃ n (Cj s) sq free
  refine ⟨m,fun g => d (Cj g),?_⟩
  intro g h gs hs H
  obtain ⟨F,F0,F1,Fb,Fs⟩ := hd (Cj g) (Cj h) (comm g gs) (comm h hs) H
  let B : C(S × unitInterval,S) := ⟨fun p => e.symm (F (e p.1,p.2)),
    e.symm.continuous.comp (F.continuous.comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  have val (z r) : e (B (z,r)) = F (e z,r) := e.apply_symm_apply _
  refine ⟨B,fun z => e.injective ?_,fun z => e.injective ?_,?_,fun z r => e.injective ?_⟩
  · rw [val,← eq g,F0,eq]
  · rw [val,F1]
  · intro r
    exact e.symm.bijective.comp ((Fb r).comp e.bijective)
  · rw [val,← eq,Fs,← val,eq]

-- Extend a motion by the identity. For continuity use the quotient map from
-- the disjoint sum of the compact patch and the closed complement of its open part.
lemma extend_on {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space Y]
    (k : C(X,Y)) (hk : Function.Injective k) (U : Set X) (ho : IsOpen (k '' U))
    (f : X → X) (hf : Continuous f) (bf : Function.Bijective f)
    (fix : ∀ x, x ∉ U → f x = x) :
    ∃ e : Y ≃ₜ Y, (∀ x, e (k x) = k (f x)) ∧ ∀ y, y ∉ Set.range k → e y = y := by
  classical
  let g (y : Y) := if h : y ∈ Set.range k then k (f (Classical.choose h)) else y
  have onK (x : X) : g (k x) = k (f x) := by
    have h : k x ∈ Set.range k := ⟨x,rfl⟩
    unfold g
    rw [dif_pos h, hk (Classical.choose_spec h)]
  have off (y) (h : y ∉ Set.range k) : g y = y := dif_neg h
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      by_cases hx : x ∈ Set.range k
      · obtain ⟨x,rfl⟩ := hx
        rw [onK] at h
        by_cases hy : y ∈ Set.range k
        · obtain ⟨y,rfl⟩ := hy
          rw [onK] at h
          exact congrArg k (bf.1 (hk h))
        · exact (hy ⟨f x, h.trans (off y hy)⟩).elim
      · rw [off x hx] at h
        by_cases hy : y ∈ Set.range k
        · obtain ⟨y,rfl⟩ := hy
          exact (hx ⟨f y, (onK y).symm.trans h.symm⟩).elim
        · exact h.trans (off y hy)
    · intro y
      by_cases hy : y ∈ Set.range k
      · obtain ⟨x,rfl⟩ := hy
        obtain ⟨z,rfl⟩ := bf.2 x
        exact ⟨k z, onK z⟩
      · exact ⟨y, off y hy⟩
  let Z := (k '' U)ᶜ
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.mp ho.isClosed_compl.isCompact
  let p : X ⊕ ↥Z → Y := Sum.elim k Subtype.val
  have cp : Continuous p := k.continuous.sumElim continuous_subtype_val
  have surj : Function.Surjective p := by
    intro y
    by_cases h : y ∈ k '' U
    · obtain ⟨x,_,rfl⟩ := h
      exact ⟨.inl x,rfl⟩
    · exact ⟨.inr ⟨y,h⟩, rfl⟩
  have co : Continuous g := by
    rw [(cp.isClosedMap.isQuotientMap cp surj).continuous_iff, continuous_sum_dom]
    constructor
    · have e : (g ∘ p) ∘ Sum.inl = k ∘ f := funext onK
      rw [e]
      exact k.continuous.comp hf
    · have e : (g ∘ p) ∘ Sum.inr = (Subtype.val : ↥Z → Y) := by
        funext y
        change g y.val = y.val
        rcases y with ⟨y,hy⟩
        change g y = y
        by_cases h : y ∈ Set.range k
        · obtain ⟨x,rfl⟩ := h
          rw [onK, fix x (fun hu => hy ⟨x,hu,rfl⟩)]
        · exact off y h
      rw [e]
      exact continuous_subtype_val
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) co, onK, off⟩

-- Transport the equivariant collar along the change of coordinates.
lemma carry_collar {Y : Type u} [TopologicalSpace Y] {S : Set Y}
    (b a e : Y ≃ₜ Y) (s : ↥S ≃ₜ ↥S) (he : ∀ x, e (b x) = a (e x))
    (keep : ∀ x, x ∈ S ↔ e x ∈ S) (hs : ∀ z : S, a z = (s z).val)
    (col : ∃ k : C(↥S × unitInterval, Y), Function.Injective k ∧
      (∀ z, k (z, 0) = z.val) ∧ IsOpen (k '' {p | p.2 ≠ 1}) ∧
      ∀ z w : S, b z = w.val → ∀ r, b (k (z, r)) = k (w, r)) :
    (∃ k : C(↥S × unitInterval, Y), Function.Injective k ∧ (∀ z, k (z, 0) = z.val) ∧
        IsOpen (k '' {p | p.2 ≠ 1}) ∧ ∀ z r, a (k (z,r)) = k (s z,r)) := by
  obtain ⟨k,hk,k0,ko,kb⟩ := col
  let g : ↥S ≃ₜ ↥S := e.subtype keep
  have eg (z : S) : e (g.symm z) = z.val := congrArg Subtype.val (g.apply_symm_apply z)
  let r := g.symm.prodCongr (Homeomorph.refl unitInterval)
  let K : C(↥S × unitInterval, Y) := ⟨e ∘ k ∘ r, e.continuous.comp (k.continuous.comp r.continuous)⟩
  refine ⟨K, e.injective.comp (hk.comp r.injective), ?_, ?_, ?_⟩
  · intro z
    change e (k (g.symm z, 0)) = z.val
    rw [k0,eg]
  · let U : Set (↥S × unitInterval) := {p | p.2 ≠ 1}
    have hU : r '' U = U := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro h
        exact ⟨r.symm p, h, r.apply_symm_apply p⟩
    change IsOpen ((e ∘ k ∘ r) '' U)
    rw [Set.image_comp, Set.image_comp, hU]
    exact e.isOpenMap _ ko
  · intro z t
    have h : b (g.symm z) = (g.symm (s z)).val := by
      apply e.injective
      rw [he,eg,eg,hs]
    change a (e (k (g.symm z, t))) = e (k (g.symm (s z), t))
    rw [← he, kb _ _ h]

-- Extend an equivariant isotopy in the collar, keeping the far end fixed.
lemma extend_boundary (h₃ : H3) (Y : TopCat.{u})
    (hY : T2Space Y) (hc : CompactSpace Y)
    (S : Set Y)
    (hS : ∃ n : ℕ, Nonempty (↥S ≃ₜ Fin n × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (a : Y ≃ₜ Y) (s : ↥S ≃ₜ ↥S) (ha : ∀ x, a (a x) = x) (na : ∀ x, a x ≠ x)
    (hs : ∀ z : S, a z = (s z).val)
    (col : (∃ k : C(↥S × unitInterval, Y), Function.Injective k ∧ (∀ z, k (z, 0) = z.val) ∧
        IsOpen (k '' {p | p.2 ≠ 1}) ∧ ∀ z r, a (k (z,r)) = k (s z,r))) :
    ∃ (m : ℕ) (d : (↥S ≃ₜ ↥S) → Fin m), ∀ g h : ↥S ≃ₜ ↥S,
      (∀ x, g (s x) = s (g x)) → (∀ x, h (s x) = s (h x)) → d g = d h →
      ∃ e : Y ≃ₜ Y, (∀ x, e (a x) = a (e x)) ∧ ∀ z : S, e (g z) = (h z).val := by
  have ss (z) : s (s z) = z := Subtype.ext (by rw [← hs, ← hs, ha])
  have ns (z) : s z ≠ z := fun h => na z ((hs z).trans (congrArg Subtype.val h))
  obtain ⟨m,d,hd⟩ := sphere_family h₃ (↥S) hS s ss ns
  obtain ⟨k,hk,k0,ho,ka⟩ := col
  obtain ⟨n,⟨b⟩⟩ := hS
  have : CompactSpace ↥S := b.symm.compactSpace
  refine ⟨m, d, fun g h gs hs' eq => ?_⟩
  obtain ⟨F,F0,F1,Fb,Fs⟩ := hd g h gs hs' eq
  let f : ↥S × unitInterval → ↥S × unitInterval := fun p => (F p,p.2)
  have cf : Continuous f := F.continuous.prodMk continuous_snd
  have bf : Function.Bijective f := by
    constructor
    · rintro ⟨x,r⟩ ⟨y,t⟩ H
      have e : r = t := congrArg Prod.snd H
      subst t
      exact Prod.ext ((Fb r).1 (congrArg Prod.fst H)) rfl
    · rintro ⟨x,r⟩
      obtain ⟨y,he⟩ := (Fb r).2 x
      exact ⟨(y,r), Prod.ext he rfl⟩
  have fix (p : ↥S × unitInterval) (hn : p ∉ {p : ↥S × unitInterval | p.2 ≠ 1}) :
      f p = p := by
    rcases p with ⟨z,r⟩
    have h : r = 1 := not_not.mp hn
    subst r
    exact Prod.ext (F1 z) rfl
  obtain ⟨e, ek, off⟩ := extend_on k hk _ ho f cf bf fix
  refine ⟨e, ?_, fun z => ?_⟩
  · intro x
    by_cases hx : x ∈ Set.range k
    · obtain ⟨⟨z,r⟩,rfl⟩ := hx
      rw [ka, ek, ek]
      change k (F (s z,r),r) = a (k (F (z,r),r))
      rw [ka, Fs]
    · have hn : a x ∉ Set.range k := by
        rintro ⟨⟨z,r⟩, h⟩
        exact hx ⟨(s z,r), by rw [← ka, h, ha]⟩
      rw [off _ hn, off _ hx]
  · rw [← k0, ek]
    change k (F (g z, 0),0) = (h z).val
    rw [F0, k0]

-- Only actions which come from an actual cut need to carry a collar.
lemma finite_cond {X : Type*} (P : Prop) (Q : Set X → Prop)
    (h : P → ∃ D : Set X, D.Finite ∧ Q D) : ∃ D : Set X, D.Finite ∧ (P → Q D) := by
  by_cases hp : P
  · obtain ⟨D,hD,hQ⟩ := h hp
    exact ⟨D,hD,fun _ => hQ⟩
  · exact ⟨∅,Set.finite_empty,fun he => (hp he).elim⟩

-- The color selects a boundary pairing up to conjugacy. The isotopy label
-- ensures the comparison extends over the whole cut space.
lemma finite_seams (h₃ : H3) (Y : TopCat.{u})
    (hY : T2Space Y) (hc : CompactSpace Y)
    (S : Set Y)
    (hS : ∃ n : ℕ, Nonempty (↥S ≃ₜ Fin n × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (a : Y ≃ₜ Y) (s : ↥S ≃ₜ ↥S) (ha : ∀ x, a (a x) = x) (na : ∀ x, a x ≠ x)
    (hs : ∀ z : S, a z = (s z).val) (fin : Finite C(Y, Bool)) :
    ∃ D : Set (↥S ≃ₜ ↥S), D.Finite ∧
      ((∃ k : C(↥S × unitInterval, Y), Function.Injective k ∧ (∀ z, k (z, 0) = z.val) ∧
        IsOpen (k '' {p | p.2 ≠ 1}) ∧ ∀ z r, a (k (z,r)) = k (s z,r)) → ∀ v : ↥S ≃ₜ ↥S,
      ((∀ x, v (v x) = x) ∧ (∀ x, v (s x) = s (v x)) ∧
        ∃ l : C(Y, Bool), (∀ x, l (a x) = l x) ∧ ∀ z : S, l (v z) = !(l z)) →
      ∃ w ∈ D, ∃ e : Y ≃ₜ Y, (∀ x, e (a x) = a (e x)) ∧
        ∀ x y, (y = x ∨ ∃ z : S, x = z.val ∧ y = (v z).val) ↔
          (e y = e x ∨ ∃ z : S, e x = z.val ∧ e y = (w z).val)) := by
  apply finite_cond
  intro col
  have boundary :
      ∃ B : Set (↥S ≃ₜ ↥S), B.Finite ∧ ∀ v : ↥S ≃ₜ ↥S,
        ((∀ x, v (v x) = x) ∧ (∀ x, v (s x) = s (v x)) ∧
          ∃ l : C(Y, Bool), (∀ x, l (a x) = l x) ∧ ∀ z : S, l (v z) = !(l z)) →
        ∃ w ∈ B, ∃ g : ↥S ≃ₜ ↥S, (∀ x, g (s x) = s (g x)) ∧ ∀ x, g (w x) = v (g x) := by
    let mark (l : C(Y, Bool)) (v : ↥S ≃ₜ ↥S) :=
      (∀ x, l (a x) = l x) ∧ ∀ z : S, l (v z) = !(l z)
    apply finite_labels_forget _ mark
    · exact fun _ h => h.2.2
    · rintro v w l ⟨hv,cv,_⟩ ⟨hw,cw,_⟩ ⟨la,lv⟩ ⟨_,lw⟩
      let L : C(↥S, Bool) := ⟨fun z => l z.val, l.continuous.comp continuous_subtype_val⟩
      have ls (z : S) : L (s z) = L z := by
        change l (s z) = l z
        rw [← hs, la]
      exact compare_matchings L s v w ls hv hw cv cw lv lw
  obtain ⟨B, hB, hb'⟩ := boundary
  obtain ⟨m, d, hd⟩ := extend_boundary h₃ Y hY hc S hS a s ha na hs col
  have : Finite ↥B := hB.to_subtype
  let L (l : ↥B × Fin m) (v : ↥S ≃ₜ ↥S) :=
    ∃ g : ↥S ≃ₜ ↥S, d g = l.2 ∧ (∀ x, g (s x) = s (g x)) ∧
      ∀ x, g (l.1.val x) = v (g x)
  apply finite_labels_forget _ L
  · intro v hv
    obtain ⟨r, hr, g, gs, gv⟩ := hb' v hv
    exact ⟨(⟨r,hr⟩,d g), g, rfl, gs, gv⟩
  · rintro v w l _ _ ⟨g, dg, gs, gv⟩ ⟨h, dh, hs', hw⟩
    obtain ⟨e, ea, he⟩ := hd g h gs hs' (dg.trans dh.symm)
    let k := g.symm.trans h
    have hk (z : S) : e z.val = (k z).val := by
      obtain ⟨u,rfl⟩ := g.surjective z
      simpa [k] using he u
    refine ⟨e, ea, relabel e k v w hk ?_⟩
    intro z
    obtain ⟨u,rfl⟩ := g.surjective z
    rw [← gv]
    simp only [k, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hw]

-- The combined quotient identifies both the paired points and their deck translates.
lemma combined_quotient {Y M : Type v} {X : Type u}
    [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace X] {S : Set Y}
    (p : C(M,X)) (q : C(Y,M)) (a : Y ≃ₜ Y) (t : M ≃ₜ M)
    (v w : ↥S ≃ₜ ↥S) (e : Y ≃ₜ Y)
    (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (ht : ∀ x y, p y = p x ↔ y = x ∨ y = t x)
    (ha : ∀ x, q (a x) = t (q x))
    (hv : ∀ x y, q y = q x ↔ y = x ∨ ∃ z : S, x = z.val ∧ y = (v z).val)
    (he : ∀ x, e (a x) = a (e x))
    (hw : ∀ x y, (y = x ∨ ∃ z : S, x = z.val ∧ y = (v z).val) ↔
      (e y = e x ∨ ∃ z : S, e x = z.val ∧ e y = (w z).val)) :
    ∃ r : C(Y,X), IsQuotientMap r ∧ ∀ x y, r y = r x ↔
      (y = x ∨ ∃ z : S, x = z.val ∧ y = (w z).val) ∨
      (y = a x ∨ ∃ z : S, a x = z.val ∧ y = (w z).val) := by
  let r : C(Y,X) := ⟨p ∘ (q ∘ e.symm), p.continuous.comp
    (q.continuous.comp e.symm.continuous)⟩
  refine ⟨r, hp.comp (hq.comp e.symm.isQuotientMap), fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  have hr (u) : r (e u) = p (q u) := by simp [r]
  rw [hr, hr, ht, ← ha, hv, hv, hw, hw, he]

lemma quotient_type {Y : Type v} [TopologicalSpace Y] (R : Y → Y → Prop) :
    Set.Finite {A : Set TopCat.{u} | ∃ X : TopCat.{u},
      (∃ p : C(Y,X), IsQuotientMap p ∧ ∀ x y, p y = p x ↔ R x y) ∧
      A = {U : TopCat.{u} | Nonempty (U ≃ₜ X)}} := by
  apply Set.Subsingleton.finite
  rintro _ ⟨X, ⟨p,hp,hp'⟩, rfl⟩ _ ⟨Z, ⟨q,hq,hq'⟩, rfl⟩
  obtain ⟨e⟩ := descend p q hp hq (Homeomorph.refl Y)
    (fun x y => (hp' y x).trans (hq' y x).symm)
  exact Set.ext fun _ => ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩

/- Pass to a small model using the countable basis. This lets all three
geometric inputs concern ordinary small spaces while keeping the original
universe for the bases. Check top relative homology across universes by
reindexing each coproduct of singular simplices and using the exact fully
faithful lift on abelian groups. -/

open CategoryTheory.Limits AlgebraicTopology

lemma simplices_small {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) :
    ∃ d : ∀ i, (TopCat.toSSet.obj Y).obj i ≃ (TopCat.toSSet.obj X).obj i,
      ∀ i j (f : i ⟶ j) z,
        d j ((TopCat.toSSet.obj Y).map f z) = (TopCat.toSSet.obj X).map f (d i z) := by
  let D (i : SimplexCategoryᵒᵖ) := (Y.toSSetObjEquiv i).trans
    (((Homeomorph.refl _).arrowCongr e.symm).toEquiv.trans (X.toSSetObjEquiv i).symm)
  refine ⟨D, ?_⟩
  intro i j f z
  obtain ⟨g,rfl⟩ := (Y.toSSetObjEquiv i).symm.surjective z
  change D (Opposite.op j.unop) ((TopCat.toSSet.obj Y).map f.unop.op
    ((Y.toSSetObjEquiv (Opposite.op i.unop)).symm g)) = _
  rw [TopCat.toSSetObjEquiv_symm_naturality]
  simp only [D, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [← Quiver.Hom.op_unop f, TopCat.toSSetObjEquiv_symm_naturality]
  rfl

lemma lift_sigma (R : AddCommGrpCat.{0}) (I : Type) (J : Type u) (d : J ≃ I) :
    let F := AddCommGrpCat.uliftFunctor.{u,0}
    ∃ t : (∐ fun _ : J => F.obj R) ≅ F.obj (∐ fun _ : I => R),
      ∀ j, Sigma.ι (fun _ : J => F.obj R) j ≫ t.hom =
        F.map (Sigma.ι (fun _ : I => R) (d j)) := by
  intro F
  let A := F.obj R
  let φ : (∐ fun _ : J => A) ≅ (∐ fun _ : I => A) :=
    ⟨Sigma.desc (fun j => Sigma.ι (fun _ : I => A) (d j)), Sigma.desc (fun i => Sigma.ι (fun _ : J => A) (d.symm i)),
      by apply Sigma.hom_ext; intro j; simp,
      by apply Sigma.hom_ext; intro i; simp⟩
  refine ⟨φ ≪≫ (PreservesCoproduct.iso F (fun _ : I => R)).symm, ?_⟩
  intro j
  simp [φ,A,PreservesCoproduct.inv_hom]

lemma large_chains {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (R : AddCommGrpCat.{0}) :
    let F := AddCommGrpCat.uliftFunctor.{u,0}
    Nonempty (((singularChainComplexFunctor AddCommGrpCat.{u}).obj (F.obj R)).obj Y ≅
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((singularChainComplexFunctor AddCommGrpCat.{0}).obj R).obj X)) := by
  intro F
  let A := TopCat.toSSet.obj X ⋙ (sigmaConst.{0}.obj R)
  let B := TopCat.toSSet.obj Y ⋙ (sigmaConst.{u}.obj (F.obj R))
  obtain ⟨d,hd⟩ := simplices_small e
  choose t ht using fun i => lift_sigma R _ _ (d i)
  have nat : ∀ {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j),
      B.map f ≫ (t j).hom = (t i).hom ≫ F.map (A.map f) := by
    intro i j f
    apply Sigma.hom_ext
    intro z
    rw [← Category.assoc, ← Category.assoc, ht, ← F.map_comp]
    simp only [A,B,Functor.comp_map,sigmaConst,Sigma.map',Sigma.ι_desc,Category.id_comp]
    rw [ht,hd]
  let v : B ≅ A ⋙ F := NatIso.ofComponents t nat
  have eq := Functor.congr_obj (map_alternatingFaceMapComplex F) A
  exact ⟨(alternatingFaceMapComplex _).mapIso v ≪≫ eqToIso eq.symm⟩

lemma large_hom {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (R : AddCommGrpCat.{0}) :
    let F := AddCommGrpCat.uliftFunctor.{u,0}
    Nonempty (((singularHomologyFunctor AddCommGrpCat.{u} 3).obj (F.obj R)).obj Y ≅
      F.obj (((singularHomologyFunctor AddCommGrpCat.{0} 3).obj R).obj X)) := by
  intro F
  obtain ⟨v⟩ := large_chains e R
  let K := ((singularChainComplexFunctor AddCommGrpCat.{0}).obj R).obj X
  exact ⟨HomologicalComplex.homologyMapIso v 3 ≪≫ (K.sc 3).mapHomologyIso F⟩

lemma ori_small {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y) (h : IsOrientable Y) :
    IsOrientable X := by
  have hb (x : X) : x ∈ manifoldBoundary X ↔ e x ∈ manifoldBoundary Y :=
    ⟨bd_map e x, fun hy => by simpa using bd_map e.symm (e x) hy⟩
  let b : BoundaryQuotient X ≃ₜ BoundaryQuotient Y :=
    Homeomorph.Quot.congr e (fun x y => and_congr (hb x) (hb y))
  let Z := AddCommGrpCat.of ℤ
  let F := AddCommGrpCat.uliftFunctor.{u,0}
  let H := singularHomologyFunctor AddCommGrpCat.{0} 3
  obtain ⟨v⟩ := large_hom (X := TopCat.of (BoundaryQuotient X))
    (Y := TopCat.of (BoundaryQuotient Y)) b Z
  obtain ⟨o⟩ := h
  let i : (H.obj Z).obj (TopCat.of (BoundaryQuotient X)) ≅ Z :=
    F.preimageIso (v.symm ≪≫ o)
  let j : AddCommGrpCat.of (ULift.{0} ℤ) ≅ Z := AddEquiv.toAddCommGrpIso AddEquiv.ulift
  exact ⟨(H.mapIso j).app _ ≪≫ i ≪≫ j.symm⟩

lemma small_model (M : TopCat.{u}) (h : IsManifold3 M) :
    ∃ X : TopCat.{0}, IsManifold3 X ∧ Nonempty (X ≃ₜ M) := by
  rcases h with ⟨ht, hc, hk, hn, ⟨ha⟩⟩
  obtain ⟨b, count, _, basis⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable ↥b := count.to_subtype
  have : Small.{0} M := by
    let f (x : M) : Set ↥b := {s | x ∈ s.val}
    apply small_of_injective.{0} (f := f)
    intro x y hxy
    apply Inseparable.eq
    apply basis.inseparable_iff.mpr
    intro s hs
    exact Set.ext_iff.mp hxy ⟨s,hs⟩
  let f := (equivShrink.{0} M).symm
  let : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced f inferInstance
  let e : Shrink.{0} M ≃ₜ M := f.toHomeomorph (fun s => by
    constructor
    · rintro ⟨t,ht',he⟩
      rwa [← Set.preimage_injective.mpr f.surjective he]
    · intro hs
      exact ⟨s,hs,rfl⟩)
  exact ⟨TopCat.of (Shrink.{0} M), ⟨e.symm.t2Space, e.secondCountableTopology,
    e.symm.compactSpace,e.connectedSpace_iff.mpr hn,⟨e.symm.chartedSpace⟩⟩, ⟨e⟩⟩

lemma homeo_pi_inj {X : Type} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Function.Injective (FundamentalGroup.map (⟨e,e.continuous⟩ : C(X,Y)) x) := by
  let f := (⟨e,e.continuous⟩ : C(X,Y))
  let g := (⟨e.symm,e.symm.continuous⟩ : C(Y,X))
  have h : Function.Injective (FundamentalGroup.map (g.comp f) x) := by
    have hid : g.comp f = ContinuousMap.id X := by ext z; exact e.symm_apply_apply z
    rw [hid]
    have inj (F : FundamentalGroupoid X ⥤ FundamentalGroupoid X) (eq : F = 𝟭 _) :
        Function.Injective (F.mapEnd (FundamentalGroupoid.mk x)) := by
      subst F
      exact fun _ _ p => p
    exact inj _ FundamentalGroupoid.map_id
  intro p q hp
  apply h
  change (FundamentalGroup.toPath p).map (g.comp f) = (FundamentalGroup.toPath q).map (g.comp f)
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  exact congrArg (fun z : Path.Homotopic.Quotient (f x) (f x) => z.map g) hp

lemma pi_inj_down {X U : Type} {Y V : Type u} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Y] [TopologicalSpace V] (e : X ≃ₜ Y) (b : U ≃ₜ V)
    (f : C(U,X)) (g : C(V,Y)) (h : (⟨e,e.continuous⟩ : C(X,Y)).comp f = g.comp (⟨b,b.continuous⟩ : C(U,V)))
    (inj : ∀ y, Function.Injective (FundamentalGroup.map g y)) (x : U) :
    Function.Injective (FundamentalGroup.map f x) := by
  have left : Function.Injective (FundamentalGroup.map (g.comp (⟨b,b.continuous⟩ : C(U,V))) x) := by
    intro p q hp
    change (FundamentalGroup.toPath p).map (g.comp (⟨b,b.continuous⟩ : C(U,V))) =
           (FundamentalGroup.toPath q).map (g.comp (⟨b,b.continuous⟩ : C(U,V))) at hp
    rw [Path.Homotopic.Quotient.map_comp,Path.Homotopic.Quotient.map_comp] at hp
    apply homeo_pi_inj b x
    apply inj (b x)
    exact hp
  rw [← h] at left
  intro p q hp
  apply left
  change (FundamentalGroup.toPath p).map ((⟨e,e.continuous⟩ : C(X,Y)).comp f) =
         (FundamentalGroup.toPath q).map ((⟨e,e.continuous⟩ : C(X,Y)).comp f)
  rw [Path.Homotopic.Quotient.map_comp,Path.Homotopic.Quotient.map_comp]
  exact congrArg (fun z : Path.Homotopic.Quotient (f x) (f x) => z.map (⟨e,e.continuous⟩ : C(X,Y))) hp

lemma tori_small {X : TopCat.{0}} {Y : TopCat.{u}} (e : X ≃ₜ Y)
    (h : HasIncompressibleTorusBoundary Y) : HasIncompressibleTorusBoundary X := by
  have hb (x : X) : x ∈ manifoldBoundary X ↔ e x ∈ manifoldBoundary Y :=
    ⟨bd_map e x, fun hy => by simpa using bd_map e.symm (e x) hy⟩
  let b : ↥(manifoldBoundary X) ≃ₜ ↥(manifoldBoundary Y) := e.subtype hb
  intro x
  have cc (z) : z ∈ connectedComponent x ↔ b z ∈ connectedComponent (b x) :=
    ⟨fun hx => b.continuous.mapsTo_connectedComponent x hx, fun hz => by
      simpa using b.symm.continuous.mapsTo_connectedComponent (b x) hz⟩
  let q : ↥(connectedComponent x) ≃ₜ ↥(connectedComponent (b x)) := b.subtype cc
  let incl : C(↥(connectedComponent (b x)),Y) :=
    ⟨fun z => z.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
  obtain ⟨⟨g⟩, hg⟩ := h (b x)
  exact ⟨⟨q.trans g⟩, pi_inj_down e q _ incl rfl hg⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_478776.main := by
  intro h₁ h₂ h₃ M₀ hm₀ ho₀ hb₀
  obtain ⟨M,hm,⟨φ⟩⟩ := small_model M₀ hm₀
  have ho := ori_small φ ho₀
  have hb := tori_small φ hb₀
  obtain ⟨k,Y,S,hY,cut⟩ := h₁ M hm ho hb
  have acts (i : Fin k) :
      ∃ D : Set (Y i ≃ₜ Y i), D.Finite ∧
        (∀ b ∈ D, (∀ x, b (b x) = x) ∧ ∀ x, b x ≠ x) ∧
        ∀ a : Y i ≃ₜ Y i, ((∀ x, a (a x) = x) ∧ ∀ x, a x ≠ x) →
          ∃ b ∈ D, ∃ e : Y i ≃ₜ Y i, ∀ x, e (a x) = b (e x) := by
    obtain ⟨m,c,hc⟩ := (hY i).2.2.2.2
    exact finite_on_pieces c (fun j => (hc j).1.2.2.2.1)
      (fun j => h₂ (TopCat.of (c ⁻¹' {j})) (hc j))
  choose A hA good rep using acts
  have : ∀ i, Finite ↥(A i) := fun i => (hA i).to_subtype
  have keeps (i) (e : Y i ≃ₜ Y i) := (hY i).2.2.2.1 e
  let s (i) (a : A i) : ↥(S i) ≃ₜ ↥(S i) := a.val.subtype (keeps i a.val)
  have colors (i) : Finite C(Y i, Bool) := by
    obtain ⟨m,c,hc⟩ := (hY i).2.2.2.2
    exact finite_colors c (fun j => (hc j).1.2.2.2.1)
  have seams (i) (a : A i) := finite_seams h₃ (Y i) (hY i).1 (hY i).2.1
    (S i) (hY i).2.2.1 a.val (s i a)
    (good i a.val a.property).1 (good i a.val a.property).2 (fun _ => rfl) (colors i)
  choose D hD pairRep using seams
  apply list_of_finite
  let R (i) (a : A i) (w : ↥(S i) ≃ₜ ↥(S i)) (x y : Y i) :=
    (y = x ∨ ∃ z : S i, x = z.val ∧ y = (w z).val) ∨
    (y = a.val x ∨ ∃ z : S i, a.val x = z.val ∧ y = (w z).val)
  apply (Set.finite_iUnion (fun i => Set.finite_iUnion fun a : A i =>
    (hD i a).biUnion (fun w _ => quotient_type (R i a w)))).subset
  rintro _ ⟨X, ⟨_, _, p₀, hp₀, two₀⟩, rfl⟩
  let p : C(M,X) := ⟨p₀ ∘ φ, p₀.continuous.comp φ.continuous⟩
  have hp : IsCoveringMap p := hp₀.comp_homeomorph φ
  have two (x : X) : Nonempty (↥(p ⁻¹' {x}) ≃ Fin 2) := by
    obtain ⟨d⟩ := two₀ x
    let u : ↥(p ⁻¹' {x}) ≃ₜ ↥(p₀ ⁻¹' {x}) := φ.subtype (fun _ => Iff.rfl)
    exact ⟨u.toEquiv.trans d⟩
  have : T2Space M := hm.1
  have surj : Function.Surjective p := by
    intro x
    obtain ⟨f⟩ := two x
    exact ⟨(f.symm 0).val, (f.symm 0).property⟩
  have qp := hp.isOpenMap.isQuotientMap p.continuous surj
  obtain ⟨t, ht, nt, orbit⟩ := exchange p p.continuous hp.isOpenMap two
  obtain ⟨i, q, b, v, hq, hbb, htq, nv, col, hv⟩ := cut t ht nt
  have nb (x) : b x ≠ x := fun h => nt (q x) ((htq x).symm.trans (congrArg q h))
  obtain ⟨a', ha', f, hf⟩ := rep i b ⟨hbb, nb⟩
  let a : A i := ⟨a',ha'⟩
  obtain ⟨q', u, hq', htq', nu, hu⟩ :=
    change_cut q b a.val t v hq htq nv hv f hf (keeps i f)
  have nfix (z : S i) : u z ≠ z := by
    obtain ⟨l,_,lu⟩ := nu
    intro h
    have h' := lu z
    rw [h] at h'
    cases hval : l z <;> simp [hval] at h'
  obtain ⟨huu, comm⟩ :=
    seam_action q' a.val (s i a) u t (fun _ => rfl) htq' nfix hu
  have hcol := carry_collar b a.val f (s i a) hf (keeps i f) (fun _ => rfl) col
  obtain ⟨w, hw, e, he, ew⟩ := pairRep i a hcol u ⟨huu, comm, nu⟩
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
    ⟨w, Set.mem_iUnion.mpr ⟨hw, X, ?_, rfl⟩⟩⟩⟩
  exact combined_quotient p q' a.val t u w e qp hq' orbit htq' hu he ew

end OMA.R_mo_478776_R1
