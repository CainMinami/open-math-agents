import FormalConjectures.ErdosProblems.«274»

/-!
# Reduction of Erdős 274 to finite homogeneous equivalence relations

Credit: @kumagi

Each relation is a colour. Its chosen class is one tile. The symmetries
must preserve every colour separately but need not preserve the chosen tiles.
The second hypothesis is an existence problem on finite relational structures.
It asks for a counterexample to the expected answer and remains open.
-/

namespace OMA.R_Erdos274_erdos_274_R1

open scoped Pointwise Cardinal
universe u v w z

/-- Pullback by a surjection with isomorphic fibres preserves unequal sizes. -/
def H1 : Prop :=
  ∀ (A X : Type) [Finite A] (f : A → X), Function.Surjective f →
    (∀ x y : X, Nonempty ({a // f a = x} ≃ {a // f a = y})) →
    ∀ s t : Set X, Nat.card s ≠ Nat.card t →
      Nat.card (f ⁻¹' s) ≠ Nat.card (f ⁻¹' t)

/-- A finite table with one equivalence relation per column, transitive
simultaneous symmetries, and one marked class per column tiling the rows. -/
def H2 : Prop :=
  ∃ (X : Type) (ι : Type) (_ : Fintype X) (_ : Fintype ι)
      (R : ι → Setoid X) (b : ι → X),
    1 < Fintype.card X ∧ 1 < Fintype.card ι ∧
    (∀ x y : X, ∃ g : Equiv.Perm X, g x = y ∧
      ∀ i a c, (R i).r (g a) (g c) ↔ (R i).r a c) ∧
    (∀ x, ∃! i, (R i).r (b i) x) ∧
    ∀ i j, i ≠ j →
      Nat.card {x // (R i).r (b i) x} ≠ Nat.card {x // (R j).r (b j) x}

/-- Pullbacks split into the selected points times one fixed fibre. -/
theorem H1_holds : H1 := by
  classical
  intro A X _ f onto uniform s t hne
  obtain ⟨x⟩ : Nonempty X := by
    by_contra! h
    exact hne (congrArg (fun w : Set X => Nat.card w) (Subsingleton.elim s t))
  let F := {a // f a = x}
  have : Nonempty F := by
    obtain ⟨a, ha⟩ := onto x
    exact ⟨⟨a, ha⟩⟩
  have factor (w : Set X) : Nat.card (f ⁻¹' w) = Nat.card w * Nat.card F := by
    let p : (f ⁻¹' w) → w := fun a => ⟨f a.val, a.property⟩
    let e (y : w) : {a // p a = y} ≃ {a // f a = y.val} :=
      { toFun := fun a => ⟨a.val.val, congrArg Subtype.val a.property⟩
        invFun := fun a => ⟨⟨a.val, show f a.val ∈ w from a.property.symm ▸ y.property⟩,
          Subtype.ext a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let k (y : w) : {a // p a = y} ≃ F := (e y).trans (uniform y.val x).some
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.sigmaFiberEquiv p).symm.trans
      ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaEquivProd w F)))
  rw [factor, factor]
  exact fun h => hne (Nat.eq_of_mul_eq_mul_right Nat.card_pos h)

/-- Change universes by transporting the finite multiplication table and the
indexing set. We track the sizes of the parts directly. Adapted from the
transport of finite covers by @paynebrowning for the index formulation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/Erdos274.herzog_schonheim.R1.lean#L185-L245 (via LTS Wiki)
theorem resize {G : Type u} [Group G] [Fintype G] {ι : Type v} [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι) (hG : 1 < ENat.card G)
    (hi : 1 < Fintype.card ι)
    (diff : ∀ i j, i ≠ j → #(P.parts i) ≠ #(P.parts j)) :
    ∃ (Y : Type w) (_ : Group Y) (_ : Fintype Y), 1 < ENat.card Y ∧
      ∃ (κ : Type z) (_ : Fintype κ) (Q : Erdos274.Group.ExactCovering Y κ),
        1 < Fintype.card κ ∧ ∀ i j, i ≠ j → #(Q.parts i) ≠ #(Q.parts j) := by
  classical
  let Y := ULift.{w} {_a : Fin (Fintype.card G) // True}
  let κ := ULift.{z} (Fin (Fintype.card ι))
  let e : Y ≃ G := Equiv.ulift.trans
    ((Equiv.subtypeUnivEquiv fun _ => trivial).trans (Fintype.equivFin G).symm)
  let _ : Group Y := e.group
  let φ : Y ≃* G := e.mulEquiv
  let d : κ ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  let V i := (P.parts (d i)).comap φ.toMonoidHom
  let a i := φ.symm (P.reps (d i))
  have mem (i : κ) (x : Y) :
      x ∈ a i • (V i : Set Y) ↔ φ x ∈ P.reps (d i) • (P.parts (d i) : Set G) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
    change φ ((φ.symm (P.reps (d i)))⁻¹ * x) ∈ P.parts (d i) ↔
      (P.reps (d i))⁻¹ * φ x ∈ P.parts (d i)
    rw [map_mul, map_inv, φ.apply_symm_apply]
  let Q : Erdos274.Group.ExactCovering Y κ :=
    { parts := V
      reps := a
      nonempty := fun i => ⟨1, (V i).one_mem⟩
      disjoint := by
        intro i _ j _ hij
        refine Set.disjoint_left.mpr fun {x} hx hy => ?_
        exact hij (d.injective (Set.pairwiseDisjoint_iff.mp P.disjoint
          (Set.mem_univ _) (Set.mem_univ _) ⟨φ x, (mem i x).mp hx, (mem j x).mp hy⟩))
      covers := by
        refine Set.eq_univ_of_forall fun x => ?_
        obtain ⟨i, hx⟩ := Set.mem_iUnion.mp (P.covers.symm ▸ Set.mem_univ (φ x) :
          φ x ∈ ⋃ i, P.reps i • (P.parts i : Set G))
        exact Set.mem_iUnion.mpr ⟨d.symm i, (mem _ x).mpr (by simpa using hx)⟩ }
  have : Nontrivial G := (ENat.one_lt_card_iff_nontrivial _).mp hG
  refine ⟨Y, inferInstance, inferInstance, (ENat.one_lt_card_iff_nontrivial _).mpr e.nontrivial,
    κ, inferInstance, Q, by rwa [Fintype.card_congr d], ?_⟩
  intro i j hij he
  have count (l : κ) : Fintype.card (V l) = Fintype.card (P.parts (d l)) :=
    Fintype.card_congr (Equiv.subtypeEquiv φ.toEquiv fun _ => Iff.rfl)
  apply diff _ _ (d.injective.ne hij)
  change #(V i) = #(V j) at he
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, count, count] at he
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype]
  exact_mod_cast he

/-- In an infinite group every part of a finite exact cover has full
cardinality. Neumann's filter leaves no part out because they are disjoint. -/
theorem infinite_parts {G : Type u} [Group G] [Infinite G] {ι : Type v} [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι) (i : ι) : #(P.parts i) = #G := by
  classical
  have cover : ⋃ j ∈ (Finset.univ : Finset ι), P.reps j • (P.parts j : Set G) =
      Set.univ := by simpa using P.covers
  have filtered := Subgroup.leftCoset_cover_filter_FiniteIndex cover
  obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (filtered.symm ▸ Set.mem_univ (P.reps i) :
      P.reps i ∈ ⋃ k ∈ Finset.univ.filter (fun k => (P.parts k).FiniteIndex),
        P.reps k • (P.parts k : Set G))
  have hi : P.reps i ∈ P.reps i • (P.parts i : Set G) :=
    Set.mem_smul_set.mpr ⟨1, (P.parts i).one_mem, mul_one _⟩
  have eq : i = j := Set.pairwiseDisjoint_iff.mp P.disjoint
    (Set.mem_univ _) (Set.mem_univ _) ⟨_, hi, hx⟩
  subst j
  let : (P.parts i).FiniteIndex := (Finset.mem_filter.mp hj).2
  have e : G ≃ (G ⧸ P.parts i) × (P.parts i) :=
    Subgroup.groupEquivQuotientProdSubgroup
  have : Infinite (P.parts i) := by
    by_contra! h
    exact not_finite_iff_infinite.mpr ‹Infinite G› (e.finite_iff.mpr inferInstance)
  have le := Cardinal.aleph0_le_mk (P.parts i)
  calc
    #(P.parts i) = #(G ⧸ P.parts i) * #(P.parts i) :=
      (Cardinal.mul_eq_right le (Cardinal.mk_lt_aleph0.le.trans le)
        (Cardinal.mk_ne_zero _)).symm
    _ = #G := by simpa [Cardinal.mk_prod] using (Cardinal.mk_congr e).symm

/-- Conversely, any witness gives the table in H2. This direction also
transfers a future impossibility proof for the finite tables. -/
theorem table_of_cover {G : Type u} [Group G] {ι : Type v} [Fintype ι]
    (P : Erdos274.Group.ExactCovering G ι) (hG : 1 < ENat.card G)
    (hi : 1 < Fintype.card ι)
    (diff : ∀ i j, i ≠ j → #(P.parts i) ≠ #(P.parts j)) : H2 := by
  classical
  have : Finite G := by
    by_contra! h
    obtain ⟨i, j, hij⟩ := (Fintype.one_lt_card_iff_nontrivial.mp hi).exists_pair_ne
    exact diff i j hij ((infinite_parts P i).trans (infinite_parts P j).symm)
  let _ := Fintype.ofFinite G
  obtain ⟨G, instG, ftG, hG, ι, ftI, P, hi, diff⟩ :=
    resize.{u,v,0,0} P hG hi diff
  let R i := QuotientGroup.leftRel (P.parts i)
  have mem (i : ι) (x : G) : x ∈ P.reps i • (P.parts i : Set G) ↔
      (R i).r (P.reps i) x := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact QuotientGroup.leftRel_apply.symm
  refine ⟨G, ι, inferInstance, inferInstance, R, P.reps,
    Fintype.one_lt_card_iff_nontrivial.mpr ((ENat.one_lt_card_iff_nontrivial _).mp hG),
    hi, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨Equiv.mulLeft (y * x⁻¹), inv_mul_cancel_right y x, ?_⟩
    intro i a c
    refine QuotientGroup.leftRel_apply.trans (Iff.trans ?_ QuotientGroup.leftRel_apply.symm)
    change ((y * x⁻¹) * a)⁻¹ * ((y * x⁻¹) * c) ∈ P.parts i ↔ a⁻¹ * c ∈ P.parts i
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · intro x
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp (P.covers.symm ▸ Set.mem_univ x :
      x ∈ ⋃ i, P.reps i • (P.parts i : Set G))
    refine ⟨i, (mem i x).mp hx, fun j hj => ?_⟩
    exact Set.pairwiseDisjoint_iff.mp P.disjoint (Set.mem_univ _) (Set.mem_univ _)
      ⟨x, (mem j x).mpr hj, hx⟩
  · have count (i : ι) :
        Nat.card {x // (R i).r (P.reps i) x} = Nat.card (P.parts i) := by
      symm
      apply Nat.card_congr
      refine Equiv.subtypeEquiv (Equiv.mulLeft (P.reps i)) fun x => ?_
      refine Iff.trans ?_ QuotientGroup.leftRel_apply.symm
      change x ∈ P.parts i ↔ (P.reps i)⁻¹ * (P.reps i * x) ∈ P.parts i
      rw [inv_mul_cancel_left]
    intro i j hij he
    rw [count, count, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
    apply diff i j hij
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, he]

theorem realize : H1 → H2 → type_of% @Erdos274.erdos_274.{w,z} := by
  classical
  rintro scale ⟨X, ι, fX, fI, R, b, hX, hI, hom, tile, sizes⟩
  let G : Subgroup (Equiv.Perm X) :=
    { carrier := {g | ∀ i a c, (R i).r (g a) (g c) ↔ (R i).r a c}
      one_mem' := fun _ _ _ => Iff.rfl
      mul_mem' := fun {_ _} hg hh i a c => (hg i _ _).trans (hh i a c)
      inv_mem' := by
        intro g hg i a c
        simpa using (hg i (g.symm a) (g.symm c)).symm }
  obtain ⟨o, z, hoz⟩ := (Fintype.one_lt_card_iff_nontrivial.mp hX).exists_pair_ne
  let f : G → X := fun g => g.val o
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨g, h, hg⟩ := hom o x
    exact ⟨⟨g, hg⟩, h⟩
  have hcard : 1 < ENat.card G := by
    obtain ⟨g, hg⟩ := onto z
    exact (ENat.one_lt_card_iff_nontrivial _).mpr
      ⟨1, g, fun eq => hoz ((congrArg f eq).trans hg)⟩
  have fibres : ∀ x y : X, Nonempty ({g // f g = x} ≃ {g // f g = y}) := by
    intro x y
    obtain ⟨k, hk, prop⟩ := hom x y
    refine ⟨Equiv.subtypeEquiv (Equiv.mulLeft (⟨k, prop⟩ : G)) ?_⟩
    intro g
    change f g = x ↔ k (f g) = y
    rw [← hk, k.injective.eq_iff]
  -- The subgroup fixing the class of o, one for each colour.
  let U : ι → Subgroup G := fun i =>
    { carrier := {g | (R i).r o (f g)}
      one_mem' := (R i).iseqv.refl o
      mul_mem' := fun {g h} hg hh =>
        (R i).iseqv.trans hg ((g.property i o (f h)).mpr hh)
      inv_mem' := by
        intro g hg
        apply (g.property i o (f g⁻¹)).mp
        change (R i).r (f g) (g.val (g.val.symm o))
        rw [Equiv.apply_symm_apply]
        exact (R i).iseqv.symm hg }
  choose r hr using fun i => onto (b i)
  have mem (i : ι) (g : G) : g ∈ r i • (U i : Set G) ↔ (R i).r (b i) (f g) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change (R i).r o (f ((r i)⁻¹ * g)) ↔ _
    rw [← (r i).property i o (f ((r i)⁻¹ * g))]
    change (R i).r (f (r i)) ((r i).val ((r i).val.symm (f g))) ↔ _
    rw [hr, Equiv.apply_symm_apply]
  let P : Erdos274.Group.ExactCovering G ι :=
    { parts := U
      reps := r
      nonempty := fun i => ⟨1, (U i).one_mem⟩
      disjoint := by
        intro i _ j _ hij
        exact Set.disjoint_left.mpr fun {g} hi hj =>
          hij ((tile (f g)).unique ((mem i g).mp hi) ((mem j g).mp hj))
      covers := by
        refine Set.eq_univ_of_forall fun g => ?_
        obtain ⟨i, hi, _⟩ := tile (f g)
        exact Set.mem_iUnion.mpr ⟨i, (mem i g).mpr hi⟩ }
  let B (i : ι) : Set X := {x | (R i).r (b i) x}
  have count (i : ι) : Nat.card (U i) = Nat.card (f ⁻¹' B i) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.mulLeft (r i)) fun g => ?_
    change g ∈ U i ↔ (R i).r (b i) (f (r i * g))
    rw [← mem, Set.mem_smul_set_iff_inv_smul_mem]
    change g ∈ U i ↔ (r i)⁻¹ * (r i * g) ∈ U i
    rw [inv_mul_cancel_left]
  suffices distinct : ∀ i j, i ≠ j → #(P.parts i) ≠ #(P.parts j) by
    obtain ⟨Y, grp, _, hy, rest⟩ := resize.{0,0,w,z} P hcard hI distinct
    exact ⟨Y, grp, hy, rest⟩
  intro i j hij eq
  change #(U i) = #(U j) at eq
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at eq
  apply scale G X f onto fibres (B i) (B j) (sizes i j hij)
  rw [← count, ← count, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast eq

theorem main : H1 → H2 → type_of% @Erdos274.erdos_274 := realize

end OMA.R_Erdos274_erdos_274_R1
