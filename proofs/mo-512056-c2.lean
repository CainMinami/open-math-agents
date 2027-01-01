import OMAStatements.S_mo_512056_c2

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

namespace OMA.S_mo_512056_c2

section
variable {C : Type 1} [Category.{0} C] [Abelian C]

omit [Abelian C] in
private theorem selfMinor (X : C) : minor X X :=
  ⟨X, 𝟙 X, 𝟙 X, inferInstance, inferInstance⟩

private theorem composeMinor {X Y Z : C} (h : minor X Y) (k : minor Y Z) : minor X Z := by
  obtain ⟨D, q, i, hq, hi⟩ := h
  obtain ⟨E, p, j, hp, hj⟩ := k
  exact ⟨pullback i p, pullback.fst i p ≫ q, pullback.snd i p ≫ j,
    inferInstance, inferInstance⟩

omit [Abelian C] in
private theorem isoMinor {X Y : C} (e : X ≅ Y) : minor X Y :=
  ⟨X, 𝟙 X, e.hom, inferInstance, inferInstance⟩

private theorem sumMinor {L M : List C} (h : List.SublistForall₂ minor L M) :
    minor (directSum L) (directSum M) := by
  induction h with
  | @nil l =>
    change minor (0 : C) (directSum l)
    exact ⟨0, 𝟙 (0 : C), 0, inferInstance, (isZero_zero C).mono _⟩
  | @cons a b l m h _ ih =>
    change minor (a ⊞ directSum l) (b ⊞ directSum m)
    obtain ⟨D, q, i, hq, hi⟩ := h
    obtain ⟨E, p, j, hp, hj⟩ := ih
    exact ⟨D ⊞ E, biprod.map q p, biprod.map i j, inferInstance, inferInstance⟩
  | @cons_right a l m _ ih =>
    change minor (directSum l) (a ⊞ directSum m)
    exact composeMinor ih ⟨directSum m, 𝟙 _, biprod.inr, inferInstance, inferInstance⟩

private theorem finiteBasis {α : Type 1} {r : α → α → Prop} (hw : WellQuasiOrdered r)
    (T : Set α) : ∃ F : Set α, F.Finite ∧ F ⊆ T ∧ ∀ x ∈ T, ∃ y ∈ F, r y x := by
  classical
  by_contra! bad
  let D := {F : Set α // F.Finite ∧ F ⊆ T}
  have h : ∀ d : D, ∃ x ∈ T, ∀ y ∈ d.val, ¬ r y x :=
    fun d => bad d.val d.property.1 d.property.2
  choose x hx avoid using h
  let step : D → D := fun d =>
    ⟨insert (x d) d.val, d.property.1.insert _, Set.insert_subset (hx d) d.property.2⟩
  let s : ℕ → D := Nat.rec ⟨∅, Set.finite_empty, Set.empty_subset _⟩ (fun _ d => step d)
  have inc : Monotone (fun n => (s n).val) :=
    monotone_nat_of_le_succ fun n => Set.subset_insert _ _
  obtain ⟨i, j, hij, hrel⟩ := hw (fun n => x (s n))
  have hi : x (s i) ∈ (s (i + 1)).val := Set.mem_insert _ _
  exact avoid (s j) _ (inc hij hi) hrel

private theorem forbiddenIff :
    WellQuasiOrdered (minor (C := C)) ↔ finiteObstructions C := by
  classical
  constructor
  · intro hw S hS
    obtain ⟨F, hf, sub, cover⟩ := finiteBasis hw Sᶜ
    refine ⟨F, hf, fun B => ⟨fun hb A ha h => sub ha (hS h hb), ?_⟩⟩
    intro h
    by_contra hb
    obtain ⟨A, ha, hab⟩ := cover B hb
    exact h A ha hab
  · intro h f
    let S : Set C := {X | ∀ n, ¬ minor (f n) X}
    obtain ⟨F, hf, eq⟩ := h S (fun _ _ hab hb n hn => hb n (composeMinor hn hab))
    have hits : ∀ A : F, ∃ n, minor (f n) A.val := by
      intro A
      by_contra! ha
      exact (eq A.val).mp ha A.val A.property (selfMinor _)
    have : Finite F := hf
    choose k hk using hits
    obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
    have hbad : f (b + 1) ∉ S := fun hs => hs (b + 1) (selfMinor _)
    rw [eq] at hbad
    push Not at hbad
    obtain ⟨A, ha, hm⟩ := hbad
    exact ⟨k ⟨A, ha⟩, b + 1, Nat.lt_succ_of_le (hb (Set.mem_range_self _)),
      composeMinor (hk ⟨A, ha⟩) hm⟩

private theorem minorPreorder : IsPreorder C minor where
  refl := selfMinor
  trans _ _ _ := composeMinor

private theorem decompIff (S : Set C)
    (decomp : ∀ X : C, ∃ L : List C, (∀ Y ∈ L, Y ∈ S) ∧ Nonempty (X ≅ directSum L)) :
    WellQuasiOrdered (minor (C := C)) ↔ S.PartiallyWellOrderedOn minor := by
  have : IsPreorder C minor := minorPreorder
  refine ⟨fun hw => Set.partiallyWellOrderedOn_of_wellQuasiOrdered hw S, ?_⟩
  intro hs f
  choose L mem iso using decomp
  have hw := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ minor hs
  obtain ⟨i, j, hij, h⟩ := hw.exists_lt (f := fun n => L (f n)) (fun n => mem (f n))
  obtain ⟨e⟩ := iso (f i)
  obtain ⟨e'⟩ := iso (f j)
  exact ⟨i, j, hij, composeMinor (isoMinor e) (composeMinor (sumMinor h) (isoMinor e'.symm))⟩

end

/- Higman 给出的子序列匹配，可以转为有限指标集之间的单射。 -/
private theorem matchList {α : Type} {r : α → α → Prop} {l m : List α}
    (h : List.SublistForall₂ r l m) :
    ∃ f : Fin l.length → Fin m.length, Function.Injective f ∧
      ∀ i, r (l.get i) (m.get (f i)) := by
  induction h with
  | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | @cons a b l m hab _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    let g : Fin (l.length + 1) → Fin (m.length + 1) :=
      Fin.cons 0 (fun i => (f i).succ)
    refine ⟨g, Fin.cons_injective_of_injective ?_ (Fin.succ_injective _ |>.comp hf), ?_⟩
    · rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero _ hi
    · intro i
      cases i using Fin.cases with
      | zero => simpa [g] using hab
      | succ i => simpa [g] using he i
  | cons_right _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    exact ⟨fun i => (f i).succ, (Fin.succ_injective _).comp hf, fun i => by simpa using he i⟩

private theorem enumerate {α ι : Type} [Fintype ι] (a : ι → α) :
    ∃ l : List α, ∃ e : Fin l.length ≃ ι, ∀ i, l.get i = a (e i) := by
  let g := (Fintype.equivFin ι).symm
  refine ⟨List.ofFn (a ∘ g), (finCongr (List.length_ofFn)).trans g, fun i => ?_⟩
  rw [List.get_ofFn]
  rfl

private theorem matchFamily {α : Type} {r : α → α → Prop} [IsPreorder α r]
    (hw : WellQuasiOrdered r) (ι : ℕ → Type) [∀ n, Fintype (ι n)]
    (a : ∀ n, ι n → α) :
    ∃ i j : ℕ, i < j ∧ ∃ f : ι i → ι j, Function.Injective f ∧ ∀ t, r (a i t) (a j (f t)) := by
  choose l e he using fun n => enumerate (a n)
  have hp := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ r
    (Set.partiallyWellOrderedOn_univ_iff.mpr hw)
  obtain ⟨i, j, hij, h⟩ := hp.exists_lt (f := l) (fun _ _ _ => Set.mem_univ _)
  obtain ⟨f, hf, hr⟩ := matchList h
  refine ⟨i, j, hij, e j ∘ f ∘ (e i).symm,
    (e j).injective.comp (hf.comp (e i).symm.injective), fun t => ?_⟩
  simpa only [he, Equiv.apply_symm_apply, Function.comp_apply] using hr ((e i).symm t)

section
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/- 子商的零化理想包含原模的零化理想。 -/
private theorem annMinor {X Y : FGModuleCat.{0} R} (h : minor X Y) :
    Module.annihilator R Y ≤ Module.annihilator R X := by
  obtain ⟨D, q, i, hq, hi⟩ := h
  let F := forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)
  have hi' := (ModuleCat.mono_iff_injective (F.map i)).mp inferInstance
  have hq' := (ModuleCat.epi_iff_surjective (F.map q)).mp inferInstance
  exact (i.hom.hom.annihilator_le_of_injective hi').trans
    (q.hom.hom.annihilator_le_of_surjective hq')

private theorem finiteMax (hw : WellQuasiOrdered (minor (C := FGModuleCat.{0} R))) :
    {I : Ideal R | I.IsMaximal}.Finite := by
  by_contra! hinf
  let f := hinf.natEmbedding _
  obtain ⟨i, j, hij, h⟩ := hw (fun n => FGModuleCat.of R (R ⧸ (f n).val))
  have hle : Module.annihilator R (R ⧸ (f j).val) ≤
      Module.annihilator R (R ⧸ (f i).val) := annMinor h
  rw [Ideal.annihilator_quotient, Ideal.annihilator_quotient] at hle
  have hj : (f j).val.IsMaximal := (f j).property
  have hi : (f i).val.IsMaximal := (f i).property
  exact hij.ne (f.injective (Subtype.ext (hj.eq_of_le hi.ne_top hle).symm))

/- 单射给出保留的坐标，理想包含给出各坐标的商映射。 -/
omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem quotientMap {ι κ : Type} (I : ι → Ideal R) (J : κ → Ideal R)
    (f : ι → κ) (hf : Function.Injective f) (hle : ∀ i, J (f i) ≤ I i) :
    ∃ q : (∀ j, R ⧸ J j) →ₗ[R] (∀ i, R ⧸ I i), Function.Surjective q := by
  let q : (∀ j, R ⧸ J j) →ₗ[R] (∀ i, R ⧸ I i) :=
    LinearMap.pi (fun i => (Submodule.factor (hle i)).comp (LinearMap.proj (f i)))
  refine ⟨q, fun y => ?_⟩
  choose a ha using fun i => (I i).mkQ_surjective (y i)
  obtain ⟨b, hb⟩ := hf.surjective_comp_right a
  refine ⟨fun j => (J j).mkQ (b j), ?_⟩
  funext i
  change (I i).mkQ (b (f i)) = y i
  rw [show b (f i) = a i from congrFun hb i, ha i]

private abbrev Label (R : Type) [CommRing R] := {I : Ideal R // I.IsMaximal} × ℕ

private def labelLE (a b : Label R) : Prop := a.1 = b.1 ∧ a.2 ≤ b.2

private theorem normalForm (X : FGModuleCat.{0} R) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (I : ι → Ideal R) (a : ι → Label R),
      (∀ i, I i = (a i).1.val ^ (a i).2) ∧
      Nonempty (X ≃ₗ[R] (Fin n → R) × (∀ i, R ⧸ I i)) := by
  obtain ⟨n, ι, inst, p, hp, e, ⟨u⟩⟩ := Module.equiv_free_prod_directSum R X
  let P : ι → {I : Ideal R // I.IsMaximal} := fun i =>
    ⟨Submodule.span R {p i}, PrincipalIdealRing.isMaximal_of_irreducible (hp i)⟩
  let I : ι → Ideal R := fun i => Submodule.span R {p i ^ e i}
  refine ⟨n, ι, inst, I, fun i => (P i, e i), ?_, ?_⟩
  · intro i
    change Submodule.span R {p i ^ e i} = (Submodule.span R {p i} : Ideal R) ^ e i
    rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq, Ideal.span_singleton_pow]
  · exact ⟨u.trans ((Finsupp.linearEquivFunOnFinite R R (Fin n)).prodCongr
      (DirectSum.linearEquivFunOnFintype R ι (fun i => R ⧸ I i)))⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem buildMinor {X Y : FGModuleCat.{0} R} {n m : ℕ} {ι κ : Type}
    {I : ι → Ideal R} {J : κ → Ideal R}
    (u : X ≃ₗ[R] (Fin n → R) × (∀ i, R ⧸ I i))
    (v : Y ≃ₗ[R] (Fin m → R) × (∀ j, R ⧸ J j))
    (h : n ≤ m) (f : ι → κ) (hf : Function.Injective f) (hle : ∀ i, J (f i) ≤ I i) :
    minor X Y := by
  obtain ⟨q, hq⟩ := quotientMap I J f hf hle
  let p : (Fin m → R) →ₗ[R] (Fin n → R) := LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  have hp : Function.Surjective p := (Fin.castLE_injective h).surjective_comp_right
  have hpq : Function.Surjective (p.prodMap q) := by
    rintro ⟨x, y⟩
    obtain ⟨x', rfl⟩ := hp x
    obtain ⟨y', rfl⟩ := hq y
    exact ⟨(x', y'), rfl⟩
  let g : Y →ₗ[R] X := u.symm.toLinearMap.comp ((p.prodMap q).comp v.toLinearMap)
  have hg : Function.Surjective g := u.symm.surjective.comp (hpq.comp v.surjective)
  exact ⟨Y, FGModuleCat.ofHom g, 𝟙 Y, ConcreteCategory.epi_of_surjective _ hg, inferInstance⟩

private theorem pidWqo (h : {I : Ideal R | I.IsMaximal}.Finite) :
    WellQuasiOrdered (minor (C := FGModuleCat.{0} R)) := by
  classical
  have : Finite {I : Ideal R // I.IsMaximal} := h
  have heq : WellQuasiOrdered (@Eq {I : Ideal R // I.IsMaximal}) := Finite.wellQuasiOrdered _
  have hnat : WellQuasiOrdered ((· ≤ ·) : ℕ → ℕ → Prop) := wellQuasiOrdered_le
  have hm : WellQuasiOrdered (labelLE (R := R)) := heq.prod hnat
  have : IsPreorder (Label R) labelLE := {
    refl := fun _ => ⟨rfl, le_rfl⟩
    trans := fun _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩ }
  intro X
  choose n ι inst I a ha u using fun k => normalForm (X k)
  obtain ⟨g, hg⟩ := hnat.exists_monotone_subseq n
  let : ∀ k, Fintype (ι (g k)) := fun k => inst (g k)
  obtain ⟨i, j, hij, f, hf, he⟩ :=
    matchFamily hm (fun k => ι (g k)) (fun k => a (g k))
  refine ⟨g i, g j, g.strictMono hij, buildMinor (u (g i)).some (u (g j)).some
    (hg i j hij.le) f hf ?_⟩
  intro t
  rw [ha, ha, (he t).1]
  exact Ideal.pow_le_pow_right (he t).2

end

end OMA.S_mo_512056_c2

open OMA.S_mo_512056_c2

theorem OMA.solution : type_of% @OMA.S_mo_512056_c2.main := by
  constructor
  · intro C _ _
    exact ⟨minorPreorder, forbiddenIff, decompIff⟩
  · intro R _ _ _
    exact ⟨finiteMax, pidWqo⟩
