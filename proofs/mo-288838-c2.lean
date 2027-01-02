import OMAStatements.S_mo_288838_c2

open OMA.S_mo_288838_c2
open scoped Classical
noncomputable section

namespace KronCount

/-- 在满足 P 的对象中，以容斥去掉所有坏事件。 -/
private theorem sieve {X I : Type} [Finite X] [Fintype I] (P : X → Prop) (R : I → X → Prop) :
    (Nat.card {x // P x ∧ ∀ i, ¬ R i x} : ℤ) =
      ∑ D ∈ (Finset.univ : Finset I).powerset,
        (-1 : ℤ) ^ D.card * Nat.card {x // P x ∧ ∀ i ∈ D, R i x} := by
  let _ := Fintype.ofFinite X
  let S : I → Finset {x // P x} := fun i => Finset.univ.filter fun x => R i x.val
  have aux (Q : X → Prop) (t : Finset {x // P x}) (h : ∀ x : {x // P x}, x ∈ t ↔ Q x.val) :
      Nat.card {x // P x ∧ Q x} = t.card := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)]
    exact Nat.subtype_card t h
  rw [aux (fun x => ∀ i, ¬ R i x) (Finset.univ.inf fun i => (S i)ᶜ)
        (by intro x; simp [Finset.mem_inf, S]),
      Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro D _
  rw [aux (fun x => ∀ i ∈ D, R i x) (D.inf S) (by intro x; simp [Finset.mem_inf, S])]

variable {K : Type} [Field K] {n a b : ℕ}

private theorem wild (X Y : Arrow K a a) (U W : Arrow K b b) (p r : Arrow K a b) :
    (∀ i x, r (triple X Y i x) = triple U W i (p x)) ↔
      r = p ∧ (∀ x, p (X x) = U (p x)) ∧ (∀ x, p (Y x) = W (p x)) := by
  constructor
  · intro h
    have e : r = p := LinearMap.ext (h 0)
    subst r
    exact ⟨rfl, h 1, h 2⟩
  · rintro ⟨rfl, hx, hy⟩ i x
    fin_cases i
    · rfl
    · exact hx x
    · exact hy x

private theorem simultaneous (X Y U W : Arrow K a a) :
    Iso (triple X Y) (triple U W) ↔
      ∃ e : V K a ≃ₗ[K] V K a, (∀ x, e (X x) = U (e x)) ∧ (∀ x, e (Y x) = W (e x)) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.1, ((wild X Y U W g.1.toLinearMap g.2.toLinearMap).mp hg).2⟩
  · rintro ⟨e, hx, hy⟩
    exact ⟨(e, e), (wild X Y U W e.toLinearMap e.toLinearMap).mpr ⟨rfl, hx, hy⟩⟩

private theorem summands_eq {L M P Q : Submodule K (V K a)}
    (h : IsCompl L M) (k : IsCompl P Q) (u : L ≤ P) (v : M ≤ Q) : L = P := by
  have e := sup_inf_assoc_of_le M u
  rw [h.sup_eq_top, top_inf_eq, (k.symm.disjoint.mono_left v).eq_bot, sup_bot_eq] at e
  exact e.symm

/-- 恒等箭头使源、靶两边的每个直和项相同。 -/
private theorem triple_indec (X Y : Arrow K a a) :
    Indecomp (triple X Y) ↔ PairIndecomp X Y := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨by omega, ?_⟩
    intro L M hc hl hm
    by_contra! hne
    let d : Split K a a := ⟨((L,L), (M,M)), hc, hc,
      fun he => hne.1 (congrArg Prod.fst he), fun he => hne.2 (congrArg Prod.fst he)⟩
    apply h d
    intro i
    fin_cases i
    · exact ⟨fun _ hx => hx, fun _ hx => hx⟩
    · exact ⟨fun x hx => (hl x hx).1, fun x hx => (hm x hx).1⟩
    · exact ⟨fun x hx => (hl x hx).2, fun x hx => (hm x hx).2⟩
  · rintro ⟨ha, h⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨⟨⟨L,P⟩,⟨M,Q⟩⟩, h₁, h₂, hn, hn'⟩ hd
    have u : L ≤ P := fun x hx => (hd 0).1 x hx
    have v : M ≤ Q := fun x hx => (hd 0).2 x hx
    have e : L = P := summands_eq h₁ h₂ u v
    have f : M = Q := summands_eq h₁.symm h₂.symm v u
    subst P Q
    obtain rfl | rfl := h L M h₁
      (fun x hx => ⟨(hd 1).1 x hx, (hd 2).1 x hx⟩)
      (fun x hx => ⟨(hd 1).2 x hx, (hd 2).2 x hx⟩)
    · exact hn rfl
    · exact hn' rfl

private theorem profile_iso {A B : Rep K n a b} (h : Iso A B) :
    profile A = profile B := by
  obtain ⟨g, hg⟩ := h
  funext T D
  let e : Maps K a b ≃ Maps K a b :=
    Equiv.prodCongr (g.1.congrRight (M := V K a)).toEquiv (g.2.congrRight (M := V K b)).toEquiv
  apply Nat.card_congr
  refine e.subtypeEquiv fun p => ?_
  change ((∀ i x, p.2 (T i x) = A i (p.1 x)) ∧
      ∀ z ∈ D, p.1 z.val.1 = 0 ∧ p.2 z.val.2 = 0) ↔
    ((∀ i x, g.2 (p.2 (T i x)) = B i (g.1 (p.1 x))) ∧
      ∀ z ∈ D, g.1 (p.1 z.val.1) = 0 ∧ g.2 (p.2 z.val.2) = 0)
  simp [← hg]

variable [Fintype K]

local instance finiteArrow (a b : ℕ) : Finite (Arrow K a b) := FunLike.finite _

private def injections (A B : Rep K n a b) :=
  {p : Maps K a b // Intertwines A B p ∧ ∀ z, ¬ Kills z p}

private theorem inj_count (A B : Rep K n a b) :
    (Nat.card (injections A B) : ℤ) =
      ∑ D ∈ (Finset.univ : Finset (Mark K a b)).powerset,
        (-1 : ℤ) ^ D.card * profile B A D :=
  sieve (Intertwines A B) Kills

private theorem complete (A B : Rep K n a b) : profile A = profile B ↔ Iso A B := by
  refine ⟨fun h => ?_, profile_iso⟩
  have eq : (Nat.card (injections A A) : ℤ) = Nat.card (injections A B) := by
    rw [inj_count, inj_count, h]
  have idmem : Nonempty (injections A A) := by
    refine ⟨⟨(LinearMap.id, LinearMap.id), fun _ _ => rfl, fun z hz => ?_⟩⟩
    exact z.property (Prod.ext hz.1 hz.2)
  have pos : 0 < Nat.card (injections A A) := Nat.card_pos_iff.mpr ⟨idmem, by
    unfold injections
    infer_instance⟩
  have eq' : Nat.card (injections A A) = Nat.card (injections A B) := by exact_mod_cast eq
  rw [eq'] at pos
  obtain ⟨⟨p, hp, hz⟩⟩ := (Nat.card_pos_iff.mp pos).1
  have h₁ : Function.Injective p.1 := by
    intro x y he
    by_contra hne
    have hn : (x - y, (0 : V K b)) ≠ 0 := fun h0 =>
      hne (sub_eq_zero.mp (congrArg Prod.fst h0))
    exact hz ⟨_, hn⟩ ⟨by change p.1 (x - y) = 0; rw [map_sub, he, sub_self], map_zero _⟩
  have h₂ : Function.Injective p.2 := by
    intro x y he
    by_contra hne
    have hn : ((0 : V K a), x - y) ≠ 0 := fun h0 =>
      hne (sub_eq_zero.mp (congrArg Prod.snd h0))
    exact hz ⟨_, hn⟩ ⟨map_zero _, by change p.2 (x - y) = 0; rw [map_sub, he, sub_self]⟩
  exact ⟨(LinearEquiv.ofBijective p.1 (h₁.bijective_of_nat_card_le le_rfl),
          LinearEquiv.ofBijective p.2 (h₂.bijective_of_nat_card_le le_rfl)), hp⟩

private theorem classify (n a b : ℕ) :
    ∃ e : Classes K n a b ≃ ↥(labels K n a b),
      ∀ A : IndecRep K n a b, (e (classOf A)).val = profile A.val := by
  let _ : Fintype (Arrow K a b) := FunLike.fintype _
  let code : IndecRep K n a b → ↥(labels K n a b) := fun A =>
    ⟨profile A.val, Finset.mem_image.mpr
      ⟨A.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.property⟩, rfl⟩⟩
  let f : Classes K n a b → ↥(labels K n a b) :=
    Quot.lift code (fun _ _ h => Subtype.ext (profile_iso h).symm)
  have hi : Function.Injective f := by
    rintro ⟨A⟩ ⟨B⟩ h
    exact Quot.sound ((complete B.val A.val).mp (congrArg Subtype.val h).symm)
  have hs : Function.Surjective f := by
    rintro ⟨l, hl⟩
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨classOf ⟨A, (Finset.mem_filter.mp ha).2⟩, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl⟩

/-- 换基后出现的非平凡分拆，沿两个顶点的同构拉回仍是非平凡分拆。 -/
private def pull (g : Base K a b) (d : Split K a b) : Split K a b := by
  let u := (Submodule.orderIsoMapComap g.1).symm
  let v := (Submodule.orderIsoMapComap g.2).symm
  have nz (L : Submodule K (V K a)) (M : Submodule K (V K b)) (h : (L, M) ≠ ⊥) :
      (u L, v M) ≠ ⊥ := by
    intro e
    apply h
    exact Prod.ext ((map_eq_bot_iff u).mp (congrArg Prod.fst e))
      ((map_eq_bot_iff v).mp (congrArg Prod.snd e))
  exact ⟨((u d.val.1.1, v d.val.1.2), (u d.val.2.1, v d.val.2.2)),
    u.isCompl_iff.mp d.property.1, v.isCompl_iff.mp d.property.2.1,
    nz _ _ d.property.2.2.1, nz _ _ d.property.2.2.2⟩

private def move (g : Base K a b) (A : IndecRep K n a b) : IndecRep K n a b := by
  let B : Rep K n a b := fun i => g.2.toLinearMap ∘ₗ A.val i ∘ₗ g.1.symm.toLinearMap
  refine ⟨B, A.property.1, fun d hd => A.property.2 (pull g d) (fun i => ?_)⟩
  have eq (x : V K a) : B i (g.1 x) = g.2 (A.val i x) := by
    change g.2 (A.val i (g.1.symm (g.1 x))) = _
    rw [LinearEquiv.symm_apply_apply]
  constructor
  · intro x hx
    change g.2 (A.val i x) ∈ d.val.1.2
    rw [← eq]
    exact (hd i).1 (g.1 x) hx
  · intro x hx
    change g.2 (A.val i x) ∈ d.val.2.2
    rw [← eq]
    exact (hd i).2 (g.1 x) hx

local instance baseAction : MulAction (Base K a b) (IndecRep K n a b) where
  smul := move
  one_smul A := by
    apply Subtype.ext
    funext i
    exact LinearMap.ext fun x => rfl
  mul_smul g h A := by
    apply Subtype.ext
    funext i
    exact LinearMap.ext fun x => rfl

omit [Fintype K] in
private theorem move_eq (g : Base K a b) (A B : IndecRep K n a b) :
    g • A = B ↔ ∀ i x, g.2 (A.val i x) = B.val i (g.1 x) := by
  constructor
  · rintro rfl i x
    change g.2 (A.val i x) = g.2 (A.val i (g.1.symm (g.1 x)))
    rw [LinearEquiv.symm_apply_apply]
  · intro h
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    change g.2 (A.val i (g.1.symm x)) = B.val i x
    rw [h, LinearEquiv.apply_symm_apply]

private def fixedCond (g : Base K a b) (A : Rep K n a b) : Prop :=
  ∀ i x, g.2 (A i x) = A i (g.1 x)

private def bad (d : Split K a b) (A : Rep K n a b) : Prop :=
  ∀ i, Respects d (A i)

/-- 对固定的若干分拆，所有箭头在同一线性空间中独立选取。 -/
private theorem intersection_count (n : ℕ) (g : Base K a b) (D : Finset (Split K a b)) :
    Nat.card {A : Rep K n a b // fixedCond g A ∧ ∀ d ∈ D, bad d A} =
      Fintype.card K ^ (Module.finrank K (constraints g D) * n) := by
  let e : {A : Rep K n a b // fixedCond g A ∧ ∀ d ∈ D, bad d A} ≃
      (Fin n → ↥(constraints g D)) :=
    { toFun := fun A i => ⟨A.val i, A.property.1 i, fun d hd => A.property.2 d hd i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property.1,
        fun d hd i => (f i).property.2 d hd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K),
    Nat.card_eq_fintype_card, pow_mul]

private theorem fixed_count (n : ℕ) (g : Base K a b) (h : 0 < a + b) :
    (Nat.card (MulAction.fixedBy (IndecRep K n a b) g) : ℤ) =
      ∑ D ∈ (Finset.univ : Finset (Split K a b)).powerset,
        (-1 : ℤ) ^ D.card * (Fintype.card K : ℤ) ^ (Module.finrank K (constraints g D) * n) := by
  let e : ↥(MulAction.fixedBy (IndecRep K n a b) g) ≃
      {A : Rep K n a b // fixedCond g A ∧ ∀ d, ¬ bad d A} :=
    { toFun := fun A => ⟨A.val.val, (move_eq g A.val A.val).mp A.property, A.val.property.2⟩
      invFun := fun A => ⟨⟨A.val, h, A.property.2⟩, (move_eq g _ _).mpr A.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, sieve (fixedCond (n := n) g) bad]
  apply Finset.sum_congr rfl
  intro D _
  rw [intersection_count, Nat.cast_pow]

omit [Fintype K] in
private theorem orbit_classes :
    Quotient (MulAction.orbitRel (Base K a b) (IndecRep K n a b)) = Classes K n a b := by
  apply congrArg (@Quot (IndecRep K n a b))
  funext A B
  apply propext
  change (∃ g : Base K a b, g • B = A) ↔ Iso B.val A.val
  exact exists_congr fun g => move_eq g B A

/-- 用 Burnside 双射消去每个同构类的轨道大小。 -/
private theorem vector_count (n a b : ℕ) :
    (Nat.card (Classes K n a b) : ℤ) = contribution K n a b := by
  let _ : Fintype (V K a ≃ₗ[K] V K a) := FunLike.fintype _
  let _ : Fintype (V K b ≃ₗ[K] V K b) := FunLike.fintype _
  by_cases h : 0 < a + b
  · have hb := Nat.card_congr
      (MulAction.sigmaFixedByEquivOrbitsProdGroup (Base K a b) (IndecRep K n a b))
    rw [Nat.card_sigma, Nat.card_prod, orbit_classes] at hb
    have hz : (∑ g : Base K a b, (Nat.card (MulAction.fixedBy (IndecRep K n a b) g) : ℤ)) =
        (Nat.card (Classes K n a b) : ℤ) * Nat.card (Base K a b) := by
      exact_mod_cast hb
    have hn : (Nat.card (Base K a b) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := Base K a b)).ne'
    simp_rw [fixed_count n _ h] at hz
    unfold contribution
    rw [if_pos h, hz, Int.mul_ediv_cancel _ hn]
  · have he : IsEmpty (Classes K n a b) := by
      constructor
      rintro ⟨A⟩
      exact h A.property.1
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact (if_neg h).symm

private theorem all_counts (n s : ℕ) :
    Finite (Σ i : Fin (s + 1), Classes K n i.val (s - i.val)) ∧
    (total K n s : ℤ) = ∑ i : Fin (s + 1), contribution K n i.val (s - i.val) := by
  have cf (a b : ℕ) : Finite (Classes K n a b) := by
    obtain ⟨e, _⟩ := classify (K := K) n a b
    exact Finite.of_injective e e.injective
  let _ (i : Fin (s + 1)) : Finite (Classes K n i.val (s - i.val)) := cf _ _
  refine ⟨inferInstance, ?_⟩
  unfold total
  rw [Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => vector_count _ _ _

end KronCount

theorem OMA.solution : type_of% @OMA.S_mo_288838_c2.main := by
  intro K _ _
  refine ⟨fun _ _ => KronCount.wild, fun _ => KronCount.simultaneous,
    fun _ => KronCount.triple_indec, ?_⟩
  intro n _
  exact ⟨fun _ _ => KronCount.complete, KronCount.classify n, KronCount.all_counts n⟩

end
