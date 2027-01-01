import OMAStatements.S_mo_286138_c2

open Cardinal Function Topology OMA.S_mo_286138_c2

namespace ProfinitePresentation

def Extends {X F : Type} [Group F] [TopologicalSpace F] (d : FreeGroup X →* F) : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (v : X → P),
    ∃ f : F →ₜ* P, ∀ x, f (d (FreeGroup.of x)) = v x

open ProfiniteGrp.ProfiniteCompletion in
/-- 取抽象自由群的预有限完备化。此处只用其稠密性和延拓性质，
后面分别对整个完备化和所需的核计算有限嵌入问题的解数。 -/
lemma completion_exists (X : Type) :
    ∃ (F : ProfiniteGrp.{0}) (d : FreeGroup X →* F), DenseRange d ∧ Extends d := by
  let D := GrpCat.of (FreeGroup X)
  refine ⟨completion D, (eta D).hom, denseRange D, ?_⟩
  intro P _ _ _ _ _ v
  let f := GrpCat.ofHom (FreeGroup.lift v)
  refine ⟨(lift (P := ProfiniteGrp.of P) (G := D) f).hom, ?_⟩
  intro x
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (lift_eta (P := ProfiniteGrp.of P) (G := D) f) (FreeGroup.of x)
  exact h.trans FreeGroup.lift_apply_of

variable {X F K A B Q : Type} [Group F] [TopologicalSpace F]
  [Group K] [TopologicalSpace K] [Group A] [Group B] [Group Q]

/-- 有限群 L 的正规子群 H 上的同态诱导出到正则花环积的同态。
在 H 上，单位陪集处的坐标还原原同态。 -/
lemma induce_finite {L : Type} [Group L] (H : Subgroup L) [H.Normal] (a : H →* A) :
    ∃ r : L →* A ≀ᵣ (L ⧸ H), ∀ h : H, (r h).right = 1 ∧ (r h).left 1 = a h := by
  let p := QuotientGroup.mk' H
  obtain ⟨s₀, hs₀⟩ := (QuotientGroup.mk'_surjective H).hasRightInverse
  let s : L ⧸ H → L := fun x => s₀ x * (s₀ 1)⁻¹
  have hs (x) : p (s x) = x := by
    dsimp only [p, s]
    rw [map_mul, map_inv, hs₀ x, hs₀ 1, inv_one, mul_one]
  have hs1 : s 1 = 1 := mul_inv_cancel _
  let c (g : L) (x : L ⧸ H) : H :=
    ⟨(s x)⁻¹ * g * s ((p g)⁻¹ * x), by
      apply (QuotientGroup.eq_one_iff _).mp
      change p _ = 1
      rw [map_mul, map_mul, map_inv, hs, hs, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]⟩
  have hc (g h : L) (x : L ⧸ H) : c (g * h) x = c g x * c h ((p g)⁻¹ * x) := by
    apply Subtype.ext
    simp only [c, Subgroup.coe_mul, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  let r : L →* A ≀ᵣ (L ⧸ H) :=
    { toFun := fun g => ⟨fun x => a (c g x), p g⟩
      map_one' := by
        apply RegularWreathProduct.ext
        · funext x
          have hx : c 1 x = 1 := by
            apply Subtype.ext
            simp [c]
          exact (congrArg a hx).trans (map_one a)
        · exact map_one p
      map_mul' := by
        intro g h
        apply RegularWreathProduct.ext
        · funext x
          exact (congrArg a (hc g h x)).trans (map_mul a _ _)
        · exact map_mul p g h }
  refine ⟨r, fun h => ?_⟩
  have ph : p h = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  refine ⟨ph, congrArg a (show c h 1 = h from ?_)⟩
  apply Subtype.ext
  simp [c, ph, hs1]

local instance wreathTopology : TopologicalSpace (A ≀ᵣ Q) := ⊥
local instance wreathDiscrete : DiscreteTopology (A ≀ᵣ Q) := ⟨rfl⟩

/-- 对花环积的函数坐标逐点作用。 -/
def push (β : B →* A) : B ≀ᵣ Q →* A ≀ᵣ Q where
  toFun z := ⟨fun q => β (z.left q), z.right⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext q
      exact map_one β
    · rfl
  map_mul' := by
    intro g h
    apply RegularWreathProduct.ext
    · funext q
      exact map_mul β _ _
    · rfl

lemma dense_unique {P : Type} [Group P] [TopologicalSpace P] [T2Space P]
    (d : FreeGroup X →* F) (hd : DenseRange d) (f g : F →ₜ* P)
    (h : ∀ x, f (d (FreeGroup.of x)) = g (d (FreeGroup.of x))) : f = g := by
  have eq := FreeGroup.ext_hom (f.toMonoidHom.comp d) (g.toMonoidHom.comp d) h
  exact ContinuousMonoidHom.ext (congrFun (hd.equalizer f.continuous g.continuous
    (funext fun w => DFunLike.congr_fun eq w)))

variable [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
  [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B]

/-- 先在环境群中取足够小的开正规子群，再对所得的有限商做诱导。 -/
lemma induce (e : K →* F) (he : IsInducing e) (hn : e.range.Normal) (α : K →ₜ* A) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (r : F →ₜ* A ≀ᵣ Q),
      ∀ k, (r (e k)).right = 1 ∧ (r (e k)).left 1 = α k := by
  obtain ⟨V, hV, hv⟩ := he.isOpen_iff.mp
    (α.continuous.isOpen_preimage {1} (isOpen_discrete _))
  have oneV : (1 : F) ∈ V := by
    rw [← e.map_one]
    change (1 : K) ∈ e ⁻¹' V
    rw [hv]
    exact α.map_one
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV oneV
  let p := QuotientGroup.mk' U.toSubgroup
  let t := p.comp e
  have ht : t.range.Normal := by
    rw [MonoidHom.range_comp]
    exact hn.map p (QuotientGroup.mk'_surjective _)
  have hker : t.rangeRestrict.ker ≤ α.toMonoidHom.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro k hk
    have h : k ∈ e ⁻¹' V := hU ((QuotientGroup.eq_one_iff (e k)).mp hk)
    rw [hv] at h
    exact h
  let a : t.range →* A :=
    t.rangeRestrict.liftOfSurjective t.rangeRestrict_surjective ⟨α.toMonoidHom, hker⟩
  obtain ⟨r, hr⟩ := induce_finite t.range a
  have hp : Continuous p := QuotientGroup.continuous_mk
  refine ⟨_, inferInstance, inferInstance,
    ⟨r.comp p, (continuous_of_discreteTopology (f := r)).comp hp⟩, fun k => ?_⟩
  have hk : a (t.rangeRestrict k) = α k :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨α.toMonoidHom, hker⟩ k
  exact ⟨(hr (t.rangeRestrict k)).1, (hr (t.rangeRestrict k)).2.trans hk⟩

omit [DiscreteTopology A] in
/-- 对上界，先把 K 上的同态延拓成 F 上的连续函数，再限制到稠密像。 -/
lemma count_upper (d : FreeGroup X →* F) (hd : DenseRange d)
    (e : K →* F) (he : IsInducing e) (hn : e.range.Normal)
    (α : K →ₜ* A) (β : B →* A) :
    #(ProperSolutions α β) ≤ #(FreeGroup X → B) := by
  have aux (z : ProperSolutions α β) :
      ∃ f : F → B, Continuous f ∧ ∀ k, f (e k) = z.1 k := by
    obtain ⟨Q, _, _, r, hr⟩ := induce e he hn z.1
    exact ⟨fun x => (r x).left 1,
      (continuous_of_discreteTopology (f := fun y : B ≀ᵣ Q => y.left 1)).comp r.continuous,
      fun k => (hr k).2⟩
  choose f hf hfk using aux
  apply mk_le_of_injective (f := fun z w => f z (d w))
  intro z z' hz
  have eq : f z = f z' := hd.equalizer (hf z) (hf z') hz
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro k
  rw [← hfk z, ← hfk z', eq]

omit [DiscreteTopology B] in
/-- 对下界，先在花环积中提升，再在 K 上取单位坐标。
可对属于 K 的指定生成元分别指定任一相容的提升。 -/
lemma lift_prescribed {J : Type} (d : FreeGroup X →* F) (hd : DenseRange d) (hex : Extends d)
    (e : K →* F) (he : IsInducing e) (hn : e.range.Normal)
    (u : J → K) (v : J → X) (hv : Injective v) (hu : ∀ i, e (u i) = d (FreeGroup.of (v i)))
    (α : K →ₜ* A) (β : B →* A) (s : A → B) (hs : RightInverse s β)
    (w : J → β.ker) :
    ∃ γ : K →ₜ* B, (∀ k, β (γ k) = α k) ∧ ∀ i, γ (u i) = (w i : B) * s (α (u i)) := by
  obtain ⟨Q, _, _, r, hr⟩ := induce e he hn α
  let z : X → β.ker := extend v w (fun _ => 1)
  let b (x : X) : B ≀ᵣ Q :=
    ⟨fun q => (z x : B) * s ((r (d (FreeGroup.of x))).left q), (r (d (FreeGroup.of x))).right⟩
  obtain ⟨t, ht⟩ := hex (B ≀ᵣ Q) b
  let p : B ≀ᵣ Q →ₜ* A ≀ᵣ Q := ⟨push β, continuous_of_discreteTopology⟩
  have eq : p.comp t = r := by
    apply dense_unique d hd
    intro x
    change push β (t (d (FreeGroup.of x))) = _
    rw [ht]
    apply RegularWreathProduct.ext
    · funext q
      change β ((z x : B) * s _) = _
      rw [map_mul, show β (z x) = 1 from (z x).property, one_mul, hs _]
    · rfl
  have hright (k) : (t (e k)).right = 1 :=
    (congrArg RegularWreathProduct.right (DFunLike.congr_fun eq (e k))).trans (hr k).1
  let γ : K →ₜ* B :=
    { toFun := fun k => (t (e k)).left 1
      map_one' := by simp
      map_mul' := by
        intro k l
        simp only [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, hright, inv_one, one_mul]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun y : B ≀ᵣ Q => y.left 1)).comp
          (t.continuous.comp he.continuous) }
  refine ⟨γ, fun k => ?_, fun i => ?_⟩
  · exact (congrArg (fun y : A ≀ᵣ Q => y.left 1) (DFunLike.congr_fun eq (e k))).trans (hr k).2
  · change (t (e (u i))).left 1 = _
    rw [hu, ht]
    change ((extend v w (fun _ => 1) (v i) : β.ker) : B) *
      s ((r (d (FreeGroup.of (v i)))).left 1) = _
    rw [hv.extend_apply, ← hu, (hr _).2]

omit [DiscreteTopology B] in
/-- 可数个额外生成元保证满射，其余 I 个生成元可独立作二元选择。 -/
lemma count_lower {I : Type} [Finite A]
    (d : FreeGroup X →* F) (hd : DenseRange d) (hex : Extends d)
    (e : K →* F) (he : IsInducing e) (hn : e.range.Normal)
    (u : I ⊕ ℕ → K) (v : I ⊕ ℕ → X) (hv : Injective v)
    (hu : ∀ i, e (u i) = d (FreeGroup.of (v i)))
    (α : K →ₜ* A) (β : B →* A) (hα : Surjective α) (hβ : Surjective β)
    (hne : ¬ Injective β) : #(Set I) ≤ #(ProperSolutions α β) := by
  classical
  obtain ⟨s, hs⟩ := hβ.hasRightInverse
  rw [injective_iff_map_eq_one] at hne
  push Not at hne
  obtain ⟨b, hb, hb1⟩ := hne
  let c : β.ker := ⟨b, hb⟩
  -- 在 α 的同一个纤维内为 β 的核中每个元素预留一个位置。
  let f (n : ℕ) := α (u (.inr n))
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  obtain ⟨l⟩ := (Cardinal.le_def β.ker (f ⁻¹' {a})).mp
    (mk_le_aleph0.trans (aleph0_le_mk _))
  let j (y : β.ker) : ℕ := (l y).1
  have hj : Injective j := fun _ _ h => l.injective (Subtype.ext h)
  have hj' (y) : α (u (.inr (j y))) = a := (l y).2
  let w (T : Set I) : I ⊕ ℕ → β.ker := Sum.elim
    (fun i => if i ∈ T then c else 1) (extend j id (fun _ => 1))
  choose γ hγ hγu using fun T => lift_prescribed d hd hex e he hn u v hv hu α β s hs (w T)
  have hy (T : Set I) (y : β.ker) : γ T (u (.inr (j y))) = (y : B) * s a := by
    rw [hγu, hj']
    simp only [w, Sum.elim_inr, hj.extend_apply, id_eq]
  have surj (T : Set I) : Surjective (γ T) := by
    intro x
    obtain ⟨k, hk⟩ := hα (β x)
    let y : β.ker := ⟨x * (γ T k)⁻¹, by
      change β (x * (γ T k)⁻¹) = 1
      rw [map_mul, map_inv, hγ, hk, mul_inv_cancel]⟩
    refine ⟨u (.inr (j y)) * (u (.inr (j 1)))⁻¹ * k, ?_⟩
    rw [map_mul, map_mul, map_inv, hy, hy]
    change (x * (γ T k)⁻¹ * s a) * (1 * s a)⁻¹ * γ T k = x
    group
  let sol (T : Set I) : ProperSolutions α β := ⟨γ T, surj T, hγ T⟩
  apply mk_le_of_injective (f := sol)
  intro S T h
  have eq : γ S = γ T := congrArg (fun z : ProperSolutions α β => z.1) h
  ext i
  have hi := DFunLike.congr_fun eq (u (.inl i))
  rw [hγu, hγu, mul_right_cancel_iff] at hi
  have read_bit (R : Set I) : i ∈ R ↔ (w R (.inl i) : B) ≠ 1 := by
    by_cases hR : i ∈ R <;> simp [w, hR, c, hb1]
  rw [read_bit S, read_bit T, hi]

/-- 同一个计数论证适用于环境群和含有这些生成元的正规子群。 -/
lemma free_of_generators [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    {I : Type} [Infinite I] [Nonempty X] (hX : #X = #I)
    (d : FreeGroup X →* F) (hd : DenseRange d) (hex : Extends d)
    (e : K →* F) (he : IsInducing e) (hn : e.range.Normal)
    (u : I ⊕ ℕ → K) (v : I ⊕ ℕ → X) (hv : Injective v)
    (hu : ∀ i, e (u i) = d (FreeGroup.of (v i))) :
    FreeProfiniteOfRank K #(Set I) := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    (aleph0_le_mk I).trans (by rw [mk_set]; exact (cantor _).le), ?_⟩
  intro A B _ _ _ _ _ _ _ _ α β hα hβ hne
  apply le_antisymm _ (count_lower d hd hex e he hn u v hv hu α β hα hβ hne)
  apply (count_upper d hd e he hn α β).trans
  have hB : 2 ≤ #B := by
    apply Cardinal.two_le_iff.mpr
    by_contra! h
    exact hne fun x y _ => h x y
  rw [mk_arrow, lift_id, lift_id, mk_freeGroup, hX, max_eq_left (aleph0_le_mk I), mk_set,
    power_eq_two_power (aleph0_le_mk I) hB (mk_le_aleph0.trans (aleph0_le_mk I))]

end ProfinitePresentation

open ProfinitePresentation

theorem OMA.solution : type_of% @OMA.S_mo_286138_c2.main := by
  intro G
  let I := G ⊕ ℕ
  let X := (I ⊕ ℕ) ⊕ G
  have hi : ℵ₀ ≤ #I := aleph0_le_mk I
  have hg : #G ≤ #I := mk_le_of_injective (f := Sum.inl (β := ℕ)) Sum.inl_injective
  have hx : #X = #I := by
    dsimp only [X]
    rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id, mk_nat,
      Cardinal.add_eq_left hi hi, Cardinal.add_eq_left hi hg]
  obtain ⟨F, d, hd, hex⟩ := completion_exists X
  -- 右侧的 G 个生成元遍历 G，左侧的生成元全部落在核中。
  obtain ⟨π, hπ⟩ := hex G (Sum.elim (fun _ => 1) id)
  let v : I ⊕ ℕ → X := Sum.inl
  let u (i) := d (FreeGroup.of (v i))
  have hu (i) : u i ∈ π.toMonoidHom.ker := hπ (v i)
  let N := π.toMonoidHom.ker
  have hclosed : IsClosed (N : Set F) :=
    (isClosed_singleton (x := (1 : G))).preimage π.continuous
  have : CompactSpace N := isCompact_iff_compactSpace.mp hclosed.isCompact
  refine ⟨F, N, inferInstance, #(Set I), hclosed, ?_, ?_, ?_⟩
  · have hn : (MonoidHom.id F).range.Normal := by
      rw [MonoidHom.range_eq_top_of_surjective _ (fun x => ⟨x, rfl⟩)]
      infer_instance
    exact free_of_generators hx d hd hex (MonoidHom.id F) IsInducing.id hn u v
      Sum.inl_injective (fun _ => rfl)
  · have hn : N.subtype.range.Normal := by
      rw [Subgroup.range_subtype]
      infer_instance
    exact free_of_generators hx d hd hex N.subtype IsInducing.subtypeVal hn
      (fun i => ⟨u i, hu i⟩) v Sum.inl_injective (fun _ => rfl)
  · have onto : Surjective π.toMonoidHom :=
      fun g => ⟨d (FreeGroup.of (.inr g)), hπ (.inr g)⟩
    let E : (F ⧸ N) ≃* G := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom onto
    have hE : Continuous E := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr π.continuous
    exact ⟨{ (Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hE) with
      map_mul' := E.map_mul }⟩
