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
    ∃ (F : ProfiniteGrp.{0}) (d : FreeGroup X →* F), DenseRange d ∧ Extends d :=
  ⟨completion (.of (FreeGroup X)), (eta (.of (FreeGroup X))).hom, denseRange _, fun P _ _ _ _ _ v =>
    let f := GrpCat.ofHom (FreeGroup.lift v)
    ⟨(lift (P := .of P) f).hom, fun x =>
      (CategoryTheory.ConcreteCategory.congr_hom (lift_eta (P := .of P) f) (FreeGroup.of x)).trans
        FreeGroup.lift_apply_of⟩⟩

variable {X F K A B Q : Type} [Group F] [TopologicalSpace F]
  [Group K] [TopologicalSpace K] [Group A] [Group B] [Group Q]

/-- 有限群 L 的正规子群 H 上的同态诱导出到正则花环积的同态。
在 H 上，单位陪集处的坐标还原原同态。 -/
lemma induce_finite {L : Type} [Group L] (H : Subgroup L) [H.Normal] (a : H →* A) :
    ∃ r : L →* A ≀ᵣ (L ⧸ H), ∀ h : H, (r h).right = 1 ∧ (r h).left 1 = a h := by
  let s (x : L ⧸ H) : L := x.out * (1 : L ⧸ H).out⁻¹
  have hs (x) : (s x : L ⧸ H) = x := by simp [s]
  let c (g : L) (x : L ⧸ H) : H :=
    ⟨(s x)⁻¹ * g * s ((g : L ⧸ H)⁻¹ * x), by
      simp [← QuotientGroup.eq_one_iff, hs, mul_assoc]⟩
  refine ⟨.mk' (fun g => ⟨fun x => a (c g x), g⟩) fun g h => ?_, fun h => ?_⟩
  · ext x
    · exact (congrArg a (Subtype.ext (by simp [c, mul_assoc]))).trans (map_mul a (c g x) _)
    · rfl
  have ph : (h : L ⧸ H) = 1 := (QuotientGroup.eq_one_iff _).mpr h.2
  exact ⟨ph, congrArg a (Subtype.ext (by simp [c, s, ph]))⟩

local instance : TopologicalSpace (A ≀ᵣ Q) := ⊥
local instance : DiscreteTopology (A ≀ᵣ Q) := ⟨rfl⟩

variable [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
  [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B]

/-- 先在环境群中取足够小的开正规子群，再对所得的有限商做诱导。 -/
lemma induce (e : K →* F) (he : IsInducing e) (hn : e.range.Normal) (α : K →ₜ* A) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (r : F →ₜ* A ≀ᵣ Q),
      ∀ k, (r (e k)).right = 1 ∧ (r (e k)).left 1 = α k := by
  obtain ⟨V, hV, hv⟩ := he.isOpen_iff.mp
    (α.continuous.isOpen_preimage {1} (isOpen_discrete _))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV
    (map_one e ▸ hv.ge (map_one α))
  let p := QuotientGroup.mk' U.toSubgroup
  let t := p.comp e
  have ht : t.range.Normal := by
    rw [MonoidHom.range_comp]
    exact hn.map p (QuotientGroup.mk'_surjective _)
  have hker : t.rangeRestrict.ker ≤ α.toMonoidHom.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun k hk => hv.le (hU ((QuotientGroup.eq_one_iff _).mp hk))
  obtain ⟨r, hr⟩ := induce_finite t.range
    (t.rangeRestrict.liftOfSurjective t.rangeRestrict_surjective ⟨_, hker⟩)
  exact ⟨_, inferInstance, inferInstance,
    ⟨r.comp p, (continuous_of_discreteTopology (f := r)).comp QuotientGroup.continuous_mk⟩, fun k =>
    ⟨(hr (t.rangeRestrict k)).1, (hr (t.rangeRestrict k)).2.trans
      (MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hker⟩ k)⟩⟩

omit [DiscreteTopology A] in
/-- 对上界，先把 K 上的同态延拓成 F 上的连续函数，再限制到稠密像。 -/
lemma count_upper (d : FreeGroup X →* F) (hd : DenseRange d)
    (e : K →* F) (he : IsInducing e) (hn : e.range.Normal)
    (α : K →ₜ* A) (β : B →* A) :
    #(ProperSolutions α β) ≤ #(FreeGroup X → B) := by
  have aux (z : ProperSolutions α β) :
      ∃ f : F → B, Continuous f ∧ ∀ k, f (e k) = z.1 k := by
    obtain ⟨Q, _, _, r, hr⟩ := induce e he hn z.1
    exact ⟨fun x => (r x).left 1, by fun_prop, fun k => (hr k).2⟩
  choose f hf hfk using aux
  refine mk_le_of_injective (f := fun z w => f z (d w)) fun z z' hz =>
    Subtype.ext <| ContinuousMonoidHom.ext fun k => ?_
  rw [← hfk z, ← hfk z', hd.equalizer (hf z) (hf z') hz]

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
  let z : X → β.ker := extend v w 1
  let b (x : X) : B ≀ᵣ Q :=
    ⟨fun q => (z x : B) * s ((r (d (.of x))).left q), (r (d (.of x))).right⟩
  obtain ⟨t, ht⟩ := hex (B ≀ᵣ Q) b
  let p : B ≀ᵣ Q →* A ≀ᵣ Q := .mk' (fun y => ⟨β ∘ y.left, y.right⟩) fun g h => by ext <;> simp
  have eq : p ∘ t = r := hd.equalizer
    (continuous_of_discreteTopology.comp t.continuous) r.continuous <| congrArg DFunLike.coe <|
      FreeGroup.ext_hom ((p.comp t).comp d) (r.toMonoidHom.comp d) fun x => by
        show p (t (d (.of x))) = _
        rw [ht]
        ext q
        · show β ((z x : B) * s _) = _
          rw [map_mul, (z x).2, one_mul, hs _]
          rfl
        · rfl
  have hright (k) : (t (e k)).right = 1 :=
    (congrArg RegularWreathProduct.right (congrFun eq (e k))).trans (hr k).1
  let γ : K →ₜ* B :=
    ⟨.mk' (fun k => (t (e k)).left 1) fun k l => by simp [hright],
      (continuous_of_discreteTopology (f := fun y : B ≀ᵣ Q => y.left 1)).comp
        (t.continuous.comp he.continuous)⟩
  refine ⟨γ, fun k => (congrArg (·.left 1) (congrFun eq (e k))).trans (hr k).2, fun i => ?_⟩
  show (t (e (u i))).left 1 = _
  rw [hu, ht]
  simp only [b, z, hv.extend_apply, ← hu, (hr _).2]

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
  obtain ⟨c, hc⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (mt β.ker_eq_bot_iff.mp hne)
  -- 在 α 的同一个纤维内为 β 的核中每个元素预留一个位置。
  let f n := α (u (.inr n))
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  obtain ⟨l⟩ : Nonempty (β.ker ↪ f ⁻¹' {a}) := mk_le_aleph0.trans (aleph0_le_mk _)
  let j := l.trans (.subtype _)
  have hj (y) : α (u (.inr (j y))) = a := (l y).2
  let w (T : Set I) : I ⊕ ℕ → β.ker := Sum.elim (fun i => if i ∈ T then c else 1) (extend j id 1)
  choose γ hγ hγu using fun T => lift_prescribed d hd hex e he hn u v hv hu α β s hs (w T)
  have hy (T : Set I) (y : β.ker) : γ T (u (.inr (j y))) = (y : B) * s a := by
    simp [hγu, hj, w, j.injective.extend_apply]
  have surj (T : Set I) : Surjective (γ T) := fun x => by
    obtain ⟨k, hk⟩ := hα (β x)
    let y : β.ker := ⟨x * (γ T k)⁻¹, by simp [MonoidHom.mem_ker, hγ, hk]⟩
    exact ⟨u (.inr (j y)) * (u (.inr (j 1)))⁻¹ * k, by simp [hy, y]⟩
  refine mk_le_of_injective (f := fun T => (⟨γ T, surj T, hγ T⟩ : ProperSolutions α β))
    fun S T h => ?_
  ext i
  have hi := DFunLike.congr_fun (congrArg Subtype.val h) (u (.inl i))
  rw [hγu, hγu, mul_right_cancel_iff] at hi
  have bit (R : Set I) : i ∈ R ↔ w R (.inl i) ≠ 1 := by simp [w, hc]
  rw [bit S, bit T, Subtype.ext hi]

/-- 同一个计数论证适用于环境群和含有这些生成元的正规子群。 -/
lemma free_of_generators [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    {I : Type} [Infinite I] [Nonempty X] (hX : #X = #I)
    (d : FreeGroup X →* F) (hd : DenseRange d) (hex : Extends d)
    (e : K →* F) (he : IsInducing e) (hn : e.range.Normal)
    (u : I ⊕ ℕ → K) (v : I ⊕ ℕ → X) (hv : Injective v)
    (hu : ∀ i, e (u i) = d (FreeGroup.of (v i))) :
    FreeProfiniteOfRank K #(Set I) := by
  refine ⟨inferInstance, inferInstance, inferInstance, aleph0_le_mk _, ?_⟩
  intro A B _ _ _ _ _ _ _ _ α β hα hβ hne
  apply le_antisymm _ (count_lower d hd hex e he hn u v hv hu α β hα hβ hne)
  apply (count_upper d hd e he hn α β).trans
  obtain ⟨x, y, -, h⟩ := not_injective_iff.mp hne
  simp [hX, power_eq_two_power (aleph0_le_mk I) (two_le_iff.mpr ⟨x, y, h⟩)
    (mk_le_aleph0.trans (aleph0_le_mk I))]

end ProfinitePresentation

open ProfinitePresentation

theorem OMA.solution : type_of% @OMA.S_mo_286138_c2.main := by
  intro G
  let I := G ⊕ ℕ
  let X := (I ⊕ ℕ) ⊕ G
  have hi : ℵ₀ ≤ #I := aleph0_le_mk I
  have hg : #G ≤ #I := mk_le_of_injective Sum.inl_injective
  have hx : #X = #I := by simp [X, add_eq_left hi hi, add_eq_left hi hg]
  obtain ⟨F, d, hd, hex⟩ := completion_exists X
  -- 右侧的 G 个生成元遍历 G，左侧的生成元全部落在核中。
  obtain ⟨π, hπ⟩ := hex G (Sum.elim 1 id)
  let v : I ⊕ ℕ → X := Sum.inl
  let u i := d (.of (v i))
  let N := π.toMonoidHom.ker
  have hclosed : IsClosed (N : Set F) := isClosed_singleton.preimage π.continuous
  have : CompactSpace N := isCompact_iff_compactSpace.mp hclosed.isCompact
  refine ⟨F, N, inferInstance, _, hclosed,
    free_of_generators hx d hd hex (.id F) .id ⟨fun _ _ _ => ⟨_, rfl⟩⟩ u v Sum.inl_injective
      fun _ => rfl,
    free_of_generators hx d hd hex N.subtype .subtypeVal (by rw [N.range_subtype]; infer_instance)
      (fun i => ⟨u i, hπ (v i)⟩) v Sum.inl_injective fun _ => rfl, ?_⟩
  let E := QuotientGroup.quotientKerEquivOfSurjective π.toMonoidHom
    fun g => ⟨d (.of (.inr g)), hπ (.inr g)⟩
  have hE : Continuous E := continuous_quot_lift _ π.continuous
  exact ⟨⟨E, hE, hE.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv)⟩⟩
