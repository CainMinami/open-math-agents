import OMAStatements.S_mo_253725_c2

namespace OMA.S_mo_253725_c2

open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

-- 在下中心列前添加整个环境群，使两个坐标都可以从零开始。
private def series (A : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => A.lowerCentralSeries n

private lemma stable (A : Subgroup G) [A.Normal] (n : ℕ) :
    (series A n).Normal := by
  cases n with
  | zero => simp only [series]; infer_instance
  | succ n =>
    simp only [series]
    induction n with
    | zero => exact ‹A.Normal›
    | succ n ih => rw [Subgroup.lowerCentralSeries_succ]; exact commutator_normal _ _

private lemma advance {A : Subgroup G} [A.Normal] {n : ℕ} {x a : G}
    (hx : x ∈ series A n) (ha : a ∈ A) : ⁅x,a⁆ ∈ series A (n+1) := by
  cases n with
  | zero => exact commutator_le_right ⊤ A (commutator_mem_commutator (mem_top x) ha)
  | succ n => exact commutator_mem_commutator hx ha

private lemma stay {A : Subgroup G} [A.Normal] {n : ℕ} {x a : G}
    (hx : x ∈ series A n) : ⁅x,a⁆ ∈ series A n := by
  have := stable A n
  exact commutator_le_left _ ⊤ (commutator_mem_commutator hx (mem_top a))

private lemma vanish {A : Subgroup G} {i m : ℕ} {x : G}
    (hm : A.lowerCentralSeries m = ⊥) (hi : m < i) (hx : x ∈ series A i) : x = 1 := by
  cases i with
  | zero => omega
  | succ i => exact mem_bot.mp ((A.lowerCentralSeries_antitone (show m ≤ i by omega)).trans hm.le hx)

private lemma nilJoin (A B : Subgroup G) [A.Normal] [B.Normal]
    (ha : Group.IsNilpotent A) (hb : Group.IsNilpotent B) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  obtain ⟨m, hm⟩ := (A.isNilpotent_iff_lowerCentralSeries).mp ha
  obtain ⟨n, hn⟩ := (B.isNilpotent_iff_lowerCentralSeries).mp hb
  let H := A ⊔ B
  -- 与 A 或 B 中的元素取交换子时，对应的下中心列指标至少增加一。
  have grid : ∀ k i j : ℕ, m+n+1 ≤ k+i+j → ∀ x : H,
      x.val ∈ series A i → x.val ∈ series B j → x ∈ Subgroup.upperCentralSeries H k := by
    intro k
    induction k with
    | zero =>
      intro i j h x hx hy
      have e : x.val = 1 := by
        by_cases hi : m < i
        · exact vanish hm hi hx
        · exact vanish hn (by omega) hy
      rw [show x = 1 from Subtype.ext e]
      exact one_mem _
    | succ k ih =>
      intro i j h x hx hy
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro y
      obtain ⟨a, ha, b, hb, he⟩ := mem_sup_of_normal_right.mp y.property
      let u : H := ⟨a, (le_sup_left : A ≤ H) ha⟩
      let v : H := ⟨b, (le_sup_right : B ≤ H) hb⟩
      have hu := ih (i+1) j (by omega) ⁅x,u⁆ (advance hx ha) (stay hy)
      have hv := ih i (j+1) (by omega) ⁅x,v⁆ (stay hx) (advance hy hb)
      rw [show y = u*v from Subtype.ext he.symm, commutatorElement_mul_right_eq_mul_conj,
        mul_assoc, mul_assoc, ← mul_assoc (u : H) _ _]
      exact mul_mem hu (Subgroup.Normal.conj_mem inferInstance _ hv u)
  exact ⟨m+n+1, top_le_iff.mp fun x _ => grid (m+n+1) 0 0 (by omega) x (mem_top _) (mem_top _)⟩

variable [Finite G]

private lemma nilFitting : Group.IsNilpotent (fitting G) := by
  suffices ∀ S : Set (Subgroup G), (∀ A ∈ S, A.Normal ∧ Group.IsNilpotent A) →
      Group.IsNilpotent (sSup S : Subgroup G) from this _ fun _ h => h
  intro S
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    intro _
    rw [sSup_empty]
    infer_instance
  | @insert A S _ _ ih =>
    intro h
    have hA := h A (Set.mem_insert _ _)
    have hS : ∀ B ∈ S, B.Normal ∧ Group.IsNilpotent B :=
      fun B hb => h B (Set.mem_insert_of_mem _ hb)
    have := hA.1
    have := sSup_normal S fun B hb => (hS B hb).1
    rw [sSup_insert]
    exact nilJoin A _ hA.2 (ih hS)

omit [Finite G] in
private lemma solv (h : Group.IsNilpotent (_root_.commutator G)) : Group.IsSolvable G := by
  let D := _root_.commutator G
  obtain ⟨n, hn⟩ := D.isNilpotent_iff_lowerCentralSeries.mp h
  have hle : ∀ i, derivedSeries G (i+1) ≤ D.lowerCentralSeries i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact commutator_mono ih (ih.trans (D.lowerCentralSeries_le_self i))
  exact ⟨n+1, le_bot_iff.mp ((hle n).trans hn.le)⟩

omit [Finite G] in
private lemma modPhi : derivedSeries (G ⧸ frattini G) 2 = ⊥ ↔
    ⁅_root_.commutator G, _root_.commutator G⁆ ≤ frattini G := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (frattini G)),
    eq_bot_iff, map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  rfl

private lemma forward (D : Subgroup G) [D.Normal] (h : Group.IsNilpotent D) :
    ⁅D,D⁆ ≤ frattini G := by
  unfold frattini Order.radical
  refine le_iInf fun M => le_iInf fun hM => ?_
  by_contra hn
  have ht : M ⊔ ⁅D,D⁆ = ⊤ := hM.2 _ (lt_of_le_not_ge le_sup_left (fun e => hn (le_sup_right.trans e)))
  -- 若 M 与 D′ 生成 G，则 M ∩ D 与 D′ 生成 D。幂零性给出 D′ ≤ Φ(D)。
  have hd : M.subgroupOf D = ⊤ := by
    refine frattini_nongenerating (top_le_iff.mp ?_)
    have hc : _root_.commutator D ≤ frattini D := by
      unfold frattini Order.radical
      refine le_iInf fun K => le_iInf fun hk => ?_
      have := (Group.isNilpotent_of_finite_tfae (G := D)).out 0 2 rfl rfl |>.mp h K hk
      obtain ⟨a, ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hk.1)
      apply Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (H := zpowers a) _ inferInstance
      exact hk.2 _ (lt_of_le_not_ge le_sup_left fun e => ha.2 ((show zpowers a ≤ K from le_sup_right.trans e) (mem_zpowers a)))
    intro x _
    have hx : x.val ∈ M ⊔ ⁅D,D⁆ := ht.symm ▸ mem_top _
    have : ((_root_.commutator D).map D.subtype).Normal := by
      rw [D.map_subtype_commutator]
      infer_instance
    rw [← D.map_subtype_commutator] at hx
    obtain ⟨a, ha, _, ⟨b,hb,rfl⟩, he⟩ := mem_sup_of_normal_right.mp hx
    have he' : (x * b⁻¹).val = a := by
      change x.val * (b.val)⁻¹ = a
      rw [← he]; exact mul_inv_cancel_right _ _
    have hm : x * b⁻¹ ∈ M.subgroupOf D := show (x * b⁻¹).val ∈ M from he'.symm ▸ ha
    simpa using mul_mem_sup hm (hc hb)
  exact hn (D.commutator_le_self.trans (fun x hx => show (⟨x,hx⟩ : D) ∈ M.subgroupOf D by rw [hd]; trivial))

private lemma backward (D : Subgroup G) [D.Normal] (h : ⁅D,D⁆ ≤ frattini G) :
    Group.IsNilpotent D := by
  rw [(Group.isNilpotent_of_finite_tfae (G := D)).out 0 3 rfl rfl]
  intro p hp P
  let K := (frattini G).subgroupOf D
  have hc : _root_.commutator D ≤ K := by
    apply map_le_iff_le_comap.mp
    rw [D.map_subtype_commutator]
    exact h
  have : ((P : Subgroup D) ⊔ K).Normal :=
    Subgroup.Normal.of_commutator_le D (hc.trans le_sup_right)
  -- 在 D 内对 P K 使用 Frattini 论证，再在 G 内对 D 使用一次。
  have ht := Sylow.normalizer_sup_eq_top' P (show (P : Subgroup D) ≤ _ ⊔ K from le_sup_left)
  change normalizer (P : Subgroup D) ⊔ ((P : Subgroup D) ⊔ K) = ⊤ at ht
  rw [← sup_assoc, sup_eq_left.mpr (show (P : Subgroup D) ≤ normalizer (P : Subgroup D) from Subgroup.le_normalizer)] at ht
  let L : Subgroup G := normalizer (P.map D.subtype : Set G)
  have hd : D ≤ L ⊔ frattini G := by
    have hm := congrArg (Subgroup.map D.subtype) ht
    rw [Subgroup.map_sup, ← MonoidHom.range_eq_map, D.range_subtype] at hm
    exact hm.ge.trans (sup_le_sup (le_normalizer_map _) (map_le_iff_le_comap.mpr le_rfl))
  have he : L ⊔ frattini G = ⊤ :=
    top_le_iff.mp ((Sylow.normalizer_sup_eq_top P).ge.trans (sup_le le_sup_left hd))
  have hP : (P.map D.subtype).Normal := normalizer_eq_top_iff.mp (frattini_nongenerating he)
  exact hP.of_map_subtype

theorem characterize (G : Type) [Group G] [Finite G] :
    ((Group.IsSolvable G ∧ Group.IsNilpotent (_root_.commutator G)) ↔
      IsMulCommutative (G ⧸ fitting G)) ∧
    ((Group.IsSolvable G ∧ Group.IsNilpotent (_root_.commutator G)) ↔
      derivedSeries (G ⧸ frattini G) 2 = ⊥) := by
  rw [Subgroup.Normal.quotient_commutative_iff_commutator_le, modPhi]
  refine ⟨⟨fun h => le_sSup (show (_root_.commutator G).Normal ∧
    Group.IsNilpotent (_root_.commutator G) from ⟨inferInstance, h.2⟩), ?_⟩,
    ⟨fun h => forward _ h.2, fun h => ⟨solv (backward _ h), backward _ h⟩⟩⟩
  intro h
  obtain ⟨n, hn⟩ := (fitting G).isNilpotent_iff_lowerCentralSeries.mp nilFitting
  have hd := Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot
    (le_bot_iff.mp ((Subgroup.lowerCentralSeries_mono n h).trans hn.le))
  exact ⟨solv hd, hd⟩

end OMA.S_mo_253725_c2

theorem OMA.solution : type_of% @OMA.S_mo_253725_c2.main :=
  OMA.S_mo_253725_c2.characterize
