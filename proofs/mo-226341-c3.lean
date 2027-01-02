import OMAStatements.S_mo_226341_c3

/-!
Proof of the exact pebble-separation number for graphs of bounded tree-width.
The tree-convexity and packing/hitting separation machinery in Part 1 is adapted from mo-226341.
-/

open scoped BigOperators

namespace OMA.P_mo_226341_c3

open SimpleGraph OMA.S_mo_226341_c3

/-!
Part 1: Tree-convexity and packing/hitting separation (adapted from mo-226341)
-/

private noncomputable def treePath {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (a b : ι) : T.Walk a b :=
  (hT.existsUnique_path a b).exists.choose

private theorem treePath_isPath {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (a b : ι) : (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).exists.choose_spec

private theorem eq_treePath {ι : Type} {T : SimpleGraph ι} (hT : T.IsTree)
    {a b : ι} {w : T.Walk a b} (hw : w.IsPath) : w = treePath hT a b :=
  (hT.existsUnique_path a b).unique hw (treePath_isPath hT a b)

private noncomputable def depth {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root a : ι) : ℕ :=
  (treePath hT a root).length

private theorem depth_lt_of_mem {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a b : ι} (h : a ∈ (treePath hT b root).support)
    (hab : a ≠ b) : depth hT root a < depth hT root b := by
  classical
  have he := eq_treePath hT ((treePath_isPath hT b root).dropUntil h)
  unfold depth
  rw [← he]
  exact Walk.length_dropUntil_lt_length h hab

private theorem path_cons_of_le {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a b : ι} (hab : T.Adj a b)
    (hle : depth hT root a ≤ depth hT root b) :
    treePath hT b root = (treePath hT a root).cons hab.symm := by
  symm
  apply eq_treePath hT
  refine (Walk.cons_isPath_iff _ _).2 ⟨treePath_isPath hT a root, ?_⟩
  intro hb
  exact (not_lt_of_ge hle) (depth_lt_of_mem hT hb hab.ne.symm)

private theorem ancestor_step {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a x y : ι} (hxy : T.Adj x y)
    (hay : depth hT root a ≤ depth hT root y)
    (hax : a ∈ (treePath hT x root).support) :
    a ∈ (treePath hT y root).support := by
  by_cases h : depth hT root x ≤ depth hT root y
  · rw [path_cons_of_le hT hxy h, Walk.support_cons]
    exact List.mem_cons_of_mem _ hax
  · rw [path_cons_of_le hT hxy.symm (le_of_not_ge h), Walk.support_cons] at hax
    rcases List.mem_cons.mp hax with rfl | hax
    · exact (h hay).elim
    · exact hax

private theorem ancestor_walk {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root a x y : ι} (w : T.Walk x y) :
    (∀ u ∈ w.support, depth hT root a ≤ depth hT root u) →
    a ∈ (treePath hT x root).support → a ∈ (treePath hT y root).support := by
  induction w with
  | nil => exact fun _ ha => ha
  | @cons x y z h w ih =>
    intro hdepth ha
    apply ih
    · intro u hu
      exact hdepth u (List.mem_cons_of_mem _ hu)
    · exact ancestor_step hT h (hdepth y (List.mem_cons_of_mem _ w.start_mem_support)) ha

private def TreeConvex {ι : Type} (T : SimpleGraph ι) (S : Set ι) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ w : T.Walk s t, w.IsPath → ∀ x ∈ w.support, x ∈ S

private theorem exists_apex {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root : ι) {S : Set ι} (hne : S.Nonempty)
    (hc : TreeConvex T S) :
    ∃ a ∈ S, ∀ t ∈ S, a ∈ (treePath hT t root).support := by
  classical
  have hex : ∃ n : ℕ, ∃ a ∈ S, depth hT root a = n := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨depth hT root a, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec hex
  refine ⟨a, ha, ?_⟩
  intro t ht
  apply ancestor_walk hT (treePath hT a t) _ (Walk.start_mem_support _)
  intro x hx
  rw [he]
  exact Nat.find_min' hex ⟨x, hc a ha t ht _ (treePath_isPath hT a t) x hx, rfl⟩

private theorem ancestor_between {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {root t a b : ι}
    (ha : a ∈ (treePath hT t root).support)
    (hb : b ∈ (treePath hT t root).support)
    (hab : depth hT root a ≤ depth hT root b) :
    b ∈ (treePath hT t a).support := by
  classical
  by_cases he : b = a
  · subst he; exact Walk.end_mem_support _
  let w := treePath hT t root
  change a ∈ w.support at ha
  change b ∈ w.support at hb
  have hp : w.takeUntil a ha = treePath hT t a :=
    eq_treePath hT ((treePath_isPath hT t root).takeUntil ha)
  have hs := eq_treePath hT ((treePath_isPath hT t root).dropUntil ha)
  rw [← w.take_spec ha, Walk.support_append] at hb
  rcases List.mem_append.mp hb with hb | hb
  · rw [← hp]
    exact hb
  · have hb' : b ∈ (treePath hT a root).support :=
      hs ▸ List.mem_of_mem_tail hb
    exact ((not_lt_of_ge hab) (depth_lt_of_mem hT hb' he)).elim

private def bagUnion {ι V : Type} (B : ι → Finset V) (C : Finset V) : Set ι :=
  {t | ∃ v ∈ C, v ∈ B t}

private theorem pack_and_hit {ι V : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) (root : ι) (B : ι → Finset V)
    (hcover : ∀ v, ∃ t, v ∈ B t) (F : Finset (Finset V)) :
    (∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C)) →
    ∃ S : Finset ι, ∃ P : Finset (Finset V),
      S.card ≤ P.card ∧ P ⊆ F ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ C ∈ F, ∃ s ∈ S, s ∈ bagUnion B C := by
  classical
  refine F.strongInductionOn ?_
  intro F ih hF
  by_cases hne : F.Nonempty
  · have hapex : ∀ C : F, ∃ a ∈ bagUnion B C.val,
        ∀ t ∈ bagUnion B C.val, a ∈ (treePath hT t root).support := by
      intro C
      obtain ⟨v, hv⟩ := (hF C C.property).1
      obtain ⟨t, ht⟩ := hcover v
      exact exists_apex hT root ⟨t, v, hv, ht⟩ (hF C C.property).2
    choose apex hm ha using hapex
    let score (C : Finset V) := if h : C ∈ F then depth hT root (apex ⟨C, h⟩) else 0
    obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image F score hne
    let s := apex ⟨C, hC⟩
    have hs : s ∈ bagUnion B C := hm ⟨C, hC⟩
    let F' := F.filter fun D => s ∉ bagUnion B D
    have hsub : F' ⊆ F := Finset.filter_subset _ _
    have hnot : C ∉ F' := fun h => (Finset.mem_filter.mp h).2 hs
    have hsmall : F' ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot (heq ▸ hC)⟩
    obtain ⟨S, P, hcard, hP, hpairs, hhit⟩ :=
      ih F' hsmall (fun D hD => hF D (hsub hD))
    have hdis (D : Finset V) (hD : D ∈ P) : Disjoint C D := by
      apply Finset.disjoint_left.mpr
      intro v hvC hvD
      obtain ⟨t, ht⟩ := hcover v
      have hD' := hP hD
      have hDF := hsub hD'
      let d := apex ⟨D, hDF⟩
      have htC : t ∈ bagUnion B C := ⟨v, hvC, ht⟩
      have htD : t ∈ bagUnion B D := ⟨v, hvD, ht⟩
      have hle : depth hT root d ≤ depth hT root s := by
        have h1 := hmax D hDF
        simpa [score, hDF, hC, d, s] using h1
      apply (Finset.mem_filter.mp hD').2
      exact (hF D hDF).2 t htD d (hm ⟨D, hDF⟩) _ (treePath_isPath hT t d) s
        (ancestor_between hT (ha ⟨D, hDF⟩ t htD) (ha ⟨C, hC⟩ t htC) hle)
    refine ⟨insert s S, insert C P, ?_, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by
        rw [Finset.card_insert_of_notMem (fun h => hnot (hP h))]
        omega)
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hC
      · exact hsub (hP hD)
    · rw [Finset.coe_insert]
      exact hpairs.insert fun D hD _ => hdis D hD
    · intro D hD
      by_cases hDs : s ∈ bagUnion B D
      · exact ⟨s, Finset.mem_insert_self _ _, hDs⟩
      · obtain ⟨s', hs', hDs'⟩ := hhit D (Finset.mem_filter.mpr ⟨hD, hDs⟩)
        exact ⟨s', Finset.mem_insert_of_mem hs', hDs'⟩
  · refine ⟨∅, ∅, by simp, Finset.empty_subset _, by simp, ?_⟩
    intro C hC
    exact (hne ⟨C, hC⟩).elim

private theorem bag_walk {ι V W : Type} {T : SimpleGraph ι} {G : SimpleGraph V}
    (hT : T.IsTree) (B : ι → Finset V)
    (hEdge : ∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t)
    (hConv : ∀ v, TreeConvex T {t | v ∈ B t})
    {H : SimpleGraph W} (f : W → V) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (C : Finset V) {u v : W} (w : H.Walk u v) :
    (∀ z ∈ w.support, f z ∈ C) →
    ∀ s, f u ∈ B s → ∀ t, f v ∈ B t →
    ∃ q : T.Walk s t, ∀ x ∈ q.support, x ∈ bagUnion B C := by
  induction w with
  | @nil u =>
    intro hw s hs t ht
    refine ⟨treePath hT s t, fun x hx => ⟨f u, ?_, ?_⟩⟩
    · exact hw u (Walk.start_mem_support _)
    · exact hConv (f u) s hs t ht _ (treePath_isPath hT s t) x hx
  | @cons u v z e rest ih =>
    intro hw s hs t ht
    obtain ⟨b, hub, hvb⟩ := hEdge (f u) (f v) (hf u v e)
    obtain ⟨q, hq⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) b hvb t ht
    refine ⟨(treePath hT s b).append q, ?_⟩
    intro x hx
    rw [Walk.support_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨f u, hw u (Walk.start_mem_support (rest.cons e)),
        hConv (f u) s hs b hub _ (treePath_isPath hT s b) x hx⟩
    · exact hq x (List.mem_of_mem_tail hx)

private theorem treePath_support_subset {ι : Type} {T : SimpleGraph ι}
    (hT : T.IsTree) {a b : ι} (w p : T.Walk a b) (hp : p.IsPath) :
    p.support ⊆ w.support := by
  classical
  have he : p = (w.toPath : T.Walk a b) :=
    (hT.existsUnique_path a b).unique hp w.toPath.isPath
  exact he ▸ w.support_toPath_subset_support

private theorem upper_general (k m : ℕ) (hm : 1 ≤ m) :
    IsSepBound k m ((k + 1) * (m - 1)) := by
  classical
  intro V _ G hG r _ p hTotal
  obtain ⟨ι, T, B, hT, hcover, hEdge, hConv, hSize⟩ := hG
  let root : ι := hT.connected.nonempty.some
  let F := (Finset.univ : Finset (Finset V)).filter fun C =>
    r < (∑ v ∈ C, p v) ∧ TreeConvex T (bagUnion B C)
  have hF : ∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C) := by
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2
    refine ⟨?_, hc.2⟩
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [he] using hc.1
  obtain ⟨S, P, hSP, hPF, hDisjoint, hHit⟩ := pack_and_hit hT root B hcover F hF
  have hSum : (∑ C ∈ P, ∑ w ∈ C, p w) ≤ r * m := by
    calc
      (∑ C ∈ P, ∑ w ∈ C, p w) = ∑ w ∈ P.biUnion id, p w :=
        (Finset.sum_biUnion (f := p) hDisjoint).symm
      _ ≤ ∑ v, p v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ r * m := hTotal
  have hLower : P.card * (r + 1) ≤ ∑ C ∈ P, ∑ w ∈ C, p w := by
    calc
      P.card * (r + 1) = ∑ _C ∈ P, (r + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun C hC =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp (hPF hC)).2.1
  have hCount : S.card ≤ m - 1 := by
    apply hSP.trans
    by_contra h
    have hl : m ≤ P.card := by omega
    have hu := (Nat.mul_le_mul_right (r + 1) hl).trans (hLower.trans hSum)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m r] at hu
    omega
  let X := S.biUnion B
  refine ⟨X, ?_, ?_⟩
  · calc
      X.card ≤ S.card * (k + 1) := Finset.card_biUnion_le_card_mul S B _ (fun s _ => hSize s)
      _ ≤ (k + 1) * (m - 1) := by nlinarith
  · intro v hv
    let R := {w : V // w ∉ X}
    let H := G.induce {w : V | w ∉ X}
    let V₀ : R := ⟨v, hv⟩
    let K : Set R := {w | H.Reachable V₀ w}
    let Kf := (Set.toFinite K).toFinset
    let emb : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let C := Kf.map emb
    unfold compPebbles
    change (∑ᶠ w ∈ K, p w.val) ≤ r
    rw [finsum_mem_eq_finite_toFinset_sum (fun w : R => p w.val) (Set.toFinite K)]
    have hsumC : (∑ x ∈ C, p x) = ∑ w ∈ Kf, p w.val := Finset.sum_map _ _ _
    by_contra h
    have hOver : r < ∑ u ∈ C, p u := hsumC.symm ▸ lt_of_not_ge h
    have hMem (u : R) (hu : H.Reachable V₀ u) : u.val ∈ C :=
      Finset.mem_map.mpr ⟨u, (Set.toFinite K).mem_toFinset.mpr hu, rfl⟩
    have hC : TreeConvex T (bagUnion B C) := by
      intro s hs t ht z hz x hx
      obtain ⟨u, hu, hus⟩ := hs
      obtain ⟨w, hw, hwt⟩ := ht
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
      have huR : H.Reachable V₀ u' := (Set.toFinite K).mem_toFinset.mp hu'
      have hwR : H.Reachable V₀ w' := (Set.toFinite K).mem_toFinset.mp hw'
      obtain ⟨q⟩ := huR.symm.trans hwR
      have hq : ∀ y ∈ q.support, (y : R).val ∈ C := by
        intro y hy
        exact hMem y (huR.trans ((q.takeUntil y hy).reachable))
      obtain ⟨path, hp⟩ := bag_walk hT B hEdge (fun v s hs t ht => hConv v s t hs ht) Subtype.val
        (fun _ _ he => he) C q hq s hus t hwt
      exact hp x (treePath_support_subset hT path z hz hx)
    have hCF : C ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOver, hC⟩
    obtain ⟨s, hs, u, hu, hub⟩ := hHit C hCF
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hu
    exact w.property (Finset.mem_biUnion.mpr ⟨s, hs, hub⟩)

/-!
Part 2: Upper bound for k ≤ 1 (forests and trees)
-/

private theorem upper_tree {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (r m : ℕ) (hm : 1 ≤ m) (p : W → ℕ) (hTotal : (∑ w, p w) ≤ r * m) :
    ∃ S : Finset W, S.card ≤ m - 1 ∧
      ∀ (v : W) (hv : v ∉ S), compPebbles T p S v hv ≤ r := by
  classical
  let root : W := hT.connected.nonempty.some
  let B : W → Finset W := fun t => {t}
  have hcover : ∀ v : W, ∃ t, v ∈ B t := fun v => ⟨v, Finset.mem_singleton_self v⟩
  let F := (Finset.univ : Finset (Finset W)).filter fun C =>
    r < (∑ v ∈ C, p v) ∧ TreeConvex T (bagUnion B C)
  have hF : ∀ C ∈ F, C.Nonempty ∧ TreeConvex T (bagUnion B C) := by
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2
    refine ⟨?_, hc.2⟩
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [he] using hc.1
  obtain ⟨S, P, hSP, hPF, hDisjoint, hHit⟩ := pack_and_hit hT root B hcover F hF
  have hSum : (∑ C ∈ P, ∑ w ∈ C, p w) ≤ r * m := by
    calc
      (∑ C ∈ P, ∑ w ∈ C, p w) = ∑ w ∈ P.biUnion id, p w :=
        (Finset.sum_biUnion (f := p) hDisjoint).symm
      _ ≤ ∑ v, p v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ r * m := hTotal
  have hLower : P.card * (r + 1) ≤ ∑ C ∈ P, ∑ w ∈ C, p w := by
    calc
      P.card * (r + 1) = ∑ _C ∈ P, (r + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun C hC =>
        Nat.succ_le_of_lt (Finset.mem_filter.mp (hPF hC)).2.1
  have hCount : S.card ≤ m - 1 := by
    apply hSP.trans
    by_contra h
    have hl : m ≤ P.card := by omega
    have hu := (Nat.mul_le_mul_right (r + 1) hl).trans (hLower.trans hSum)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m r] at hu
    omega
  refine ⟨S, hCount, ?_⟩
  intro v hv
  let R := {w : W // w ∉ S}
  let H := T.induce {w : W | w ∉ S}
  let V₀ : R := ⟨v, hv⟩
  let K : Set R := {w | H.Reachable V₀ w}
  let Kf := (Set.toFinite K).toFinset
  let emb : R ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
  let C := Kf.map emb
  unfold compPebbles
  change (∑ᶠ w ∈ K, p w.val) ≤ r
  rw [finsum_mem_eq_finite_toFinset_sum (fun w : R => p w.val) (Set.toFinite K)]
  have hsumC : (∑ x ∈ C, p x) = ∑ w ∈ Kf, p w.val := Finset.sum_map _ _ _
  by_contra h
  have hOver : r < ∑ u ∈ C, p u := hsumC.symm ▸ lt_of_not_ge h
  have hMem (u : R) (hu : H.Reachable V₀ u) : u.val ∈ C :=
    Finset.mem_map.mpr ⟨u, (Set.toFinite K).mem_toFinset.mpr hu, rfl⟩
  have hbagEq : bagUnion B C = (C : Set W) := by
    ext x
    simp [bagUnion, B]
  have hC : TreeConvex T (bagUnion B C) := by
    rw [hbagEq]
    intro s hs t ht z hz x hx
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp ht
    have huR : H.Reachable V₀ u' := (Set.toFinite K).mem_toFinset.mp hu'
    have hwR : H.Reachable V₀ w' := (Set.toFinite K).mem_toFinset.mp hw'
    obtain ⟨q⟩ := huR.symm.trans hwR
    let fH : H →g T := ⟨Subtype.val, fun h => h⟩
    let qT : T.Walk (fH u') (fH w') := q.map fH
    have hsub : z.support ⊆ qT.support := treePath_support_subset hT qT z hz
    have hx' : x ∈ q.support.map fH := by
      have h1 : x ∈ (q.map fH).support := hsub hx
      rwa [Walk.support_map] at h1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
    exact hMem y (huR.trans ((q.takeUntil y hy).reachable))
  have hCF : C ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOver, hC⟩
  obtain ⟨s, hs, u, hu, hub⟩ := hHit C hCF
  have hsu : u = s := Finset.mem_singleton.mp hub
  subst hsu
  obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hu
  exact w.property hs

private theorem hasTreeWidthLE_one_isAcyclic {V : Type} {G : SimpleGraph V}
    (hG : HasTreeWidthLE G 1) : G.IsAcyclic := by
  classical
  obtain ⟨ι, T, B, hT, hcover, hEdge, hConv, hSize⟩ := hG
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ u _ hadj rest =>
    have hlen : 3 ≤ (Walk.cons hadj rest).length := hc.three_le_length
    have hnodup : rest.support.Nodup := by
      have h1 := hc.support_nodup
      simpa [Walk.support_cons] using h1
    have hrest_len : 2 ≤ rest.length := by simp [Walk.length_cons] at hlen; omega
    cases rest with
    | nil => simp at hrest_len
    | @cons _ w₁ _ hadj1 rest1 =>
      have hrest1_len : 1 ≤ rest1.length := by simp [Walk.length_cons] at hrest_len; omega
      have hrev_len : 1 ≤ rest1.reverse.length := by simpa using hrest1_len
      cases hrev : rest1.reverse with
      | nil => rw [hrev] at hrev_len; simp at hrev_len
      | @cons _ w₂ _ hadj2 midRev =>
        have hrest1_eq : rest1 = midRev.reverse.concat hadj2.symm := by
          have := congrArg Walk.reverse hrev
          simpa [Walk.concat_eq_append] using this
        let mid : G.Walk w₁ w₂ := midRev.reverse
        have hv_ne_u : v ≠ u := hadj.ne
        have hmid_ne_u : ∀ z ∈ mid.support, z ≠ u := by
          intro z hz hzu
          subst hzu
          have hsupp : (Walk.cons hadj1 rest1).support = z :: rest1.support := rfl
          rw [hsupp] at hnodup
          have hu_not : z ∉ rest1.support := (List.nodup_cons.mp hnodup).1
          apply hu_not
          rw [hrest1_eq, Walk.support_concat]
          exact List.mem_append_left _ hz
        have hmid_ne_v : ∀ z ∈ mid.support, z ≠ v := by
          intro z hz hzv
          subst hzv
          have hrev_nodup : rest1.reverse.support.Nodup := by
            rw [Walk.support_reverse, List.nodup_reverse]
            exact (List.nodup_cons.mp hnodup).2
          rw [hrev, Walk.support_cons] at hrev_nodup
          have hv_not : z ∉ midRev.support := (List.nodup_cons.mp hrev_nodup).1
          apply hv_not
          simpa [mid, Walk.support_reverse] using hz
        obtain ⟨s₁, hus₁, hw₁s₁⟩ := hEdge u w₁ hadj1
        obtain ⟨s₂, hvs₂, hw₂s₂⟩ := hEdge v w₂ hadj2
        obtain ⟨t₀, hvt₀, hut₀⟩ := hEdge v u hadj
        have hex : ∃ n : ℕ, ∃ t : ι, v ∈ B t ∧ u ∈ B t ∧ depth hT s₁ t = n :=
          ⟨depth hT s₁ t₀, t₀, hvt₀, hut₀, rfl⟩
        obtain ⟨t, hvt, hut, hdt⟩ := Nat.find_spec hex
        have hBt_sub : ∀ z ∈ B t, z = v ∨ z = u := by
          intro z hz
          have hpair : ({v, u} : Finset V) ⊆ B t := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hvt
            · rw [Finset.mem_singleton.mp hx]; exact hut
          have hcard : ({v, u} : Finset V).card = 2 := Finset.card_pair hv_ne_u
          have heq : ({v, u} : Finset V) = B t :=
            Finset.eq_of_subset_of_card_le hpair (by have := hSize t; omega)
          rw [← heq] at hz
          simpa using hz
        have hmid_not_Bt : ∀ z ∈ mid.support, z ∉ B t := by
          intro z hz hzt
          rcases hBt_sub z hzt with rfl | rfl
          · exact hmid_ne_v z hz rfl
          · exact hmid_ne_u z hz rfl
        have hts₁ : t ≠ s₁ := by
          intro hEq
          subst hEq
          exact hmid_not_Bt w₁ (Walk.start_mem_support mid) hw₁s₁
        cases hp : treePath hT t s₁ with
        | nil => exact hts₁ rfl
        | @cons _ t' _ htt' rest_p =>
          have hrest_isPath : rest_p.IsPath := by
            have h1 := treePath_isPath hT t s₁
            rw [hp] at h1
            exact h1.of_cons
          have ht_not_rest : t ∉ rest_p.support := by
            have h1 := treePath_isPath hT t s₁
            rw [hp] at h1
            exact ((Walk.cons_isPath_iff _ _).mp h1).2
          have hdt' : depth hT s₁ t' < depth hT s₁ t := by
            unfold depth
            rw [hp, ← eq_treePath hT hrest_isPath]
            simp
          have hut' : u ∈ B t' := by
            have hm : t' ∈ (treePath hT t s₁).support := by
              rw [hp, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
            exact hConv u t s₁ hut hus₁ (treePath hT t s₁) (treePath_isPath hT t s₁) t' hm
          obtain ⟨p_mid, hp_mid⟩ := bag_walk hT B hEdge (fun x a ha b hb => hConv x a b ha hb)
            id (fun _ _ he => he) mid.support.toFinset mid
            (fun z hz => List.mem_toFinset.mpr hz) s₁ hw₁s₁ s₂ hw₂s₂
          have ht_not_pmid : t ∉ p_mid.support := by
            intro hmem
            obtain ⟨z, hz, hzt⟩ := hp_mid t hmem
            exact hmid_not_Bt z (List.mem_toFinset.mp hz) hzt
          let q_t' : T.Walk t' s₂ := rest_p.append p_mid
          have ht_not_q : t ∉ q_t'.support := by
            intro hmem
            rw [Walk.support_append] at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact ht_not_rest h1
            · exact ht_not_pmid (List.mem_of_mem_tail h2)
          let p2 : T.Walk t s₂ := (q_t'.toPath : T.Walk t' s₂).cons htt'
          have hp2_isPath : p2.IsPath := by
            refine (Walk.cons_isPath_iff _ _).mpr ⟨q_t'.toPath.isPath, ?_⟩
            intro hmem
            exact ht_not_q (q_t'.support_toPath_subset_support hmem)
          have hvt' : v ∈ B t' := by
            have hm : t' ∈ p2.support := by
              simp [p2, Walk.support_cons]
            exact hConv v t s₂ hvt hvs₂ p2 hp2_isPath t' hm
          have hmin := Nat.find_min' hex ⟨t', hvt', hut', rfl⟩
          omega

private theorem upper_forest {V : Type} [Fintype V] (G : SimpleGraph V) (hAcyc : G.IsAcyclic)
    (r m : ℕ) (hm : 1 ≤ m) (p : V → ℕ) (hTotal : (∑ v, p v) ≤ r * m) :
    ∃ X : Finset V, X.card ≤ m - 1 ∧
      ∀ (v : V) (hv : v ∉ X), compPebbles G p X v hv ≤ r := by
  classical
  let rep : G.ConnectedComponent → V := fun c => c.exists_rep.choose
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c => c.exists_rep.choose_spec
  let isRep (v : V) : Prop := ∃ c : G.ConnectedComponent, rep c = v
  let T : SimpleGraph (Option V) :=
    { Adj := fun a b =>
        match a, b with
        | some u, some v => G.Adj u v
        | none, some v => isRep v
        | some u, none => isRep u
        | none, none => False
      symm := ⟨fun a b h => by
        cases a <;> cases b
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun a => by
        cases a with
        | none => exact id
        | some u => exact G.loopless.irrefl u⟩ }
  have hG_to_T : ∀ {u v : V}, G.Reachable u v → T.Reachable (some u) (some v) := by
    intro u v ⟨w⟩
    exact ⟨w.map ⟨some, fun h => h⟩⟩
  have hT_conn : T.Connected := by
    refine ⟨fun a b => ?_⟩
    have hnone : ∀ x : Option V, T.Reachable none x := by
      intro x
      cases x with
      | none => exact Reachable.refl _
      | some v =>
        let c := G.connectedComponentMk v
        have h1 : T.Adj none (some (rep c)) := ⟨c, rfl⟩
        have h2 : G.Reachable (rep c) v :=
          SimpleGraph.ConnectedComponent.eq.mp (hrep c)
        exact h1.reachable.trans (hG_to_T h2)
    exact (hnone a).symm.trans (hnone b)
  have hT_lift_aux : ∀ {a b : Option V} (w : T.Walk a b),
      none ∉ w.support →
      ∀ {u v : V}, a = some u → b = some v →
      ∃ w' : G.Walk u v, w'.support.map some = w.support ∧
        w'.edges.map (Sym2.map some) = w.edges := by
    intro a b w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Option.some.inj (hu.symm.trans hv)
      subst huv
      exact ⟨Walk.nil, by simp [hu], rfl⟩
    | @cons x y z hxy rest ih =>
      intro hw u v hu hv
      subst hu
      cases y with
      | none =>
        exfalso
        apply hw
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      | some y' =>
        have hGxy : G.Adj u y' := hxy
        have hrest : none ∉ rest.support := fun h => hw (List.mem_cons_of_mem _ h)
        obtain ⟨w', hw'_supp, hw'_edges⟩ := ih hrest rfl hv
        exact ⟨Walk.cons hGxy w', by simp [Walk.support_cons, hw'_supp],
          by simp [Walk.edges_cons, hw'_edges]⟩
  have hT_lift : ∀ {u v : V} (w : T.Walk (some u) (some v)),
      none ∉ w.support → G.Reachable u v := by
    intro u v w hw
    obtain ⟨w', _, _⟩ := hT_lift_aux w hw rfl rfl
    exact ⟨w'⟩
  have hT_acyc : T.IsAcyclic := by
    intro x c hc
    by_cases hmem : none ∈ c.support
    · let c' := c.rotate none hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hlen : 3 ≤ c'.length := hc'.three_le_length
      have hnodup : c'.support.tail.Nodup := hc'.support_nodup
      cases hceq : c' with
      | nil => exact hc'.ne_nil hceq
      | @cons _ a _ h1 rest =>
        cases a with
        | none => exact h1
        | some u =>
          have hrest_len : 2 ≤ rest.length := by
            rw [hceq, Walk.length_cons] at hlen; omega
          cases hrev : rest.reverse with
          | @cons _ b _ h2 midRev =>
            cases b with
            | none => exact h2
            | some v =>
              have hrest_eq : rest = midRev.reverse.concat h2.symm := by
                have := congrArg Walk.reverse hrev
                simpa [Walk.concat_eq_append] using this
              have huv : u ≠ v := by
                intro hEq
                subst hEq
                have htail : c'.support.tail = rest.support := by
                  rw [hceq, Walk.support_cons]; rfl
                rw [htail] at hnodup
                have hrest_len2 : 1 ≤ midRev.reverse.length := by
                  rw [hrest_eq, Walk.length_concat] at hrest_len; omega
                cases hm : midRev.reverse with
                | nil => rw [hm] at hrest_len2; simp at hrest_len2
                | @cons _ z _ hmid1 mid2 =>
                  rw [hrest_eq, hm, Walk.concat_cons, Walk.support_cons] at hnodup
                  have hnot : some u ∉ (mid2.concat h2.symm).support :=
                    (List.nodup_cons.mp hnodup).1
                  apply hnot
                  rw [Walk.support_concat]
                  exact List.mem_append_left _ (Walk.end_mem_support _)
              have hnone_mid : none ∉ midRev.reverse.support := by
                intro hnm
                have htail : c'.support.tail = rest.support := by
                  rw [hceq, Walk.support_cons]; rfl
                rw [htail, hrest_eq, Walk.support_concat] at hnodup
                have hrev_nodup : (none :: midRev.support).Nodup := by
                  have := List.nodup_reverse.mpr hnodup
                  simpa [Walk.support_reverse] using this
                have hnot : none ∉ midRev.support := (List.nodup_cons.mp hrev_nodup).1
                apply hnot
                simpa [Walk.support_reverse] using hnm
              have hreach : G.Reachable u v := hT_lift midRev.reverse hnone_mid
              obtain ⟨c₁, hc₁⟩ := h1
              obtain ⟨c₂, hc₂⟩ := h2
              have heq1 : G.connectedComponentMk u = c₁ := by rw [← hc₁, hrep]
              have heq2 : G.connectedComponentMk v = c₂ := by rw [← hc₂, hrep]
              have hc12 : c₁ = c₂ := by
                rw [← heq1, ← heq2]
                exact SimpleGraph.ConnectedComponent.eq.mpr hreach
              exact huv (by rw [← hc₁, ← hc₂, hc12])
    · cases x with
      | none => exact hmem (Walk.start_mem_support _)
      | some u =>
        obtain ⟨w', hw', hedge_map⟩ := hT_lift_aux c hmem rfl rfl
        apply hAcyc w'
        have hlen : 3 ≤ w'.length := by
          have h1 := hc.three_le_length
          have h2 : w'.support.length = c.support.length := by
            have := congrArg List.length hw'
            simpa using this
          simp only [Walk.length_support] at h2
          omega
        have hnodup : w'.support.tail.Nodup := by
          have h1 := hc.support_nodup
          rw [← hw', ← List.map_tail] at h1
          exact List.Nodup.of_map some h1
        have hne : w' ≠ Walk.nil := by
          intro h; rw [h] at hlen; simp at hlen
        have htrail : w'.IsTrail := by
          rw [Walk.isTrail_def]
          have h2 := hc.edges_nodup
          rw [← hedge_map] at h2
          exact List.Nodup.of_map (Sym2.map some) h2
        exact { edges_nodup := htrail.edges_nodup, ne_nil := hne, support_nodup := hnodup }
  have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
  let p' : Option V → ℕ := fun x => match x with | none => 0 | some v => p v
  have hTot' : (∑ x : Option V, p' x) ≤ r * m := by
    rw [Fintype.sum_option]
    simpa [p'] using hTotal
  obtain ⟨S, hScard, hScomp⟩ := upper_tree T hT r m hm p' hTot'
  let emb : V ↪ Option V := ⟨some, Option.some_injective V⟩
  let X : Finset V := Finset.univ.filter fun v => some v ∈ S
  refine ⟨X, ?_, ?_⟩
  · have hsub : X.map emb ⊆ S := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hv).2
    calc
      X.card = (X.map emb).card := (Finset.card_map emb).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ m - 1 := hScard
  · intro v hv
    have hvS : some v ∉ S := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hle := hScomp (some v) hvS
    unfold compPebbles at hle ⊢
    let R := {x : V // x ∉ X}
    let R' := {x : Option V // x ∉ S}
    let K : Set R := {w | (G.induce {x : V | x ∉ X}).Reachable ⟨v, hv⟩ w}
    let K' : Set R' := {w | (T.induce {x : Option V | x ∉ S}).Reachable ⟨some v, hvS⟩ w}
    change (∑ᶠ w ∈ K, p w.1) ≤ r
    change (∑ᶠ w ∈ K', p' w.1) ≤ r at hle
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite K)]
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite K')] at hle
    refine le_trans ?_ hle
    let f : R ↪ R' :=
      ⟨fun x => ⟨some x.1, fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
       fun a b h => Subtype.ext (Option.some_injective V (congrArg Subtype.val h))⟩
    have hmap : ((Set.toFinite K).toFinset).map f ⊆ (Set.toFinite K').toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      rw [Set.Finite.mem_toFinset] at hx ⊢
      obtain ⟨w⟩ := hx
      exact ⟨w.map ⟨f, fun h => h⟩⟩
    calc
      ∑ w ∈ (Set.toFinite K).toFinset, p w.1
          = ∑ w ∈ ((Set.toFinite K).toFinset).map f, p' w.1 := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ w ∈ (Set.toFinite K').toFinset, p' w.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.zero_le _)

private theorem upper_bound (k m : ℕ) (hm : 1 ≤ m) :
    IsSepBound k m (exactF k m) := by
  unfold exactF
  split_ifs with hk
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa using upper_general 0 m hm
    · intro V _ G hG r _ p hTot
      exact upper_forest G (hasTreeWidthLE_one_isAcyclic hG) r m hm p hTot
  · exact upper_general k m hm

/-!
Part 3: Lower bound for k ≤ 1
-/

private theorem lower_le_one (k m : ℕ) (hm : 1 ≤ m) (b : ℕ) (hb : IsSepBound k m b) :
    m - 1 ≤ b := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  have hm2 : 2 ≤ m := by omega
  let V := Fin (m - 1)
  let G : SimpleGraph V := ⊥
  have htw : HasTreeWidthLE G k := by
    let T : SimpleGraph (Option V) :=
      { Adj := fun a b =>
          match a, b with
          | none, some _ => True
          | some _, none => True
          | _, _ => False
        symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
        loopless := ⟨fun a => by cases a <;> exact id⟩ }
    have hconn : T.Connected := by
      refine ⟨fun a b => ?_⟩
      have hn : ∀ x : Option V, T.Reachable none x := by
        intro x; cases x with
        | none => exact Reachable.refl _
        | some v => exact SimpleGraph.Adj.reachable (show T.Adj none (some v) from trivial)
      exact (hn a).symm.trans (hn b)
    have hacyc : T.IsAcyclic := by
      intro x c hc
      have hlen := hc.three_le_length
      have hnodup := hc.support_nodup
      cases hceq : c with
      | nil => exact hc.ne_nil hceq
      | @cons _ y _ h1 rest =>
        cases x with
        | none =>
          cases y with
          | none => exact h1
          | some u =>
            cases rest with
            | @cons _ z _ h2 rest2 =>
              cases z with
              | some _ => exact h2
              | none =>
                cases rest2 with
                | nil => rw [hceq] at hlen; simp at hlen
                | @cons _ w _ h3 rest3 =>
                  rw [hceq] at hnodup
                  simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
                  exact hnodup.2.1 (Walk.end_mem_support rest3)
        | some u =>
          cases y with
          | some _ => exact h1
          | none =>
            cases rest with
            | @cons _ z _ h2 rest2 =>
              cases z with
              | none => exact h2
              | some v =>
                cases rest2 with
                | nil =>
                  rw [hceq] at hlen; simp at hlen
                | @cons _ w _ h3 rest3 =>
                  cases w with
                  | some _ => exact h3
                  | none =>
                    rw [hceq] at hnodup
                    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
                    have hnot : none ∉ (Walk.cons h3 rest3).support := hnodup.1
                    exact hnot (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    refine ⟨Option V, T, fun t => match t with | none => ∅ | some v => {v},
      ⟨hconn, hacyc⟩, ?_, ?_, ?_, ?_⟩
    · intro v; exact ⟨some v, Finset.mem_singleton_self v⟩
    · intro u v h; exact False.elim h
    · intro v s t hs ht w hw x hx
      cases s with
      | none => simp at hs
      | some u =>
        have hvu : v = u := Finset.mem_singleton.mp hs
        subst hvu
        cases t with
        | none => simp at ht
        | some u' =>
          have hvu' : v = u' := Finset.mem_singleton.mp ht
          subst hvu'
          have hw_nil : w = Walk.nil := by
            cases w with
            | nil => rfl
            | cons h1 rest =>
              have hnod := hw.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnod
              exact (hnod.1 (Walk.end_mem_support _)).elim
          subst hw_nil
          have hxEq : x = some v := by simpa using hx
          subst hxEq
          exact Finset.mem_singleton_self v
    · intro t; cases t <;> simp
  let r := m - 1
  have hr : 1 ≤ r := by omega
  let p : V → ℕ := fun _ => m
  have hTot : (∑ v : V, p v) ≤ r * m := by simp [p, V, r]
  obtain ⟨X, hXb, hXcomp⟩ := hb V G htw r hr p hTot
  have hall : ∀ v : V, v ∈ X := by
    intro v
    by_contra hv
    have hle := hXcomp v hv
    unfold compPebbles at hle
    let R := {x : V // x ∉ X}
    let K : Set R := {w | (G.induce {x : V | x ∉ X}).Reachable ⟨v, hv⟩ w}
    change (∑ᶠ w ∈ K, p w.1) ≤ r at hle
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite K)] at hle
    have hmem : (⟨v, hv⟩ : R) ∈ (Set.toFinite K).toFinset :=
      (Set.toFinite K).mem_toFinset.mpr (Reachable.refl _)
    have hge : p v ≤ ∑ w ∈ (Set.toFinite K).toFinset, p w.1 :=
      Finset.single_le_sum (f := fun w : R => p w.1) (fun _ _ => Nat.zero_le _) hmem
    have : m ≤ r := hge.trans hle
    omega
  have hcard : m - 1 ≤ X.card := by
    have hsub : (Finset.univ : Finset V) ⊆ X := fun v _ => hall v
    simpa [V] using Finset.card_le_card hsub
  exact hcard.trans hXb

/-!
Part 4: Generic Blob-Graph machinery for k ≥ 2 lower bounds
-/

section BlobGraph

variable {α β : Type}

private def skelGraph {B : ℕ} (bag : Fin B → Finset α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ i : Fin B, u ∈ bag i ∧ v ∈ bag i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hi => ⟨hi.2, hi.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem skelGraph_adj {B : ℕ} {bag : Fin B → Finset α} {u v : α} :
    (skelGraph bag).Adj u v ↔ u ≠ v ∧ ∃ i : Fin B, u ∈ bag i ∧ v ∈ bag i := Iff.rfl

private def blobGraph {B : ℕ} (bag : Fin B → Finset α) (attach : β → Finset α) (N : ℕ) :
    SimpleGraph (α ⊕ (β × Fin N)) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => (skelGraph bag).Adj u v
    | Sum.inl u, Sum.inr p => u ∈ attach p.1
    | Sum.inr p, Sum.inl u => u ∈ attach p.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x => by
    cases x with
    | inl u => exact (skelGraph bag).loopless.irrefl u
    | inr _ => exact id⟩

private theorem blobGraph_adj_inl {B : ℕ} {bag : Fin B → Finset α} {attach : β → Finset α}
    {N : ℕ} {u v : α} :
    (blobGraph bag attach N).Adj (Sum.inl u) (Sum.inl v) ↔ (skelGraph bag).Adj u v := Iff.rfl

private theorem blobGraph_adj_inl_inr {B : ℕ} {bag : Fin B → Finset α} {attach : β → Finset α}
    {N : ℕ} {u : α} {q : β × Fin N} :
    (blobGraph bag attach N).Adj (Sum.inl u) (Sum.inr q) ↔ u ∈ attach q.1 := Iff.rfl

private theorem blobGraph_adj_inr_inl {B : ℕ} {bag : Fin B → Finset α} {attach : β → Finset α}
    {N : ℕ} {q : β × Fin N} {v : α} :
    (blobGraph bag attach N).Adj (Sum.inr q) (Sum.inl v) ↔ v ∈ attach q.1 := Iff.rfl

private theorem blobGraph_adj_inr_inr {B : ℕ} {bag : Fin B → Finset α} {attach : β → Finset α}
    {N : ℕ} {p q : β × Fin N} :
    (blobGraph bag attach N).Adj (Sum.inr p) (Sum.inr q) ↔ False := Iff.rfl

private def pathTree {B : ℕ} (anchor : β → Fin B) (N : ℕ) :
    SimpleGraph (Fin B ⊕ (β × Fin N)) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | Sum.inl i, Sum.inr p => i = anchor p.1
    | Sum.inr p, Sum.inl i => i = anchor p.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x => by
    cases x with
    | inl i => omega
    | inr _ => exact id⟩

private theorem pathTree_adj_inl_inl {B : ℕ} {anchor : β → Fin B} {N : ℕ}
    {i j : Fin B} :
    (pathTree anchor N).Adj (Sum.inl i) (Sum.inl j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

private theorem pathTree_adj_inl_inr {B : ℕ} {anchor : β → Fin B} {N : ℕ}
    {i : Fin B} {p : β × Fin N} :
    (pathTree anchor N).Adj (Sum.inl i) (Sum.inr p) ↔ i = anchor p.1 := Iff.rfl

private theorem pathTree_adj_inr_inl {B : ℕ} {anchor : β → Fin B} {N : ℕ}
    {p : β × Fin N} {i : Fin B} :
    (pathTree anchor N).Adj (Sum.inr p) (Sum.inl i) ↔ i = anchor p.1 := Iff.rfl

private theorem pathTree_adj_inr_inr {B : ℕ} {anchor : β → Fin B} {N : ℕ}
    {p q : β × Fin N} :
    (pathTree anchor N).Adj (Sum.inr p) (Sum.inr q) ↔ False := Iff.rfl

private theorem pathTree_isTree {B : ℕ} (hB : 0 < B) (anchor : β → Fin B) (N : ℕ) :
    (pathTree anchor N).IsTree := by
  classical
  let T := pathTree anchor N
  have hpath_reach : ∀ (n : ℕ) (hn : n < B), T.Reachable (Sum.inl ⟨0, hB⟩) (Sum.inl ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact Reachable.refl _
    | succ n ih =>
      intro hn
      have h1 : T.Adj (Sum.inl ⟨n, by omega⟩) (Sum.inl ⟨n + 1, hn⟩) :=
        pathTree_adj_inl_inl.mpr (Or.inl rfl)
      exact (ih (by omega)).trans h1.reachable
  have : Nonempty (Fin B ⊕ (β × Fin N)) := ⟨Sum.inl ⟨0, hB⟩⟩
  have hconn : T.Connected := by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ x, T.Reachable (Sum.inl ⟨0, hB⟩) x := by
      intro x
      cases x with
      | inl i => exact hpath_reach i.1 i.2
      | inr p =>
        have h1 : T.Adj (Sum.inl (anchor p.1)) (Sum.inr p) :=
          pathTree_adj_inl_inr.mpr rfl
        exact (hpath_reach (anchor p.1).1 (anchor p.1).2).trans h1.reachable
    exact (h0 a).symm.trans (h0 b)
  have hacyc : T.IsAcyclic := by
    intro x c hc
    have hno_inr : ∀ p : β × Fin N, Sum.inr p ∉ c.support := by
      intro p hmem
      let c' := c.rotate (Sum.inr p) hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hlen := hc'.three_le_length
      have hnod := hc'.support_nodup
      cases hceq : c' with
      | nil => exact hc'.ne_nil hceq
      | @cons _ y _ h1 rest =>
        cases y with
        | inr _ => exact (pathTree_adj_inr_inr.mp h1).elim
        | inl i =>
          have hi : i = anchor p.1 := pathTree_adj_inr_inl.mp h1
          cases hrev : rest.reverse with
          | @cons _ z _ h2 midRev =>
            cases z with
            | inr _ => exact (pathTree_adj_inr_inr.mp h2).elim
            | inl j =>
              have hj : j = anchor p.1 := pathTree_adj_inr_inl.mp h2
              have hij : i = j := hi.trans hj.symm
              subst hij
              have hrest_eq : rest = midRev.reverse.concat h2.symm := by
                have := congrArg Walk.reverse hrev
                simpa [Walk.concat_eq_append] using this
              have hrest_len : 2 ≤ rest.length := by
                rw [hceq, Walk.length_cons] at hlen; omega
              have hmid_len : 1 ≤ midRev.reverse.length := by
                rw [hrest_eq, Walk.length_concat] at hrest_len; omega
              have htail : c'.support.tail = rest.support := by
                rw [hceq, Walk.support_cons]; rfl
              rw [htail] at hnod
              cases hm : midRev.reverse with
              | nil => rw [hm] at hmid_len; simp at hmid_len
              | @cons _ w _ hw1 mid2 =>
                rw [hrest_eq, hm, Walk.concat_cons, Walk.support_cons] at hnod
                have hnot := (List.nodup_cons.mp hnod).1
                apply hnot
                rw [Walk.support_concat]
                exact List.mem_append_left _ (Walk.end_mem_support _)
    -- All vertices in c.support are Sum.inl i; pick maximum index
    have hex_max : ∃ i : Fin B, Sum.inl i ∈ c.support ∧
        ∀ j : Fin B, Sum.inl j ∈ c.support → j.1 ≤ i.1 := by
      let S : Finset (Fin B) := Finset.univ.filter fun i => Sum.inl i ∈ c.support
      have hne : S.Nonempty := by
        cases x with
        | inl i => exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.start_mem_support _⟩⟩
        | inr p => exact (hno_inr p (Walk.start_mem_support _)).elim
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun j : Fin B => j.1) hne
      exact ⟨i, (Finset.mem_filter.mp hi).2, fun j hj =>
        hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    obtain ⟨i, hi, hmax⟩ := hex_max
    let c' := c.rotate (Sum.inl i) hi
    have hc' : c'.IsCycle := hc.rotate hi
    have hlen := hc'.three_le_length
    have hnod := hc'.support_nodup
    have hsupp_eq : ∀ z, z ∈ c'.support ↔ z ∈ c.support :=
      fun z => Walk.mem_support_rotate_iff c (Sum.inl i) hi
    cases hceq : c' with
    | nil => exact hc'.ne_nil hceq
    | @cons _ y _ h1 rest =>
      cases y with
      | inr p =>
        exact hno_inr p ((hsupp_eq _).mp (by rw [hceq, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)))
      | inl j1 =>
        have hj1_le : j1.1 ≤ i.1 := hmax j1 ((hsupp_eq _).mp (by rw [hceq, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)))
        have hj1_eq : j1.1 + 1 = i.1 := by
          rcases pathTree_adj_inl_inl.mp h1 with h1 | h1 <;> omega
        cases hrev : rest.reverse with
        | nil =>
          have : rest.length = 0 := by
            have := congrArg Walk.length hrev; simpa using this
          rw [hceq, Walk.length_cons] at hlen; omega
        | @cons _ z _ h2 midRev =>
          cases z with
          | inr p =>
            have hzm : Sum.inr p ∈ rest.support := by
              have : Sum.inr p ∈ rest.reverse.support := by
                rw [hrev, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
              simpa [Walk.support_reverse] using this
            exact hno_inr p ((hsupp_eq _).mp (by rw [hceq, Walk.support_cons]; exact List.mem_cons_of_mem _ hzm))
          | inl j2 =>
            have hj2_mem : Sum.inl j2 ∈ rest.support := by
              have : Sum.inl j2 ∈ rest.reverse.support := by
                rw [hrev, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
              simpa [Walk.support_reverse] using this
            have hj2_le : j2.1 ≤ i.1 := hmax j2 ((hsupp_eq _).mp (by rw [hceq, Walk.support_cons]; exact List.mem_cons_of_mem _ hj2_mem))
            have hj2_eq : j2.1 + 1 = i.1 := by
              rcases pathTree_adj_inl_inl.mp h2 with h2 | h2 <;> omega
            have hj12 : j1 = j2 := Fin.ext (by omega)
            subst hj12
            have hrest_eq : rest = midRev.reverse.concat h2.symm := by
              have := congrArg Walk.reverse hrev
              simpa [Walk.concat_eq_append] using this
            have hrest_len : 2 ≤ rest.length := by
              rw [hceq, Walk.length_cons] at hlen; omega
            have hmid_len : 1 ≤ midRev.reverse.length := by
              rw [hrest_eq, Walk.length_concat] at hrest_len; omega
            have htail : c'.support.tail = rest.support := by
              rw [hceq, Walk.support_cons]; rfl
            rw [htail] at hnod
            cases hm : midRev.reverse with
            | nil => rw [hm] at hmid_len; simp at hmid_len
            | @cons _ w _ hw1 mid2 =>
              rw [hrest_eq, hm, Walk.concat_cons, Walk.support_cons] at hnod
              have hnot := (List.nodup_cons.mp hnod).1
              apply hnot
              rw [Walk.support_concat]
              exact List.mem_append_left _ (Walk.end_mem_support _)
  exact ⟨hconn, hacyc⟩

private theorem pathTree_path_interval {B : ℕ} (anchor : β → Fin B) (N : ℕ)
    {i j : Fin B} (w : (pathTree anchor N).Walk (Sum.inl i) (Sum.inl j))
    (hw : w.IsPath) :
    ∀ x ∈ w.support, ∃ m : Fin B, x = Sum.inl m ∧ min i.1 j.1 ≤ m.1 ∧ m.1 ≤ max i.1 j.1 := by
  have hmono : ∀ (a b : Fin B), ∃ w₀ : (pathTree anchor N).Walk (Sum.inl a) (Sum.inl b),
      w₀.IsPath ∧ ∀ x ∈ w₀.support, ∃ m : Fin B, x = Sum.inl m ∧
        min a.1 b.1 ≤ m.1 ∧ m.1 ≤ max a.1 b.1 := by
    have hup : ∀ (d : ℕ) (a b : Fin B), a.1 + d = b.1 →
        ∃ w₀ : (pathTree anchor N).Walk (Sum.inl a) (Sum.inl b),
          w₀.IsPath ∧ ∀ x ∈ w₀.support, ∃ m : Fin B, x = Sum.inl m ∧
            a.1 ≤ m.1 ∧ m.1 ≤ b.1 := by
      intro d
      induction d with
      | zero =>
        intro a b h
        have hab : a = b := Fin.ext (by omega)
        subst hab
        exact ⟨Walk.nil, Walk.IsPath.nil, fun x hx => by
          simp at hx; exact ⟨a, hx, le_rfl, le_rfl⟩⟩
      | succ d ih =>
        intro a b h
        let a' : Fin B := ⟨a.1 + 1, by omega⟩
        obtain ⟨w', hw', hmem'⟩ := ih a' b (by simp [a']; omega)
        have hadj : (pathTree anchor N).Adj (Sum.inl a) (Sum.inl a') :=
          pathTree_adj_inl_inl.mpr (Or.inl rfl)
        refine ⟨Walk.cons hadj w', (Walk.cons_isPath_iff _ _).mpr ⟨hw', ?_⟩, ?_⟩
        · intro hmem
          obtain ⟨m, hm, hle, _⟩ := hmem' _ hmem
          have : a = m := Sum.inl.inj hm
          subst this
          simp [a'] at hle
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨a, rfl, le_rfl, by omega⟩
          · obtain ⟨m, hm, h1, h2⟩ := hmem' x hx
            exact ⟨m, hm, by simp [a'] at h1; omega, h2⟩
    intro a b
    by_cases hab : a.1 ≤ b.1
    · obtain ⟨w₀, hw₀, hm₀⟩ := hup (b.1 - a.1) a b (by omega)
      refine ⟨w₀, hw₀, fun x hx => ?_⟩
      obtain ⟨m, hm, h1, h2⟩ := hm₀ x hx
      exact ⟨m, hm, by omega, by omega⟩
    · obtain ⟨w₀, hw₀, hm₀⟩ := hup (a.1 - b.1) b a (by omega)
      refine ⟨w₀.reverse, hw₀.reverse, fun x hx => ?_⟩
      have hx' : x ∈ w₀.support := by simpa [Walk.support_reverse] using hx
      obtain ⟨m, hm, h1, h2⟩ := hm₀ x hx'
      exact ⟨m, hm, by omega, by omega⟩
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hT := pathTree_isTree hB anchor N
  obtain ⟨w₀, hw₀, hm₀⟩ := hmono i j
  have heq : w = w₀ := (hT.existsUnique_path _ _).unique hw hw₀
  rw [heq]
  exact hm₀

private theorem blobGraph_hasTreeWidthLE {B k : ℕ} (hB : 0 < B)
    (bag : Fin B → Finset α)
    (hcard : ∀ i, (bag i).card ≤ k + 1)
    (hcover : ∀ v : α, ∃ i, v ∈ bag i)
    (hinter : ∀ v : α, ∀ i j l : Fin B, i.1 ≤ j.1 → j.1 ≤ l.1 → v ∈ bag i → v ∈ bag l → v ∈ bag j)
    (anchor : β → Fin B) (attach : β → Finset α)
    (hattach_sub : ∀ b, attach b ⊆ bag (anchor b))
    (hattach_card : ∀ b, (attach b).card ≤ k)
    (N : ℕ) :
    HasTreeWidthLE (blobGraph bag attach N) k := by
  classical
  let G := blobGraph bag attach N
  let T := pathTree anchor N
  let inlEmb : α ↪ α ⊕ (β × Fin N) := ⟨Sum.inl, Sum.inl_injective⟩
  let B' : Fin B ⊕ (β × Fin N) → Finset (α ⊕ (β × Fin N)) := fun t =>
    match t with
    | Sum.inl i => (bag i).map inlEmb
    | Sum.inr p => insert (Sum.inr p) ((attach p.1).map inlEmb)
  refine ⟨Fin B ⊕ (β × Fin N), T, B', pathTree_isTree hB anchor N, ?_, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | inl u =>
      obtain ⟨i, hi⟩ := hcover u
      exact ⟨Sum.inl i, Finset.mem_map.mpr ⟨u, hi, rfl⟩⟩
    | inr p =>
      exact ⟨Sum.inr p, Finset.mem_insert_self _ _⟩
  · intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        obtain ⟨_, i, hui, hvi⟩ := skelGraph_adj.mp (blobGraph_adj_inl.mp hxy)
        exact ⟨Sum.inl i, Finset.mem_map.mpr ⟨u, hui, rfl⟩, Finset.mem_map.mpr ⟨v, hvi, rfl⟩⟩
      | inr p =>
        exact ⟨Sum.inr p, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, blobGraph_adj_inl_inr.mp hxy, rfl⟩),
          Finset.mem_insert_self _ _⟩
    | inr p =>
      cases y with
      | inl v =>
        exact ⟨Sum.inr p, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, blobGraph_adj_inr_inl.mp hxy, rfl⟩)⟩
      | inr _ => exact False.elim (blobGraph_adj_inr_inr.mp hxy)
  · intro v s t hs ht w hw x hx
    cases v with
    | inr p =>
      have hs_eq : s = Sum.inr p := by
        cases s with
        | inl i => simp [B', inlEmb] at hs
        | inr q =>
          simp only [B', Finset.mem_insert, Finset.mem_map, inlEmb, Function.Embedding.coeFn_mk] at hs
          rcases hs with h | ⟨_, _, h⟩
          · exact congrArg Sum.inr (Sum.inr.inj h.symm)
          · cases h
      have ht_eq : t = Sum.inr p := by
        cases t with
        | inl i => simp [B', inlEmb] at ht
        | inr q =>
          simp only [B', Finset.mem_insert, Finset.mem_map, inlEmb, Function.Embedding.coeFn_mk] at ht
          rcases ht with h | ⟨_, _, h⟩
          · exact congrArg Sum.inr (Sum.inr.inj h.symm)
          · cases h
      subst hs_eq; subst ht_eq
      have hwnil : w = Walk.nil := (pathTree_isTree hB anchor N).existsUnique_path _ _ |>.unique hw Walk.IsPath.nil
      subst hwnil
      simp at hx
      subst hx
      exact hs
    | inl u =>
      -- Helper: if u is in B' z, then z is inl i with u ∈ bag i, or z is inr p with u ∈ attach p.1
      let inBag (z : Fin B ⊕ (β × Fin N)) : Prop :=
        match z with
        | Sum.inl i => u ∈ bag i
        | Sum.inr p => u ∈ attach p.1
      have hmem_iff : ∀ z, Sum.inl u ∈ B' z ↔ inBag z := by
        intro z
        cases z with
        | inl i => simp [B', inlEmb, inBag]
        | inr p => simp [B', inlEmb, inBag]
      rw [hmem_iff] at hs ht
      -- If x = s or x = t, done immediately!
      by_cases hxs : x = s
      · subst hxs; exact (hmem_iff x).mpr hs
      by_cases hxt : x = t
      · subst hxt; exact (hmem_iff x).mpr ht
      -- Otherwise x is an interior vertex of the path w from s to t!
      -- Peel first step if s = Sum.inr p, and last step if t = Sum.inr q.
      have hpeel_left : ∀ {s' t' : Fin B ⊕ (β × Fin N)} (w' : T.Walk s' t'),
          w'.IsPath → inBag s' → inBag t' →
          ∀ y ∈ w'.support, y ≠ s' → y ≠ t' → Sum.inl u ∈ B' y := by
        intro s' t' w' hw' hs' ht' y hy hys hyt
        cases s' with
        | inl i =>
          cases t' with
          | inl j =>
            obtain ⟨m, rfl, h1, h2⟩ := pathTree_path_interval anchor N w' hw' y hy
            refine (hmem_iff (Sum.inl m)).mpr ?_
            by_cases hij : i.1 ≤ j.1
            · exact hinter u i m j (by omega) (by omega) hs' ht'
            · exact hinter u j m i (by omega) (by omega) ht' hs'
          | inr q =>
            cases hrev : w'.reverse with
            | @cons _ z _ hz rest =>
              cases z with
              | inr _ => exact (pathTree_adj_inr_inr.mp hz).elim
              | inl j =>
                have hj : j = anchor q.1 := pathTree_adj_inr_inl.mp hz
                have hy_rest : y ∈ rest.reverse.support := by
                  have hy_rev : y ∈ w'.reverse.support := by simpa [Walk.support_reverse] using hy
                  rw [hrev, Walk.support_cons] at hy_rev
                  rcases List.mem_cons.mp hy_rev with h | h
                  · exact (hyt h).elim
                  · simpa [Walk.support_reverse] using h
                have hrest_path : rest.reverse.IsPath := by
                  have h1 : w'.reverse.IsPath := hw'.reverse
                  rw [hrev] at h1
                  exact h1.of_cons.reverse
                obtain ⟨m, rfl, h1, h2⟩ := pathTree_path_interval anchor N rest.reverse hrest_path y hy_rest
                have huj : u ∈ bag j := hj ▸ hattach_sub q.1 ht'
                refine (hmem_iff (Sum.inl m)).mpr ?_
                by_cases hij : i.1 ≤ j.1
                · exact hinter u i m j (by omega) (by omega) hs' huj
                · exact hinter u j m i (by omega) (by omega) huj hs'
        | inr p =>
          cases w' with
          | nil =>
            simp at hy; exact (hys hy).elim
          | @cons _ z _ hz rest =>
            cases z with
            | inr _ => exact (pathTree_adj_inr_inr.mp hz).elim
            | inl i =>
              have hi : i = anchor p.1 := pathTree_adj_inr_inl.mp hz
              have hui : u ∈ bag i := hi ▸ hattach_sub p.1 hs'
              have hy_rest : y ∈ rest.support := by
                rw [Walk.support_cons] at hy
                rcases List.mem_cons.mp hy with h | h
                · exact (hys h).elim
                · exact h
              have hrest_path : rest.IsPath := hw'.of_cons
              cases t' with
              | inl j =>
                obtain ⟨m, rfl, h1, h2⟩ := pathTree_path_interval anchor N rest hrest_path y hy_rest
                refine (hmem_iff (Sum.inl m)).mpr ?_
                by_cases hij : i.1 ≤ j.1
                · exact hinter u i m j (by omega) (by omega) hui ht'
                · exact hinter u j m i (by omega) (by omega) ht' hui
              | inr q =>
                cases hrev : rest.reverse with
                | @cons _ z2 _ hz2 rest2 =>
                  cases z2 with
                  | inr _ => exact (pathTree_adj_inr_inr.mp hz2).elim
                  | inl j =>
                    have hj : j = anchor q.1 := pathTree_adj_inr_inl.mp hz2
                    have huj : u ∈ bag j := hj ▸ hattach_sub q.1 ht'
                    have hy_r2 : y ∈ rest2.reverse.support := by
                      have hy_rev : y ∈ rest.reverse.support := by simpa [Walk.support_reverse] using hy_rest
                      rw [hrev, Walk.support_cons] at hy_rev
                      rcases List.mem_cons.mp hy_rev with h | h
                      · exact (hyt h).elim
                      · simpa [Walk.support_reverse] using h
                    have hr2_path : rest2.reverse.IsPath := by
                      have h1 : rest.reverse.IsPath := hrest_path.reverse
                      rw [hrev] at h1
                      exact h1.of_cons.reverse
                    obtain ⟨m, rfl, h1, h2⟩ := pathTree_path_interval anchor N rest2.reverse hr2_path y hy_r2
                    refine (hmem_iff (Sum.inl m)).mpr ?_
                    by_cases hij : i.1 ≤ j.1
                    · exact hinter u i m j (by omega) (by omega) hui huj
                    · exact hinter u j m i (by omega) (by omega) huj hui
      exact hpeel_left w hw hs ht x hx hxs hxt
  · intro t
    cases t with
    | inl i =>
      simpa [B', Finset.card_map] using hcard i
    | inr p =>
      calc
        (B' (Sum.inr p)).card ≤ ((attach p.1).map inlEmb).card + 1 := Finset.card_insert_le _ _
        _ = (attach p.1).card + 1 := by rw [Finset.card_map]
        _ ≤ k + 1 := Nat.add_le_add_right (hattach_card p.1) 1

private def blobPebbles (wt : β → ℕ) (N : ℕ) : α ⊕ (β × Fin N) → ℕ
  | Sum.inl _ => 0
  | Sum.inr q => wt q.1

private theorem blobGraph_component_pebbles_ge {B : ℕ} [Fintype α] [Fintype β]
    (bag : Fin B → Finset α) (attach : β → Finset α) (wt : β → ℕ) (N : ℕ)
    (X : Finset (α ⊕ (β × Fin N)))
    (Wmax : ℕ) (hWmax : ∀ b, wt b ≤ Wmax)
    (S_sk : Finset α) (v₀ : α) (_hv₀S : v₀ ∈ S_sk) (hv₀X : Sum.inl v₀ ∉ X)
    (hreach : ∀ u ∈ S_sk, ∃ huX : Sum.inl u ∉ X,
      ((blobGraph bag attach N).induce {x | x ∉ X}).Reachable ⟨Sum.inl v₀, hv₀X⟩ ⟨Sum.inl u, huX⟩)
    (B_hit : Finset β)
    (hhit : ∀ b ∈ B_hit, ∃ u ∈ S_sk, u ∈ attach b) :
    N * (∑ b ∈ B_hit, wt b) ≤
      compPebbles (blobGraph bag attach N) (blobPebbles wt N)
        X (Sum.inl v₀) hv₀X + X.card * Wmax := by
  classical
  let G := blobGraph bag attach N
  let p := blobPebbles (α := α) wt N
  let R := {x : α ⊕ (β × Fin N) // x ∉ X}
  let K : Set R := {w | (G.induce {x | x ∉ X}).Reachable ⟨Sum.inl v₀, hv₀X⟩ w}
  unfold compPebbles
  change N * (∑ b ∈ B_hit, wt b) ≤ (∑ᶠ w ∈ K, p w.1) + X.card * Wmax
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite K)]
  let P : Finset (β × Fin N) := B_hit ×ˢ (Finset.univ : Finset (Fin N))
  have hP_sum : ∑ q ∈ P, wt q.1 = N * ∑ b ∈ B_hit, wt b := by
    rw [Finset.sum_product]
    simp [Finset.sum_const, Finset.mul_sum]
  let P_out := P.filter fun q => Sum.inr q ∉ X
  let P_in := P.filter fun q => Sum.inr q ∈ X
  have hsplit : ∑ q ∈ P, wt q.1 = (∑ q ∈ P_out, wt q.1) + (∑ q ∈ P_in, wt q.1) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not P (fun q => Sum.inr q ∈ X) (fun q => wt q.1)).symm
  rw [← hP_sum, hsplit]
  apply Nat.add_le_add
  · -- P_out embeds into (Set.toFinite K).toFinset
    let inrEmb : β × Fin N ↪ α ⊕ (β × Fin N) := ⟨Sum.inr, Sum.inr_injective⟩
    let K_val : Finset (α ⊕ (β × Fin N)) := ((Set.toFinite K).toFinset).map ⟨Subtype.val, Subtype.val_injective⟩
    have hKsum : ∑ w ∈ (Set.toFinite K).toFinset, p w.1 = ∑ x ∈ K_val, p x := by
      rw [Finset.sum_map]; rfl
    rw [hKsum]
    have hsub : P_out.map inrEmb ⊆ K_val := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hx
      have hqP := (Finset.mem_filter.mp hq).1
      have hqX := (Finset.mem_filter.mp hq).2
      have hqb : q.1 ∈ B_hit := (Finset.mem_product.mp hqP).1
      obtain ⟨u, huS, huatt⟩ := hhit q.1 hqb
      obtain ⟨huX, hru⟩ := hreach u huS
      have hadj : (G.induce {x | x ∉ X}).Adj ⟨Sum.inl u, huX⟩ ⟨Sum.inr q, hqX⟩ :=
        (blobGraph_adj_inl_inr (bag := bag) (attach := attach) (N := N)).mpr huatt
      have hmemK : (⟨Sum.inr q, hqX⟩ : R) ∈ (Set.toFinite K).toFinset :=
        (Set.toFinite K).mem_toFinset.mpr (hru.trans hadj.reachable)
      exact Finset.mem_map.mpr ⟨⟨Sum.inr q, hqX⟩, hmemK, rfl⟩
    calc
      ∑ q ∈ P_out, wt q.1 = ∑ x ∈ P_out.map inrEmb, p x := by
        rw [Finset.sum_map]; rfl
      _ ≤ ∑ x ∈ K_val, p x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  · -- P_in embeds into X, each wt q.1 ≤ Wmax
    let inrEmb : β × Fin N ↪ α ⊕ (β × Fin N) := ⟨Sum.inr, Sum.inr_injective⟩
    have hsub : P_in.map inrEmb ⊆ X := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hq).2
    have hcard_in : P_in.card ≤ X.card := by
      calc P_in.card = (P_in.map inrEmb).card := (Finset.card_map inrEmb).symm
        _ ≤ X.card := Finset.card_le_card hsub
    calc
      ∑ q ∈ P_in, wt q.1 ≤ ∑ _q ∈ P_in, Wmax := Finset.sum_le_sum fun q _ => hWmax q.1
      _ = P_in.card * Wmax := by simp
      _ ≤ X.card * Wmax := Nat.mul_le_mul_right Wmax hcard_in

end BlobGraph

/-!
Part 5: Lower bound for k ≥ 2, m = 2
-/

private theorem lower_ge_two_m_eq_two (k : ℕ) (hk : 2 ≤ k) (b : ℕ) (hb : IsSepBound k 2 b) :
    k + 1 ≤ b := by
  classical
  let bag : Fin 1 → Finset (Fin (k + 1)) := fun _ => Finset.univ
  let anchor : Fin (k + 1) → Fin 1 := fun _ => 0
  let attach : Fin (k + 1) → Finset (Fin (k + 1)) := fun r => Finset.univ.erase r
  let wt : Fin (k + 1) → ℕ := fun _ => 1
  let N := 2 * k + 2
  let r := k * N - (k + 1)
  have hr : 1 ≤ r := by
    have h1 : k + 2 ≤ k * (2 * k + 2) := by nlinarith
    dsimp only [r, N]
    omega
  let G := blobGraph bag attach N
  have htw : HasTreeWidthLE G k := by
    refine blobGraph_hasTreeWidthLE (by omega) bag ?_ ?_ ?_ anchor attach ?_ ?_ N
    · intro _; simp [bag]
    · intro v; exact ⟨0, Finset.mem_univ v⟩
    · intro v _ _ _ _ _ _ _; exact Finset.mem_univ v
    · intro _; exact Finset.subset_univ _
    · intro r; simp [attach]
  let p := blobPebbles (α := Fin (k + 1)) wt N
  have hTot : (∑ x, p x) ≤ r * 2 := by
    have hsum : (∑ x, p x) = (k + 1) * N := by
      rw [Fintype.sum_sum_type]
      simp [p, blobPebbles, wt, Finset.sum_const, mul_comm]
    rw [hsum]
    have h1 : k + 1 ≤ k * N := by dsimp only [N]; nlinarith
    have h2 : (k + 1) * N + 2 * (k + 1) ≤ 2 * (k * N) := by dsimp only [N]; nlinarith
    dsimp only [r]
    omega
  obtain ⟨X, hXb, hXcomp⟩ := hb _ G htw r hr p hTot
  by_contra hlt
  have hXk : X.card ≤ k := by omega
  have hex : ∃ v : Fin (k + 1), Sum.inl v ∉ X := by
    by_contra hall
    push Not at hall
    let inlEmb : Fin (k + 1) ↪ Fin (k + 1) ⊕ (Fin (k + 1) × Fin N) := ⟨Sum.inl, Sum.inl_injective⟩
    have hsub : (Finset.univ : Finset (Fin (k + 1))).map inlEmb ⊆ X := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact hall v
    have hcard : k + 1 ≤ X.card := by
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := hex
  have hge := blobGraph_component_pebbles_ge bag attach wt N X 1 (fun _ => le_rfl)
    {v} v (Finset.mem_singleton_self v) hv
    (fun u hu => by
      have : u = v := Finset.mem_singleton.mp hu
      subst this
      exact ⟨hv, Reachable.refl _⟩)
    (Finset.univ.erase v)
    (fun r hr => ⟨v, Finset.mem_singleton_self v, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1.symm, Finset.mem_univ _⟩⟩)
  have hsumB : ∑ b ∈ (Finset.univ.erase v : Finset (Fin (k + 1))), wt b = k := by
    simp [wt]
  rw [hsumB] at hge
  have hcomp : compPebbles (blobGraph bag attach N) (blobPebbles wt N) X (Sum.inl v) hv ≤ r :=
    hXcomp (Sum.inl v) hv
  have : N * k ≤ r + X.card * 1 := hge.trans (Nat.add_le_add_right hcomp (X.card * 1))
  have : k * N ≤ k * N - (k + 1) + k := by linarith
  have hkN : k + 1 ≤ k * N := by dsimp only [N]; nlinarith
  omega

/-!
Part 6: Lower bound for k ≥ 2, m ≥ 3
-/

private inductive Skel (k t : ℕ) where
  | x0 : Skel k t
  | L : Fin (t + 1) → Fin k → Skel k t
  | z : Fin t → Skel k t
  | R : Fin t → Fin 2 → Skel k t
  deriving DecidableEq

private def skelEquiv (k t : ℕ) :
    Skel k t ≃ Unit ⊕ (Fin (t + 1) × Fin k) ⊕ Fin t ⊕ (Fin t × Fin 2) where
  toFun
    | .x0 => Sum.inl ()
    | .L j r => Sum.inr (Sum.inl (j, r))
    | .z j => Sum.inr (Sum.inr (Sum.inl j))
    | .R j c => Sum.inr (Sum.inr (Sum.inr (j, c)))
  invFun
    | Sum.inl () => .x0
    | Sum.inr (Sum.inl (j, r)) => .L j r
    | Sum.inr (Sum.inr (Sum.inl j)) => .z j
    | Sum.inr (Sum.inr (Sum.inr (j, c))) => .R j c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨j, r⟩ | j | ⟨j, c⟩ <;> rfl

private instance (k t : ℕ) : Fintype (Skel k t) :=
  Fintype.ofEquiv _ (skelEquiv k t).symm

private inductive Blob (k t : ℕ) where
  | leftCap : Fin k → Blob k t
  | trans0 : Fin (t - 1) → Blob k t
  | trans1 : Fin (t - 1) → Fin (k - 1) → Blob k t
  | right1 : Blob k t
  | right2 : Blob k t
  | right3 : Blob k t
  deriving DecidableEq

private def blobEquiv (k t : ℕ) :
    Blob k t ≃ Fin k ⊕ Fin (t - 1) ⊕ (Fin (t - 1) × Fin (k - 1)) ⊕ Fin 3 where
  toFun
    | .leftCap r => Sum.inl r
    | .trans0 j => Sum.inr (Sum.inl j)
    | .trans1 j r => Sum.inr (Sum.inr (Sum.inl (j, r)))
    | .right1 => Sum.inr (Sum.inr (Sum.inr 0))
    | .right2 => Sum.inr (Sum.inr (Sum.inr 1))
    | .right3 => Sum.inr (Sum.inr (Sum.inr 2))
  invFun
    | Sum.inl r => .leftCap r
    | Sum.inr (Sum.inl j) => .trans0 j
    | Sum.inr (Sum.inr (Sum.inl (j, r))) => .trans1 j r
    | Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩)) => .right1
    | Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩)) => .right2
    | Sum.inr (Sum.inr (Sum.inr ⟨2, _⟩)) => .right3
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with r | j | ⟨j, r⟩ | f
    · rfl
    · rfl
    · rfl
    · fin_cases f <;> rfl

private instance (k t : ℕ) : Fintype (Blob k t) :=
  Fintype.ofEquiv _ (blobEquiv k t).symm

private def embL (k : ℕ) {t : ℕ} (j : Fin (t + 1)) : Fin k ↪ Skel k t :=
  ⟨Skel.L j, fun _ _ h => by injection h⟩
private theorem embL_apply (k : ℕ) {t : ℕ} (j : Fin (t + 1)) (r : Fin k) :
    embL k j r = Skel.L j r := rfl

private def embR (k : ℕ) {t : ℕ} (j : Fin t) : Fin 2 ↪ Skel k t :=
  ⟨Skel.R j, fun _ _ h => by injection h⟩
private theorem embR_apply (k : ℕ) {t : ℕ} (j : Fin t) (c : Fin 2) :
    embR k j c = Skel.R j c := rfl

private def embLeftCap (k t : ℕ) : Fin k ↪ Blob k t :=
  ⟨Blob.leftCap, fun _ _ h => by injection h⟩
private theorem embLeftCap_apply (k t : ℕ) (r : Fin k) :
    embLeftCap k t r = Blob.leftCap r := rfl

private def embTrans1 (k : ℕ) {t : ℕ} (j : Fin (t - 1)) : Fin (k - 1) ↪ Blob k t :=
  ⟨Blob.trans1 j, fun _ _ h => by injection h⟩
private theorem embTrans1_apply (k : ℕ) {t : ℕ} (j : Fin (t - 1)) (r : Fin (k - 1)) :
    embTrans1 k j r = Blob.trans1 j r := rfl

private def skelLo {k t : ℕ} : Skel k t → ℕ
  | .x0 => 0
  | .L j r => if j.1 = 0 then 0 else 4 * (j.1 - 1) + (if r.1 + 1 < k then 3 else 4)
  | .z j => 4 * j.1 + 1
  | .R j _ => 4 * j.1 + 2

private def skelHi {k t : ℕ} : Skel k t → ℕ
  | .x0 => 0
  | .L j _ => if j.1 < t then 4 * j.1 + 1 else 4 * t
  | .z j => 4 * j.1 + 2
  | .R j c => if c.1 = 0 then 4 * j.1 + 3 else 4 * j.1 + 4

private def skelBag (k t : ℕ) (i : Fin (4 * t + 1)) : Finset (Skel k t) :=
  Finset.univ.filter fun v => skelLo v ≤ i.1 ∧ i.1 ≤ skelHi v

private theorem skelBag_card_le {k t : ℕ} (hk : 2 ≤ k) (i : Fin (4 * t + 1)) :
    (skelBag k t i).card ≤ k + 1 := by
  by_cases hi0 : i.1 = 0
  · let S : Finset (Skel k t) :=
      insert Skel.x0 (Finset.univ.map ⟨Skel.L ⟨0, Nat.zero_lt_succ t⟩, fun {_ _} h => by injection h⟩)
    have hsub : skelBag k t i ⊆ S := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      cases v with
      | x0 => exact Finset.mem_insert_self _ _
      | L j r =>
        have hj0 : j.1 = 0 := by
          dsimp only [skelLo] at h
          split_ifs at h with h0 <;> omega
        have hj : j = ⟨0, Nat.zero_lt_succ t⟩ := Fin.ext hj0
        subst hj
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
      | z j => dsimp only [skelLo, skelHi] at h; omega
      | R j c => dsimp only [skelLo, skelHi] at h; omega
    calc (skelBag k t i).card ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.map _).card + 1 := Finset.card_insert_le _ _
      _ = k + 1 := by simp
  · let q := (i.1 - 1) / 4
    let rem := (i.1 - 1) % 4
    have hq_lt : q < t := by omega
    have hq_lt' : q < t + 1 := Nat.lt_succ_of_lt hq_lt
    have hq_succ : q + 1 < t + 1 := Nat.succ_lt_succ hq_lt
    have hi_eq : i.1 = 4 * q + rem + 1 := by omega
    have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
    rcases hrem with hrem | hrem | hrem | hrem
    · -- i = 4 * q + 1: subset of {z q} ∪ {L q r | r}
      let S : Finset (Skel k t) :=
        insert (Skel.z ⟨q, hq_lt⟩)
          (Finset.univ.map ⟨Skel.L ⟨q, hq_lt'⟩, fun {_ _} h => by injection h⟩)
      have hsub : skelBag k t i ⊆ S := by
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        cases v with
        | x0 => dsimp only [skelLo, skelHi] at h; omega
        | L j r =>
          have hj : j = ⟨q, hq_lt'⟩ := by
            apply Fin.ext; dsimp only
            dsimp only [skelLo, skelHi] at h
            split_ifs at h <;> omega
          subst hj
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        | z j =>
          have hj : j = ⟨q, hq_lt⟩ := by
            apply Fin.ext; dsimp only; dsimp only [skelLo, skelHi] at h; omega
          subst hj
          exact Finset.mem_insert_self _ _
        | R j c =>
          dsimp only [skelLo, skelHi] at h
          split_ifs at h <;> omega
      calc (skelBag k t i).card ≤ S.card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.map _).card + 1 := Finset.card_insert_le _ _
        _ = k + 1 := by simp
    · -- i = 4 * q + 2: subset of {z q, R q 0, R q 1}
      let S : Finset (Skel k t) := {Skel.z ⟨q, hq_lt⟩, Skel.R ⟨q, hq_lt⟩ 0, Skel.R ⟨q, hq_lt⟩ 1}
      have hsub : skelBag k t i ⊆ S := by
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        cases v with
        | x0 => dsimp only [skelLo, skelHi] at h; omega
        | L j r =>
          dsimp only [skelLo, skelHi] at h
          split_ifs at h <;> omega
        | z j =>
          have hj : j = ⟨q, hq_lt⟩ := by
            apply Fin.ext; dsimp only; dsimp only [skelLo, skelHi] at h; omega
          subst hj
          simp [S]
        | R j c =>
          have hj : j = ⟨q, hq_lt⟩ := by
            apply Fin.ext; dsimp only; dsimp only [skelLo, skelHi] at h; split_ifs at h <;> omega
          subst hj
          fin_cases c <;> simp [S]
      have hScard : S.card ≤ 3 := by
        calc S.card ≤ ({Skel.R ⟨q, hq_lt⟩ 0, Skel.R ⟨q, hq_lt⟩ 1} : Finset (Skel k t)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
      exact (Finset.card_le_card hsub).trans (hScard.trans (by omega))
    · -- i = 4 * q + 3: subset of {R q 0, R q 1} ∪ {L (q+1) r | r + 1 < k}
      let Fk : Finset (Fin k) := Finset.univ.filter fun r : Fin k => r.1 + 1 < k
      have hFk : Fk.card ≤ k - 1 := by
        have hsub : Fk ⊆ Finset.univ.erase ⟨k - 1, by omega⟩ := by
          intro r hr
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          have hr' := (Finset.mem_filter.mp hr).2
          intro heq
          have : r.1 = k - 1 := congrArg Fin.val heq
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
      let S : Finset (Skel k t) :=
        insert (Skel.R ⟨q, hq_lt⟩ 0)
          (insert (Skel.R ⟨q, hq_lt⟩ 1)
            (Fk.map ⟨Skel.L ⟨q + 1, hq_succ⟩, fun {_ _} h => by injection h⟩))
      have hsub : skelBag k t i ⊆ S := by
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        cases v with
        | x0 => dsimp only [skelLo, skelHi] at h; omega
        | L j r =>
          have hj : j = ⟨q + 1, hq_succ⟩ := by
            apply Fin.ext; dsimp only
            dsimp only [skelLo, skelHi] at h
            split_ifs at h <;> omega
          subst hj
          have hr : r.1 + 1 < k := by
            by_contra hge
            have hlo : skelLo (Skel.L ⟨q + 1, hq_succ⟩ r) ≤ i.1 := h.1
            have h1 : 4 * q + 4 ≤ i.1 := by simpa [skelLo, hge] using hlo
            omega
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))
        | z j => dsimp only [skelLo, skelHi] at h; omega
        | R j c =>
          have hj : j = ⟨q, hq_lt⟩ := by
            apply Fin.ext; dsimp only; dsimp only [skelLo, skelHi] at h; split_ifs at h <;> omega
          subst hj
          fin_cases c
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      calc (skelBag k t i).card ≤ S.card := Finset.card_le_card hsub
        _ ≤ (insert (Skel.R ⟨q, hq_lt⟩ 1) (Fk.map _)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((Fk.map _).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = Fk.card + 2 := by simp
        _ ≤ k + 1 := by omega
    · -- i = 4 * q + 4: subset of {R q 1} ∪ {L (q+1) r | r}
      let S : Finset (Skel k t) :=
        insert (Skel.R ⟨q, hq_lt⟩ 1)
          (Finset.univ.map ⟨Skel.L ⟨q + 1, hq_succ⟩, fun {_ _} h => by injection h⟩)
      have hsub : skelBag k t i ⊆ S := by
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        cases v with
        | x0 => dsimp only [skelLo, skelHi] at h; omega
        | L j r =>
          have hj : j = ⟨q + 1, hq_succ⟩ := by
            apply Fin.ext; dsimp only
            dsimp only [skelLo, skelHi] at h
            split_ifs at h <;> omega
          subst hj
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        | z j => dsimp only [skelLo, skelHi] at h; omega
        | R j c =>
          have hj : j = ⟨q, hq_lt⟩ := by
            apply Fin.ext; dsimp only; dsimp only [skelLo, skelHi] at h; split_ifs at h <;> omega
          subst hj
          have hc : c = 1 := by
            fin_cases c
            · dsimp only [skelLo, skelHi] at h; simp at h; omega
            · rfl
          subst hc
          exact Finset.mem_insert_self _ _
      calc (skelBag k t i).card ≤ S.card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.map _).card + 1 := Finset.card_insert_le _ _
        _ = k + 1 := by simp

private def blobAnchor {k t : ℕ} (ht : 1 ≤ t) : Blob k t → Fin (4 * t + 1)
  | .leftCap _ => ⟨0, by omega⟩
  | .trans0 j => ⟨4 * j.1 + 3, by omega⟩
  | .trans1 j _ => ⟨4 * j.1 + 4, by omega⟩
  | .right1 => ⟨4 * (t - 1) + 3, by omega⟩
  | .right2 => ⟨4 * (t - 1) + 4, by omega⟩
  | .right3 => ⟨4 * (t - 1) + 4, by omega⟩

private def blobAttach {k t : ℕ} (ht : 1 ≤ t) : Blob k t → Finset (Skel k t)
  | .leftCap r =>
      insert Skel.x0
        ((Finset.univ.erase r).map ⟨Skel.L ⟨0, by omega⟩, fun {_ _} h => by injection h⟩)
  | .trans0 j =>
      insert (Skel.R ⟨j.1, by omega⟩ 0)
        ((Finset.univ.filter fun r : Fin k => r.1 + 1 < k).map
          ⟨Skel.L ⟨j.1 + 1, by omega⟩, fun {_ _} h => by injection h⟩)
  | .trans1 j r =>
      insert (Skel.R ⟨j.1, by omega⟩ 1)
        ((Finset.univ.erase ⟨r.1, by omega⟩).map
          ⟨Skel.L ⟨j.1 + 1, by omega⟩, fun {_ _} h => by injection h⟩)
  | .right1 =>
      insert (Skel.R ⟨t - 1, by omega⟩ 0)
        ((Finset.univ.filter fun r : Fin k => r.1 + 1 < k).map
          ⟨Skel.L ⟨t, Nat.lt_succ_self t⟩, fun {_ _} h => by injection h⟩)
  | .right2 =>
      insert (Skel.R ⟨t - 1, by omega⟩ 1)
        ((Finset.univ.filter fun r : Fin k => 0 < r.1).map
          ⟨Skel.L ⟨t, Nat.lt_succ_self t⟩, fun {_ _} h => by injection h⟩)
  | .right3 =>
      Finset.univ.map ⟨Skel.L ⟨t, Nat.lt_succ_self t⟩, fun {_ _} h => by injection h⟩

private def blobWt {k t : ℕ} : Blob k t → ℕ
  | .leftCap _ => 2 * (k - 1)
  | .trans0 _ => k * (k - 1)
  | .trans1 _ _ => k
  | .right1 => k * (k - 1)
  | .right2 => k * (k - 1)
  | .right3 => k * (k - 1)

private theorem blobAttach_subset {k t : ℕ} (ht : 1 ≤ t) (b : Blob k t) :
    blobAttach ht b ⊆ skelBag k t (blobAnchor ht b) := by
  intro v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  cases b with
  | leftCap r =>
    simp only [blobAttach, blobAnchor, Finset.mem_insert, Finset.mem_map] at hv ⊢
    rcases hv with rfl | ⟨r', _, rfl⟩
    · simp [skelLo, skelHi]
    · simp [skelLo, skelHi]
  | trans0 j =>
    simp only [blobAttach, blobAnchor, Finset.mem_insert, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨r', hr', rfl⟩
    · simp [skelLo, skelHi]
    · change skelLo (Skel.L ⟨j.1 + 1, by omega⟩ r') ≤ 4 * j.1 + 3 ∧
        4 * j.1 + 3 ≤ skelHi (Skel.L ⟨j.1 + 1, by omega⟩ r')
      dsimp only [skelLo, skelHi]
      split_ifs <;> omega
  | trans1 j r =>
    simp only [blobAttach, blobAnchor, Finset.mem_insert, Finset.mem_map] at hv ⊢
    rcases hv with rfl | ⟨r', _, rfl⟩
    · simp [skelLo, skelHi]
    · change skelLo (Skel.L ⟨j.1 + 1, by omega⟩ r') ≤ 4 * j.1 + 4 ∧
        4 * j.1 + 4 ≤ skelHi (Skel.L ⟨j.1 + 1, by omega⟩ r')
      dsimp only [skelLo, skelHi]
      split_ifs <;> omega
  | right1 =>
    simp only [blobAttach, blobAnchor, Finset.mem_insert, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨r', hr', rfl⟩
    · simp [skelLo, skelHi]
    · change skelLo (Skel.L ⟨t, Nat.lt_succ_self t⟩ r') ≤ 4 * (t - 1) + 3 ∧
        4 * (t - 1) + 3 ≤ skelHi (Skel.L ⟨t, Nat.lt_succ_self t⟩ r')
      dsimp only [skelLo, skelHi]
      split_ifs <;> omega
  | right2 =>
    simp only [blobAttach, blobAnchor, Finset.mem_insert, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨r', _, rfl⟩
    · simp [skelLo, skelHi]
    · change skelLo (Skel.L ⟨t, Nat.lt_succ_self t⟩ r') ≤ 4 * (t - 1) + 4 ∧
        4 * (t - 1) + 4 ≤ skelHi (Skel.L ⟨t, Nat.lt_succ_self t⟩ r')
      dsimp only [skelLo, skelHi]
      split_ifs <;> omega
  | right3 =>
    simp only [blobAttach, blobAnchor, Finset.mem_map] at hv ⊢
    rcases hv with ⟨r', _, rfl⟩
    change skelLo (Skel.L ⟨t, Nat.lt_succ_self t⟩ r') ≤ 4 * (t - 1) + 4 ∧
      4 * (t - 1) + 4 ≤ skelHi (Skel.L ⟨t, Nat.lt_succ_self t⟩ r')
    dsimp only [skelLo, skelHi]
    split_ifs <;> omega

private theorem blobAttach_card_le {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (b : Blob k t) :
    (blobAttach ht b).card ≤ k := by
  have hlt : (Finset.univ.filter fun r : Fin k => r.1 + 1 < k).card ≤ k - 1 := by
    have hsub : (Finset.univ.filter fun r : Fin k => r.1 + 1 < k) ⊆
        Finset.univ.erase ⟨k - 1, by omega⟩ := by
      intro r hr
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      have hr' := (Finset.mem_filter.mp hr).2
      intro heq
      have : r.1 = k - 1 := congrArg Fin.val heq
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hpos : (Finset.univ.filter fun r : Fin k => 0 < r.1).card ≤ k - 1 := by
    have hsub : (Finset.univ.filter fun r : Fin k => 0 < r.1) ⊆
        Finset.univ.erase ⟨0, by omega⟩ := by
      intro r hr
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      have hr' := (Finset.mem_filter.mp hr).2
      intro heq
      have : r.1 = 0 := congrArg Fin.val heq
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  cases b with
  | leftCap r =>
    calc (blobAttach ht (Blob.leftCap r)).card
        ≤ ((Finset.univ.erase r).map _).card + 1 := Finset.card_insert_le _ _
      _ = k - 1 + 1 := by simp
      _ = k := by omega
  | trans0 j =>
    calc (blobAttach ht (Blob.trans0 j)).card
        ≤ ((Finset.univ.filter _).map _).card + 1 := Finset.card_insert_le _ _
      _ = (Finset.univ.filter _).card + 1 := by rw [Finset.card_map]
      _ ≤ k - 1 + 1 := Nat.add_le_add_right hlt 1
      _ = k := by omega
  | trans1 j r =>
    calc (blobAttach ht (Blob.trans1 j r)).card
        ≤ ((Finset.univ.erase _).map _).card + 1 := Finset.card_insert_le _ _
      _ = k - 1 + 1 := by simp
      _ = k := by omega
  | right1 =>
    calc (blobAttach ht Blob.right1).card
        ≤ ((Finset.univ.filter _).map _).card + 1 := Finset.card_insert_le _ _
      _ = (Finset.univ.filter _).card + 1 := by rw [Finset.card_map]
      _ ≤ k - 1 + 1 := Nat.add_le_add_right hlt 1
      _ = k := by omega
  | right2 =>
    calc (blobAttach ht Blob.right2).card
        ≤ ((Finset.univ.filter _).map _).card + 1 := Finset.card_insert_le _ _
      _ = (Finset.univ.filter _).card + 1 := by rw [Finset.card_map]
      _ ≤ k - 1 + 1 := Nat.add_le_add_right hpos 1
      _ = k := by omega
  | right3 =>
    simp [blobAttach]

private theorem blobWt_sum {k t : ℕ} (ht : 1 ≤ t) :
    (∑ b : Blob k t, blobWt b) = (2 * t + 3) * (k * (k - 1)) := by
  have heq : (∑ b : Blob k t, blobWt b) =
      ∑ x : Fin k ⊕ Fin (t - 1) ⊕ (Fin (t - 1) × Fin (k - 1)) ⊕ Fin 3,
        blobWt ((blobEquiv k t).symm x) :=
    Fintype.sum_equiv (blobEquiv k t) _ _ (fun b => by simp)
  rw [heq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three,
    blobEquiv, Equiv.coe_fn_symm_mk, blobWt, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  calc
    k * (2 * (k - 1)) + ((t - 1) * (k * (k - 1)) + ((t - 1) * (k - 1) * k +
        (k * (k - 1) + k * (k - 1) + k * (k - 1))))
        = (2 + (t - 1) + (t - 1) + 3) * (k * (k - 1)) := by ring
    _ = (2 * t + 3) * (k * (k - 1)) := by
        congr 1; omega

private theorem lower_ge_two_m_ge_three (k m : ℕ) (hk : 2 ≤ k) (hm : 3 ≤ m)
    (b : ℕ) (hb : IsSepBound k m b) :
    (k + 1) * (m - 1) ≤ b := by
  classical
  let t := m - 2
  have ht : 1 ≤ t := by omega
  let D := 2 * k * (k - 1)
  let Wmax := k * (k - 1)
  let s_need := (k + 1) * (m - 1)
  let N := 2 * m * s_need
  let r := (N - s_need) * D
  have hD_pos : 1 ≤ D := by
    dsimp only [D]
    have : 1 ≤ k - 1 := by omega
    nlinarith
  have hs_pos : 1 ≤ s_need := by
    dsimp only [s_need]
    have : 1 ≤ m - 1 := by omega
    nlinarith
  have hNs : s_need < N := by
    dsimp only [N]
    nlinarith
  have hr : 1 ≤ r := by
    dsimp only [r]
    have : 1 ≤ N - s_need := by omega
    nlinarith
  let bag := skelBag k t
  let anchor := blobAnchor (k := k) ht
  let attach := blobAttach (k := k) ht
  let wt := blobWt (k := k) (t := t)
  let G := blobGraph bag attach N
  have htw : HasTreeWidthLE G k := by
    refine blobGraph_hasTreeWidthLE (by omega) bag (skelBag_card_le hk) ?_ ?_
      anchor attach (blobAttach_subset ht) (blobAttach_card_le hk ht) N
    · intro v
      have hlo_hi : skelLo v ≤ skelHi v ∧ skelHi v ≤ 4 * t := by
        cases v with
        | x0 => simp [skelLo, skelHi]
        | L j r =>
          dsimp only [skelLo, skelHi]
          split_ifs <;> omega
        | z j => simp [skelLo, skelHi]; omega
        | R j c =>
          dsimp only [skelLo, skelHi]
          split_ifs <;> omega
      exact ⟨⟨skelLo v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlo_hi.1⟩⟩
    · intro v i j l hij hjl hi hl
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
  let p := blobPebbles (α := Skel k t) wt N
  have hTot : (∑ x, p x) ≤ r * m := by
    have hsum : (∑ x, p x) = N * (∑ bl : Blob k t, wt bl) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [p, blobPebbles, Finset.sum_const, Finset.mul_sum]
    rw [hsum, blobWt_sum ht]
    have h2t : 2 * t + 3 = 2 * m - 1 := by omega
    rw [h2t]
    -- Show N * ((2 * m - 1) * Wmax) ≤ (N - s_need) * D * m
    -- Note D = 2 * Wmax, so RHS = (2 * m * N - 2 * m * s_need) * Wmax = (2 * m * N - N) * Wmax = (2 * m - 1) * N * Wmax!
    have hEq : N * ((2 * m - 1) * (k * (k - 1))) = (N - s_need) * D * m := by
      have hD2 : D = 2 * (k * (k - 1)) := by dsimp [D]; ring
      rw [hD2]
      have hNs' : s_need ≤ N := le_of_lt hNs
      have h1 : (N - s_need) * (2 * (k * (k - 1))) * m =
          (2 * m * (N - s_need)) * (k * (k - 1)) := by ring
      rw [h1]
      have h2 : 2 * m * (N - s_need) = N * (2 * m - 1) := by
        have : 2 * m * N - 2 * m * s_need = 2 * m * (N - s_need) := (Nat.mul_sub_left_distrib _ _ _).symm
        rw [← this]
        have hNdef : 2 * m * s_need = N := rfl
        rw [hNdef]
        have : 2 * m * N - N = (2 * m - 1) * N := by
          rw [Nat.sub_mul, one_mul]
        rw [this, mul_comm]
      rw [h2]
      dsimp only [N]
      ring
    exact le_of_eq hEq
  obtain ⟨X, hXb, hXcomp⟩ := hb _ G htw r hr p hTot
  by_contra hlt
  have hXs : X.card < s_need := by omega
  have hWmax : ∀ bl : Blob k t, wt bl ≤ Wmax := by
    intro bl
    cases bl with
    | leftCap _ => exact Nat.mul_le_mul_right (k - 1) hk
    | trans0 _ => exact le_rfl
    | trans1 _ _ => exact Nat.le_mul_of_pos_right k (by omega)
    | right1 => exact le_rfl
    | right2 => exact le_rfl
    | right3 => exact le_rfl
  -- Key contradiction lemma: no connected skeleton set S_sk disjoint from X can hit blobs of weight ≥ D!
  have hno_heavy : ∀ (S_sk : Finset (Skel k t)) (v₀ : Skel k t),
      v₀ ∈ S_sk → ∀ (hv₀ : Sum.inl v₀ ∉ X),
      (∀ u ∈ S_sk, ∃ hu : Sum.inl u ∉ X,
        (G.induce {x | x ∉ X}).Reachable ⟨Sum.inl v₀, hv₀⟩ ⟨Sum.inl u, hu⟩) →
      ∀ (B_hit : Finset (Blob k t)),
      (∀ bl ∈ B_hit, ∃ u ∈ S_sk, u ∈ attach bl) →
      ∑ bl ∈ B_hit, wt bl < D := by
    intro S_sk v₀ hv₀S hv₀ hreach B_hit hhit
    by_contra hgeD
    push Not at hgeD
    have h1 := blobGraph_component_pebbles_ge bag attach wt N X Wmax hWmax
      S_sk v₀ hv₀S hv₀ hreach B_hit hhit
    have h2 : N * D ≤ N * ∑ bl ∈ B_hit, wt bl := Nat.mul_le_mul_left N hgeD
    have hcomp : compPebbles (blobGraph bag attach N) (blobPebbles wt N) X (Sum.inl v₀) hv₀ ≤ r :=
      hXcomp (Sum.inl v₀) hv₀
    have h3 : N * D ≤ r + X.card * Wmax := h2.trans (h1.trans (Nat.add_le_add_right hcomp (X.card * Wmax)))
    have h4 : X.card * Wmax < s_need * D := by
      have hWD : Wmax < D := by
        dsimp only [Wmax, D]
        have : 1 ≤ k - 1 := by omega
        nlinarith
      calc X.card * Wmax ≤ X.card * D := Nat.mul_le_mul_left _ (le_of_lt hWD)
        _ < s_need * D := Nat.mul_lt_mul_of_pos_right hXs hD_pos
    have h5 : r + s_need * D = N * D := by
      dsimp [r]
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hNs)]
    omega
  -- Helper: adjacent in skelGraph via a common bag
  have hadj_bag : ∀ {u v : Skel k t} (i : Fin (4 * t + 1)),
      u ≠ v → u ∈ bag i → v ∈ bag i → (skelGraph bag).Adj u v :=
    fun i hne hu hv => skelGraph_adj.mpr ⟨hne, i, hu, hv⟩
  -- Helper: singleton cannot hit weight ≥ D
  have hsingle : ∀ (v : Skel k t), Sum.inl v ∉ X →
      ∀ (B_hit : Finset (Blob k t)),
      (∀ bl ∈ B_hit, v ∈ attach bl) → ∑ bl ∈ B_hit, wt bl < D := by
    intro v hv B_hit hhit
    exact hno_heavy {v} v (Finset.mem_singleton_self v) hv
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact ⟨hv, Reachable.refl _⟩)
      B_hit (fun bl hbl => ⟨v, Finset.mem_singleton_self v, hhit bl hbl⟩)
  -- Helper: adjacent pair cannot hit weight ≥ D
  have hpair : ∀ (u v : Skel k t) (i : Fin (4 * t + 1)),
      u ≠ v → u ∈ bag i → v ∈ bag i →
      Sum.inl u ∉ X → Sum.inl v ∉ X →
      ∀ (B_hit : Finset (Blob k t)),
      (∀ bl ∈ B_hit, u ∈ attach bl ∨ v ∈ attach bl) → ∑ bl ∈ B_hit, wt bl < D := by
    intro u v i hne hui hvi huX hvX B_hit hhit
    have hadj : (G.induce {x | x ∉ X}).Adj ⟨Sum.inl u, huX⟩ ⟨Sum.inl v, hvX⟩ :=
      (blobGraph_adj_inl (bag := bag) (attach := attach) (N := N)).mpr (hadj_bag i hne hui hvi)
    refine hno_heavy {u, v} u (Finset.mem_insert_self _ _) huX ?_ B_hit ?_
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨huX, Reachable.refl _⟩
      · rw [Finset.mem_singleton.mp hw]
        exact ⟨hvX, hadj.reachable⟩
    · intro bl hbl
      rcases hhit bl hbl with h1 | h2
      · exact ⟨u, Finset.mem_insert_self _ _, h1⟩
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h2⟩
  -- Helper: triple u - z - v cannot hit weight ≥ D
  have htriple : ∀ (u z v : Skel k t) (i₁ i₂ : Fin (4 * t + 1)),
      u ≠ z → z ≠ v → u ∈ bag i₁ → z ∈ bag i₁ → z ∈ bag i₂ → v ∈ bag i₂ →
      Sum.inl u ∉ X → Sum.inl z ∉ X → Sum.inl v ∉ X →
      ∀ (B_hit : Finset (Blob k t)),
      (∀ bl ∈ B_hit, u ∈ attach bl ∨ v ∈ attach bl) → ∑ bl ∈ B_hit, wt bl < D := by
    intro u z v i₁ i₂ huz hzv hui₁ hzi₁ hzi₂ hvi₂ huX hzX hvX B_hit hhit
    have hadj1 : (G.induce {x | x ∉ X}).Adj ⟨Sum.inl z, hzX⟩ ⟨Sum.inl u, huX⟩ :=
      (blobGraph_adj_inl (bag := bag) (attach := attach) (N := N)).mpr (hadj_bag i₁ huz.symm hzi₁ hui₁)
    have hadj2 : (G.induce {x | x ∉ X}).Adj ⟨Sum.inl z, hzX⟩ ⟨Sum.inl v, hvX⟩ :=
      (blobGraph_adj_inl (bag := bag) (attach := attach) (N := N)).mpr (hadj_bag i₂ hzv hzi₂ hvi₂)
    refine hno_heavy {u, z, v} z (by simp) hzX ?_ B_hit ?_
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨huX, hadj1.reachable⟩
      · exact ⟨hzX, Reachable.refl _⟩
      · exact ⟨hvX, hadj2.reachable⟩
    · intro bl hbl
      rcases hhit bl hbl with h1 | h2
      · exact ⟨u, by simp, h1⟩
      · exact ⟨v, by simp, h2⟩
  -- Now establish all forced deletions in X_sk!
  let X_sk : Finset (Skel k t) := Finset.univ.filter fun v => Sum.inl v ∈ X
  -- 1. x0 ∈ X_sk
  have hx0_in : Skel.x0 ∈ X_sk := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hx0
    let B_left : Finset (Blob k t) :=
      Finset.univ.map (embLeftCap k t)
    have hsum : ∑ bl ∈ B_left, wt bl = D := by
      dsimp only [B_left]
      rw [Finset.sum_map]
      simp only [embLeftCap_apply, wt, blobWt, D,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hlt' := hsingle Skel.x0 hx0 B_left (fun bl hbl => by
      obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hbl
      exact Finset.mem_insert_self _ _)
    omega
  -- 2. All L ⟨t, _⟩ r ∈ X_sk
  have hU_in : ∀ r : Fin k, Skel.L ⟨t, Nat.lt_succ_self t⟩ r ∈ X_sk := by
    intro r'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hrX
    by_cases hr0 : r'.1 = 0
    · -- Hits right1 and right3
      have hlt' := hsingle _ hrX {Blob.right1, Blob.right3} (fun bl hbl => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbl
        rcases hbl with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        · exact Finset.mem_map.mpr ⟨r', Finset.mem_univ _, rfl⟩)
      have hsum : ∑ bl ∈ ({Blob.right1, Blob.right3} : Finset (Blob k t)), wt bl = D := by
        rw [Finset.sum_pair (by intro h; cases h)]
        dsimp [wt, blobWt, D]; ring
      omega
    · -- Hits right2 and right3
      have hlt' := hsingle _ hrX {Blob.right2, Blob.right3} (fun bl hbl => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbl
        rcases hbl with rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        · exact Finset.mem_map.mpr ⟨r', Finset.mem_univ _, rfl⟩)
      have hsum : ∑ bl ∈ ({Blob.right2, Blob.right3} : Finset (Blob k t)), wt bl = D := by
        rw [Finset.sum_pair (by intro h; cases h)]
        dsimp [wt, blobWt, D]; ring
      omega
  -- Helper: left blobs of block j (j : Fin t)
  let leftBlobs (j : Fin t) : Finset (Blob k t) :=
    if h : j.1 = 0 then
      Finset.univ.map (embLeftCap k t)
    else
      insert (Blob.trans0 ⟨j.1 - 1, by omega⟩)
        (Finset.univ.map (embTrans1 k ⟨j.1 - 1, by omega⟩))
  have hleftBlobs_sum : ∀ j : Fin t, ∑ bl ∈ leftBlobs j, wt bl = D := by
    intro j
    dsimp only [leftBlobs]
    split_ifs with hj0
    · rw [Finset.sum_map]
      simp only [embLeftCap_apply, wt, blobWt, D,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    · rw [Finset.sum_insert (by simp [embTrans1_apply]), Finset.sum_map]
      simp only [embTrans1_apply, wt, blobWt, D,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  -- Helper: right blobs of block j (j : Fin t)
  let rightBlobs (j : Fin t) : Finset (Blob k t) :=
    if h : j.1 + 1 < t then
      insert (Blob.trans0 ⟨j.1, by omega⟩)
        (Finset.univ.map (embTrans1 k ⟨j.1, by omega⟩))
    else
      {Blob.right1, Blob.right2}
  have hrightBlobs_sum : ∀ j : Fin t, ∑ bl ∈ rightBlobs j, wt bl = D := by
    intro j
    dsimp only [rightBlobs]
    split_ifs with hjt
    · rw [Finset.sum_insert (by simp [embTrans1_apply]), Finset.sum_map]
      simp only [embTrans1_apply, wt, blobWt, D,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    · rw [Finset.sum_pair (by intro h; cases h)]
      dsimp [wt, blobWt, D]; ring
  -- Disjointness of leftBlobs j and rightBlobs j!
  have hLR_disj : ∀ j : Fin t, Disjoint (leftBlobs j) (rightBlobs j) := by
    intro j
    refine Finset.disjoint_left.mpr ?_
    intro bl hL hR
    dsimp only [leftBlobs] at hL
    dsimp only [rightBlobs] at hR
    split_ifs at hL hR with hj0 hjt hjt
    · simp only [Finset.mem_map] at hL
      obtain ⟨_, _, rfl⟩ := hL
      simp [embLeftCap_apply, embTrans1_apply] at hR
    · simp only [Finset.mem_map] at hL
      obtain ⟨_, _, rfl⟩ := hL
      simp [embLeftCap_apply] at hR
    · simp only [Finset.mem_insert, Finset.mem_map] at hL hR
      rcases hL with rfl | ⟨_, _, rfl⟩ <;> rcases hR with h | ⟨_, _, h⟩
      · have : j.1 - 1 = j.1 := congrArg Fin.val (by injection h)
        omega
      · rw [embTrans1_apply] at h; cases h
      · rw [embTrans1_apply] at h; cases h
      · rw [embTrans1_apply, embTrans1_apply] at h
        injection h with hj _
        have : j.1 - 1 = j.1 := congrArg Fin.val hj.symm
        omega
    · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_singleton] at hL hR
      rcases hL with rfl | ⟨_, _, rfl⟩ <;> rcases hR with h | h
      · cases h
      · cases h
      · rw [embTrans1_apply] at h; cases h
      · rw [embTrans1_apply] at h; cases h
  -- Claim 3a: For every j : Fin t, at most 1 vertex of L j survives!
  have hL_surv : ∀ (j : Fin t) (r₁ r₂ : Fin k), r₁ ≠ r₂ →
      Sum.inl (Skel.L ⟨j.1, by omega⟩ r₁) ∉ X →
      Sum.inl (Skel.L ⟨j.1, by omega⟩ r₂) ∉ X → False := by
    intro j r₁ r₂ hne hr1 hr2
    let iBag : Fin (4 * t + 1) := ⟨4 * j.1 + 1, by omega⟩
    have hmemBag : ∀ r' : Fin k, Skel.L ⟨j.1, by omega⟩ r' ∈ bag iBag := by
      intro r'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [skelLo, skelHi]
      split_ifs <;> simp [iBag] <;> omega
    have hlt' := hpair (Skel.L ⟨j.1, by omega⟩ r₁) (Skel.L ⟨j.1, by omega⟩ r₂) iBag
      (fun h => hne (by injection h)) (hmemBag r₁) (hmemBag r₂) hr1 hr2 (leftBlobs j) ?_
    · rw [hleftBlobs_sum j] at hlt'; omega
    · intro bl hbl
      dsimp only [leftBlobs] at hbl
      split_ifs at hbl with hj0
      · obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hbl
        rw [embLeftCap_apply]
        have hjEq : (⟨j.1, by omega⟩ : Fin (t + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjEq]
        by_cases h1 : r₁ = r'
        · right
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨r₂, Finset.mem_erase.mpr ⟨fun h => hne (h1.trans h.symm), Finset.mem_univ _⟩, rfl⟩)
        · left
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨r₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, rfl⟩)
      · have hjEq : (⟨j.1, by omega⟩ : Fin (t + 1)) = ⟨(j.1 - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hjEq]
        rcases Finset.mem_insert.mp hbl with rfl | hbl
        · -- trans0: contains all r with r.1 + 1 < k. Since r₁ ≠ r₂, at least one has r.1 + 1 < k!
          by_cases h1 : r₁.1 + 1 < k
          · left
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
          · right
            have h2 : r₂.1 + 1 < k := by
              have := r₁.2; have := r₂.2
              have : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
              omega
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)
        · obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hbl
          rw [embTrans1_apply]
          by_cases h1 : r₁.1 = r'.1
          · right
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨r₂, Finset.mem_erase.mpr ⟨fun h => hne (Fin.ext (h1.trans (congrArg Fin.val h).symm)),
                Finset.mem_univ _⟩, rfl⟩)
          · left
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨r₁, Finset.mem_erase.mpr ⟨fun h => h1 (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩)
  -- Claim 3b: For every j : Fin t, at most 1 vertex of R j survives!
  have hR_surv : ∀ (j : Fin t),
      Sum.inl (Skel.R j 0) ∉ X → Sum.inl (Skel.R j 1) ∉ X → False := by
    intro j h0 h1
    let iBag : Fin (4 * t + 1) := ⟨4 * j.1 + 2, by omega⟩
    have hmemBag : ∀ c : Fin 2, Skel.R j c ∈ bag iBag := by
      intro c
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [skelLo, skelHi, iBag]
      split_ifs <;> omega
    have hlt' := hpair (Skel.R j 0) (Skel.R j 1) iBag (by intro h; cases h) (hmemBag 0) (hmemBag 1)
      h0 h1 (rightBlobs j) ?_
    · rw [hrightBlobs_sum j] at hlt'; omega
    · intro bl hbl
      dsimp only [rightBlobs] at hbl
      split_ifs at hbl with hjt
      · rcases Finset.mem_insert.mp hbl with rfl | hbl
        · left; exact Finset.mem_insert_self _ _
        · obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hbl
          right; exact Finset.mem_insert_self _ _
      · have ht1 : t - 1 < t := by omega
        have hjEq : j = ⟨t - 1, ht1⟩ := Fin.ext (by dsimp only; omega)
        subst hjEq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbl
        rcases hbl with rfl | rfl
        · left; exact Finset.mem_insert_self _ _
        · right; exact Finset.mem_insert_self _ _
  -- Claim 3c: Cannot have L j r, z j, and R j c all surviving!
  have hL_hit_half : ∀ (j : Fin t) (r' : Fin k),
      ∃ B1 : Finset (Blob k t), B1 ⊆ leftBlobs j ∧
        (∀ bl ∈ B1, Skel.L ⟨j.1, by omega⟩ r' ∈ attach bl) ∧
        Wmax ≤ ∑ bl ∈ B1, wt bl := by
    intro j r'
    by_cases hj0 : j.1 = 0
    · let B1 : Finset (Blob k t) :=
        (Finset.univ.erase r').map (embLeftCap k t)
      refine ⟨B1, ?_, ?_, ?_⟩
      · intro bl hbl
        obtain ⟨r'', _, rfl⟩ := Finset.mem_map.mp hbl
        dsimp only [leftBlobs]; rw [dif_pos hj0]
        exact Finset.mem_map.mpr ⟨r'', Finset.mem_univ _, rfl⟩
      · intro bl hbl
        obtain ⟨r'', hr'', rfl⟩ := Finset.mem_map.mp hbl
        rw [embLeftCap_apply]
        have hjEq : (⟨j.1, by omega⟩ : Fin (t + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjEq]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨r', Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr'').1.symm, Finset.mem_univ _⟩, rfl⟩)
      · dsimp only [B1]
        rw [Finset.sum_map]
        simp only [embLeftCap_apply, wt, blobWt, Wmax,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [mul_comm k (k - 1)]
        exact Nat.mul_le_mul_left (k - 1) (by omega)
    · have hjEq : (⟨j.1, by omega⟩ : Fin (t + 1)) = ⟨(j.1 - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hrk : r'.1 + 1 < k
      · refine ⟨{Blob.trans0 ⟨j.1 - 1, by omega⟩}, ?_, ?_, ?_⟩
        · intro bl hbl
          rw [Finset.mem_singleton.mp hbl]
          dsimp only [leftBlobs]; rw [dif_neg hj0]
          exact Finset.mem_insert_self _ _
        · intro bl hbl
          rw [Finset.mem_singleton.mp hbl, hjEq]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩)
        · simp [wt, blobWt, Wmax]
      · let B1 : Finset (Blob k t) :=
          Finset.univ.map (embTrans1 k ⟨j.1 - 1, by omega⟩)
        refine ⟨B1, ?_, ?_, ?_⟩
        · intro bl hbl
          obtain ⟨r'', _, rfl⟩ := Finset.mem_map.mp hbl
          dsimp only [leftBlobs]; rw [dif_neg hj0]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r'', Finset.mem_univ _, rfl⟩)
        · intro bl hbl
          obtain ⟨r'', _, rfl⟩ := Finset.mem_map.mp hbl
          rw [embTrans1_apply]
          rw [hjEq]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨r', Finset.mem_erase.mpr ⟨fun h => by
              have hval : r'.1 = r''.1 := congrArg Fin.val h
              have := r''.2; omega, Finset.mem_univ _⟩, rfl⟩)
        · dsimp only [B1]
          rw [Finset.sum_map]
          simp only [embTrans1_apply, wt, blobWt, Wmax,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [mul_comm]
  have hR_hit_half : ∀ (j : Fin t) (c : Fin 2),
      ∃ B2 : Finset (Blob k t), B2 ⊆ rightBlobs j ∧
        (∀ bl ∈ B2, Skel.R j c ∈ attach bl) ∧
        Wmax ≤ ∑ bl ∈ B2, wt bl := by
    intro j c
    by_cases hjt : j.1 + 1 < t
    · fin_cases c
      · refine ⟨{Blob.trans0 ⟨j.1, by omega⟩}, ?_, ?_, ?_⟩
        · intro bl hbl; rw [Finset.mem_singleton.mp hbl]
          dsimp only [rightBlobs]; rw [dif_pos hjt]; exact Finset.mem_insert_self _ _
        · intro bl hbl; rw [Finset.mem_singleton.mp hbl]; exact Finset.mem_insert_self _ _
        · simp [wt, blobWt, Wmax]
      · let B2 : Finset (Blob k t) :=
          Finset.univ.map (embTrans1 k ⟨j.1, by omega⟩)
        refine ⟨B2, ?_, ?_, ?_⟩
        · intro bl hbl
          obtain ⟨r'', _, rfl⟩ := Finset.mem_map.mp hbl
          dsimp only [rightBlobs]; rw [dif_pos hjt]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r'', Finset.mem_univ _, rfl⟩)
        · intro bl hbl; obtain ⟨r'', _, rfl⟩ := Finset.mem_map.mp hbl; exact Finset.mem_insert_self _ _
        · dsimp only [B2]
          rw [Finset.sum_map]
          simp only [embTrans1_apply, wt, blobWt, Wmax,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [mul_comm]
    · have ht1 : t - 1 < t := by omega
      have hjEq : j = ⟨t - 1, ht1⟩ := Fin.ext (by dsimp only; omega)
      subst hjEq
      fin_cases c
      · refine ⟨{Blob.right1}, ?_, ?_, ?_⟩
        · intro bl hbl; rw [Finset.mem_singleton.mp hbl]
          dsimp only [rightBlobs]; rw [dif_neg hjt]; exact Finset.mem_insert_self _ _
        · intro bl hbl; rw [Finset.mem_singleton.mp hbl]; exact Finset.mem_insert_self _ _
        · simp [wt, blobWt, Wmax]
      · refine ⟨{Blob.right2}, ?_, ?_, ?_⟩
        · intro bl hbl; rw [Finset.mem_singleton.mp hbl]
          dsimp only [rightBlobs]; rw [dif_neg hjt]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · intro bl hbl; rw [Finset.mem_singleton.mp hbl]; exact Finset.mem_insert_self _ _
        · simp [wt, blobWt, Wmax]
  have hLZR_surv : ∀ (j : Fin t) (r' : Fin k) (c : Fin 2),
      Sum.inl (Skel.L ⟨j.1, by omega⟩ r') ∉ X →
      Sum.inl (Skel.z j) ∉ X →
      Sum.inl (Skel.R j c) ∉ X → False := by
    intro j r' c hrX hzX hcX
    obtain ⟨B1, hB1sub, hB1att, hB1w⟩ := hL_hit_half j r'
    obtain ⟨B2, hB2sub, hB2att, hB2w⟩ := hR_hit_half j c
    have hdisj : Disjoint B1 B2 := (hLR_disj j).mono hB1sub hB2sub
    let i1 : Fin (4 * t + 1) := ⟨4 * j.1 + 1, by omega⟩
    let i2 : Fin (4 * t + 1) := ⟨4 * j.1 + 2, by omega⟩
    have hLbag : Skel.L ⟨j.1, by omega⟩ r' ∈ bag i1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [skelLo, skelHi]; split_ifs <;> simp [i1] <;> omega
    have hzbag1 : Skel.z j ∈ bag i1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [skelLo, skelHi, i1]
    have hzbag2 : Skel.z j ∈ bag i2 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [skelLo, skelHi, i2]
    have hRbag : Skel.R j c ∈ bag i2 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [skelLo, skelHi]; split_ifs <;> simp [i2]
    have hlt' := htriple _ _ _ i1 i2 (by intro h; cases h) (by intro h; cases h)
      hLbag hzbag1 hzbag2 hRbag hrX hzX hcX (B1 ∪ B2) (fun bl hbl => by
        rcases Finset.mem_union.mp hbl with h1 | h2
        · exact Or.inl (hB1att bl h1)
        · exact Or.inr (hB2att bl h2))
    rw [Finset.sum_union hdisj] at hlt'
    have hD2 : D = Wmax + Wmax := by dsimp [D, Wmax]; ring
    omega
  -- Now count deletions in each disjoint block j : Fin t!
  let Lset (j : Fin t) : Finset (Skel k t) :=
    Finset.univ.map (embL k ⟨j.1, by omega⟩)
  let Rset (j : Fin t) : Finset (Skel k t) :=
    Finset.univ.map (embR k j)
  let Block (j : Fin t) : Finset (Skel k t) :=
    insert (Skel.z j) (Lset j ∪ Rset j)
  have hBlock_card : ∀ j : Fin t, (Block j).card = k + 3 := by
    intro j
    have hdisj : Disjoint (Lset j) (Rset j) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      simp [Rset, embL_apply, embR_apply] at h2
    have hznot : Skel.z j ∉ Lset j ∪ Rset j := by
      simp [Lset, Rset, embL_apply, embR_apply]
    rw [Finset.card_insert_of_notMem hznot, Finset.card_union_of_disjoint hdisj]
    simp [Lset, Rset]
  have hBlock_del : ∀ j : Fin t, k + 1 ≤ (Block j ∩ X_sk).card := by
    intro j
    -- Show (Block j \ X_sk).card ≤ 2
    let surv := Block j \ X_sk
    have hL1 : (Lset j \ X_sk).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨r1, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp ha).1
      obtain ⟨r2, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hb).1
      by_contra hne
      have hne' : r1 ≠ r2 := fun h => hne (congrArg _ h)
      have h1 : Sum.inl (Skel.L ⟨j.1, by omega⟩ r1) ∉ X := fun h =>
        (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : Sum.inl (Skel.L ⟨j.1, by omega⟩ r2) ∉ X := fun h =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hL_surv j r1 r2 hne' h1 h2
    have hR1 : (Rset j \ X_sk).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨c1, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp ha).1
      obtain ⟨c2, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hb).1
      by_contra hne
      have h1 : Sum.inl (Skel.R j c1) ∉ X := fun h =>
        (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : Sum.inl (Skel.R j c2) ∉ X := fun h =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      fin_cases c1 <;> fin_cases c2
      · exact hne rfl
      · exact hR_surv j h1 h2
      · exact hR_surv j h2 h1
      · exact hne rfl
    have hsurv_le : surv.card ≤ 2 := by
      by_cases hz : Skel.z j ∈ X_sk
      · have hsub : surv ⊆ (Lset j \ X_sk) ∪ (Rset j \ X_sk) := by
          intro x hx
          have hB := (Finset.mem_sdiff.mp hx).1
          have hX := (Finset.mem_sdiff.mp hx).2
          rcases Finset.mem_insert.mp hB with rfl | hLR
          · exact (hX hz).elim
          · rcases Finset.mem_union.mp hLR with hL | hR
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL, hX⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hR, hX⟩)
        calc surv.card ≤ ((Lset j \ X_sk) ∪ (Rset j \ X_sk)).card := Finset.card_le_card hsub
          _ ≤ (Lset j \ X_sk).card + (Rset j \ X_sk).card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add hL1 hR1
      · have hzX : Sum.inl (Skel.z j) ∉ X := fun h =>
          hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hEmpty : Lset j \ X_sk = ∅ ∨ Rset j \ X_sk = ∅ := by
          by_contra hboth
          push Not at hboth
          obtain ⟨a, ha⟩ := hboth.1
          obtain ⟨b, hb⟩ := hboth.2
          obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp ha).1
          obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hb).1
          have hrX : Sum.inl (Skel.L ⟨j.1, by omega⟩ r') ∉ X := fun h =>
            (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hcX : Sum.inl (Skel.R j c) ∉ X := fun h =>
            (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact hLZR_surv j r' c hrX hzX hcX
        have hsub : surv ⊆ insert (Skel.z j) ((Lset j \ X_sk) ∪ (Rset j \ X_sk)) := by
          intro x hx
          have hB := (Finset.mem_sdiff.mp hx).1
          have hX := (Finset.mem_sdiff.mp hx).2
          rcases Finset.mem_insert.mp hB with rfl | hLR
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hLR with hL | hR
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL, hX⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hR, hX⟩))
        calc surv.card ≤ (insert (Skel.z j) ((Lset j \ X_sk) ∪ (Rset j \ X_sk))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Lset j \ X_sk) ∪ (Rset j \ X_sk)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 1 + 1 := by
              rcases hEmpty with hE | hE <;> simp [hE, hL1, hR1]
    have hpart := Finset.card_sdiff_add_card_inter (Block j) X_sk
    rw [hBlock_card j] at hpart
    dsimp only [surv] at hsurv_le
    omega
  -- Sum over pairwise disjoint pieces: {x0}, Uset, and Block j for j : Fin t
  let Uset : Finset (Skel k t) :=
    Finset.univ.map (embL k ⟨t, Nat.lt_succ_self t⟩)
  let allBlocks : Finset (Skel k t) := (Finset.univ : Finset (Fin t)).biUnion fun j => Block j ∩ X_sk
  have hblocks_disj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
      (fun j => Block j ∩ X_sk) := by
    intro j1 _ j2 _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    have hb1 := (Finset.mem_inter.mp h1).1
    have hb2 := (Finset.mem_inter.mp h2).1
    simp only [Block, Lset, Rset, Finset.mem_insert, Finset.mem_union, Finset.mem_map] at hb1 hb2
    rcases hb1 with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      rcases hb2 with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact hne (by injection h)
    · rw [embL_apply] at h; cases h
    · rw [embR_apply] at h; cases h
    · rw [embL_apply] at h; cases h
    · rw [embL_apply, embL_apply] at h
      injection h with hj _
      exact hne (Fin.ext (congrArg (Fin.val : Fin (t + 1) → ℕ) hj.symm))
    · rw [embL_apply, embR_apply] at h; cases h
    · rw [embR_apply] at h; cases h
    · rw [embR_apply, embL_apply] at h; cases h
    · rw [embR_apply, embR_apply] at h
      injection h with hj _
      exact hne hj.symm
  have hallBlocks_card : t * (k + 1) ≤ allBlocks.card := by
    rw [Finset.card_biUnion hblocks_disj]
    calc t * (k + 1) = ∑ _j : Fin t, (k + 1) := by simp
      _ ≤ ∑ j : Fin t, (Block j ∩ X_sk).card := Finset.sum_le_sum fun j _ => hBlock_del j
  have hdisj_x0_U : Disjoint ({Skel.x0} : Finset (Skel k t)) Uset := by
    simp [Uset, embL_apply]
  have hdisj_x0U_B : Disjoint ({Skel.x0} ∪ Uset) allBlocks := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
    have hbj := (Finset.mem_inter.mp hj).1
    simp only [Block, Lset, Rset, Finset.mem_insert, Finset.mem_union, Finset.mem_map] at hbj
    rcases Finset.mem_union.mp h1 with hx0 | hU
    · rw [Finset.mem_singleton.mp hx0] at hbj
      rcases hbj with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · rw [embL_apply] at h; cases h
      · rw [embR_apply] at h; cases h
    · obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hU
      rcases hbj with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rw [embL_apply] at h; cases h
      · rw [embL_apply, embL_apply] at h
        injection h with hj _
        have : j.1 = t := congrArg Fin.val hj
        omega
      · rw [embL_apply, embR_apply] at h; cases h
  have hsub_Xsk : ({Skel.x0} ∪ Uset) ∪ allBlocks ⊆ X_sk := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_union.mp h1 with hx0 | hU
      · rw [Finset.mem_singleton.mp hx0]; exact hx0_in
      · obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hU
        exact hU_in r'
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.mem_inter.mp hj).2
  have hXsk_ge : s_need ≤ X_sk.card := by
    have h1 := Finset.card_le_card hsub_Xsk
    rw [Finset.card_union_of_disjoint hdisj_x0U_B, Finset.card_union_of_disjoint hdisj_x0_U] at h1
    have hUcard : Uset.card = k := by simp [Uset]
    have hx0card : ({Skel.x0} : Finset (Skel k t)).card = 1 := Finset.card_singleton _
    rw [hx0card, hUcard] at h1
    have hs_eq : s_need = 1 + k + t * (k + 1) := by
      dsimp [s_need, t]
      have : m - 1 = (m - 2) + 1 := by omega
      rw [this]; ring
    omega
  have hXsk_le_X : X_sk.card ≤ X.card := by
    let inlEmb : Skel k t ↪ Skel k t ⊕ (Blob k t × Fin N) := ⟨Sum.inl, Sum.inl_injective⟩
    have hsub : X_sk.map inlEmb ⊆ X := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hv).2
    calc X_sk.card = (X_sk.map inlEmb).card := (Finset.card_map inlEmb).symm
      _ ≤ X.card := Finset.card_le_card hsub
  omega

private theorem lower_bound (k m : ℕ) (hm : 1 ≤ m) (b : ℕ) (hb : IsSepBound k m b) :
    exactF k m ≤ b := by
  unfold exactF
  split_ifs with hk
  · exact lower_le_one k m hm b hb
  · have hk2 : 2 ≤ k := by omega
    by_cases hm1 : m = 1
    · subst hm1; simp
    by_cases hm2 : m = 2
    · subst hm2
      simpa using lower_ge_two_m_eq_two k hk2 b hb
    · exact lower_ge_two_m_ge_three k m hk2 (by omega) b hb

theorem solution_main : ∀ (k m : ℕ), 1 ≤ m →
    IsLeast {b : ℕ | IsSepBound k m b} (exactF k m) := by
  intro k m hm
  exact ⟨upper_bound k m hm, fun b hb => lower_bound k m hm b hb⟩

end OMA.P_mo_226341_c3

theorem OMA.solution : type_of% @OMA.S_mo_226341_c3.main :=
  @OMA.P_mo_226341_c3.solution_main
