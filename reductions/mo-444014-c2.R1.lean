import OMAStatements.S_mo_444014_c2

-- Reduction mo-444014-c2.R1 of Skein tree depth on a minimal knot or link diagram
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_444014_c2_R1

open OMA.S_mo_444014_c2 Set

-- Composition and reversal for the oriented polygonal isotopy relation.
def H1 : Prop :=
  ∀ X Y Z, Diagram X → Diagram Y → Diagram Z →
    SameLink X Y → (SameLink X Z ↔ SameLink Y Z)

-- No nonempty set of positive crossing minima at a fixed level traps every
-- switch. One may first redraw a member without increasing its crossing count.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S : Set Drawing, S.Nonempty →
    (∀ X ∈ S, Diagram X ∧ crossings X = n ∧ Minimal X) →
    ∃ X ∈ S, ∃ D E F, SameLink X D ∧ Resolution D E F ∧ crossings D = n ∧ E ∉ S

-- The next two tests take labels r on links. Below n crossings, the labels
-- satisfy the local upper inequalities, and each nontrivial label can be
-- decreased on both branches at some crossing of a minimum diagram.
-- Test a single triple with cheaper representatives at both switch endpoints
-- when the triple itself has no simultaneous realization below n crossings.
def H3 : Prop :=
  ∀ (n : ℕ) (r : Drawing → ℕ),
    (∀ X Y, Diagram X → Diagram Y → SameLink X Y → r X = r Y) →
    (∀ D, Diagram D → crossings D = 0 → r D = 0) →
    (∀ D E F, Resolution D E F → crossings D < n → r D ≤ max (r E) (r F) + 1) →
    (∀ X, Diagram X → crossings X < n →
      (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
      ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧ crossings D < n ∧
        r E < r X ∧ r F < r X) →
    ∀ D E F, Resolution D E F → crossings D = n → ¬ Minimal D → ¬ Minimal E →
      (¬ ∃ X Y Z, Resolution X Y Z ∧ crossings X < n ∧
        SameLink D X ∧ SameLink E Y ∧ SameLink F Z) →
      r D ≤ max (r E) (r F) + 1

-- Test a simple path of switches through links of crossing number n. The two
-- ends and all smoothings have representatives below n. If no smoothing
-- accounts for the starting label, the final switch endpoint must account for it.
def H4 : Prop :=
  ∀ (n : ℕ) (r : Drawing → ℕ),
    (∀ X Y, Diagram X → Diagram Y → SameLink X Y → r X = r Y) →
    (∀ D, Diagram D → crossings D = 0 → r D = 0) →
    (∀ D E F, Resolution D E F → crossings D < n → r D ≤ max (r E) (r F) + 1) →
    (∀ X, Diagram X → crossings X < n →
      (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
      ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧ crossings D < n ∧
        r E < r X ∧ r F < r X) →
    ∀ (A B C : ℕ → Drawing) (k : ℕ), 0 < k →
    (∀ i ≤ k, Resolution (A i) (B i) (C i) ∧ crossings (A i) = n) →
    ¬ Minimal (A 0) → ¬ Minimal (B k) →
    (∀ i < k, Minimal (B i) ∧ SameLink (B i) (A (i+1))) →
    (∀ i j, i < j → j ≤ k → ¬ SameLink (B i) (B j)) →
    (∀ i ≤ k, r (C i) + i + 1 < r (A 0)) →
      r (A 0) ≤ r (B k) + k + 1

lemma link_refl (D : Drawing) : SameLink D D := by
  refine ⟨fun _ => Homeomorph.refl Space, rfl, continuous_snd, continuous_snd, ?_, ?_⟩
  · exact image_id _
  · intro e he
    refine ⟨e, he, 1/3, 2/3, 1/3, 2/3, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    all_goals norm_num
    exact fun t hl hu => ⟨t, ⟨hl, hu⟩, rfl⟩

lemma tree_diagram {D : Drawing} {k} (ht : Tree D k) : Diagram D := by
  cases ht with
  | leaf h _ _ _ => exact h
  | branch r _ _ _ _ => exact r.1

lemma projected_injective {e : Edge} (hne : e.1.1 ≠ e.2.1) :
    Function.Injective (fun t => (along e t).1) := by
  intro s t h
  by_contra hs
  apply hne
  have h' : (s - t) • (e.2.1 - e.1.1) = (0 : Plane) := by
    change (1 - s) • e.1.1 + s • e.2.1 = (1 - t) • e.1.1 + t • e.2.1 at h
    calc
      _ = ((1 - s) • e.1.1 + s • e.2.1) - ((1 - t) • e.1.1 + t • e.2.1) := by module
      _ = 0 := sub_eq_zero.mpr h
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hs))).symm

lemma no_self {D : Drawing} (hD : Diagram D) {e : Edge} (he : e ∈ D) :
    ¬ below e e := by
  rintro ⟨s, _, t, _, h, hl⟩
  have st := projected_injective (hD.2.2.2.2.2.2.1 e he).1 h
  exact (ne_of_lt hl) (congrArg (fun t => (along e t).2) st)

lemma cross_finite {D : Drawing} (hD : Diagram D) :
    {p : Edge × Edge | p.1 ∈ D ∧ p.2 ∈ D ∧ below p.1 p.2}.Finite :=
  (hD.1.prod hD.1).subset fun _ h => ⟨h.1, h.2.1⟩

lemma no_reverse {D : Drawing} (hD : Diagram D) {e f : Edge} (he : e ∈ D)
    (hf : f ∈ D) (h : below e f) : ¬ below f e := by
  have hne : e ≠ f := fun heq => no_self hD he (heq.symm ▸ h)
  obtain ⟨a, ha, b, hb, hc, hl⟩ := h
  have hn := (hD.2.2.2.2.2.2.2 e he f hf hne _ ⟨a,ha,rfl⟩ ⟨b,hb,hc.symm⟩).1
  rintro ⟨d, _, c, _, hc', hl'⟩
  have eq : a = c := by
    have p := congrArg Prod.fst hc
    have q := congrArg Prod.snd hc
    have r := congrArg Prod.fst hc'
    have s := congrArg Prod.snd hc'
    simp only [along, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at p q r s
    have hz : (a-c) * turn e f = 0 := by
      simp only [turn, Prod.fst_sub, Prod.snd_sub]
      linear_combination (f.2.1.2-f.1.1.2)*(p+r) - (f.2.1.1-f.1.1.1)*(q+s)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  subst c
  have eq' := projected_injective (hD.2.2.2.2.2.2.1 f hf).1 (hc.symm.trans hc'.symm)
  subst d
  exact lt_asymm hl hl'

-- Taking the determinant against the first diagonal gives a strictly
-- positive multiple of the original determinant if the new sides meet.
lemma sides_disjoint {e f : Edge} (hn : turn e f ≠ 0) (h : below e f)
    {x : Plane} (hl : interior (e.1, f.2) x) (hr : interior (f.1, e.2) x) : False := by
  obtain ⟨a, _, b, hb, hc, _⟩ := h
  obtain ⟨t, ht, ht'⟩ := hl
  obtain ⟨u, hu, hu'⟩ := hr
  have p := congrArg Prod.fst hc
  have q := congrArg Prod.snd hc
  have r := congrArg Prod.fst (ht'.trans hu'.symm)
  have s := congrArg Prod.snd (ht'.trans hu'.symm)
  simp only [along, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at p q r s
  have hz : (t*(1-b)+(1-u)*b) * turn e f = 0 := by
    simp only [turn, Prod.fst_sub, Prod.snd_sub]
    linear_combination (e.2.1.1-e.1.1.1)*(s - (1-t-u)*q) -
      (e.2.1.2-e.1.1.2)*(r - (1-t-u)*p)
  have hp := add_pos (mul_pos ht.1 (sub_pos.mpr hb.2)) (mul_pos (sub_pos.mpr hu.2) hb.1)
  exact (mul_ne_zero hp.ne' hn) hz

lemma shadow_injective {D : Drawing} (hD : Diagram D) : InjOn shadow D := by
  intro e he f hf h
  apply hD.2.2.2.1 he hf
  apply hD.2.2.2.2.2.1 (mem_image_of_mem _ he) (mem_image_of_mem _ hf)
  exact congrArg (fun p : Shadow => p.1) h

lemma under_card {D : Drawing} (hD : Diagram D) :
    {p : Shadow × Shadow | Under D p.1 p.2}.ncard = crossings D ∧
    {p : Shadow × Shadow | Under D p.1 p.2}.Finite := by
  let S := {p : Edge × Edge | p.1 ∈ D ∧ p.2 ∈ D ∧ below p.1 p.2}
  have hin : InjOn (fun p : Edge × Edge => (shadow p.1, shadow p.2)) S :=
    fun _ ha _ hb eq => Prod.ext
      (shadow_injective hD ha.1 hb.1 (congrArg (fun p : Shadow × Shadow => p.1) eq))
      (shadow_injective hD ha.2.1 hb.2.1 (congrArg (fun p : Shadow × Shadow => p.2) eq))
  have eq : {p : Shadow × Shadow | Under D p.1 p.2} =
      (fun p : Edge × Edge => (shadow p.1, shadow p.2)) '' S := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨e,he,f,hf,rfl,rfl,h⟩
      exact ⟨(e,f), ⟨he,hf,h⟩, rfl⟩
    · rintro ⟨⟨e,f⟩, ⟨he,hf,h⟩, h'⟩
      exact ⟨e, he, f, hf, congrArg Prod.fst h', congrArg Prod.snd h', h⟩
  rw [eq]
  exact ⟨hin.ncard_image, (cross_finite hD).image _⟩

-- Switching replaces a single ordered pair in the set of projected crossings.
lemma switch_count {D E F : Drawing} (res : Resolution D E F) :
    crossings E = crossings D := by
  obtain ⟨hD,hE,_,e,he,f,hf,h,_,_,hs,_⟩ := res
  let S := {p : Shadow × Shadow | Under D p.1 p.2 ∧ p ≠ (shadow e, shadow f)}
  have hfS : S.Finite := (under_card hD).2.subset (fun _ h => h.1)
  have h1 : {p : Shadow × Shadow | Under D p.1 p.2} =
      insert (shadow e, shadow f) S := by
    ext p
    change Under D p.1 p.2 ↔ p = (shadow e, shadow f) ∨
      (Under D p.1 p.2 ∧ p ≠ (shadow e, shadow f))
    constructor
    · exact fun hp => or_iff_not_imp_left.mpr (fun hn => ⟨hp, hn⟩)
    · rintro (rfl | hp)
      · exact ⟨e,he,f,hf,rfl,rfl,h⟩
      · exact hp.1
  have h2 : {p : Shadow × Shadow | Under E p.1 p.2} =
      insert (shadow f, shadow e) S := by
    ext ⟨u,v⟩
    simp only [S, mem_ofPred_eq, hs, mem_insert_iff, Prod.mk.injEq]
  have h3 : (shadow f, shadow e) ∉ S := by
    rintro ⟨⟨a,ha,b,hb,haf,hbe,hab⟩,_⟩
    have : a = f := shadow_injective hD ha hf haf
    have : b = e := shadow_injective hD hb he hbe
    subst a b
    exact no_reverse hD he hf h hab
  have h4 : (shadow e, shadow f) ∉ S := fun hp => hp.2 rfl
  rw [← (under_card hE).1, ← (under_card hD).1, h1, h2,
    ncard_insert_of_notMem h3 hfS, ncard_insert_of_notMem h4 hfS]

lemma localize {S : Set Plane} {e : Edge} {x : Plane} (ha : e.1.1 ∈ S) (hb : e.2.1 ∈ S)
    (hx : interior e x) : x ∈ convexHull ℝ S := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact convex_convexHull ℝ S (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)

lemma apart {T : Set Plane} {a b : Edge}
    (ha : ∀ t ∈ Ioo (0 : ℝ) 1, (along a t).1 ∉ convexHull ℝ T)
    (hb : b.1.1 ∈ T ∧ b.2.1 ∈ T) :
    ¬ below a b ∧ ¬ below b a := by
  constructor
  · rintro ⟨s,hs,t,ht,he,_⟩
    exact ha s hs (localize (e := b) hb.1 hb.2 ⟨t,ht,he.symm⟩)
  · rintro ⟨t,ht,s,hs,he,_⟩
    exact ha s hs (localize (e := b) hb.1 hb.2 ⟨t,ht,he⟩)

-- The old edges outside the quadrilateral see neither diagonal nor new side.
-- Their ordered crossings are precisely the crossings after smoothing.
lemma smooth_count {D E F : Drawing} (res : Resolution D E F) :
    crossings F + 1 = crossings D := by
  obtain ⟨hD,_,hF,e,he,f,hf,h,hi,_,_,rfl⟩ := res
  let R := D \ {e,f}
  let i : Edge := (e.1,f.2)
  let j : Edge := (f.1,e.2)
  let T : Set Plane := {e.1.1,e.2.1,f.1.1,f.2.1}
  have old {a} (ha : a ∈ R) : ∀ t ∈ Ioo (0 : ℝ) 1, (along a t).1 ∉ convexHull ℝ T :=
    hi a ha.1 (fun eq => ha.2 (Or.inl eq)) (fun eq => ha.2 (Or.inr eq))
  have ce : e.1.1 ∈ T ∧ e.2.1 ∈ T := by simp [T]
  have cf : f.1.1 ∈ T ∧ f.2.1 ∈ T := by simp [T]
  have ci : i.1.1 ∈ T ∧ i.2.1 ∈ T := ⟨ce.1,cf.2⟩
  have cj : j.1.1 ∈ T ∧ j.2.1 ∈ T := ⟨cf.1,ce.2⟩
  have casesD {a} (ha : a ∈ D) : a ∈ R ∨ a = e ∨ a = f := by
    by_cases h' : a ∈ ({e,f} : Drawing)
    · exact Or.inr h'
    · exact Or.inl ⟨ha,h'⟩
  have hn : turn e f ≠ 0 := by
    have hne : e ≠ f := fun heq => no_self hD he (heq.symm ▸ h)
    obtain ⟨a,ha,b,hb,hc,_⟩ := h
    exact (hD.2.2.2.2.2.2.2 e he f hf hne _ ⟨a,ha,rfl⟩ ⟨b,hb,hc.symm⟩).1
  have eqD : {p : Edge × Edge | p.1 ∈ D ∧ p.2 ∈ D ∧ below p.1 p.2} =
      insert (e,f) {p : Edge × Edge | p.1 ∈ R ∧ p.2 ∈ R ∧ below p.1 p.2} := by
    ext ⟨a,b⟩
    change (a ∈ D ∧ b ∈ D ∧ below a b) ↔ (a,b) = (e,f) ∨ (a ∈ R ∧ b ∈ R ∧ below a b)
    constructor
    · rintro ⟨ha,hb,hab⟩
      rcases casesD ha with h₁ | rfl | rfl <;> rcases casesD hb with h₂ | rfl | rfl
      · exact Or.inr ⟨h₁,h₂,hab⟩
      · exact ((apart (old h₁) ce).1 hab).elim
      · exact ((apart (old h₁) cf).1 hab).elim
      · exact ((apart (old h₂) ce).2 hab).elim
      · exact (no_self hD ha hab).elim
      · exact Or.inl rfl
      · exact ((apart (old h₂) cf).2 hab).elim
      · exact (no_reverse hD he hf h hab).elim
      · exact (no_self hD ha hab).elim
    · rintro (heq | ⟨ha,hb,hab⟩)
      · cases heq
        exact ⟨he,hf,h⟩
      · exact ⟨ha.1,hb.1,hab⟩
  have eqF : {p : Edge × Edge | p.1 ∈ R ∪ {i,j} ∧ p.2 ∈ R ∪ {i,j} ∧ below p.1 p.2} =
      {p : Edge × Edge | p.1 ∈ R ∧ p.2 ∈ R ∧ below p.1 p.2} := by
    ext ⟨a,b⟩
    change ((a ∈ R ∨ a = i ∨ a = j) ∧ (b ∈ R ∨ b = i ∨ b = j) ∧ below a b) ↔
      (a ∈ R ∧ b ∈ R ∧ below a b)
    constructor
    · rintro ⟨ha,hb,hab⟩
      rcases ha with h₁ | rfl | rfl <;> rcases hb with h₂ | rfl | rfl
      · exact ⟨h₁,h₂,hab⟩
      · exact ((apart (old h₁) ci).1 hab).elim
      · exact ((apart (old h₁) cj).1 hab).elim
      · exact ((apart (old h₂) ci).2 hab).elim
      · exact (no_self hF (Or.inr (Or.inl rfl)) hab).elim
      · obtain ⟨a,ha,b,hb,hc,_⟩ := hab
        exact (sides_disjoint hn h ⟨a,ha,rfl⟩ ⟨b,hb,hc.symm⟩).elim
      · exact ((apart (old h₂) cj).2 hab).elim
      · obtain ⟨a,ha,b,hb,hc,_⟩ := hab
        exact (sides_disjoint hn h ⟨b,hb,rfl⟩ ⟨a,ha,hc⟩).elim
      · exact (no_self hF (Or.inr (Or.inr rfl)) hab).elim
    · exact fun h => ⟨Or.inl h.1, Or.inl h.2.1,h.2.2⟩
  have hr : R.Finite := hD.1.subset (fun _ ha => ha.1)
  have hc : {p : Edge × Edge | p.1 ∈ R ∧ p.2 ∈ R ∧ below p.1 p.2}.Finite :=
    (hr.prod hr).subset fun _ hp => ⟨hp.1,hp.2.1⟩
  unfold crossings
  rw [eqD, eqF, ncard_insert_of_notMem (fun hp => hp.1.2 (Or.inl rfl)) hc]

-- Construct attainable heights using only minimum diagrams, at every node.
-- If any link is missing, choose the least crossing count of a missing
-- diagram. All such diagrams are minimum. A switch leaving this set and
-- the strictly smaller smoothing together contradict missingness.
lemma make_rank
    (eqv : H1)
    (escape : H2) :
    ∃ r : Drawing → ℕ, (∀ X Y, Diagram X → Diagram Y → SameLink X Y → r X = r Y) ∧
    (∀ D, Diagram D → crossings D = 0 → r D = 0) ∧
    (∀ D E F, Resolution D E F → Minimal D → r D ≤ max (r E) (r F) + 1) ∧
    ∀ X, Diagram X →
      (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
      ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧
        r E < r X ∧ r F < r X := by
  classical
  let G : (Drawing → ℕ → Prop) →o (Drawing → ℕ → Prop) :=
    { toFun := fun P X k => ¬ Diagram X ∨
        ∃ D, Diagram D ∧ SameLink X D ∧ Minimal D ∧
          ((crossings D = 0 ∧ k = 0) ∨
          ∃ E F i j, Resolution D E F ∧ P E i ∧ P F j ∧ k = max i j + 1)
      monotone' := by
        intro P Q hp X k h
        rcases h with hx | ⟨D,hd,s,m,ht⟩
        · exact Or.inl hx
        refine Or.inr ⟨D,hd,s,m,?_⟩
        rcases ht with z | ⟨E,F,i,j,res,he,hf,rfl⟩
        · exact Or.inl z
        exact Or.inr ⟨E,F,i,j,res,hp E i he,hp F j hf,rfl⟩ }
  let P := G.lfp
  have unfoldP (X k) : P X k ↔ ¬ Diagram X ∨
      ∃ D, Diagram D ∧ SameLink X D ∧ Minimal D ∧
        ((crossings D = 0 ∧ k = 0) ∨
        ∃ E F i j, Resolution D E F ∧ P E i ∧ P F j ∧ k = max i j + 1) := by
    change G.lfp X k ↔ G G.lfp X k
    rw [G.map_lfp]
  have iso {X Y} (hx : Diagram X) (hy : Diagram Y) (s : SameLink X Y) (k) :
      P X k ↔ P Y k := by
    rw [unfoldP, unfoldP]
    constructor
    · intro h
      obtain ⟨D,hd,hs,t⟩ := h.resolve_left (not_not.mpr hx)
      exact Or.inr ⟨D,hd,(eqv X Y D hx hy hd s).mp hs,t⟩
    · intro h
      obtain ⟨D,hd,hs,t⟩ := h.resolve_left (not_not.mpr hy)
      exact Or.inr ⟨D,hd,(eqv X Y D hx hy hd s).mpr hs,t⟩
  have vz {X} (hx : Diagram X) (hz : crossings X = 0) : P X 0 :=
    (unfoldP X 0).mpr (Or.inr ⟨X,hx,link_refl X,
      fun _ _ _ => le_trans hz.le (Nat.zero_le _),Or.inl ⟨hz,rfl⟩⟩)
  have total (X) : ∃ k, P X k := by
    by_contra h
    have bad : ∃ n, ∃ Y, crossings Y = n ∧ ¬∃ k, P Y k := ⟨_,X,rfl,h⟩
    let n := Nat.find bad
    let S : Set Drawing := {Y | crossings Y = n ∧ ¬∃ k, P Y k}
    have hne : S.Nonempty := Nat.find_spec bad
    have good {Y} (lt : crossings Y < n) : ∃ k, P Y k :=
      Classical.byContradiction fun h' => (Nat.find_min bad lt) ⟨Y,rfl,h'⟩
    have hs : ∀ Y ∈ S, Diagram Y ∧ crossings Y = n ∧ Minimal Y := by
      intro Y hy
      have hd : Diagram Y := by
        by_contra h'
        exact hy.2 ⟨0,(unfoldP Y 0).mpr (Or.inl h')⟩
      refine ⟨hd,hy.1,?_⟩
      intro Z hz s
      by_contra! h'
      rw [hy.1] at h'
      obtain ⟨k,hk⟩ := good h'
      exact hy.2 ⟨k,(iso hd hz s k).mpr hk⟩
    have pos : 0 < n := by
      obtain ⟨Y,hy⟩ := hne
      exact Nat.pos_of_ne_zero (fun h' => hy.2 ⟨0,vz (hs Y hy).1 (hy.1.trans h')⟩)
    obtain ⟨Y,hy,D,E,F,s,res,eq,he⟩ := escape n pos S hne hs
    have minD : Minimal D := by
      intro Z hz t
      rw [eq, ← hy.1]
      exact (hs Y hy).2.2 Z hz ((eqv Y D Z (hs Y hy).1 res.1 hz s).mpr t)
    obtain ⟨i,hi⟩ : ∃ i, P E i :=
      Classical.byContradiction fun hn => he ⟨(switch_count res).trans eq,hn⟩
    obtain ⟨j,hj⟩ := good (Nat.lt_of_succ_le ((smooth_count res).trans eq).le)
    exact hy.2 ⟨max i j + 1, (unfoldP Y _).mpr (Or.inr ⟨D,res.1,s,minD,
      Or.inr ⟨E,F,i,j,res,hi,hj,rfl⟩⟩)⟩
  let r := fun X => Nat.find (total X)
  have att (X) : P X (r X) := Nat.find_spec (total X)
  have lb {X k} (h : P X k) : r X ≤ k := Nat.find_min' (total X) h
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro X Y hx hy s
    exact le_antisymm (lb ((iso hx hy s _).mpr (att Y))) (lb ((iso hx hy s _).mp (att X)))
  · intro D hd hz
    exact Nat.eq_zero_of_le_zero (lb (vz hd hz))
  · intro D E F res m
    exact lb ((unfoldP D _).mpr (Or.inr ⟨D,res.1,link_refl D,m,
      Or.inr ⟨E,F,_,_,res,att E,att F,rfl⟩⟩))
  · intro X hx
    obtain ⟨D,hd,s,m,ht⟩ := ((unfoldP X _).mp (att X)).resolve_left (not_not.mpr hx)
    rcases ht with z | ⟨E,F,i,j,res,he,hf,hk⟩
    · exact Or.inl ⟨D,hd,s,z.1⟩
    exact Or.inr ⟨D,E,F,s,m,res,
      lt_of_le_of_lt (lb he) (by omega),lt_of_le_of_lt (lb hf) (by omega)⟩

lemma min_le
    (eqv : H1)
    {X D} (hx : Diagram X) (hd : Diagram D) (s : SameLink X D) (m : Minimal D) :
    crossings D ≤ crossings X :=
  m X hx ((eqv X D X hx hd hx s).mp (link_refl X))

-- A strictly decreasing rank gives an actual tree on a minimum diagram.
lemma realize (r : Drawing → ℕ)
    (tight : ∀ X, Diagram X →
      (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
      ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧
        r E < r X ∧ r F < r X) :
    ∀ X, Diagram X → ∃ D k, SameLink X D ∧ Minimal D ∧ Tree D k ∧ k ≤ r X := by
  suffices aux : ∀ n, ∀ X, Diagram X → r X = n →
      ∃ D k, SameLink X D ∧ Minimal D ∧ Tree D k ∧ k ≤ r X from
    fun X h => aux _ X h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hx eq
    rcases tight X hx with ⟨D,hd,s,hz⟩ | ⟨D,E,F,s,m,res,he,hf⟩
    · exact ⟨D,0,s,fun _ _ _ => le_trans hz.le (Nat.zero_le _),
        Tree.leaf hd hd (link_refl D) hz,Nat.zero_le _⟩
    obtain ⟨A,i,ha,_,ta,ia⟩ := ih _ (he.trans_eq eq) E res.2.1 rfl
    obtain ⟨B,j,hb,_,tb,ib⟩ := ih _ (hf.trans_eq eq) F res.2.2.1 rfl
    exact ⟨D,_,s,m,Tree.branch res ha hb ta tb, Nat.succ_le_of_lt
      (max_lt (ia.trans_lt he) (ib.trans_lt hf))⟩

-- Once the local inequality holds everywhere, the very same rank is
-- a lower bound on unrestricted trees, even after redrawing the children.
lemma lower (r : Drawing → ℕ)
    (inv : ∀ X Y, Diagram X → Diagram Y → SameLink X Y → r X = r Y)
    (zero : ∀ D, Diagram D → crossings D = 0 → r D = 0)
    (all : ∀ D E F, Resolution D E F → r D ≤ max (r E) (r F) + 1)
    {X h} (t : Tree X h) : r X ≤ h := by
  induction t with
  | leaf hx hd s z => exact le_of_eq ((inv _ _ hx hd s).trans (zero _ hd z))
  | branch res s t a b ih jh =>
    refine (all _ _ _ res).trans (Nat.succ_le_succ (max_le_max ?_ ?_))
    · rwa [inv _ _ res.2.1 (tree_diagram a) s]
    · rwa [inv _ _ res.2.2.1 (tree_diagram b) t]

-- Follow just the switched child. At each minimum reached use a rank
-- witness to continue. The switched ranks decrease strictly, so the walk
-- exits and cannot revisit a link. The index charges one unit per move.
lemma follow_switch
    (eqv : H1)
    (r : Drawing → ℕ)
    (tight : ∀ X, Diagram X →
      (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
      ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧
        r E < r X ∧ r F < r X)
    (n : ℕ) (hn : 0 < n) (b : ℕ) (D E F : Drawing)
    (res : Resolution D E F) (hc : crossings D = n) (he : r E < b) (hf : r F < b) :
    ∃ (A B C : ℕ → Drawing) (k : ℕ), A 0 = D ∧ B 0 = E ∧
      (∀ i j, i < j → j ≤ k → r (B j) < r (B i)) ∧
      (∀ i ≤ k, Resolution (A i) (B i) (C i) ∧ crossings (A i) = n) ∧
      ¬ Minimal (B k) ∧ (∀ i < k, Minimal (B i) ∧ SameLink (B i) (A (i+1))) ∧
      (∀ i ≤ k, r (C i) + i + 1 ≤ b) ∧ r (B k) + k + 1 ≤ b := by
  induction b generalizing D E F with
  | zero => omega
  | succ b ih =>
    by_cases m : OMA.S_mo_444014_c2.Minimal E
    · have ec := (switch_count res).trans hc
      rcases tight E res.2.1 with ⟨Z,hz,s,z⟩ | ⟨X,Y,Z,s,mx,rx,hy,hz⟩
      · have := m Z hz s
        omega
      have xc := le_antisymm (min_le eqv res.2.1 rx.1 s mx) (m _ rx.1 s)
      obtain ⟨A,B,C,k,hx,hy0,dec,step,last,mid,side,tail⟩ :=
        ih X Y Z rx (xc.trans ec) (by omega) (by omega)
      let push (d : Drawing) (a : ℕ → Drawing) : ℕ → Drawing
        | 0 => d
        | i+1 => a i
      refine ⟨push D A,push E B,push F C,k+1,rfl,rfl,?_,?_,last,?_,?_,?_⟩
      · rintro (_|i) (_|j) lt le
        · omega
        · change r (B j) < r E
          have h0 : r (B 0) < r E := hy0.symm ▸ hy
          by_cases z : j = 0
          · exact z.symm ▸ h0
          exact (dec 0 j (by omega) (by omega)).trans h0
        · omega
        · exact dec i j (Nat.lt_of_succ_lt_succ lt) (Nat.le_of_succ_le_succ le)
      · rintro (_|i) hi
        · exact ⟨res,hc⟩
        · exact step i (Nat.le_of_succ_le_succ hi)
      · rintro (_|i) hi
        · exact ⟨m,show SameLink E (A 0) from hx.symm ▸ s⟩
        · exact mid i (Nat.lt_of_succ_lt_succ hi)
      · rintro (_|i) hi
        · exact Nat.succ_le_of_lt hf
        · change r (C i) + (i+1) + 1 ≤ b+1
          have := side i (Nat.le_of_succ_le_succ hi)
          omega
      · change r (B k) + (k+1) + 1 ≤ b+1
        omega
    · refine ⟨fun _ => D,fun _ => E,fun _ => F,0,rfl,rfl,by intros; omega,fun _ _ => ⟨res,hc⟩,m,?_,?_,?_⟩
      · intro i hi
        omega
      · intro i hi
        change r F + i + 1 ≤ b+1
        omega
      · exact Nat.succ_le_of_lt he

-- Induct on the crossing count of the proposed resolution. A violation
-- would yield either a new single triple or a path with all costs too low.
lemma rank_inequality
    (eqv : H1)
    (one : H3)
    (many : H4)
    (r : Drawing → ℕ)
    (label : (∀ X Y, Diagram X → Diagram Y → SameLink X Y → r X = r Y) ∧
    (∀ D, Diagram D → crossings D = 0 → r D = 0) ∧
    (∀ D E F, Resolution D E F → Minimal D → r D ≤ max (r E) (r F) + 1) ∧
    ∀ X, Diagram X →
      (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
      ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧
        r E < r X ∧ r F < r X) :
    ∀ D E F, Resolution D E F → r D ≤ max (r E) (r F) + 1 := by
  obtain ⟨inv,zero,root,tight⟩ := label
  suffices go : ∀ n, ∀ D E F, Resolution D E F → crossings D = n →
      r D ≤ max (r E) (r F) + 1 from fun _ _ _ t => go _ _ _ _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have short : ∀ D E F, Resolution D E F → crossings D < n →
        r D ≤ max (r E) (r F) + 1 :=
      fun _ _ _ res lt => ih _ lt _ _ _ res rfl
    have witness : ∀ X, Diagram X → crossings X < n →
        (∃ D, Diagram D ∧ SameLink X D ∧ crossings D = 0) ∨
        ∃ D E F, SameLink X D ∧ Minimal D ∧ Resolution D E F ∧ crossings D < n ∧
          r E < r X ∧ r F < r X := by
      intro X hx lt
      rcases tight X hx with z | ⟨D,E,F,s,m,res,h⟩
      · exact Or.inl z
      exact Or.inr ⟨D,E,F,s,m,res,(min_le eqv hx res.1 s m).trans_lt lt,h⟩
    intro D E F res hc
    by_cases m : OMA.S_mo_444014_c2.Minimal D
    · exact root D E F res m
    have hn : 0 < n := by
      have := smooth_count res
      omega
    let b := max (r E) (r F) + 1
    obtain ⟨A,B,C,k,hA,_,dec,step,last,mid,side,tail⟩ :=
      follow_switch eqv r tight n hn b D E F res hc
        (Nat.lt_succ_of_le (le_max_left ..)) (Nat.lt_succ_of_le (le_max_right ..))
    change r D ≤ b
    rw [← hA] at m ⊢
    by_contra! high
    by_cases z : k = 0
    · subst k
      have h0 := (step 0 le_rfl).1
      have h : r (A 0) ≤ max (r (B 0)) (r (C 0)) + 1 := by
        by_cases lift : ∃ X Y Z, Resolution X Y Z ∧ crossings X < n ∧
            SameLink (A 0) X ∧ SameLink (B 0) Y ∧ SameLink (C 0) Z
        · obtain ⟨X,Y,Z,t,lt,sx,sy,sz⟩ := lift
          rw [inv _ _ h0.1 t.1 sx, inv _ _ h0.2.1 t.2.1 sy, inv _ _ h0.2.2.1 t.2.2.1 sz]
          exact short X Y Z t lt
        exact one n r inv zero short witness _ _ _ h0 (step 0 le_rfl).2 m last lift
      have := side 0 le_rfl
      omega
    have sep : ∀ i j, i < j → j ≤ k → ¬ SameLink (B i) (B j) := by
      intro i j hij hj s
      exact (dec i j hij hj).ne' (inv _ _ (step i (hij.le.trans hj)).1.2.1
        (step j hj).1.2.1 s)
    have h := many n r inv zero short witness A B C k (Nat.pos_of_ne_zero z)
      step m last mid sep (fun i hi => (side i hi).trans_lt high)
    exact (not_le_of_gt high) (h.trans tail)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_444014_c2.main := by
  intro eqv escape one many
  obtain ⟨r,label⟩ := make_rank eqv escape
  have all := rank_inequality eqv one many r label
  obtain ⟨inv,zero,_,tight⟩ := label
  intro L hl
  obtain ⟨D,k,s,m,t,h⟩ := realize r tight L hl
  refine ⟨D,k,s,m,t,?_⟩
  intro E j se te
  exact h.trans ((inv L E hl (tree_diagram te) se).le.trans (lower r inv zero all te))

end OMA.R_mo_444014_c2_R1
