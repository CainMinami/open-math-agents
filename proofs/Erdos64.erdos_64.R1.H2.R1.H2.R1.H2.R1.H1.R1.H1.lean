import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# The thirteen-vertex case with a vertex of degree four

The second layer consists of four pairs of siblings. Walking four steps in
this layer either gives an eight-cycle through the root or exchanges siblings.
-/

-- Step Erdos64.erdos_64.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Source: adapted from my PR #426111, adding the triangle component argument.
-- Credit: @sashaMSU
open SimpleGraph Finset
namespace LeafPath
variable {W : Type} {G : SimpleGraph W}

private lemma around {n : ℕ} (v : Fin (n+2) → W) (inj : Function.Injective v)
    (adj : ∀ i, G.Adj (v i) (v (i+1))) : cycleGraph (n+2) ⊑ G := by
  refine ⟨⟨⟨v, ?_⟩, inj⟩⟩
  intro i j h
  rcases cycleGraph_adj.mp h with e|e
  · have eq : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
    subst i
    exact (adj j).symm
  · have eq : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
    subst j
    exact adj i

private lemma eight {x a b c d e f g : W} (nd : [x,a,b,c,d,e,f,g].Nodup)
    (h1 : G.Adj x a) (h2 : G.Adj a b) (h3 : G.Adj b c)
    (h4 : G.Adj c d) (h5 : G.Adj d e) (h6 : G.Adj e f)
    (h7 : G.Adj f g) (h8 : G.Adj g x) : cycleGraph 8 ⊑ G := by
  apply around (n := 6) [x,a,b,c,d,e,f,g].get (List.nodup_iff_injective_get.mp nd)
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8




-- If every four steps switch a leaf to its unique sibling, eight steps
-- return to the start. The branch labels separate the remaining pairs.
private lemma leafCycle (L : Finset W) (p : W → W) (start : L.Nonempty)
    (step : ∀ a ∈ L, ∀ b : W, ∃ c ∈ L, G.Adj a c ∧ c ≠ b)
    (pair : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, p a = p b → p a = p c → a ≠ b → b ≠ c → a = c)
    (window : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, ∀ e ∈ L,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → c ≠ a → d ≠ b → e ≠ c →
      [a,b,c,d,e].Nodup ∧ p a = p e) : cycleGraph 8 ⊑ G := by
  obtain ⟨a, ha⟩ := start
  obtain ⟨b, hb, ab, _⟩ := step a ha a
  obtain ⟨c, hc, bc, ca⟩ := step b hb a
  obtain ⟨d, hd, cd, db⟩ := step c hc b
  obtain ⟨e, he, de, ec⟩ := step d hd c
  obtain ⟨f, hf, ef, fd⟩ := step e he d
  obtain ⟨g, hg, fg, ge⟩ := step f hf e
  obtain ⟨h, hh, gh, hf'⟩ := step g hg f
  obtain ⟨i, hi, hi', ig⟩ := step h hh g
  obtain ⟨w1, ae⟩ := window a ha b hb c hc d hd e he ab bc cd de ca db ec
  obtain ⟨w2, bf⟩ := window b hb c hc d hd e he f hf bc cd de ef db ec fd
  obtain ⟨w3, cg⟩ := window c hc d hd e he f hf g hg cd de ef fg ec fd ge
  obtain ⟨w4, dh⟩ := window d hd e he f hf g hg h hh de ef fg gh fd ge hf'
  obtain ⟨w5, ei⟩ := window e he f hf g hg h hh i hi ef fg gh hi' ge hf' ig
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true] at w1 w2 w3 w4 w5
  have ai : a = i := pair a ha e he i hi ae (ae.trans ei) (by grind only) (by grind only)
  subst i
  have nfg : p f ≠ p g := fun eq => by
    have := pair b hb f hf c hc bf (bf.trans (eq.trans cg.symm)) (by grind only) (by grind only)
    grind only
  have nfh : p f ≠ p h := fun eq => by
    have := pair b hb f hf d hd bf (bf.trans (eq.trans dh.symm)) (by grind only) (by grind only)
    grind only
  have ngh : p g ≠ p h := fun eq => by
    have := pair c hc g hg d hd cg (cg.trans (eq.trans dh.symm)) (by grind only) (by grind only)
    grind only
  refine eight ?_ ab bc cd de ef fg gh hi'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  repeat' apply And.intro
  all_goals grind only

-- A triangle among leaves consumes both available leaf edges at each vertex.
-- Delete such components in triples. Eight leaves cannot all disappear.
private lemma core [Fintype W] [DecidableRel G.Adj] (L : Finset W) (size : L.card = 8)
    (out : ∀ a ∈ L, ∃ d ∉ L, G.Adj a d)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → G.degree a = 3) :
    ∃ T ⊆ L, T.Nonempty ∧ (∀ a ∈ T, ∀ b ∈ L, G.Adj a b → b ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
  classical
  let ok (T : Finset W) := T.card % 3 = 2 ∧ ∀ a ∈ T, ∀ b ∈ L, G.Adj a b → b ∈ T
  have init : L ∈ L.powerset.filter ok :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),⟨by omega, fun _ _ _ h _ => h⟩⟩
  obtain ⟨T,ht,minT⟩ := exists_min_image _ Finset.card (show (L.powerset.filter ok).Nonempty from ⟨_,init⟩)
  obtain ⟨sub,modT,closed⟩ := mem_filter.mp ht
  have sub' := mem_powerset.mp sub
  refine ⟨T,sub',card_pos.mp (by omega),closed,?_⟩
  intro a ha b hb c hc ab bc ca
  have two (u v w : W) (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
      (uv : G.Adj u v) (vw : G.Adj v w) (wu : G.Adj w u)
      (y : W) (hy : y ∈ L) (uy : G.Adj u y) : y = v ∨ y = w := by
    obtain ⟨d,hd,ud⟩ := out u hu
    have vd : v ≠ d := by grind
    have wd : w ≠ d := by grind
    have eq : ({v,w,d} : Finset W) = G.neighborFinset u := by
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,uv,wu.symm,ud]
      · rw [card_neighborFinset_eq_degree,tri _ _ _ uv vw wu]
        simp [vw.ne,vd,wd]
    have h := (G.mem_neighborFinset _ _).mpr uy
    rw [← eq] at h
    simp only [mem_insert,mem_singleton] at h
    grind
  let D : Finset W := {a,b,c}
  have ds : D ⊆ T := by simp [D,insert_subset_iff,ha,hb,hc]
  have dc : D.card = 3 := by simp [D,ab.ne,bc.ne,ca.ne.symm]
  have count := card_sdiff_add_card_eq_card ds
  have h : T \ D ∈ L.powerset.filter ok := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans sub'),by
      refine ⟨by omega,?_⟩
      intro y hy z hz yz
      obtain ⟨yt,yd⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨closed _ yt _ hz yz,?_⟩
      simp only [D,mem_insert,mem_singleton] at yd ⊢
      rintro (rfl|rfl|rfl)
      · have := two _ _ _ (sub' ha) (sub' hb) (sub' hc) ab bc ca y (sub' yt) yz.symm
        tauto
      · have := two _ _ _ (sub' hb) (sub' hc) (sub' ha) bc ca ab y (sub' yt) yz.symm
        tauto
      · have := two _ _ _ (sub' hc) (sub' ha) (sub' hb) ca ab bc y (sub' yt) yz.symm
        tauto⟩
  have := minT _ h
  omega

open scoped Classical in
private lemma force [Fintype W] [DecidableRel G.Adj] (x : W)
    (mind : 3 ≤ G.minDegree) (dx : G.degree x = 4)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → G.degree a = 3)
    (common : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (bound : Fintype.card W ≤ 13) : cycleGraph 8 ⊑ G := by
  classical
  have sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a →
      a = b ∨ x = y := by
    intro a u b v au ub bv va
    by_cases h : a = b
    · exact Or.inl h
    right
    apply card_le_one.mp (common a b h)
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr au, (G.mem_neighborFinset _ _).mpr ub.symm⟩
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr va.symm, (G.mem_neighborFinset _ _).mpr bv⟩
  let R := G.neighborFinset x
  let branch := fun r => (G.neighborFinset r).erase x
  let L := R.biUnion branch
  have hr : R.card = 4 := by simp [R, dx]
  have first : ∀ r ∈ R, G.Adj x r := fun r h => (G.mem_neighborFinset x r).mp h
  have second : ∀ r b, b ∈ branch r ↔ b ≠ x ∧ G.Adj r b := by
    intro r b
    simp [branch]
  have dis : (R : Set W).PairwiseDisjoint branch := by
    intro r h s k ne
    refine Finset.disjoint_left.mpr fun b hb hc => ?_
    obtain ⟨nb, rb⟩ := (second r b).mp hb
    exact (sq x r b s (first r h) rb ((second s b).mp hc).2.symm
      (first s k).symm).elim nb.symm ne

  have sum : L.card = ∑ r ∈ R, (branch r).card := card_biUnion dis
  have two : ∀ r ∈ R, 2 ≤ (branch r).card := by
    intro r h
    have hx := (G.mem_neighborFinset r x).mpr (first r h).symm
    unfold branch
    rw [card_erase_of_mem hx, card_neighborFinset_eq_degree]
    have := G.minDegree_le_degree r
    omega
  have low : 8 ≤ L.card := by
    rw [sum]
    exact le_trans (by simp [hr] : 8 ≤ ∑ _r ∈ R, 2) (sum_le_sum two)
  have parents : ∀ b ∈ L, ∃ r ∈ R, G.Adj r b ∧ b ≠ x := by
    intro b hb
    obtain ⟨r, hr', br⟩ := mem_biUnion.mp hb
    exact ⟨r, hr', ((second r b).mp br).symm⟩
  choose! p hp using parents
  have sep : ∀ b ∈ L, b ∉ R := by
    intro b hb br
    obtain ⟨pr, pb, _⟩ := hp b hb
    exact (by decide : (4 : ℕ) ≠ 3) (dx.symm.trans (tri _ _ _ (first _ pr) pb (first _ br).symm))
  have xr : x ∉ R := fun h => (first x h).ne rfl
  have xl : x ∉ L := fun h => (hp x h).2.2 rfl
  have count : (insert x (R ∪ L)).card = 5 + L.card := by
    have rl : Disjoint R L := Finset.disjoint_left.mpr fun b br bl => sep b bl br
    rw [card_insert_of_notMem (by simp [xr, xl]), card_union_of_disjoint rl, hr]
    omega
  have high := card_le_univ (insert x (R ∪ L))
  have allv : insert x (R ∪ L) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  have exactTwo : ∀ r ∈ R, (branch r).card = 2 := by
    intro r h
    by_contra hn
    have lt := Finset.sum_lt_sum two ⟨r, h, lt_of_le_of_ne (two r h) (Ne.symm hn)⟩
    rw [← sum, sum_const, smul_eq_mul, hr] at lt
    omega
  have step : ∀ a ∈ L, ∀ b : W, ∃ c ∈ L, G.Adj a c ∧ c ≠ b := by
    intro a ha b
    have big : ({b, p a} : Finset W).card < (G.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree]
      exact lt_of_le_of_lt card_le_two (mind.trans (G.minDegree_le_degree a))
    obtain ⟨c, hc, out⟩ := exists_mem_notMem_of_card_lt_card big
    simp only [mem_insert, mem_singleton, not_or] at out
    have ac := (G.mem_neighborFinset _ _).mp hc
    refine ⟨c, ?_, ac, out.1⟩
    have mc : c ∈ insert x (R ∪ L) := by rw [allv]; exact mem_univ _
    rcases mem_insert.mp mc with rfl | m
    · exact (sep a ha ((G.mem_neighborFinset _ _).mpr ac.symm)).elim
    rcases mem_union.mp m with cr | cl
    · obtain ⟨pr, pa, ax⟩ := hp a ha
      exact ((sq _ _ _ _ (first _ cr) ac.symm pa.symm (first _ pr).symm).elim ax.symm out.2).elim
    exact cl
  have pair : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, p a = p b → p a = p c → a ≠ b → b ≠ c → a = c := by
    intro a ha b hb c hc eq1 eq2 ab bc
    have bm : ∀ u ∈ L, u ∈ branch (p u) := fun u h =>
      (second _ _).mpr (hp u h).2.symm
    have ma := bm a ha
    have mb := bm b hb
    have mc := bm c hc
    rw [← eq1] at mb
    rw [← eq2] at mc
    obtain ⟨u, v, _, eq⟩ := card_eq_two.mp (exactTwo (p a) (hp a ha).1)
    simp only [eq, mem_insert, mem_singleton] at ma mb mc
    grind only
  have out (a) (ha : a ∈ L) : ∃ d ∉ L, G.Adj a d :=
    ⟨p a, fun h => sep _ h (hp a ha).1, (hp a ha).2.1.symm⟩
  obtain ⟨T,sub,ne,closed,free⟩ := core L (by omega) out tri
  by_contra no
  apply no
  refine leafCycle T p ne ?_ ?_ ?_
  · intro a ha b
    obtain ⟨c,hc,ac,cb⟩ := step a (sub ha) b
    exact ⟨c,closed _ ha _ hc ac,ac,cb⟩
  · exact fun a ha b hb c hc => pair a (sub ha) b (sub hb) c (sub hc)
  intro a ha b hb c hc d hd e he ab bc cd de ca db ec
  have ad : a ≠ d := by
    rintro rfl
    exact free _ ha _ hb _ hc ab bc cd
  have be : b ≠ e := by
    rintro rfl
    exact free _ hb _ hc _ hd bc cd de
  have ha := sub ha
  have hb := sub hb
  have hc := sub hc
  have hd := sub hd
  have he := sub he
  have ae : a ≠ e := by
    rintro rfl
    exact (sq _ _ _ _ ab bc cd de).elim ca.symm db.symm
  have nd : [a,b,c,d,e].Nodup := by
    have := ab.ne
    have nbc := bc.ne
    have ncd := cd.ne
    have nde := de.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
      not_false_eq_true, and_true]
    grind only
  refine ⟨nd, ?_⟩
  by_contra diff
  obtain ⟨ar, pa, _⟩ := hp a ha
  obtain ⟨er, pe, _⟩ := hp e he
  apply no
  refine eight ?_ (first _ ar) pa ab bc cd de pe.symm (first _ er).symm
  have na := sep a ha
  have nb := sep b hb
  have nc := sep c hc
  have nd' := sep d hd
  have ne := sep e he
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true] at nd ⊢
  repeat' apply And.intro
  all_goals grind only

end LeafPath

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V G _ _ _ _ bound mind cap high _ _ _ _ _ common _ _ _ tri _
  obtain ⟨x, hx⟩ := high
  have dx : G.degree x = 4 := by have := cap x hx; omega
  have cyc := LeafPath.force x mind dx (fun a b c ab bc ca => (tri a b c ab bc ca).1) common bound
  obtain ⟨v, w, hw, len⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp cyc
  exact ⟨3, v, w, by decide, hw, len⟩


