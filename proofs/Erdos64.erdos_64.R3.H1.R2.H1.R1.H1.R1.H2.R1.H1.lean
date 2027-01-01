import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1_H2_R1

/-!
# The thirteen-vertex case with a vertex of degree four

The second layer consists of four pairs of siblings. Walking four steps in
this layer either gives an eight-cycle through the root or exchanges siblings.
-/

-- Step Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1.H2.R1.H1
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
    (apart : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, G.Adj a b → G.Adj b c → c ≠ a →
      p a ≠ p b ∧ p a ≠ p c)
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
  obtain ⟨nfg, nfh⟩ := apart f hf g hg h hh fg gh hf'
  obtain ⟨ngh, _⟩ := apart g hg h hh a ha gh hi' ig
  refine eight ?_ ab bc cd de ef fg gh hi'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  repeat' apply And.intro
  all_goals grind only

open scoped Classical in
private lemma force [Fintype W] [DecidableRel G.Adj] (x : W)
    (mind : 3 ≤ G.minDegree) (dx : G.degree x = 4)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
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
    exact tri _ _ _ (first _ pr) pb (first _ br).symm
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
  have apart : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, G.Adj a b → G.Adj b c → c ≠ a →
      p a ≠ p b ∧ p a ≠ p c := by
    intro a ha b hb c hc ab bc ca
    have pa := (hp a ha).2.1
    constructor
    · intro e
      rw [e] at pa
      exact tri _ _ _ pa ab (hp b hb).2.1.symm
    · intro e
      rw [e] at pa
      have eq := (sq _ _ _ _ pa ab bc (hp c hc).2.1.symm).resolve_right ca.symm
      exact sep b hb (eq ▸ (hp c hc).1)
  by_contra no
  apply no
  refine leafCycle L p (card_pos.mp (by omega)) step pair apart ?_
  intro a ha b hb c hc d hd e he ab bc cd de ca db ec
  have ad : a ≠ d := by
    rintro rfl
    exact tri _ _ _ ab bc cd
  have be : b ≠ e := by
    rintro rfl
    exact tri _ _ _ bc cd de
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

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ _ bound mind high cap _ tri common _ _
  obtain ⟨x, hx⟩ := high
  have dx : G.degree x = 4 := by have := cap x; omega
  have cyc := LeafPath.force x mind dx tri common bound
  obtain ⟨v, w, hw, len⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp cyc
  exact ⟨3, v, w, by decide, hw, len⟩

