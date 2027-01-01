import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-!
# An eight-cycle in a cubic graph on twelve vertices with girth at least five

Delete a closed neighborhood. The remaining graph has six leaves of the
distance-two tree and two more vertices y and z. A path of length four
between leaves of different branches closes through the root. Without
such a path, extending paths from y forces three length-three paths to z,
and two of those give the desired path after all.
-/

-- Step Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1
-- Credit: @sashaMSU
open SimpleGraph Finset
namespace OuterPaths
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





private lemma outerPaths [Fintype W] [DecidableRel G.Adj]
    (U L : Finset W) (p : W → W) (y z : W)
    (yu : y ∈ U) (zu : z ∈ U) (deg : G.degree y = 3)
    (near : ∀ a, G.Adj y a → a ∈ U)
    (leaf : ∀ a ∈ U, a ≠ y → a ≠ z → a ∈ L)
    (next : ∀ a ∈ U, ∀ b : W, ∃ c ∈ U, G.Adj a c ∧ c ≠ b)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (diff : ∀ a ∈ L, ∀ b ∈ L, G.Adj y a → G.Adj y b → a ≠ b → p a ≠ p b)
    (window : ∀ a ∈ L, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ L,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → c ≠ a → d ≠ b → e ≠ c →
      p a = p e) : False := by
  classical
  have two : ∀ u, G.Adj y u → ∃ a b, G.Adj y a ∧ G.Adj y b ∧ a ≠ u ∧ b ≠ u ∧ a ≠ b := by
    intro u h
    have card : ((G.neighborFinset y).erase u).card = 2 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h), card_neighborFinset_eq_degree, deg]
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (show 1 < ((G.neighborFinset y).erase u).card by omega)
    simp only [mem_erase, mem_neighborFinset] at ha hb
    exact ⟨a, b, ha.2, hb.2, ha.1, hb.1, ne⟩
  have direct : ∀ u, G.Adj y u → (∀ a, G.Adj y a → a ≠ u → a ∈ L) →
      ∃ v ∈ U, G.Adj u v ∧ G.Adj v z ∧ u ≠ z := by
    intro u hu other
    obtain ⟨a, b, ha, hb, au, bu, ab⟩ := two u hu
    have al := other a ha au
    have bl := other b hb bu
    have uu := near u hu
    obtain ⟨v, vu, uv, vy⟩ := next u uu y
    obtain ⟨w, wu, vw, wu'⟩ := next v vu u
    have wy : w ≠ y := by
      rintro rfl
      exact tri _ _ _ hu uv vw
    have wz : w = z := by
      by_contra ne
      have wl := leaf w wu wy ne
      have aw := window a al y yu u uu v vu w wl ha.symm hu uv vw au.symm vy wu'
      have bw := window b bl y yu u uu v vu w wl hb.symm hu uv vw bu.symm vy wu'
      exact diff a al b bl ha hb ab (aw.trans bw.symm)
    subst w
    exact ⟨v, vu, uv, vw, wu'.symm⟩
  have far : ¬ G.Adj y z := by
    intro h
    obtain ⟨_, _, _, _, ne⟩ := direct z h fun a ha az => leaf a (near a ha) ha.ne.symm az
    exact ne rfl
  have yl : ∀ a, G.Adj y a → a ∈ L := by
    intro a ha
    exact leaf a (near a ha) ha.ne.symm (fun e => far (e ▸ ha))
  have pos : 0 < (G.neighborFinset y).card := by rw [card_neighborFinset_eq_degree, deg]; decide
  obtain ⟨u, hu⟩ := card_pos.mp pos
  have yu' := (G.mem_neighborFinset _ _).mp hu
  obtain ⟨a, b, ha, hb, _, _, ab⟩ := two u yu'
  obtain ⟨v, vu, av, vz, az⟩ := direct a ha fun c h _ => yl c h
  obtain ⟨w, wu, bw, wz, bz⟩ := direct b hb fun c h _ => yl c h
  have wv : w ≠ v := by
    rintro rfl
    exact (sq _ _ _ _ ha av bw.symm hb.symm).elim (fun e => far (e.symm ▸ wz)) ab
  exact diff a (yl a ha) b (yl b hb) ha hb ab
    (window a (yl a ha) v vu z zu w wu b (yl b hb) av vz wz.symm bw.symm az.symm wv bz)

open scoped Classical in
private lemma force [Fintype W] [DecidableRel G.Adj] (x : W)
    (reg : ∀ a, G.degree a = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (bound : Fintype.card W = 12) : cycleGraph 8 ⊑ G := by
  classical
  have sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a →
      a = b ∨ x = y := by
    intro a u b v au ub bv va
    by_cases h : a = b
    · exact Or.inl h
    right
    by_contra diff
    have nd : [a,u,b,v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
        not_false_eq_true, and_true]
      exact ⟨⟨au.ne, h, va.ne.symm⟩, ⟨ub.ne, diff⟩, bv.ne⟩
    apply no4
    apply around (n := 2) [a,u,b,v].get (List.nodup_iff_injective_get.mp nd)
    intro i
    fin_cases i
    · exact au
    · exact ub
    · exact bv
    · exact va
  let R := G.neighborFinset x
  let branch := fun r => (G.neighborFinset r).erase x
  let L := R.biUnion branch
  have hr : R.card = 3 := by simp [R, reg]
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

  have hl : L.card = 6 := by
    unfold L
    rw [card_biUnion dis]
    calc
      _ = ∑ _r ∈ R, 2 := by
        apply sum_congr rfl
        intro r h
        have hx := (G.mem_neighborFinset r x).mpr (first r h).symm
        unfold branch
        rw [card_erase_of_mem hx, card_neighborFinset_eq_degree, reg]
      _ = _ := by simp [hr]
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

  let U := univ \ insert x R
  have mem : ∀ v, v ∈ U ↔ v ≠ x ∧ v ∉ R := by
    intro v
    simp [U]
  have lu : L ⊆ U := fun b h => (mem b).mpr ⟨(hp b h).2.2, sep b h⟩
  have count : (U \ L).card = 2 := by
    rw [card_sdiff_of_subset lu, hl]
    unfold U
    rw [card_sdiff_of_subset (subset_univ _), card_univ, bound, card_insert_of_notMem xr, hr]
  obtain ⟨y, z, _, eq⟩ := card_eq_two.mp count
  have yt : y ∈ U \ L := by simp [eq]
  have zt : z ∈ U \ L := by simp [eq]
  obtain ⟨yu, yn⟩ := mem_sdiff.mp yt
  obtain ⟨zu, _⟩ := mem_sdiff.mp zt
  have near : ∀ a ∈ U, a ∉ L → ∀ b, G.Adj a b → b ∈ U := by
    intro a au al b ab
    obtain ⟨ax, ar⟩ := (mem a).mp au
    refine (mem b).mpr ⟨?_, ?_⟩
    · rintro rfl
      exact ar ((G.mem_neighborFinset _ _).mpr ab.symm)
    · intro br
      exact al (mem_biUnion.mpr ⟨b, br, (second b a).mpr ⟨ax, ab.symm⟩⟩)
  have leaf : ∀ a ∈ U, a ≠ y → a ≠ z → a ∈ L := by
    intro a au ay az
    by_contra al
    have := mem_sdiff.mpr ⟨au, al⟩
    simp [eq, ay, az] at this
  have next : ∀ a ∈ U, ∀ b : W, ∃ c ∈ U, G.Adj a c ∧ c ≠ b := by
    intro a au b
    have big : ({b, p a} : Finset W).card < (G.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree, reg]
      exact lt_of_le_of_lt card_le_two (by decide)
    obtain ⟨c, hc, out⟩ := exists_mem_notMem_of_card_lt_card big
    simp only [mem_insert, mem_singleton, not_or] at out
    have ac := (G.mem_neighborFinset _ _).mp hc
    refine ⟨c, ?_, ac, out.1⟩
    by_cases ha : a ∈ L
    · obtain ⟨pr, pa, ax⟩ := hp a ha
      refine (mem c).mpr ⟨?_, ?_⟩
      · rintro rfl
        exact sep a ha ((G.mem_neighborFinset _ _).mpr ac.symm)
      · intro cr
        exact (sq _ _ _ _ (first _ cr) ac.symm pa.symm (first _ pr).symm).elim ax.symm out.2
    exact near a au ha c ac
  by_contra no
  apply outerPaths U L p y z yu zu (reg y) (near y yu yn) leaf next tri sq
  · intro a ha b hb ya yb ne e
    have pb := (hp b hb).2.1
    rw [← e] at pb
    have eq' := (sq _ _ _ _ ya (hp a ha).2.1.symm pb yb.symm).resolve_right ne
    exact ((mem y).mp yu).2 (eq' ▸ (hp a ha).1)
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
  by_contra diff
  obtain ⟨ar, pa, _⟩ := hp a ha
  obtain ⟨er, pe, _⟩ := hp e he
  apply no
  refine eight ?_ (first _ ar) pa ab bc cd de pe.symm (first _ er).symm
  have na := sep a ha
  have ne := sep e he
  obtain ⟨bx, nb⟩ := (mem b).mp hb
  obtain ⟨cx, nc⟩ := (mem c).mp hc
  obtain ⟨dx', nd'⟩ := (mem d).mp hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true] at nd ⊢
  repeat' apply And.intro
  all_goals grind only

end OuterPaths

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ lower upper _ reg _ no3 no4 _ _ _
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp only [reg, sum_const, card_univ, smul_eq_mul] at handshake
  have bound : Fintype.card V = 12 := by omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  refine ⟨3, by decide, OuterPaths.force x reg ?_ no4 bound⟩
  intro a b c ab bc ca
  apply no3
  have nd : [a,b,c].Nodup := by simp [ab.ne, bc.ne, ca.ne.symm]
  refine ⟨⟨[a,b,c].get, List.nodup_iff_injective_get.mp nd⟩, ?_⟩
  intro i j ne
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact ab
    | exact ab.symm
    | exact bc
    | exact bc.symm
    | exact ca
    | exact ca.symm

