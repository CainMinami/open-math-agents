import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# An eight-cycle on ten vertices with two independent vertices of degree four

The two open neighborhoods cover the other eight vertices. A vertex left
over would have at most one neighbor in each neighborhood. Square-freeness
then forces a matching inside each side and a matching across the sides.
-/

-- Step Erdos64.erdos_64.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @sashaMSU
open SimpleGraph Finset
namespace TwoCenters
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






open scoped Classical in
private lemma cover [Fintype W] [DecidableRel G.Adj]
    (card : Fintype.card W = 10) (mind : 3 ≤ G.minDegree)
    (common : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {x y : W} (xy : x ≠ y) (non : ¬ G.Adj x y)
    (dx : G.degree x = 4) (dy : G.degree y = 4) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) ∧
    ∀ w, w = x ∨ w = y ∨ G.Adj x w ∨ G.Adj y w := by
  let R := G.neighborFinset x
  let T := G.neighborFinset y
  let U := insert x (insert y (R ∪ T))
  have rx : R.card = 4 := by simp [R, dx]
  have ty : T.card = 4 := by simp [T, dy]
  have eq : U.card = (R ∪ T).card + 2 := by
    have non' : ¬ G.Adj y x := fun h => non h.symm
    unfold U
    rw [card_insert_of_notMem (by simp [R, T, xy, non']),
      card_insert_of_notMem (by simp [R, T, non])]
  have nine : 9 ≤ U.card := by
    have := card_union_add_card_inter R T
    have cap : (R ∩ T).card ≤ 1 := common x y xy
    omega
  have full : ∀ w, w ∈ U := by
    intro w
    by_contra out
    have wx : w ≠ x := fun h => out (h.symm ▸ mem_insert_self _ _)
    have wy : w ≠ y := by rintro rfl; exact out (by simp [U])
    have rest : (univ \ U).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card]
      omega
    have sub : G.neighborFinset w ⊆ (G.neighborFinset w ∩ R) ∪ (G.neighborFinset w ∩ T) := by
      intro v hv
      have wv := (G.mem_neighborFinset _ _).mp hv
      have inside : v ∈ U := by
        by_contra outside
        exact wv.ne (card_le_one.mp rest w (mem_sdiff.mpr ⟨mem_univ _, out⟩)
          v (mem_sdiff.mpr ⟨mem_univ _, outside⟩))
      simp only [U, mem_insert, mem_union] at inside out
      rcases inside with rfl | rfl | r | t
      · exact (out (.inr (.inr (.inl ((G.mem_neighborFinset _ _).mpr wv.symm))))).elim
      · exact (out (.inr (.inr (.inr ((G.mem_neighborFinset _ _).mpr wv.symm))))).elim
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, r⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, t⟩)
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (common w x wx) (common w y wy)))
    rw [card_neighborFinset_eq_degree] at h
    have := G.minDegree_le_degree w
    omega
  have allU : U = univ := eq_univ_of_forall full
  have uc : U.card = 10 := by rw [allU, card_univ, card]
  constructor
  · have := card_union_add_card_inter R T
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (show (R ∩ T).card = 0 by omega))
  · intro w
    simpa [U, R, T] using full w

open scoped Classical in
private lemma build [Fintype W] [DecidableRel G.Adj]
    (card : Fintype.card W = 10) (mind : 3 ≤ G.minDegree)
    (common : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {x y : W} (xy : x ≠ y) (non : ¬ G.Adj x y)
    (dx : G.degree x = 4) (dy : G.degree y = 4) : cycleGraph 8 ⊑ G := by
  obtain ⟨dis, allv⟩ := cover card mind common xy non dx dy
  have sep : ∀ u, G.Adj y u → ¬ G.Adj x u := by
    intro u yu xu
    exact Finset.disjoint_left.mp dis ((G.mem_neighborFinset _ _).mpr xu)
      ((G.mem_neighborFinset _ _).mpr yu)
  have both : ∀ u, G.Adj y u →
      (∃ v, G.Adj u v ∧ G.Adj x v) ∧ (∃ v, G.Adj u v ∧ G.Adj y v) := by
    intro u yu
    have ux : u ≠ x := by rintro rfl; exact non yu.symm
    have chooseSide : ∀ r : W, u ≠ r → ∃ v, G.Adj u v ∧ v ≠ y ∧ ¬ G.Adj r v := by
      intro r ur
      have size := card_insert_le y (G.neighborFinset u ∩ G.neighborFinset r)
      have cap := common u r ur
      have deg := mind.trans (G.minDegree_le_degree u)
      have lt : (insert y (G.neighborFinset u ∩ G.neighborFinset r)).card <
          (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree]; omega
      obtain ⟨v, h, out⟩ := exists_mem_notMem_of_card_lt_card lt
      simp only [mem_insert, mem_inter, not_or, mem_neighborFinset] at out
      exact ⟨v, (G.mem_neighborFinset _ _).mp h, out.1, fun rv =>
        out.2 ⟨(G.mem_neighborFinset _ _).mp h, rv⟩⟩
    constructor
    · obtain ⟨v, uv, vy, nv⟩ := chooseSide y yu.ne.symm
      refine ⟨v, uv, ?_⟩
      rcases allv v with rfl | e | h | h
      · exact (sep u yu uv.symm).elim
      · exact (vy e).elim
      · exact h
      · exact (nv h).elim
    · obtain ⟨v, uv, vy, nv⟩ := chooseSide x ux
      refine ⟨v, uv, ?_⟩
      rcases allv v with rfl | e | h | h
      · exact (sep u yu uv.symm).elim
      · exact (vy e).elim
      · exact (nv h).elim
      · exact h
  have uniq : ∀ r u v, r ≠ y → G.Adj r u → G.Adj y u → G.Adj r v → G.Adj y v → u = v := by
    intro r u v ne ru yu rv yv
    apply card_le_one.mp (common r y ne)
    · simp [ru, yu]
    · simp [rv, yv]
  have cy : (G.neighborFinset y).card = 4 := by simp [dy]
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (G.neighborFinset y).card by omega)
  have ya := (G.mem_neighborFinset _ _).mp ha
  obtain ⟨⟨u, au, xu⟩, ⟨b, ab, yb⟩⟩ := both a ya
  obtain ⟨c, hc, cout⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset W).card < (G.neighborFinset y).card by
      rw [cy]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert, mem_singleton, not_or] at cout
  have yc := (G.mem_neighborFinset _ _).mp hc
  obtain ⟨d, cd, yd⟩ := (both c yc).2
  obtain ⟨v, dv, xv⟩ := (both d yd).1
  have da : d ≠ a := by
    rintro rfl
    exact cout.2 (uniq d c b yd.ne.symm cd.symm yc ab yb)
  have db : d ≠ b := by
    rintro rfl
    exact cout.1 (uniq d c a yd.ne.symm cd.symm yc ab.symm ya)
  have uv : u ≠ v := by
    rintro rfl
    have uy : u ≠ y := by rintro rfl; exact non xu
    exact da (uniq u d a uy dv.symm yd au.symm ya)
  refine eight ?_ xu au.symm ab yb.symm yc cd dv xv.symm
  have side : ∀ z, G.Adj y z → z ≠ x ∧ z ≠ y ∧ z ≠ u ∧ z ≠ v := by
    intro z h
    exact ⟨fun e => non (e ▸ h.symm), h.ne.symm, fun e => sep z h (e.symm ▸ xu),
      fun e => sep z h (e.symm ▸ xv)⟩
  have sa := side a ya
  have sb := side b yb
  have sc := side c yc
  have sd := side d yd
  have uy : u ≠ y := by rintro rfl; exact non xu
  have vy : v ≠ y := by rintro rfl; exact non xv
  have nab := ab.ne
  have ncd := cd.ne
  have nxu := xu.ne
  have nxv := xv.ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  repeat' apply And.intro
  all_goals grind only

end TwoCenters

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G _ _ _ lo hi mind cap high indep _ _ _ _ common _ _ _ _ _
  have card : Fintype.card V = 10 := by omega
  obtain ⟨x, hx⟩ := high
  have dx : G.degree x = 4 := by have := cap x; omega
  have other : ∃ y, x ≠ y ∧ G.degree y = 4 := by
    by_contra! h
    have deg (v : V) : G.degree v = 3 + if x = v then 1 else 0 := by
      split
      · subst v; exact dx
      · have := mind.trans (G.minDegree_le_degree v)
        have := cap v
        specialize h v (by assumption)
        omega
    have eq := G.sum_degrees_eq_twice_card_edges
    simp [deg, sum_add_distrib, card] at eq
    omega
  obtain ⟨y, xy, dy⟩ := other
  have non : ¬ G.Adj x y := fun h => by have := indep h; omega
  have cyc := TwoCenters.build card mind common xy non dx dy
  obtain ⟨v, w, hw, len⟩ := (cycleGraph_isContained_iff (by decide : 2 < 8)).mp cyc
  exact ⟨3, v, w, by decide, hw, len⟩

