import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1
-- Credit: @Qwert-ly
/-!
A full partner forces four disjoint sectors. At the end of each
three-step path avoiding the partner we count the endpoint together
with its three forward neighbors. In a sector these stars have total
size 32. Overlap between two groups costs at most three contacts plus
one extra per pentagon. Three pentagons force a saving of one contact
on another pair, by the exclusion of pentagons at full partners.
Thus every sector contributes at least 21 vertices outside the ball
of radius two.
-/

namespace OMA

open SimpleGraph Finset
open scoped Classical

private theorem squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl, Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, yp.ne.symm, pq, xp.ne.symm, yq.ne, xy.symm, xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

private lemma shortSquare {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  obtain ⟨p, hp, hl⟩ := squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

private theorem eightOfTrace {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (parity : ∀ i j, v i = v j → i.val % 2 = j.val % 2) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  by_cases inj : Function.Injective v
  · have numerical : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
    let hom : cycleGraph 8 →g G := ⟨v, fun {i j} h => by
      rcases numerical i j h with hj | hi
      · rw [hj]; exact edge i
      · rw [hi]; exact (edge j).symm⟩
    exact .inr ⟨hom.toCopy inj⟩
  · obtain ⟨i, j, hit, ij⟩ := Function.not_injective_iff.mp inj
    have near : ∀ k m : Fin 8, k.val % 2 = m.val % 2 → k ≠ m →
        m = k + 2 ∨ k = m + 2 ∨ m = k + 4 := by decide
    rcases near i j (parity i j hit) ij with e | e | e
    · exact (turn i (by rw [← e]; exact hit)).elim
    · exact (turn j (by rw [← e]; exact hit.symm)).elim
    have opp : v (i + 4) = v i := by rw [← e]; exact hit.symm
    have hops : ∀ k : Fin 8,
        (k + 1) + 1 = k + 2 ∧ (k + 2) + 1 = k + 3 ∧ (k + 3) + 1 = k + 4 ∧ (k + 1) + 2 = k + 3 := by
      decide
    obtain ⟨h1, h2, h3, h4⟩ := hops i
    have ea := edge (i + 1)
    have eb := edge (i + 2)
    have ec := edge (i + 3)
    have ht := turn (i + 1)
    rw [h1] at ea
    rw [h2] at eb
    rw [h3, opp] at ec
    rw [h4] at ht
    exact .inl (shortSquare (edge i) ea eb ec (turn i) ht)

private theorem eightWithoutTriangles {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  apply eightOfTrace v edge turn
  have three (i : Fin 8) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 8, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1)
    have e' := edge (i + 2)
    rw [s] at e; rw [t] at e'
    intro h; rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  have odd : ∀ i j : Fin 8, i.val % 2 ≠ j.val % 2 →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 3 ∨ i = j + 3 := by decide
  intro i j eq
  by_contra h
  rcases odd i j h with e | e | e | e
  · exact (edge i).ne (by rw [← e]; exact eq)
  · exact (edge j).ne (by rw [← e]; exact eq.symm)
  · exact three i (by rw [← e]; exact eq)
  · exact three j (by rw [← e]; exact eq.symm)

variable {V : Type} {M : SimpleGraph V}

private lemma noTrace
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) {a b c d e f g h : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (gh : M.Adj g h) (ha : M.Adj h a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fh : f ≠ h) (ga : g ≠ a) (hb : h ≠ b) : False := by
  let v : Fin 8 → V := ![a, b, c, d, e, f, g, h]
  have step : ∀ i, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact gh
    · exact ha
  have turn : ∀ i, v i ≠ v (i + 2) := by
    intro i; fin_cases i
    · exact ac
    · exact bd
    · exact ce
    · exact df
    · exact eg
    · exact fh
    · exact ga
    · exact hb
  exact (eightWithoutTriangles v step turn tri).elim no4 no8

private lemma apart (no4 : ¬ cycleGraph 4 ⊑ M) {x p q a b : V}
    (xp : M.Adj x p) (xq : M.Adj x q) (pa : M.Adj p a) (qb : M.Adj q b)
    (pq : p ≠ q) (ax : a ≠ x) : a ≠ b := by
  rintro rfl
  exact no4 (shortSquare xp pa qb.symm xq.symm ax.symm pq)

private lemma uniqueCommon (no4 : ¬ cycleGraph 4 ⊑ M) {a b p q : V}
    (hab : a ≠ b) (ap : M.Adj a p) (bp : M.Adj b p) (aq : M.Adj a q) (bq : M.Adj b q) :
    p = q := by
  by_contra hpq
  exact no4 (shortSquare ap bp.symm bq aq.symm hab hpq)

section Layers
variable [Fintype V] [DecidableRel M.Adj]
-- Canonical distance layers around x
private noncomputable def N2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
private lemma mem_N2_iff (x z : V) :
    z ∈ N2 M x ↔ z ≠ x ∧ ∃ p, M.Adj x p ∧ M.Adj p z := by
  simp only [N2, mem_biUnion, mem_erase, M.mem_neighborFinset]
  constructor
  · rintro ⟨p, xp, zx, pz⟩; exact ⟨zx, p, xp, pz⟩
  · rintro ⟨zx, p, xp, pz⟩; exact ⟨p, xp, zx, pz⟩

private lemma N2_card (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (N2 M x).card = 12 := by
  let next (p : V) := (M.neighborFinset p).erase x
  have d : ((M.neighborFinset x : Finset V) : Set V).PairwiseDisjoint next := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun z haz hbz => ?_
    obtain ⟨hzx, haz⟩ := mem_erase.mp haz
    have hbz := (mem_erase.mp hbz).2
    exact apart no4 ((M.mem_neighborFinset x a).mp ha) ((M.mem_neighborFinset x b).mp hb)
      ((M.mem_neighborFinset a z).mp haz) ((M.mem_neighborFinset b z).mp hbz) hab hzx rfl
  have size : ∀ p ∈ M.neighborFinset x, (next p).card = 3 := by
    intro p hp
    have hx := (M.mem_neighborFinset p x).mpr ((M.mem_neighborFinset x p).mp hp).symm
    rw [show next p = _ from rfl, card_erase_of_mem hx, card_neighborFinset_eq_degree, reg p]
  rw [N2, card_biUnion d, sum_const_nat size, card_neighborFinset_eq_degree, reg x]

end Layers

private lemma cycle7_of_vertices {v0 v1 v2 v3 v4 v5 v6 : V}
    (e01 : M.Adj v0 v1) (e12 : M.Adj v1 v2) (e23 : M.Adj v2 v3)
    (e34 : M.Adj v3 v4) (e45 : M.Adj v4 v5) (e56 : M.Adj v5 v6) (e60 : M.Adj v6 v0)
    (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h46 : v4 ≠ v6) :
    cycleGraph 7 ⊑ M := by
  let v : Fin 7 → V := ![v0, v1, v2, v3, v4, v5, v6]
  have edge : ∀ i : Fin 7, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e56
    · exact e60
  have inj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v] at hij ⊢
    all_goals first
      | rfl
      | exact (e01.ne hij).elim | exact (e01.ne hij.symm).elim
      | exact (e12.ne hij).elim | exact (e12.ne hij.symm).elim
      | exact (e23.ne hij).elim | exact (e23.ne hij.symm).elim
      | exact (e34.ne hij).elim | exact (e34.ne hij.symm).elim
      | exact (e45.ne hij).elim | exact (e45.ne hij.symm).elim
      | exact (e56.ne hij).elim | exact (e56.ne hij.symm).elim
      | exact (e60.ne hij).elim | exact (e60.ne hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h04 hij).elim | exact (h04 hij.symm).elim
      | exact (h05 hij).elim | exact (h05 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h14 hij).elim | exact (h14 hij.symm).elim
      | exact (h15 hij).elim | exact (h15 hij.symm).elim
      | exact (h16 hij).elim | exact (h16 hij.symm).elim
      | exact (h24 hij).elim | exact (h24 hij.symm).elim
      | exact (h25 hij).elim | exact (h25 hij.symm).elim
      | exact (h26 hij).elim | exact (h26 hij.symm).elim
      | exact (h35 hij).elim | exact (h35 hij.symm).elim
      | exact (h36 hij).elim | exact (h36 hij.symm).elim
      | exact (h46 hij).elim | exact (h46 hij.symm).elim
  have numerical : ∀ i j : Fin 7, (cycleGraph 7).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
  let hom : cycleGraph 7 →g M := ⟨v, fun {i j} h => by
    rcases numerical i j h with hj | hi
    · rw [hj]; exact edge i
    · rw [hi]; exact (edge j).symm⟩
  exact ⟨hom.toCopy inj⟩

private structure Rules (M : SimpleGraph V) : Prop where
  tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a
  no4 : ¬ cycleGraph 4 ⊑ M
  no7 : ¬ cycleGraph 7 ⊑ M
  no8 : ¬ cycleGraph 8 ⊑ M

private lemma far (R : Rules M) {a b c d : V} (ab : M.Adj a b) (bc : M.Adj b c)
    (cd : M.Adj c d) : a ≠ d := by
  rintro rfl
  exact R.tri _ _ _ ab bc cd

private lemma seven (R : Rules M) {a b c d e f g : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (ga : M.Adj g a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fa : f ≠ a) (gb : g ≠ b) : False :=
  R.no7 (cycle7_of_vertices ab bc cd de ef fg ga ac (far R ab bc cd)
    (far R ef fg ga).symm fa.symm bd (far R bc cd de) (far R fg ga ab).symm gb.symm
    ce (far R cd de ef) (far R ga ab bc).symm df (far R de ef fg) eg)

variable [Fintype V] [DecidableRel M.Adj]

private def PureBall (M : SimpleGraph V) [DecidableRel M.Adj] : Prop :=
  ∀ x w, ¬ M.Adj x w → 4 ≤ (M.neighborFinset w ∩ N2 M x).card →
    ∀ a ∈ N2 M x, ∀ b ∈ N2 M x, ¬ M.Adj a b

private noncomputable def kids (M : SimpleGraph V) [DecidableRel M.Adj] (p w u : V) :=
  ((M.neighborFinset u).erase p).erase w

private lemma kid {p w u z : V} (hz : z ∈ kids M p w u) :
    M.Adj u z ∧ z ≠ p ∧ z ≠ w := by
  obtain ⟨zw, h⟩ := mem_erase.mp hz
  obtain ⟨zp, h⟩ := mem_erase.mp h
  exact ⟨(M.mem_neighborFinset _ _).mp h, zp, zw⟩

private lemma kid_size (reg : M.IsRegularOfDegree 4) {p u : V} (pu : M.Adj p u) (w : V) :
    (kids M p w u).card ≤ 3 := by
  have sub : kids M p w u ⊆ (M.neighborFinset u).erase p := fun _ hz => (mem_erase.mp hz).2
  have h := card_le_card sub
  rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pu.symm),
    card_neighborFinset_eq_degree, reg u] at h
  exact h

private noncomputable def starSet (M : SimpleGraph V) [DecidableRel M.Adj] (u z : V) :=
  insert z ((M.neighborFinset z).erase u)

private noncomputable def fanSet (M : SimpleGraph V) [DecidableRel M.Adj] (p w u : V) :=
  (kids M p w u).biUnion (starSet M u)

private noncomputable def links (M : SimpleGraph V) [DecidableRel M.Adj] (p w u v : V) :=
  (kids M p w u ×ˢ kids M p w v).filter fun t =>
    (starSet M u t.1 ∩ starSet M v t.2).Nonempty

private noncomputable def pens (M : SimpleGraph V) [DecidableRel M.Adj] (p w u v : V) :=
  (links M p w u v).filter fun t => M.Adj t.1 t.2

private structure ForkAt (M : SimpleGraph V) (p u v : V) : Prop where
  pu : M.Adj p u
  pv : M.Adj p v
  uv : u ≠ v

variable {p w u v a : V}

private lemma ends {i : V × V} (h : i ∈ links M p w u v) :
    i.1 ∈ kids M p w u ∧ i.2 ∈ kids M p w v :=
  mem_product.mp (mem_filter.mp h).1

private lemma pen_edges {i : V × V} (h : i ∈ pens M p w u v) :
    M.Adj u i.1 ∧ M.Adj v i.2 ∧ M.Adj i.1 i.2 := by
  obtain ⟨h, e⟩ := mem_filter.mp h
  exact ⟨(kid (ends h).1).1, (kid (ends h).2).1, e⟩

private lemma pen_left (R : Rules M) (F : ForkAt M p u v) {i j : V × V}
    (hi : i ∈ pens M p w u v) (hj : j ∈ pens M p w u v) (h : i.1 = j.1) : i = j := by
  obtain ⟨_, vi, ei⟩ := pen_edges hi
  obtain ⟨_, vj, ej⟩ := pen_edges hj
  rw [← h] at ej
  have ne : i.1 ≠ v := by
    intro e
    have t := (kid (ends (mem_filter.mp hi).1).1).1
    rw [e] at t
    exact R.tri _ _ _ F.pu t F.pv.symm
  exact Prod.ext h (uniqueCommon R.no4 ne ei vi ej vj)

private lemma pen_right (R : Rules M) (F : ForkAt M p u v) {i j : V × V}
    (hi : i ∈ pens M p w u v) (hj : j ∈ pens M p w u v) (h : i.2 = j.2) : i = j := by
  obtain ⟨ui, vi, ei⟩ := pen_edges hi
  obtain ⟨uj, _, ej⟩ := pen_edges hj
  rw [← h] at ej
  have ne : u ≠ i.2 := by
    intro e
    rw [← e] at vi
    exact R.tri _ _ _ F.pv vi F.pu.symm
  exact Prod.ext (uniqueCommon R.no4 ne ui ei.symm uj ej.symm) h

private lemma link_middle (R : Rules M) (F : ForkAt M p u v) {i : V × V}
    (hi : i ∈ links M p w u v) (hn : i ∉ pens M p w u v) :
    ∃ y, M.Adj i.1 y ∧ M.Adj i.2 y ∧ y ≠ u ∧ y ≠ v := by
  obtain ⟨y, hy⟩ := (mem_filter.mp hi).2
  obtain ⟨hl, hr⟩ := mem_inter.mp hy
  have ne : i.1 ≠ i.2 := by
    exact apart R.no4 F.pu F.pv (kid (ends hi).1).1 (kid (ends hi).2).1 F.uv
      (kid (ends hi).1).2.1
  rcases mem_insert.mp hl with e | hl
  · subst y
    have h := (mem_insert.mp hr).resolve_left ne
    exact (hn (mem_filter.mpr ⟨hi, ((M.mem_neighborFinset _ _).mp (mem_erase.mp h).2).symm⟩)).elim
  rcases mem_insert.mp hr with e | hr
  · subst y
    exact (hn (mem_filter.mpr ⟨hi, (M.mem_neighborFinset _ _).mp (mem_erase.mp hl).2⟩)).elim
  exact ⟨y, (M.mem_neighborFinset _ _).mp (mem_erase.mp hl).2,
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hr).2, (mem_erase.mp hl).1, (mem_erase.mp hr).1⟩

private lemma cross (R : Rules M) (F : ForkAt M p u v) {i j : V × V}
    (hi : i ∈ links M p w u v) (hj : j ∈ links M p w u v)
    (h : i.1 ≠ j.1) (k : i.2 ≠ j.2) : i ∈ pens M p w u v := by
  by_contra hn
  obtain ⟨y, iy, ty, yu, yv⟩ := link_middle R F hi hn
  obtain ⟨ui, ip, _⟩ := kid (ends hi).1
  obtain ⟨vt, _, _⟩ := kid (ends hi).2
  obtain ⟨uj, jp, _⟩ := kid (ends hj).1
  obtain ⟨vs, _, _⟩ := kid (ends hj).2
  have it := apart R.no4 F.pu F.pv ui vt F.uv ip
  have js := apart R.no4 F.pu F.pv uj vs F.uv jp
  by_cases e : j ∈ pens M p w u v
  · have ed := (pen_edges e).2.2
    exact seven R ui iy ty.symm vt.symm vs ed.symm uj.symm yu.symm it yv k
      (far R F.pv.symm F.pu uj) (far R vs.symm F.pv.symm F.pu) h.symm
  obtain ⟨z, jz, sz, zu, zv⟩ := link_middle R F hj e
  exact noTrace R.tri R.no4 R.no8 ui iy ty.symm vt.symm vs sz jz.symm uj.symm
    yu.symm it yv k zv.symm js.symm zu h.symm

private lemma pen_bound (R : Rules M) (F : ForkAt M p u v) (w : V) :
    (pens M p w u v).card ≤ (kids M p w u).card := by
  refine card_le_card_of_injOn Prod.fst (fun _ hi => (ends (mem_filter.mp hi).1).1) ?_
  intro i hi j hj h
  exact pen_left R F hi hj h

private lemma link_bound (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (F : ForkAt M p u v) (w : V) : (links M p w u v).card ≤ 3 := by
  have hu := kid_size reg F.pu w
  have hv := kid_size reg F.pv w
  by_cases sub : links M p w u v ⊆ pens M p w u v
  · exact (card_le_card sub).trans ((pen_bound R F w).trans hu)
  have witness : ∃ i ∈ links M p w u v, i ∉ pens M p w u v := by
    by_contra! h
    exact sub (fun i hi => h i hi)
  obtain ⟨i, hi, ni⟩ := witness
  have meet (j : V × V) (hj : j ∈ links M p w u v) : i.1 = j.1 ∨ i.2 = j.2 := by
    by_cases e : i.1 = j.1
    · exact .inl e
    exact .inr (by by_contra h; exact ni (cross R F hi hj e h))
  by_cases left : ∀ j ∈ links M p w u v, i.1 = j.1
  · refine le_trans ?_ hv
    refine card_le_card_of_injOn Prod.snd (fun _ hj => (ends hj).2) ?_
    intro j hj k hk e
    exact Prod.ext ((left j hj).symm.trans (left k hk)) e
  by_cases right : ∀ j ∈ links M p w u v, i.2 = j.2
  · refine le_trans ?_ hu
    refine card_le_card_of_injOn Prod.fst (fun _ hj => (ends hj).1) ?_
    intro j hj k hk e
    exact Prod.ext e ((right j hj).symm.trans (right k hk))
  push Not at left right
  obtain ⟨j, hj, ij⟩ := left
  obtain ⟨k, hk, ik⟩ := right
  have js := (meet j hj).resolve_left ij
  have kt := (meet k hk).resolve_right ik
  have pj := cross R F hj hk (fun e => ij (kt.trans e.symm)) (fun e => ik (js.trans e))
  have pk := cross R F hk hj (fun e => ij (kt.trans e)) (fun e => ik (js.trans e.symm))
  have cover : links M p w u v ⊆ {i, j, k} := by
    intro z hz
    simp only [mem_insert, mem_singleton]
    by_cases a : i.1 = z.1
    · by_cases b : i.2 = z.2
      · exact .inl (Prod.ext a.symm b.symm)
      have pz := cross R F hz hj (fun e => ij (a.trans e)) (fun e => b (js.trans e.symm))
      exact .inr (.inr (pen_left R F pz pk (a.symm.trans kt)))
    have b := (meet z hz).resolve_left a
    have pz := cross R F hz hk (fun e => a (kt.trans e.symm)) (fun e => ik (b.trans e))
    exact .inr (.inl (pen_right R F pz pj (b.symm.trans js)))
  exact (card_le_card cover).trans (by
    have h1 := card_insert_le i ({j, k} : Finset (V × V))
    have h2 := card_insert_le j ({k} : Finset (V × V))
    rw [card_singleton] at h2
    omega)

private lemma saving (R : Rules M) (pureH : PureBall M) (F : ForkAt M p a u)
    (small : (kids M p w a).card ≤ 2) (none : (pens M p w a u).card = 0)
    (dirty : ∃ b ∈ N2 M u, ∃ c ∈ N2 M u, M.Adj b c) :
    (links M p w a u).card ≤ 2 := by
  have clean (i : V × V) : i ∉ pens M p w a u := by
    rw [card_eq_zero.mp none]
    exact notMem_empty _
  by_cases coll : ∃ i ∈ links M p w a u, ∃ j ∈ links M p w a u, i.1 = j.1 ∧ i ≠ j
  case neg =>
    refine le_trans ?_ small
    refine card_le_card_of_injOn Prod.fst (fun _ h => (ends h).1) ?_
    intro i hi j hj e
    by_contra ne
    exact coll ⟨i, hi, j, hj, e, ne⟩
  obtain ⟨i, hi, j, hj, e, ne⟩ := coll
  have same (k : V × V) (hk : k ∈ links M p w a u) : i.1 = k.1 := by
    by_contra d
    have h : i.2 = k.2 := by
      by_contra f
      exact clean i (cross R F hi hk d f)
    have h' : j.2 = k.2 := by
      by_contra f
      exact clean j (cross R F hj hk (fun t => d (e.trans t)) f)
    exact ne (Prod.ext e (h.trans h'.symm))
  obtain ⟨az, zp, _⟩ := kid (ends hi).1
  have nu : ¬ M.Adj u i.1 := by
    intro h
    exact R.no4 (shortSquare F.pu az h.symm F.pv.symm zp.symm F.uv)
  let D := M.neighborFinset i.1 ∩ N2 M u
  have ha : a ∈ D := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr az.symm,
    (mem_N2_iff _ _).mpr ⟨F.uv, p, F.pv.symm, F.pu⟩⟩
  have paths (k : V × V) (hk : k ∈ links M p w a u) :
      ∃ y ∈ D.erase a, M.Adj k.2 y ∧ y ≠ u := by
    obtain ⟨y, zy, ty, ya, yu⟩ := link_middle R F hk (clean k)
    rw [← same k hk] at zy
    exact ⟨y, mem_erase.mpr ⟨ya, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr zy,
      (mem_N2_iff _ _).mpr ⟨yu, k.2, (kid (ends hk).2).1, ty⟩⟩⟩, ty, yu⟩
  let _ : Nonempty V := ⟨p⟩
  choose! f hf using paths
  have le : (links M p w a u).card ≤ (D.erase a).card := by
    refine card_le_card_of_injOn f (fun k hk => (hf k hk).1) ?_
    intro k hk l hl eq
    obtain ⟨_, ky, yu⟩ := hf k hk
    have ly := (hf l hl).2.1
    rw [← eq] at ly
    exact Prod.ext ((same k hk).symm.trans (same l hl))
      (uniqueCommon R.no4 yu ky.symm (kid (ends hk).2).1 ly.symm (kid (ends hl).2).1)
  rw [card_erase_of_mem ha] at le
  by_contra h
  obtain ⟨b, hb, c, hc, bc⟩ := dirty
  exact pureH u i.1 nu (show 4 ≤ D.card by omega) b hb c hc bc

private lemma flip_pen {i : V × V} (hi : i ∈ pens M p w u v) :
    (i.2, i.1) ∈ pens M p w v u := by
  obtain ⟨h, e⟩ := mem_filter.mp hi
  obtain ⟨h, n⟩ := mem_filter.mp h
  rw [inter_comm] at n
  obtain ⟨hu, hv⟩ := mem_product.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, n⟩, e.symm⟩

private lemma align (R : Rules M) (F : ForkAt M p u v) (G : ForkAt M p u a)
    (va : v ≠ a) {i j : V × V} (hi : i ∈ pens M p w u v) (hj : j ∈ pens M p w u a) :
    i.1 = j.1 := by
  obtain ⟨ui, vi, ei⟩ := pen_edges hi
  obtain ⟨uj, aj, ej⟩ := pen_edges hj
  by_contra h
  exact noTrace R.tri R.no4 R.no8 ui ei vi.symm F.pv.symm G.pv aj ej.symm uj.symm
    (far R F.pu.symm F.pv vi) (far R ui.symm F.pu.symm F.pv)
    (kid (ends (mem_filter.mp hi).1).2).2.1 va
    (kid (ends (mem_filter.mp hj).1).2).2.1.symm
    (far R G.pv.symm G.pu uj) (far R aj.symm G.pv.symm G.pu) (Ne.symm h)

private lemma budget (R : Rules M) (reg : M.IsRegularOfDegree 4) (pureH : PureBall M)
    (A : ForkAt M p a u) (B : ForkAt M p a v) (C : ForkAt M p u v)
    (small : (kids M p w a).card ≤ 2) :
    (links M p w a u).card + (links M p w a v).card + (links M p w u v).card +
    (pens M p w a u).card + (pens M p w a v).card + (pens M p w u v).card ≤ 11 := by
  have l₁ := link_bound R reg A w
  have l₂ := link_bound R reg B w
  have l₃ := link_bound R reg C w
  have p₁ := (pen_bound R A w).trans small
  have p₂ := (pen_bound R B w).trans small
  have p₃ := (pen_bound R C w).trans (kid_size reg C.pu w)
  have ab (i : V × V) (hi : i ∈ pens M p w a u) (j : V × V) (hj : j ∈ pens M p w a v) :
      i.1 = j.1 := align R A B C.uv hi hj
  have ac (i : V × V) (hi : i ∈ pens M p w a u) (k : V × V) (hk : k ∈ pens M p w u v) :
      i.2 = k.1 := align R ⟨A.pv, A.pu, A.uv.symm⟩ C B.uv (flip_pen hi) hk
  have bc (j : V × V) (hj : j ∈ pens M p w a v) (k : V × V) (hk : k ∈ pens M p w u v) :
      j.2 = k.2 := align R ⟨B.pv, B.pu, B.uv.symm⟩ ⟨C.pv, C.pu, C.uv.symm⟩
        A.uv (flip_pen hj) (flip_pen hk)
  by_cases z : (pens M p w u v).card = 0
  · by_cases x : (pens M p w a u).card = 0
    · omega
    by_cases y : (pens M p w a v).card = 0
    · omega
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero x)
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero y)
    have m : (pens M p w a u).card ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      exact pen_left R A hr hs ((ab r hr j hj).trans (ab s hs j hj).symm)
    have n : (pens M p w a v).card ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      exact pen_left R B hr hs ((ab i hi r hr).symm.trans (ab i hi s hs))
    omega
  obtain ⟨k, hk⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  have m : (pens M p w a u).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    exact pen_right R A hr hs ((ac r hr k hk).trans (ac s hs k hk).symm)
  have n : (pens M p w a v).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    exact pen_right R B hr hs ((bc r hr k hk).trans (bc s hs k hk).symm)
  by_cases x : (pens M p w a u).card = 0
  · by_cases y : (pens M p w a v).card = 0
    · obtain ⟨uk, vk, ek⟩ := pen_edges hk
      have d : ∃ b ∈ N2 M u, ∃ c ∈ N2 M u, M.Adj b c := by
        refine ⟨v, (mem_N2_iff _ _).mpr ⟨C.uv.symm, p, C.pu.symm, C.pv⟩,
          k.2, (mem_N2_iff _ _).mpr ⟨?_, k.1, uk, ek⟩, vk⟩
        exact far R vk.symm C.pv.symm C.pu
      have := saving R pureH A small x d
      omega
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero y)
    have t : (pens M p w u v).card ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      exact pen_right R C hr hs ((bc j hj r hr).symm.trans (bc j hj s hs))
    omega
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero x)
  have t : (pens M p w u v).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    exact pen_left R C hr hs ((ac i hi r hr).symm.trans (ac i hi s hs))
  by_cases y : (pens M p w a v).card = 0
  · omega
  obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero y)
  have ei := (pen_edges hi).2.2
  have ej := (pen_edges hj).2.2
  rw [ab i hi j hj, ac i hi k hk] at ei
  rw [bc j hj k hk] at ej
  exact (R.tri _ _ _ ei (pen_edges hk).2.2 ej.symm).elim

private lemma star_mem {z y : V} (h : y ∈ starSet M u z) :
    y = z ∨ y ≠ u ∧ M.Adj z y := by
  simp only [starSet, mem_insert, mem_erase, M.mem_neighborFinset] at h
  exact h

private lemma fan_card (R : Rules M) (reg : M.IsRegularOfDegree 4) (p w u : V) :
    (fanSet M p w u).card = (kids M p w u).card * 4 := by
  have dis : (↑(kids M p w u) : Set V).PairwiseDisjoint (starSet M u) := by
    intro z hz t ht ne
    have uz := (kid hz).1
    have ut := (kid ht).1
    refine disjoint_left.mpr fun y hy hy' => ?_
    rcases star_mem hy with e | ⟨yu, zy⟩ <;> rcases star_mem hy' with f | ⟨_, ty⟩
    · exact ne (e.symm.trans f)
    · subst y
      exact R.tri _ _ _ ut ty uz.symm
    · subst y
      exact R.tri _ _ _ uz zy ut.symm
    exact R.no4 (shortSquare uz zy ty.symm ut.symm yu.symm ne)
  have size : ∀ z ∈ kids M p w u, (starSet M u z).card = 4 := by
    intro z hz
    have uz := (kid hz).1
    have hn : z ∉ (M.neighborFinset z).erase u := by
      intro h
      exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp h).2).ne rfl
    rw [starSet, card_insert_of_notMem hn,
      card_erase_of_mem ((M.mem_neighborFinset _ _).mpr uz.symm),
      card_neighborFinset_eq_degree, reg z]
  rw [fanSet, card_biUnion dis, sum_const_nat size]

private lemma fan_overlap (R : Rules M) (F : ForkAt M p u v) (w : V) :
    (fanSet M p w u ∩ fanSet M p w v).card ≤
      (links M p w u v).card + (pens M p w u v).card := by
  let f := fun i : V × V => starSet M u i.1 ∩ starSet M v i.2
  have sub : fanSet M p w u ∩ fanSet M p w v ⊆ (links M p w u v).biUnion f := by
    intro y hy
    obtain ⟨hu, hv⟩ := mem_inter.mp hy
    obtain ⟨z, hz, zy⟩ := mem_biUnion.mp hu
    obtain ⟨t, ht, ty⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨(z,t), mem_filter.mpr ⟨mem_product.mpr ⟨hz, ht⟩,
      y, mem_inter.mpr ⟨zy, ty⟩⟩, mem_inter.mpr ⟨zy, ty⟩⟩
  have bound (i : V × V) (hi : i ∈ links M p w u v) :
      (f i).card ≤ 1 + if M.Adj i.1 i.2 then 1 else 0 := by
    by_cases e : M.Adj i.1 i.2
    · rw [if_pos e]
      have h : f i ⊆ {i.1, i.2} := by
        intro y hy
        obtain ⟨h, k⟩ := mem_inter.mp hy
        rcases star_mem h with r | ⟨_, r⟩
        · exact mem_insert.mpr (.inl r)
        rcases star_mem k with s | ⟨_, s⟩
        · exact mem_insert.mpr (.inr (mem_singleton.mpr s))
        exact (R.tri _ _ _ e s r.symm).elim
      exact (card_le_card h).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
    rw [if_neg e, add_zero]
    have ne := apart R.no4 F.pu F.pv (kid (ends hi).1).1 (kid (ends hi).2).1 F.uv
      (kid (ends hi).1).2.1
    have both (y : V) (hy : y ∈ f i) : M.Adj i.1 y ∧ M.Adj i.2 y := by
      obtain ⟨h, k⟩ := mem_inter.mp hy
      rcases star_mem h with r | ⟨_, r⟩ <;> rcases star_mem k with s | ⟨_, s⟩
      · exact (ne (r.symm.trans s)).elim
      · subst y
        exact (e s.symm).elim
      · subst y
        exact (e r).elim
      exact ⟨r, s⟩
    apply card_le_one.mpr
    intro y hy z hz
    exact uniqueCommon R.no4 ne (both y hy).1 (both y hy).2 (both z hz).1 (both z hz).2
  have h := sum_le_sum bound
  rw [sum_add_distrib, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, ← card_filter] at h
  exact (card_le_card sub).trans (card_biUnion_le.trans h)

omit [Fintype V] [DecidableRel M.Adj] in
private lemma three_union (s t r : Finset V) :
    s.card + t.card + r.card ≤ (s ∪ t ∪ r).card + (s ∩ t).card +
      (s ∩ r).card + (t ∩ r).card := by
  have e := card_union_add_card_inter s t
  have f := card_union_add_card_inter (s ∪ t) r
  have sub : (s ∪ t) ∩ r ⊆ (s ∩ r) ∪ (t ∩ r) := by
    intro y h
    obtain ⟨h, k⟩ := mem_inter.mp h
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨h, k⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨h, k⟩)
  have g := (card_le_card sub).trans (card_union_le _ _)
  omega

private noncomputable def sector (M : SimpleGraph V) [DecidableRel M.Adj] (x w p : V) :=
  ((M.neighborFinset p).erase x).biUnion (fanSet M p w)

private lemma large_sector (R : Rules M) (reg : M.IsRegularOfDegree 4) (pureH : PureBall M)
    {x : V} (xp : M.Adj x p) (nw : ¬ M.Adj x w) (pa : M.Adj p a) (aw : M.Adj a w) :
    21 ≤ (sector M x w p).card := by
  have ax : a ≠ x := fun e => nw (by rw [← e]; exact aw)
  have pw : p ≠ w := fun e => nw (by rw [← e]; exact xp)
  let s := (M.neighborFinset p).erase x
  have ha : a ∈ s := mem_erase.mpr ⟨ax, (M.mem_neighborFinset _ _).mpr pa⟩
  have h : 1 < (s.erase a).card := by
    rw [card_erase_of_mem ha]
    dsimp [s]
    rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr xp.symm),
      card_neighborFinset_eq_degree, reg p]
    decide
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp h
  obtain ⟨ua, us⟩ := mem_erase.mp hu
  obtain ⟨va, vs⟩ := mem_erase.mp hv
  have pu := (M.mem_neighborFinset _ _).mp (mem_erase.mp us).2
  have pv := (M.mem_neighborFinset _ _).mp (mem_erase.mp vs).2
  have A : ForkAt M p a u := ⟨pa, pu, ua.symm⟩
  have B : ForkAt M p a v := ⟨pa, pv, va.symm⟩
  have C : ForkAt M p u v := ⟨pu, pv, uv⟩
  have size : (kids M p w a).card = 2 := by
    have hw : w ∈ (M.neighborFinset a).erase p :=
      mem_erase.mpr ⟨pw.symm, (M.mem_neighborFinset _ _).mpr aw⟩
    rw [kids, card_erase_of_mem hw, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pa.symm),
      card_neighborFinset_eq_degree, reg a]
  have other (b : V) (pb : M.Adj p b) (ba : b ≠ a) : (kids M p w b).card = 3 := by
    have hn : w ∉ (M.neighborFinset b).erase p := by
      intro hw
      have bw := (M.mem_neighborFinset _ _).mp (mem_erase.mp hw).2
      exact R.no4 (shortSquare pb bw aw.symm pa.symm pw ba)
    rw [kids, erase_eq_of_notMem hn, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pb.symm),
      card_neighborFinset_eq_degree, reg b]
  have cover : fanSet M p w a ∪ fanSet M p w u ∪ fanSet M p w v ⊆ sector M x w p := by
    intro y hy
    rcases mem_union.mp hy with h' | h'
    · rcases mem_union.mp h' with h' | h'
      · exact mem_biUnion.mpr ⟨a, ha, h'⟩
      exact mem_biUnion.mpr ⟨u, us, h'⟩
    exact mem_biUnion.mpr ⟨v, vs, h'⟩
  have e := three_union (fanSet M p w a) (fanSet M p w u) (fanSet M p w v)
  rw [fan_card R reg, fan_card R reg, fan_card R reg, size, other u pu ua, other v pv va] at e
  have g := budget R reg pureH A B C size.le
  have g₁ := fan_overlap R A w
  have g₂ := fan_overlap R B w
  have g₃ := fan_overlap R C w
  have d := card_le_card cover
  omega

private def Arms (M : SimpleGraph V) (x w : V) : Prop :=
  ∀ p, M.Adj x p → ∃ a, M.Adj p a ∧ M.Adj a w

variable {x q z : V}

private lemma all_arms (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (nw : ¬ M.Adj x w) (hd : (M.neighborFinset w ∩ N2 M x).card = 4) : Arms M x w := by
  let S := M.neighborFinset w ∩ N2 M x
  have paths (a : V) (ha : a ∈ S) : ∃ p ∈ M.neighborFinset x, M.Adj p a := by
    obtain ⟨_, p, xp, pa⟩ := (mem_N2_iff _ _).mp (mem_inter.mp ha).2
    exact ⟨p, (M.mem_neighborFinset _ _).mpr xp, pa⟩
  let _ : Nonempty V := ⟨x⟩
  choose! f hf using paths
  let T := (M.neighborFinset x).filter fun p => ∃ a, M.Adj p a ∧ M.Adj a w
  have h : S.card ≤ T.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨(hf a ha).1, a, (hf a ha).2,
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm⟩
    intro a ha b hb eq
    have fb := (hf b hb).2
    rw [← eq] at fb
    have xp := (M.mem_neighborFinset _ _).mp (hf a ha).1
    have pw : f a ≠ w := fun e => nw (by rw [← e]; exact xp)
    exact uniqueCommon R.no4 pw (hf a ha).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
      fb ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1)
  have eq : T = M.neighborFinset x := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [card_neighborFinset_eq_degree, reg x, ← hd]
    exact h
  intro p xp
  have hp : p ∈ T := by rw [eq]; exact (M.mem_neighborFinset _ _).mpr xp
  exact (mem_filter.mp hp).2

omit [Fintype V] [DecidableRel M.Adj] in
private lemma other_arm {s : Finset V} (hs : 3 ≤ s.card) (p q : V) :
    ∃ r ∈ s, r ≠ p ∧ r ≠ q := by
  by_contra! h
  have sub : s ⊆ {p, q} := by
    intro r hr
    by_cases e : r = p
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (h r hr e)))
  have hle := (card_le_card sub).trans (card_insert_le p {q})
  rw [card_singleton] at hle
  omega

private lemma on_arm (R : Rules M) (reg : M.IsRegularOfDegree 4) (nw : ¬ M.Adj x w)
    (arms : Arms M x w) (xp : M.Adj x p) (xq : M.Adj x q) (pq : p ≠ q)
    (pu : M.Adj p u) (qv : M.Adj q v) (uz : M.Adj u z) (vz : M.Adj v z)
    (ux : u ≠ x) (vx : v ≠ x) (zq : z ≠ q) (zw : z ≠ w) (uw : M.Adj u w) : False := by
  have hs : 3 ≤ (M.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree, reg x]
    decide
  obtain ⟨r, hr, rp, rq⟩ := other_arm hs p q
  have xr := (M.mem_neighborFinset _ _).mp hr
  obtain ⟨c, rc, cw⟩ := arms r xr
  have cx : c ≠ x := fun e => nw (by rw [← e]; exact cw)
  have rw' : r ≠ w := fun e => nw (by rw [← e]; exact xr)
  exact noTrace R.tri R.no4 R.no8 uz vz.symm qv.symm xq.symm xr rc cw uw.symm
    (apart R.no4 xp xq pu qv pq ux) zq vx rq.symm cx.symm rw'
    (apart R.no4 xr xp rc pu rp cx) zw.symm

private lemma only_parent (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (nw : ¬ M.Adj x w) (arms : Arms M x w) (xp : M.Adj x p)
    (pu : M.Adj p u) (ux : u ≠ x) (hz : z ∈ kids M p w u)
    (hv : v ∈ N2 M x) (vz : M.Adj v z) : v = u := by
  obtain ⟨uz, zp, zw⟩ := kid hz
  obtain ⟨vx, q, xq, qv⟩ := (mem_N2_iff _ _).mp hv
  by_cases pq : p = q
  · subst q
    exact uniqueCommon R.no4 zp vz.symm qv uz.symm pu
  have zq : z ≠ q := by
    intro e
    rw [e] at uz
    exact R.no4 (shortSquare xp pu uz xq.symm ux.symm pq)
  obtain ⟨a, pa, aw⟩ := arms p xp
  obtain ⟨b, qb, bw⟩ := arms q xq
  have pw : p ≠ w := fun e => nw (by rw [← e]; exact xp)
  have qw : q ≠ w := fun e => nw (by rw [← e]; exact xq)
  have ax : a ≠ x := fun e => nw (by rw [← e]; exact aw)
  by_cases ua : u = a
  · rw [← ua] at aw
    exact (on_arm R reg nw arms xp xq pq pu qv uz vz ux vx zq zw aw).elim
  by_cases vb : v = b
  · rw [← vb] at bw
    exact (on_arm R reg nw arms xq xp (Ne.symm pq) qv pu vz uz vx ux zp zw bw).elim
  exact (noTrace R.tri R.no4 R.no8 pu uz vz.symm qv.symm qb bw aw.symm pa.symm
    zp.symm (apart R.no4 xp xq pu qv pq ux) zq vb qw
    (apart R.no4 xp xq pa qb pq ax).symm pw.symm (Ne.symm ua)).elim

private lemma sector_mem {y : V} (h : y ∈ sector M x w p) :
    ∃ u z, M.Adj p u ∧ u ≠ x ∧ z ∈ kids M p w u ∧ y ∈ starSet M u z := by
  obtain ⟨u, hu, hy⟩ := mem_biUnion.mp h
  obtain ⟨z, hz, h⟩ := mem_biUnion.mp hy
  obtain ⟨ux, pu⟩ := mem_erase.mp hu
  exact ⟨u, z, (M.mem_neighborFinset _ _).mp pu, ux, hz, h⟩

private lemma separated (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (nw : ¬ M.Adj x w) (arms : Arms M x w) (xp : M.Adj x p) (xq : M.Adj x q)
    (pq : p ≠ q) (indep : ∀ b ∈ N2 M x, ∀ c ∈ N2 M x, ¬ M.Adj b c) :
    Disjoint (sector M x w p) (sector M x w q) := by
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨u, z, pu, ux, hz, zy⟩ := sector_mem hy
  obtain ⟨v, t, qv, vx, ht, ty⟩ := sector_mem hy'
  have uz := (kid hz).1
  have vt := (kid ht).1
  have zp := (kid hz).2.1
  have tq := (kid ht).2.1
  have zt : z ≠ t := by
    intro e
    rw [← e] at vt
    exact (apart R.no4 xp xq pu qv pq ux) (only_parent R reg nw arms xp pu ux hz
      ((mem_N2_iff _ _).mpr ⟨vx, q, xq, qv⟩) vt).symm
  have no := indep u ((mem_N2_iff _ _).mpr ⟨ux, p, xp, pu⟩)
    v ((mem_N2_iff _ _).mpr ⟨vx, q, xq, qv⟩)
  have ut : u ≠ t := fun e => no (by rw [e]; exact vt.symm)
  have zv : z ≠ v := fun e => no (by rw [← e]; exact uz)
  rcases star_mem zy with e | ⟨yu, zy⟩ <;> rcases star_mem ty with f | ⟨yv, ty⟩
  · exact zt (e.symm.trans f)
  · subst y
    exact seven R xp pu uz ty.symm vt.symm qv.symm xq.symm ux.symm zp.symm
      ut yv tq vx pq.symm
  · subst y
    exact seven R xp pu uz zy vt.symm qv.symm xq.symm ux.symm zp.symm
      yu.symm zv tq vx pq.symm
  exact noTrace R.tri R.no4 R.no8 xp pu uz zy ty.symm vt.symm qv.symm xq.symm
    ux.symm zp.symm yu.symm zt yv tq vx pq.symm

private noncomputable def nearSet (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  insert x (M.neighborFinset x ∪ N2 M x)

private lemma near_size (R : Rules M) (reg : M.IsRegularOfDegree 4) (x : V) :
    (nearSet M x).card = 17 := by
  have dis : Disjoint (M.neighborFinset x) (N2 M x) := by
    refine disjoint_left.mpr fun u hu h => ?_
    obtain ⟨_, p, xp, pu⟩ := (mem_N2_iff _ _).mp h
    exact R.tri _ _ _ xp pu ((M.mem_neighborFinset _ _).mp hu).symm
  have hn : x ∉ M.neighborFinset x ∪ N2 M x := by
    intro h
    rcases mem_union.mp h with h | h
    · exact ((M.mem_neighborFinset _ _).mp h).ne rfl
    exact ((mem_N2_iff _ _).mp h).1 rfl
  rw [nearSet, card_insert_of_notMem hn, card_union_of_disjoint dis,
    card_neighborFinset_eq_degree, reg x, N2_card reg R.no4]

private lemma outside (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (nw : ¬ M.Adj x w) (arms : Arms M x w) (xp : M.Adj x p)
    (indep : ∀ b ∈ N2 M x, ∀ c ∈ N2 M x, ¬ M.Adj b c) :
    Disjoint (sector M x w p) (nearSet M x) := by
  refine disjoint_left.mpr fun y hy hn => ?_
  obtain ⟨u, z, pu, ux, hz, h⟩ := sector_mem hy
  obtain ⟨uz, zp, _⟩ := kid hz
  have zx := far R xp pu uz
  have xz : ¬ M.Adj x z := fun e => R.no4 (shortSquare xp pu uz e.symm ux.symm zp.symm)
  have nz : z ∉ N2 M x := fun e => indep u ((mem_N2_iff _ _).mpr ⟨ux, p, xp, pu⟩) z e uz
  rcases star_mem h with e | ⟨yu, zy⟩
  · subst y
    rcases mem_insert.mp hn with e | h'
    · exact zx e.symm
    rcases mem_union.mp h' with h' | h'
    · exact xz ((M.mem_neighborFinset _ _).mp h')
    exact nz h'
  rcases mem_insert.mp hn with e | h'
  · subst y
    exact xz zy.symm
  rcases mem_union.mp h' with h' | h'
  · exact nz ((mem_N2_iff _ _).mpr ⟨zx.symm, y, (M.mem_neighborFinset _ _).mp h', zy.symm⟩)
  exact yu (only_parent R reg nw arms xp pu ux hz h' zy.symm)

private lemma full_size (R : Rules M) (reg : M.IsRegularOfDegree 4) (pureH : PureBall M)
    (nw : ¬ M.Adj x w) (hd : (M.neighborFinset w ∩ N2 M x).card = 4) :
    101 ≤ Fintype.card V := by
  have arms := all_arms R reg nw hd
  have indep := pureH x w nw hd.ge
  have pair : (↑(M.neighborFinset x) : Set V).PairwiseDisjoint (sector M x w) := by
    intro p hp q hq pq
    exact separated R reg nw arms ((M.mem_neighborFinset _ _).mp hp)
      ((M.mem_neighborFinset _ _).mp hq) pq indep
  have dis : Disjoint ((M.neighborFinset x).biUnion (sector M x w)) (nearSet M x) := by
    refine disjoint_left.mpr fun y hy hn => ?_
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (outside R reg nw arms ((M.mem_neighborFinset _ _).mp hp) indep) h hn
  have count : (∑ _p ∈ M.neighborFinset x, (21 : ℕ)) ≤
      ∑ p ∈ M.neighborFinset x, (sector M x w p).card := by
    refine sum_le_sum fun p hp => ?_
    have xp := (M.mem_neighborFinset _ _).mp hp
    obtain ⟨a, pa, aw⟩ := arms p xp
    exact large_sector R reg pureH xp nw pa aw
  rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, reg x] at count
  have lim := card_le_univ ((M.neighborFinset x).biUnion (sector M x w) ∪ nearSet M x)
  rw [card_union_of_disjoint dis, card_biUnion pair, near_size R reg] at lim
  omega

private theorem solution_aux : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro V _ M _ _n _B _d _s _S6 e _S5 _T _U _lo hi reg no4 no8 _nb tri _c6 _c5 no7
    _h5 _e12 _theta _matching four zero _hu _hut _ht _pent _hex _low _dense
  have R : Rules M := ⟨tri, no4, no7, no8⟩
  have pureH : PureBall M := by
    intro x w nw hd a ha b hb ab
    have h : e x = 0 := zero x w nw hd
    obtain ⟨ax, p, xp, pa⟩ := (mem_N2_iff _ _).mp ha
    obtain ⟨bx, q, xq, qb⟩ := (mem_N2_iff _ _).mp hb
    have pos : 0 < e x := by
      apply card_pos.mpr
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        ⟨p, xp, pa, ax⟩, ⟨q, xq, qb, bx⟩, ab⟩⟩
    exact (Nat.ne_of_gt pos) h
  obtain ⟨x, w, nw, hd⟩ := four
  have big := full_size R reg pureH nw hd
  exact (Nat.not_le_of_gt (show 100 < Fintype.card V from big) hi).elim

end OMA

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := OMA.solution_aux
