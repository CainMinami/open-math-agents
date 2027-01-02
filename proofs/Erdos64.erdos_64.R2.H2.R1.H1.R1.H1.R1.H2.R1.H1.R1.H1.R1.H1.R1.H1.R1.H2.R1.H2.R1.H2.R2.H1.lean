import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
-- Credit: @Qwert-ly
/-!
Count oriented two-edge paths, called turns below. A pentagon has at most
one turn shared with another pentagon. At any vertex the pentagon turns
form a graph on its four neighbours with at most two undirected edges.
A hexagon using a pentagon turn forces a shared turn two places away.

Write F for the number of oriented rooted pentagons, L for those with
shared initial turn, Q for distinct initial turns and H for the hexagon
turns. We obtain
  5 L ≤ F,   2 F ≤ 2 Q + L,   Q ≤ 4 n,   H + Q ≤ 12 n + 2 L.
These imply 9 (7 S6 + 12 S5) ≤ 1096 n, contradicting the density bound.
The short trace and hexagon projection arguments come from the parent.
-/

namespace OMA
open SimpleGraph Finset
open scoped Classical

section Helpers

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
      · exact hj ▸ edge i
      · exact hi ▸ (edge j).symm⟩
    exact .inr ⟨hom.toCopy inj⟩
  · obtain ⟨i, j, hit, ij⟩ := Function.not_injective_iff.mp inj
    have near : ∀ k m : Fin 8, k.val % 2 = m.val % 2 → k ≠ m →
        m = k + 2 ∨ k = m + 2 ∨ m = k + 4 := by decide
    rcases near i j (parity i j hit) ij with e | e | e
    · exact (turn i (e ▸ hit)).elim
    · exact (turn j (e ▸ hit.symm)).elim
    have opp : v (i + 4) = v i := e ▸ hit.symm
    have hops : ∀ k : Fin 8,
        (k + 1) + 1 = k + 2 ∧ (k + 2) + 1 = k + 3 ∧ (k + 3) + 1 = k + 4 ∧ (k + 1) + 2 = k + 3 := by
      decide
    obtain ⟨h1, h2, h3, h4⟩ := hops i
    exact .inl (shortSquare (edge i) (h1 ▸ edge (i + 1)) (h2 ▸ edge (i + 2))
      (opp ▸ h3 ▸ edge (i + 3)) (turn i) (h4 ▸ turn (i + 1)))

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
  · exact (edge i).ne (e ▸ eq)
  · exact (edge j).ne (e ▸ eq.symm)
  · exact three i (e ▸ eq)
  · exact three j (e ▸ eq.symm)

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
    · exact hj ▸ edge i
    · exact hi ▸ (edge j).symm⟩
  exact ⟨hom.toCopy inj⟩

private def Via (M : SimpleGraph V) (a c p : V) : Prop :=
  M.Adj c p ∧ p ≠ a ∧ ∃ z, M.Adj a z ∧ M.Adj z p

private structure Rules (M : SimpleGraph V) : Prop where
  tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a
  no4 : ¬ cycleGraph 4 ⊑ M
  no7 : ¬ cycleGraph 7 ⊑ M
  no8 : ¬ cycleGraph 8 ⊑ M
  cap : ∀ {a c p q r}, ¬ M.Adj a c → Via M a c p → Via M a c q → Via M a c r →
    p ≠ q → p ≠ r → q = r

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

private structure Pent (M : SimpleGraph V) where
  a : V
  b : V
  c : V
  d : V
  e : V
  ab : M.Adj a b
  bc : M.Adj b c
  cd : M.Adj c d
  de : M.Adj d e
  ea : M.Adj e a
  ac : a ≠ c
  bd : b ≠ d
  ce : c ≠ e
  da : d ≠ a
  eb : e ≠ b

private lemma pent_eq {f g : Pent M} (a : f.a = g.a) (b : f.b = g.b) (c : f.c = g.c)
    (d : f.d = g.d) (e : f.e = g.e) : f = g := by
  cases f
  cases g
  dsimp only at a b c d e
  subst_vars
  rfl

private noncomputable abbrev pentFinite (M : SimpleGraph V) [Fintype V] : Fintype (Pent M) :=
  Fintype.ofInjective (fun f : Pent M => (f.a, f.b, f.c, f.d, f.e)) (by
    intro f g h
    simp only [Prod.mk.injEq] at h
    exact pent_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

private def rot : Pent M ≃ Pent M where
  toFun f := ⟨f.b, f.c, f.d, f.e, f.a, f.bc, f.cd, f.de, f.ea, f.ab,
    f.bd, f.ce, f.da, f.eb, f.ac⟩
  invFun f := ⟨f.e, f.a, f.b, f.c, f.d, f.ea, f.ab, f.bc, f.cd, f.de,
    f.eb, f.ac, f.bd, f.ce, f.da⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def revTurn (f : Pent M) : Pent M :=
  ⟨f.c, f.b, f.a, f.e, f.d, f.bc.symm, f.ab.symm, f.ea.symm, f.de.symm, f.cd.symm,
    f.ac.symm, f.eb.symm, f.da.symm, f.ce.symm, f.bd.symm⟩

private def front (f : Pent M) := (f.a, f.c)

private def shared (f : Pent M) : Prop :=
  ∃ u v, M.Adj f.c u ∧ M.Adj u v ∧ M.Adj v f.a ∧ u ≠ f.d ∧ v ≠ f.e

private lemma next_excl (R : Rules M) (f : Pent M) (h : shared f) :
    ¬ shared (rot f) := by
  obtain ⟨u, v, cu, uv, va, ud, _⟩ := h
  rintro ⟨i, j, di, ij, jb, _, ja⟩
  exact noTrace R.tri R.no4 R.no8 va.symm uv.symm cu.symm f.cd di ij jb f.ab.symm
    (far R f.ab f.bc cu) (far R va f.ab f.bc) ud
    (far R f.bc.symm jb.symm ij.symm) (far R f.cd.symm f.bc.symm jb.symm)
    (far R di.symm f.cd.symm f.bc.symm) ja (far R f.bc cu uv)

private lemma second_excl (R : Rules M) (f : Pent M) (h : shared f) :
    ¬ shared (rot (rot f)) := by
  obtain ⟨u, v, cu, uv, va, _, ve⟩ := h
  rintro ⟨i, j, ei, ij, jc, ia, _⟩
  change M.Adj f.e i at ei
  change M.Adj j f.c at jc
  have cv := far R f.bc.symm f.ab.symm va.symm
  have ua := far R cu.symm f.bc.symm f.ab.symm
  have ej := far R f.de.symm f.cd.symm jc.symm
  have ic := far R ei.symm f.de.symm f.cd.symm
  by_cases eq : j = u
  · subst j
    exact noTrace R.tri R.no4 R.no8 f.bc.symm f.ab.symm va.symm uv.symm ij.symm
      ei.symm f.de.symm f.cd.symm f.ac.symm (far R f.bc cu uv) ua.symm
      (far R va f.ea.symm ei) ej.symm (far R ij cu.symm f.cd) f.ce.symm f.bd.symm
  exact seven R cu uv va f.ea.symm ei ij jc cv ua ve ia.symm ej ic eq

-- A shared turn is the only one of its kind on this pentagon.
private noncomputable def mark (f : Pent M) : ℕ := if shared f then 1 else 0

private lemma incompatible {f g : Pent M} (h : shared f → ¬ shared g) :
    mark f + mark g ≤ 1 := by
  unfold mark
  by_cases hf : shared f
  · simp [hf, h hf]
  · rw [if_neg hf]
    split <;> decide

private lemma five_numbers {a b c d e : ℕ}
    (ab : a + b ≤ 1) (ac : a + c ≤ 1) (bc : b + c ≤ 1)
    (bd : b + d ≤ 1) (cd : c + d ≤ 1) (ce : c + e ≤ 1)
    (de : d + e ≤ 1) (da : d + a ≤ 1) (ea : e + a ≤ 1) (eb : e + b ≤ 1) :
    a + b + c + d + e ≤ 1 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0 <;> omega
    · omega
  · omega

private lemma one_mark (R : Rules M) (f : Pent M) :
    mark f + mark (rot f) + mark (rot (rot f)) + mark (rot.symm (rot.symm f)) +
      mark (rot.symm f) ≤ 1 := by
  apply five_numbers
  · exact incompatible (next_excl R f)
  · exact incompatible (second_excl R f)
  · exact incompatible (next_excl R (rot f))
  · exact incompatible (second_excl R (rot f))
  · exact incompatible (next_excl R (rot (rot f)))
  · exact incompatible (second_excl R (rot (rot f)))
  · exact incompatible (next_excl R (rot.symm (rot.symm f)))
  · exact incompatible (second_excl R (rot.symm (rot.symm f)))
  · exact incompatible (next_excl R (rot.symm f))
  · exact incompatible (second_excl R (rot.symm f))

private lemma shift_sum [Fintype (Pent M)] (g : Pent M → ℕ) :
    (∑ f : Pent M, g (rot f)) = ∑ f : Pent M, g f :=
  Equiv.sum_comp rot g

private lemma back_sum [Fintype (Pent M)] (g : Pent M → ℕ) :
    (∑ f : Pent M, g (rot.symm f)) = ∑ f : Pent M, g f :=
  Equiv.sum_comp rot.symm g

private lemma marks_bound [Fintype (Pent M)] (R : Rules M) :
    5 * (∑ f : Pent M, mark f) ≤ Fintype.card (Pent M) := by
  have h := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Pent M))) => one_mark R f)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h
  rw [shift_sum (fun f : Pent M => mark (rot f)), back_sum (fun f : Pent M => mark (rot.symm f)),
    shift_sum (M := M) mark, back_sum (M := M) mark] at h
  omega

private lemma count_by {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (p : α → β)
    (hp : ∀ x ∈ s, p x ∈ t) :
    (∑ y ∈ t, (s.filter fun x => p x = y).card) = s.card := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ s, (1 : ℕ) := by
      refine sum_congr rfl fun x hx => ?_
      simp [hp x hx]
    _ = _ := by simp

private lemma viaPent (f : Pent M) : Via M f.a f.c f.d :=
  ⟨f.cd, f.da, f.e, f.ea.symm, f.de.symm⟩

private lemma same_turn (R : Rules M) {f g : Pent M} (h : front f = front g)
    (ne : f ≠ g) : f.d ≠ g.d ∧ shared f := by
  have a : f.a = g.a := congrArg Prod.fst h
  have c : f.c = g.c := congrArg Prod.snd h
  have b := uniqueCommon R.no4 f.ac f.ab f.bc.symm (a.symm ▸ g.ab) (c.symm ▸ g.bc.symm)
  have dd : f.d ≠ g.d := by
    intro d
    have e := uniqueCommon R.no4 f.da f.de f.ea.symm (d.symm ▸ g.de) (a.symm ▸ g.ea.symm)
    exact ne (pent_eq a b c d e)
  have ee : f.e ≠ g.e := by
    intro e
    exact dd (uniqueCommon R.no4 f.ce f.cd f.de.symm (c.symm ▸ g.cd) (e.symm ▸ g.de.symm))
  exact ⟨dd, g.d, g.e, c.symm ▸ g.cd, g.de, a.symm ▸ g.ea, dd.symm, ee.symm⟩

private lemma two_pents (R : Rules M) {f g k : Pent M} (hg : front f = front g)
    (hk : front f = front k) (fg : f ≠ g) (fk : f ≠ k) : g = k := by
  have via {t : Pent M} (ht : front f = front t) : Via M f.a f.c t.d := by
    rw [show f.a = t.a from congrArg Prod.fst ht, show f.c = t.c from congrArg Prod.snd ht]
    exact viaPent t
  have h := R.cap (R.tri _ _ _ f.bc.symm f.ab.symm) (viaPent f) (via hg) (via hk)
    (same_turn R hg fg).1 (same_turn R hk fk).1
  by_contra ne
  exact (same_turn R (hg.symm.trans hk) ne).1 h

private noncomputable def turns (M : SimpleGraph V) [Fintype (Pent M)] : Finset (V × V) :=
  univ.image (front (M := M))

private lemma fiber_bound [Fintype (Pent M)] (R : Rules M) (y : V × V) :
    (univ.filter fun f : Pent M => front f = y).card +
      ((univ.filter fun f : Pent M => ¬ shared f).filter fun f => front f = y).card ≤ 2 := by
  let s := univ.filter fun f : Pent M => front f = y
  let t := (univ.filter fun f : Pent M => ¬ shared f).filter fun f => front f = y
  change s.card + t.card ≤ 2
  have sub : t ⊆ s := by
    intro f h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  by_cases ht : t.Nonempty
  · obtain ⟨f, hf⟩ := ht
    have h1 : s.card ≤ 1 := by
      have eq : ∀ g ∈ s, f = g := by
        intro g hg
        by_contra ne
        exact (mem_filter.mp (mem_filter.mp hf).1).2
          (same_turn R ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) ne).2
      exact card_le_one.mpr fun g hg k hk => (eq g hg).symm.trans (eq k hk)
    have := card_le_card sub
    omega
  rw [not_nonempty_iff_eq_empty.mp ht, card_empty, add_zero]
  by_cases hs : s.Nonempty
  · obtain ⟨f, hf⟩ := hs
    have he : (s.erase f).card ≤ 1 := by
      apply card_le_one.mpr
      intro g hg k hk
      obtain ⟨gf, gs⟩ := mem_erase.mp hg
      obtain ⟨kf, ks⟩ := mem_erase.mp hk
      exact two_pents R ((mem_filter.mp hf).2.trans (mem_filter.mp gs).2.symm)
        ((mem_filter.mp hf).2.trans (mem_filter.mp ks).2.symm) gf.symm kf.symm
    rw [card_erase_of_mem hf] at he
    omega
  rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
  decide

private lemma turn_count [Fintype (Pent M)] (R : Rules M) :
    2 * Fintype.card (Pent M) ≤ 2 * (turns M).card + ∑ f : Pent M, mark f := by
  have h := sum_le_sum (fun y (_ : y ∈ turns M) => fiber_bound R y)
  have mem (f : Pent M) : front f ∈ turns M := mem_image.mpr ⟨f, mem_univ _, rfl⟩
  rw [sum_add_distrib, count_by (univ : Finset (Pent M)) (turns M) front (fun f _ => mem f),
    count_by (univ.filter fun f : Pent M => ¬ shared f) (turns M) front (fun f _ => mem f),
    card_univ, sum_const, smul_eq_mul] at h
  have eq : (univ.filter fun f : Pent M => ¬ shared f).card + (∑ f : Pent M, mark f) =
      Fintype.card (Pent M) := by
    rw [card_filter, ← sum_add_distrib]
    calc
      _ = ∑ _f : Pent M, (1 : ℕ) := by
        refine sum_congr rfl fun f _ => ?_
        by_cases hf : shared f <;> simp [mark, hf]
      _ = _ := by simp
  omega

-- If two turns at b have the same first edge, the two pentagons
-- must agree one step further back, or their union contains an octagon.
private lemma fork (R : Rules M) {f g : Pent M}
    (a : f.a = g.a) (b : f.b = g.b) (c : f.c ≠ g.c) :
    f.e = g.e ∧ shared (rot.symm f) := by
  have av : M.Adj f.a g.e := a.symm ▸ g.ea.symm
  have zb : M.Adj g.c f.b := b.symm ▸ g.bc.symm
  have e : f.e = g.e := by
    by_contra ne
    exact noTrace R.tri R.no4 R.no8 f.bc f.cd f.de f.ea av g.de.symm g.cd.symm zb
      f.bd f.ce f.da ne (a.symm ▸ g.da.symm) g.ce.symm (b.symm ▸ g.bd.symm) c.symm
  have d : f.d ≠ g.d := by
    intro eq
    exact c (uniqueCommon R.no4 f.bd f.bc f.cd.symm zb.symm (eq.symm ▸ g.cd.symm))
  exact ⟨e, g.c, g.d, zb.symm, g.cd, (show M.Adj g.d f.e from e.symm ▸ g.de), c.symm, d.symm⟩

private lemma fork_leaf (R : Rules M) {f g k : Pent M}
    (a : f.a = g.a) (b : f.b = g.b) (c : f.c ≠ g.c)
    (ka : k.a = f.c) (kb : k.b = f.b) : k.c = f.a := by
  by_contra ne
  have h := (fork R (f := revTurn f) (g := k) ka.symm kb.symm (Ne.symm ne)).2
  obtain ⟨u, v, bu, uv, vd, ua, ve⟩ := h
  exact second_excl R (rot.symm f) (fork R a b c).2
    ⟨v, u, vd.symm, uv.symm, bu.symm, ve, ua⟩

private lemma fork_limit (R : Rules M) {f g k : Pent M}
    (a : f.a = g.a) (b : f.b = g.b) (c : f.c ≠ g.c)
    (ka : k.a = f.a) (kb : k.b = f.b) : k.c = f.c ∨ k.c = g.c := by
  by_cases h : k.c = f.c
  · exact .inl h
  have via {t : Pent M} (ta : f.a = t.a) (tb : f.b = t.b) (tc : f.c ≠ t.c) :
      Via M f.e f.b t.c := by
    rw [(fork R ta tb tc).1, tb]
    exact ⟨t.bc, t.ce, t.d, t.de.symm, t.cd.symm⟩
  have vf : Via M f.e f.b f.c := ⟨f.bc, f.ce, f.d, f.de.symm, f.cd.symm⟩
  exact .inr (R.cap (R.tri _ _ _ f.ab.symm f.ea.symm) vf
    (via ka.symm kb.symm (Ne.symm h)) (via a b c) (Ne.symm h) c)

private noncomputable def linkAt (M : SimpleGraph V) [Fintype (Pent M)] (b : V) :=
  (univ.filter fun f : Pent M => f.b = b).image front

private lemma link_card [Fintype (Pent M)] (R : Rules M) (b : V) (N : Finset V)
    (mem : ∀ x, M.Adj b x → x ∈ N) (size : N.card = 4) : (linkAt M b).card ≤ 4 := by
  by_cases h : ∃ f g : Pent M, f.b = b ∧ g.b = b ∧ f.a = g.a ∧ f.c ≠ g.c
  · obtain ⟨f, g, fb, gb, a, c⟩ := h
    have bg := fb.trans gb.symm
    have meet (k : Pent M) (kb : k.b = b) (ha : k.a ≠ f.a) (hc : k.c ≠ f.a) :
        k.a = f.c ∨ k.a = g.c ∨ k.c = f.c ∨ k.c = g.c := by
      have m1 : f.a ∈ N := mem _ (fb ▸ f.ab.symm)
      have m2 : f.c ∈ N.erase f.a := mem_erase.mpr ⟨f.ac.symm, mem _ (fb ▸ f.bc)⟩
      have m3 : g.c ∈ (N.erase f.a).erase f.c := mem_erase.mpr
        ⟨c.symm, mem_erase.mpr ⟨a.symm ▸ g.ac.symm, mem _ (gb ▸ g.bc)⟩⟩
      have one : (((N.erase f.a).erase f.c).erase g.c).card ≤ 1 := by
        rw [card_erase_of_mem m3, card_erase_of_mem m2, card_erase_of_mem m1]
        omega
      by_contra! hn
      exact k.ac (card_le_one.mp one k.a
        (mem_erase.mpr ⟨hn.2.1, mem_erase.mpr ⟨hn.1, mem_erase.mpr
          ⟨ha, mem _ (kb ▸ k.ab.symm)⟩⟩⟩) k.c
        (mem_erase.mpr ⟨hn.2.2.2, mem_erase.mpr ⟨hn.2.2.1, mem_erase.mpr
          ⟨hc, mem _ (kb ▸ k.bc)⟩⟩⟩))
    have at_a (k : Pent M) (kb : k.b = b) (ha : k.a = f.a) : k.c = f.c ∨ k.c = g.c :=
      fork_limit R a bg c ha (kb.trans fb.symm)
    have sub : linkAt M b ⊆ {(f.a, f.c), (f.a, g.c), (f.c, f.a), (g.c, f.a)} := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      have kb := (mem_filter.mp hk).2
      simp only [front, mem_insert, mem_singleton, Prod.mk.injEq]
      by_cases ha : k.a = f.a
      · rcases at_a k kb ha with he | he
        · exact .inl ⟨ha, he⟩
        · exact .inr (.inl ⟨ha, he⟩)
      by_cases hc : k.c = f.a
      · rcases at_a (revTurn k) kb hc with he | he
        · exact .inr (.inr (.inl ⟨he, hc⟩))
        · exact .inr (.inr (.inr ⟨he, hc⟩))
      exfalso
      rcases meet k kb ha hc with he | he | he | he
      · exact hc (fork_leaf R a bg c he (kb.trans fb.symm))
      · exact hc ((fork_leaf R a.symm bg.symm c.symm he (kb.trans gb.symm)).trans a.symm)
      · exact ha (fork_leaf R (k := revTurn k) a bg c he (kb.trans fb.symm))
      · exact ha ((fork_leaf R (k := revTurn k) a.symm bg.symm c.symm he
          (kb.trans gb.symm)).trans a.symm)
    refine (card_le_card sub).trans ?_
    have step {s : Finset (V × V)} {p : V × V} {n : ℕ} (hs : s.card ≤ n) :
        (insert p s).card ≤ n + 1 := by
      have ht : (insert p s).card ≤ s.card + 1 := card_insert_le _ _
      omega
    apply step (n := 3)
    apply step (n := 2)
    apply step (n := 1)
    exact (card_singleton _).le
  rw [← size]
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    exact mem _ ((mem_filter.mp hf).2 ▸ f.ab.symm)
  intro y hy z hz eq
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
  exact Prod.ext eq (by
    by_contra ne
    exact h ⟨f, g, (mem_filter.mp hf).2, (mem_filter.mp hg).2, eq, ne⟩)

private lemma turns_bound [Fintype V] [DecidableRel M.Adj] [Fintype (Pent M)]
    (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    (turns M).card ≤ 4 * Fintype.card V := by
  have sub : turns M ⊆ univ.biUnion (linkAt M) := by
    intro y hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨f.b, mem_univ _, mem_image.mpr
      ⟨f, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
  have h := sum_le_sum (fun b (_ : b ∈ (univ : Finset V)) =>
    link_card R b (M.neighborFinset b) (fun x => (M.mem_neighborFinset b x).mpr)
      (by rw [card_neighborFinset_eq_degree, reg b]))
  rw [sum_const, smul_eq_mul, card_univ, mul_comm] at h
  exact (card_le_card sub).trans (card_biUnion_le.trans h)

private lemma two_only {s : Finset V} (hs : s.card ≤ 2) {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  have h := card_erase_of_mem ha
  exact card_le_one.mp (show (s.erase a).card ≤ 1 by omega)
    b (mem_erase.mpr ⟨ab.symm, hb⟩) c (mem_erase.mpr ⟨ac.symm, hc⟩)

variable [Fintype V] [DecidableRel M.Adj]
-- Canonical distance layers around x
private noncomputable def N2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x

private noncomputable def D (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (M.neighborFinset w) ∩ (N2 M x)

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

private noncomputable def E2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
    M.Adj p.1 p.2

private noncomputable def triples (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun t : V × V × V =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
    M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2

private lemma make_rules
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 2) : Rules M := by
  have mem {a c p : V} (h : Via M a c p) : p ∈ D M a c :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h.1, (mem_N2_iff _ _).mpr h.2⟩
  refine ⟨tri, no4, no7, no8, ?_⟩
  intro a c p q r h hp hq hr pq pr
  exact two_only (small a c h) (mem hp) (mem hq) (mem hr) pq pr

private lemma pent_lower [Fintype (Pent M)] (R : Rules M) :
    (∑ x, (E2 M x).card) ≤ Fintype.card (Pent M) := by
  have per (x : V) : (E2 M x).card ≤ (univ.filter fun f : Pent M => f.a = x).card := by
    let s := univ.filter fun f : Pent M => f.a = x
    have sub : E2 M x ⊆ s.image (fun f => (f.c, f.d)) := by
      rintro ⟨c, d⟩ h
      obtain ⟨_, ⟨b, xb, bc, cx⟩, ⟨e, xe, ed, dx⟩, cd⟩ := mem_filter.mp h
      have bd : b ≠ d := far R xb.symm xe ed
      have ce : c ≠ e := far R bc.symm xb.symm xe
      have eb : e ≠ b := fun eq => R.tri b c d bc cd (eq ▸ ed).symm
      let f : Pent M := ⟨x, b, c, d, e, xb, bc, cd, ed.symm, xe.symm, cx.symm, bd, ce, dx, eb⟩
      exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    exact (card_le_card sub).trans card_image_le
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [count_by univ univ (fun f : Pent M => f.a) (fun _ _ => mem_univ _), card_univ] at h
  exact h

private noncomputable def hexTurns (M : SimpleGraph V) [DecidableRel M.Adj] :=
  univ.filter fun y : V × V => ∃ z w, (y.2, z, w) ∈ triples M y.1

private lemma hex_inj (R : Rules M) (x : V) :
    Set.InjOn Prod.fst (triples M x : Set (V × V × V)) := by
  rintro ⟨a,b,w⟩ ht ⟨a',c,v⟩ hu eq
  change a = a' at eq
  subst a'
  obtain ⟨_, ab, ax, bx, nxw, ⟨u, xu, ua⟩, ⟨p, xp, pb⟩, aw, bw⟩ := mem_filter.mp ht
  obtain ⟨_, ac, _, cx, nxv, _, ⟨r, xr, rc⟩, av, cv⟩ := mem_filter.mp hu
  change a ≠ b at ab
  change a ≠ c at ac
  by_cases e : w = v
  · subst v
    have bc : b = c := R.cap nxw ⟨aw.symm, ax, u, xu, ua⟩
      ⟨bw.symm, bx, p, xp, pb⟩ ⟨cv.symm, cx, r, xr, rc⟩ ab ac
    rw [bc]
  have pw : p ≠ w := fun h => nxw (h ▸ xp)
  have rv : r ≠ v := fun h => nxv (h ▸ xr)
  have pr : p = r := by
    by_contra h
    exact noTrace R.tri R.no4 R.no8 xp pb bw aw.symm av cv.symm rc.symm xr.symm
      bx.symm pw ab.symm e ac rv.symm cx (Ne.symm h)
  subst r
  have nap : ¬ M.Adj a p := fun ap => R.no4 (shortSquare ap pb bw aw.symm ab pw)
  have bc : b = c := R.cap nap ⟨xp.symm, ax.symm, u, ua.symm, xu.symm⟩
    ⟨pb, ab.symm, w, aw, bw.symm⟩ ⟨rc, ac.symm, v, av, cv.symm⟩ bx.symm cx.symm
  subst c
  exact (e (uniqueCommon R.no4 ab aw bw av cv)).elim

private lemma hex_lower (R : Rules M) :
    (∑ x, (triples M x).card) ≤ (hexTurns M).card := by
  have per (x : V) :
      (triples M x).card ≤ ((hexTurns M).filter fun y => y.1 = x).card := by
    refine card_le_card_of_injOn (fun t => (x, t.1)) ?_ ?_
    · rintro ⟨a,b,w⟩ ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, b, w, ht⟩, rfl⟩
    intro t ht u hu eq
    exact hex_inj R x ht hu (congrArg Prod.snd eq)
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [count_by (hexTurns M) univ Prod.fst (fun _ _ => mem_univ _)] at h
  exact h

private lemma overlap (R : Rules M) (f : Pent M) (h : front f ∈ hexTurns M) :
    shared (rot (rot f)) ∨ shared (rot.symm (rot.symm f)) := by
  obtain ⟨z, w, hw⟩ := (mem_filter.mp h).2
  change (f.c, z, w) ∈ triples M f.a at hw
  obtain ⟨_, cz, _, za, naw, _, ⟨q, aq, qz⟩, cw, zw⟩ := mem_filter.mp hw
  change f.c ≠ z at cz
  change z ≠ f.a at za
  change ¬ M.Adj f.a w at naw
  have wb : w ≠ f.b := fun e => naw (e.symm ▸ f.ab)
  have qw : q ≠ w := fun e => naw (e ▸ aq)
  by_cases eq : q = f.e
  · subst q
    exact .inl ⟨z, w, qz, zw, cw.symm, za, wb⟩
  by_cases ed : f.d = w
  · have qb : q ≠ f.b := by
      intro e
      exact R.no4 (shortSquare (e.symm ▸ f.bc) cw zw.symm qz.symm qw cz)
    exact .inr ⟨q, z, aq, qz, (show M.Adj z f.d from ed.symm ▸ zw), qb, cz.symm⟩
  exact (seven R f.cd f.de f.ea aq qz zw cw.symm f.ce f.da (Ne.symm eq) za.symm qw cz.symm
    (Ne.symm ed)).elim

section Intersection
variable [Fintype (Pent M)]

private lemma overlap_bound (R : Rules M) :
    (turns M ∩ hexTurns M).card ≤ 2 * ∑ f : Pent M, mark f := by
  let s := univ.filter fun f : Pent M => front f ∈ hexTurns M
  have sub : turns M ∩ hexTurns M ⊆ s.image front := by
    intro y hy
    obtain ⟨ht, hh⟩ := mem_inter.mp hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  have per (f : Pent M) : (if front f ∈ hexTurns M then 1 else 0) ≤
      mark (rot (rot f)) + mark (rot.symm (rot.symm f)) := by
    split
    next h =>
      rcases overlap R f h with he | he
      · unfold mark
        rw [if_pos he]
        omega
      · unfold mark
        rw [if_pos he]
        omega
    next => exact Nat.zero_le _
  have h := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Pent M))) => per f)
  rw [← card_filter, sum_add_distrib, shift_sum (fun f : Pent M => mark (rot f)),
    back_sum (fun f : Pent M => mark (rot.symm f)), shift_sum (M := M) mark, back_sum (M := M) mark,
    ← two_mul] at h
  exact h

private lemma union_bound (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    (turns M ∪ hexTurns M).card ≤ 12 * Fintype.card V := by
  let s := turns M ∪ hexTurns M
  have per (x : V) : (s.filter fun y => y.1 = x).card ≤ 12 := by
    rw [← N2_card reg R.no4 x]
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨a, c⟩ h
      obtain ⟨hm, hx⟩ := mem_filter.mp h
      change a = x at hx
      subst a
      apply (mem_N2_iff _ _).mpr
      rcases mem_union.mp hm with ht | hh
      · obtain ⟨f, _, he⟩ := mem_image.mp ht
        change (f.a, f.c) = (x, c) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨f.ac.symm, f.b, f.ab, f.bc⟩
      · obtain ⟨z, w, hw⟩ := (mem_filter.mp hh).2
        obtain ⟨_, _, cx, _, _, path, _⟩ := mem_filter.mp hw
        exact ⟨cx, path⟩
    intro y hy z hz he
    exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) he
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [count_by s univ Prod.fst (fun _ _ => mem_univ _), sum_const, card_univ,
    smul_eq_mul, mul_comm] at h
  exact h

end Intersection

private lemma numerical {n F L Q H S5 S6 : ℕ}
    (hL : 5 * L ≤ F) (hF : 2 * F ≤ 2 * Q + L) (hQ : Q ≤ 4 * n)
    (hH : Q + H ≤ 12 * n + 2 * L) (h5 : S5 ≤ F) (h6 : S6 ≤ H) :
    9 * (7 * S6 + 12 * S5) ≤ 1096 * n := by
  omega

private lemma weighted (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    9 * (7 * (∑ x, (triples M x).card) + 12 * (∑ x, (E2 M x).card)) ≤
      1096 * Fintype.card V := by
  let _ := pentFinite M
  have h := Nat.add_le_add (union_bound R reg) (overlap_bound R)
  rw [card_union_add_card_inter] at h
  exact numerical (marks_bound R) (turn_count R) (turns_bound R reg) h
    (pent_lower R) (hex_lower R)

end Helpers

private theorem solution_aux :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro V _ M _ n _B _d _s S6 _e S5 lo hi reg no4 no8 _ tri _ _ no7 _ _ _ small _ _ dense
  have R : Rules M := make_rules tri no4 no7 no8 small
  have upper : 9 * (7 * S6 + 12 * S5) ≤ 1096 * n := weighted R reg
  have hn : n * n ≤ n * 100 := Nat.mul_le_mul_left n hi
  exfalso
  omega

end OMA

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := OMA.solution_aux
