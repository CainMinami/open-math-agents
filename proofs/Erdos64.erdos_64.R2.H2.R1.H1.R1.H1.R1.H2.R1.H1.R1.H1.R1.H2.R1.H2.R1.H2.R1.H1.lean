import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- PROVENANCE by Odysseus (building on Jay Trotter's Tier C 16 lemmas), 2026-12-31

open SimpleGraph Finset
open scoped Classical

section H3Proof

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

private lemma odd_walk_has_odd_cycle :
    ∀ (L : ℕ) {u : V} (p : M.Walk u u), p.length = L → Odd L →
      ∃ k, 3 ≤ k ∧ Odd k ∧ k ≤ L ∧ cycleGraph k ⊑ M := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u p hp hodd
    cases p with
    | nil =>
      simp at hp; rw [← hp] at hodd
      exact (Nat.not_odd_zero hodd).elim
    | @cons _ v _ huv q =>
      have hlen : q.length + 1 = L := by simpa using hp
      by_cases hpath : q.IsPath
      · have h3 : 3 ≤ (Walk.cons huv q).length := by
          have h1 : (Walk.cons huv q).length ≠ 1 := by
            intro h1
            have hq0 : q.length = 0 := by simpa using h1
            cases q with
            | nil => exact huv.ne rfl
            | cons _ _ => simp at hq0
          rw [hp]; obtain ⟨m, hm⟩ := hodd; omega
        have hcyc : (Walk.cons huv q).IsCycle :=
          Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [Walk.tail_cons] using hpath, h3⟩
        refine ⟨L, by omega, hodd, le_refl _, ?_⟩
        exact (cycleGraph_isContained_iff (by omega : 2 < L)).mpr ⟨u, Walk.cons huv q, hcyc, hp⟩
      · have hnd : ¬ q.support.Nodup := fun h => hpath (Walk.IsPath.mk' h)
        have hsplit : ∃ (w : V) (q₁ : M.Walk v w) (c : M.Walk w w) (q₂ : M.Walk w u),
            0 < c.length ∧ q₁.length + c.length + q₂.length = q.length := by
          clear ih hodd hp hlen hpath huv L
          induction q with
          | nil => exact (hnd (by simp)).elim
          | @cons a b c hab q' ihq =>
            rw [Walk.support_cons, List.nodup_cons] at hnd
            push Not at hnd
            by_cases ha : a ∈ q'.support
            · let p₁ := q'.takeUntil a ha
              let p₂ := q'.dropUntil a ha
              refine ⟨a, .nil, .cons hab p₁, p₂, by simp, ?_⟩
              have hcat := congrArg Walk.length (Walk.take_spec q' ha)
              simp only [Walk.length_append] at hcat
              simp [p₁, p₂]; omega
            · obtain ⟨w, q₁, cyc, q₂, hpos, hsum⟩ := ihq (hnd ha)
              exact ⟨w, .cons hab q₁, cyc, q₂, hpos, by simp; omega⟩
        obtain ⟨w, q₁, c, q₂, hcpos, hsum⟩ := hsplit
        by_cases hcodd : Odd c.length
        · obtain ⟨k, hk3, hkodd, hkle, hk⟩ := ih c.length (by omega) c rfl hcodd
          exact ⟨k, hk3, hkodd, by omega, hk⟩
        · have hceven : Even c.length := Nat.not_odd_iff_even.mp hcodd
          let p' : M.Walk u u := (Walk.cons huv q₁).append q₂
          have hp'len : p'.length = 1 + q₁.length + q₂.length := by
            simp [p', Walk.length_append]; omega
          have hp'odd : Odd p'.length := by
            obtain ⟨m, hm⟩ := hodd; obtain ⟨r, hr⟩ := hceven
            exact ⟨m - r, by omega⟩
          obtain ⟨k, hk3, hkodd, hkle, hk⟩ := ih p'.length (by omega) p' rfl hp'odd
          exact ⟨k, hk3, hkodd, by omega, hk⟩

private lemma no_odd_le5
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M)
    {u : V} (p : M.Walk u u) (hodd : Odd p.length) (hle : p.length ≤ 5) : False := by
  obtain ⟨k, hk3, hkodd, hkle, hck⟩ := odd_walk_has_odd_cycle p.length p rfl hodd
  have hk_cases : k = 3 ∨ k = 5 := by obtain ⟨m, rfl⟩ := hkodd; omega
  rcases hk_cases with rfl | rfl
  · obtain ⟨a, c, _, hcl⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).mp hck
    cases c with
    | nil => simp at hcl
    | @cons _ b _ hab c1 =>
      cases c1 with
      | nil => simp at hcl
      | @cons _ d _ hbd c2 =>
        cases c2 with
        | nil => simp at hcl
        | @cons _ e _ hde c3 =>
          cases c3 with
          | nil => exact tri a b d hab hbd hde
          | cons _ _ => simp at hcl
  · exact no5 hck

variable [Fintype V] [DecidableRel M.Adj]

private lemma tripleUnique (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x y w : V} {S T : Finset V} (hs : 3 ≤ S.card) (ht : 3 ≤ T.card)
    (s : ∀ p ∈ S, M.Adj x p ∧ p ≠ y ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z y)
    (t : ∀ p ∈ T, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w) : y = w := by
  by_contra yw
  have union : (S ∪ T).card ≤ 4 := by
    rw [← reg x, ← card_neighborFinset_eq_degree]
    apply card_le_card
    intro p hp
    apply (M.mem_neighborFinset _ _).mpr
    exact (mem_union.mp hp).elim (fun a => (s _ a).1) (fun a => (t _ a).1)
  have inter : 1 < (S ∩ T).card := by
    have := card_union_add_card_inter S T
    omega
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp inter
  obtain ⟨sp, tp⟩ := mem_inter.mp hp
  obtain ⟨sq, tq⟩ := mem_inter.mp hq
  have diff {i j a : V} (si : i ∈ S) (tj : j ∈ T) (ij : i ≠ j)
      (ax : a ≠ x) (ia : M.Adj i a) (ay : M.Adj a y) (aw : M.Adj a w) : False := by
    have enough : 1 < (S.erase i).card := by rw [card_erase_of_mem si]; omega
    obtain ⟨k, hk, kj⟩ := exists_mem_ne enough j
    obtain ⟨ki, sk⟩ := mem_erase.mp hk
    obtain ⟨xk, ky, b, bx, kb, by'⟩ := s k sk
    obtain ⟨xj, jw, c, cx, jc, cw⟩ := t j tj
    exact noTrace tri no4 no8 xk kb by' ay.symm aw cw.symm jc.symm xj.symm
      bx.symm ky (apart no4 xk (s _ si).1 kb ia ki bx) yw
      (apart no4 (s _ si).1 xj ia jc ij ax) jw.symm cx kj.symm
  obtain ⟨xp, py, a, ax, pa, ay⟩ := s p sp
  obtain ⟨_, pw, b, bx, pb, bw⟩ := t p tp
  obtain ⟨xq, qy, c, cx, qc, cy⟩ := s q sq
  obtain ⟨_, qw, d, dx, qd, dw⟩ := t q tq
  have ab : a ≠ b := fun e => diff sp tq pq ax pa ay (e.symm ▸ bw)
  have cd : c ≠ d := fun e => diff sq tp pq.symm cx qc cy (e.symm ▸ dw)
  exact noTrace tri no4 no8 ay.symm pa.symm pb bw dw.symm qd.symm qc cy
    py.symm ab pw (apart no4 xp xq pb qd pq bx) qw.symm cd.symm qy
    (apart no4 xq xp qc pa pq.symm cx)

private lemma branches (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    (v : V) (I : Finset V) (sub : I ⊆ M.neighborFinset v) :
    ∃ T : Finset V, T.card = I.card * 3 ∧
      ∀ z ∈ T, z ≠ v ∧ ∃ y ∈ I, M.Adj y z := by
  let next (y : V) := (M.neighborFinset y).erase v
  have d : (I : Set V).PairwiseDisjoint next := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hxz hyz => ?_
    obtain ⟨hzv, hxz⟩ := mem_erase.mp hxz
    have hyz := (mem_erase.mp hyz).2
    exact apart no4 ((M.mem_neighborFinset v x).mp (sub hx))
      ((M.mem_neighborFinset v y).mp (sub hy))
      ((M.mem_neighborFinset x z).mp hxz) ((M.mem_neighborFinset y z).mp hyz) hxy hzv rfl
  have size : ∀ y ∈ I, (next y).card = 3 := by
    intro y hy
    have hv := (M.mem_neighborFinset y v).mpr ((M.mem_neighborFinset v y).mp (sub hy)).symm
    rw [show next y = _ from rfl, card_erase_of_mem hv, card_neighborFinset_eq_degree, reg y]
  refine ⟨I.biUnion next, ?_, ?_⟩
  · rw [card_biUnion d, sum_const_nat size]
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
    obtain ⟨hne, hyz⟩ := mem_erase.mp hyz
    exact ⟨hne, y, hy, (M.mem_neighborFinset y z).mp hyz⟩

-- Canonical distance layers around x
private noncomputable def N2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x

private noncomputable def N3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => ∃ z ∈ N2 M x, M.Adj z w ∧ ∀ p, M.Adj x p → M.Adj p z → w ≠ p

private noncomputable def D (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (M.neighborFinset w) ∩ (N2 M x)

private noncomputable def c6Ord (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ N3 M x, (D M x w).card * ((D M x w).card - 1)

private noncomputable def evenReach (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w

private noncomputable def routeReach (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  ((evenReach M x).erase x).filter fun y =>
    ∃ z ∈ N2 M x, ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
      x ≠ z ∧ p ≠ q ∧ z ≠ y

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

private lemma N3_disjoint_N1 (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    Disjoint (N3 M x) (M.neighborFinset x) := by
  refine disjoint_left.mpr fun w hw3 hw1 => ?_
  obtain ⟨z, hz2, zw, hne⟩ := (mem_filter.mp hw3).2
  obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hw1
  exact no4 (shortSquare xp pz zw xw.symm zx.symm (hne p xp pz).symm)

private lemma x_not_mem_N3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    x ∉ N3 M x := by
  intro hx
  obtain ⟨z, hz2, zx, _⟩ := (mem_filter.mp hx).2
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  exact tri x p z xp pz zx

private lemma N2_disjoint_N1 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    Disjoint (N2 M x) (M.neighborFinset x) := by
  refine disjoint_left.mpr fun z hz2 hz1 => ?_
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  exact tri x p z xp pz ((M.mem_neighborFinset _ _).mp hz1).symm

private lemma N3_disjoint_N2 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M) (x : V) :
    Disjoint (N3 M x) (N2 M x) := by
  refine disjoint_left.mpr fun w hw3 hw2 => ?_
  obtain ⟨z, hz2, zw, hne⟩ := (mem_filter.mp hw3).2
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  obtain ⟨_, q, xq, qw⟩ := (mem_N2_iff x w).mp hw2
  exact no_odd_le5 tri no5
    (.cons xp (.cons pz (.cons zw (.cons qw.symm (.cons xq.symm .nil)))))
    (by simp; decide) (by simp)

private lemma c6Ord_eq_triple_card (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card = c6Ord M x := by
  let S : Finset (V × V × V) := (N3 M x).biUnion fun w =>
    ((D M x w).offDiag).image fun p => (p.1, p.2, w)
  have heq : (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2) = S := by
    ext ⟨z₁, z₂, w⟩
    simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_offDiag,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hz1x, hz2x, hnxw, hp1, hp2, hz1w, hz2w⟩
      have hz1 : z₁ ∈ N2 M x := (mem_N2_iff x z₁).mpr ⟨hz1x, hp1⟩
      have hz2 : z₂ ∈ N2 M x := (mem_N2_iff x z₂).mpr ⟨hz2x, hp2⟩
      have hw3 : w ∈ N3 M x := mem_filter.mpr ⟨mem_univ _, z₁, hz1, hz1w, fun p xp _ hwp =>
        hnxw (hwp ▸ xp)⟩
      exact ⟨w, hw3, z₁, z₂, ⟨mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hz1w.symm, hz1⟩,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hz2w.symm, hz2⟩, hne⟩, rfl, rfl, rfl⟩
    · rintro ⟨w', hw', a, b, ⟨ha, hb, hne⟩, rfl, rfl, rfl⟩
      have ha2 : a ∈ N2 M x := (mem_inter.mp ha).2
      have hb2 : b ∈ N2 M x := (mem_inter.mp hb).2
      obtain ⟨hax, hpa⟩ := (mem_N2_iff x a).mp ha2
      obtain ⟨hbx, hpb⟩ := (mem_N2_iff x b).mp hb2
      have haw : M.Adj a w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
      have hbw : M.Adj b w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm
      have hnxw : ¬ M.Adj x w' := fun h =>
        (disjoint_left.mp (N3_disjoint_N1 no4 x) hw') ((M.mem_neighborFinset _ _).mpr h)
      exact ⟨hne, hax, hbx, hnxw, hpa, hpb, haw, hbw⟩
  have hdisj : ((N3 M x : Finset V) : Set V).PairwiseDisjoint fun w =>
      ((D M x w).offDiag).image fun p => (p.1, p.2, w) := by
    intro w₁ _ w₂ _ hne
    refine disjoint_left.mpr fun t ht₁ ht₂ => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp ht₁
    obtain ⟨_, _, h2⟩ := mem_image.mp ht₂
    exact hne (congrArg (fun u => u.2.2) h2).symm
  rw [heq, card_biUnion hdisj, c6Ord]
  refine sum_congr rfl fun w _ => ?_
  rw [card_image_of_injective _ (fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
  rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]

/-- Core C16-forcing lemma (uses ONLY 4-regularity, ¬C3, ¬C4, ¬C8, ¬Θ(3,3,3), and W disjoint from N2;
    does NOT use ¬C5, ¬C7, or ¬C9, so it is directly reusable in C5-allowed leaves). -/
private theorem c16_of_no_theta333_and_c6Ord_gt_8
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (hno_th : ∀ u w : V, ¬ M.Adj u w →
      (univ.filter fun z => z ≠ u ∧ (∃ p, M.Adj u p ∧ M.Adj p z) ∧ M.Adj z w).card ≤ 2)
    (x : V) (hW_not_N2 : ∀ w ∈ N3 M x, 2 ≤ (D M x w).card → w ∉ N2 M x)
    (hgt8 : 8 < c6Ord M x) :
    cycleGraph 16 ⊑ M := by
  -- Unique N1-parent function on N2 M x
  have hpar_ex : ∀ z, ∃ p, z ∈ N2 M x → M.Adj x p ∧ M.Adj p z := fun z => by
    by_cases hz : z ∈ N2 M x
    · obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz; exact ⟨p, fun _ => ⟨xp, pz⟩⟩
    · exact ⟨x, fun h => (hz h).elim⟩
  choose par hpar using hpar_ex
  have par_eq : ∀ {z p}, z ∈ N2 M x → M.Adj x p → M.Adj p z → par z = p := fun hz xp pz =>
    uniqueCommon no4 ((mem_N2_iff x _).mp hz).1.symm (hpar _ hz).1 (hpar _ hz).2.symm xp pz.symm
  have par_ne_w : ∀ {w}, w ∈ N3 M x → ∀ {a}, a ∈ D M x w → par a ≠ w := by
    intro w hw a ha hEq
    have ha2 := (mem_inter.mp ha).2
    have hxp : M.Adj x w := hEq ▸ (hpar a ha2).1
    exact (disjoint_left.mp (N3_disjoint_N1 no4 x) hw) ((M.mem_neighborFinset _ _).mpr hxp)
  have par_inj : ∀ {w}, w ∈ N3 M x → ∀ {a b}, a ∈ D M x w → b ∈ D M x w → a ≠ b → par a ≠ par b := by
    intro w hw a b ha hb hab hpeq
    have wa := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
    have wb := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
    have pa := (hpar a (mem_inter.mp ha).2).2
    have pb : M.Adj (par a) b := hpeq ▸ (hpar b (mem_inter.mp hb).2).2
    exact no4 (shortSquare pa wa.symm wb pb.symm (par_ne_w hw ha) hab)
  -- Jay's Type-2 C8 lemma
  have type2 : ∀ {w₁ w₂}, w₁ ∈ N3 M x → w₂ ∈ N3 M x → w₁ ≠ w₂ →
      ∀ {a b c}, a ∈ D M x w₁ → b ∈ D M x w₁ → b ∈ D M x w₂ → c ∈ D M x w₂ →
        a ≠ b → c ≠ b → par a = par c := by
    intro w₁ w₂ hw₁ hw₂ hwne a b c ha₁ hb₁ hb₂ hc₂ hab hcb
    by_contra hpac
    have ha2 := (mem_inter.mp ha₁).2
    have hc2 := (mem_inter.mp hc₂).2
    have wa₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1
    have wb₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₁).1
    have wb₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1
    have wc₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hc₂).1
    exact noTrace tri no4 no8
      (hpar a ha2).1 (hpar a ha2).2 wa₁.symm wb₁ wb₂.symm wc₂ (hpar c hc2).2.symm (hpar c hc2).1.symm
      ((mem_N2_iff x a).mp ha2).1.symm (par_ne_w hw₁ ha₁) hab hwne hcb.symm
      (par_ne_w hw₂ hc₂).symm ((mem_N2_iff x c).mp hc2).1 (Ne.symm hpac)
  -- Jay's Type-1 C8 lemma
  have type1 : ∀ {w₁ w₂}, w₁ ∈ N3 M x → w₂ ∈ N3 M x → w₁ ≠ w₂ →
      ∀ {a₁ b₁ a₂ b₂}, a₁ ∈ D M x w₁ → b₁ ∈ D M x w₁ → a₂ ∈ D M x w₂ → b₂ ∈ D M x w₂ →
        a₁ ≠ b₁ → par a₁ = par a₂ → par b₁ = par b₂ → a₁ = a₂ ∨ b₁ = b₂ := by
    intro w₁ w₂ hw₁ hw₂ hwne a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb
    by_contra! hne
    obtain ⟨ha_ne, hb_ne⟩ := hne
    have wa₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1
    have wb₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₁).1
    have wa₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₂).1
    have wb₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1
    have pa₁ := (hpar a₁ (mem_inter.mp ha₁).2).2
    have pb₁ := (hpar b₁ (mem_inter.mp hb₁).2).2
    have pa₂ : M.Adj (par a₁) a₂ := hpa ▸ (hpar a₂ (mem_inter.mp ha₂).2).2
    have pb₂ : M.Adj (par b₁) b₂ := hpb ▸ (hpar b₂ (mem_inter.mp hb₂).2).2
    have ha₂b₂ : a₂ ≠ b₂ := fun h => par_inj hw₁ ha₁ hb₁ hab₁ (hpa.trans ((congrArg par h).trans hpb.symm))
    exact noTrace tri no4 no8
      pa₁ wa₁.symm wb₁ pb₁.symm pb₂ wb₂.symm wa₂ pa₂.symm
      (par_ne_w hw₁ ha₁) hab₁ (par_ne_w hw₁ hb₁).symm hb_ne
      (hpb ▸ par_ne_w hw₂ hb₂) ha₂b₂.symm (hpa ▸ par_ne_w hw₂ ha₂).symm ha_ne.symm
  -- Under hno_th, every w ∈ N3 M x has |D M x w| ≤ 2
  have hD_le2 : ∀ w ∈ N3 M x, (D M x w).card ≤ 2 := by
    intro w hw
    have hnxw : ¬ M.Adj x w := fun h =>
      (disjoint_left.mp (N3_disjoint_N1 no4 x) hw) ((M.mem_neighborFinset _ _).mpr h)
    have heq : D M x w = univ.filter fun z => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧ M.Adj z w := by
      ext z
      simp only [D, mem_inter, M.mem_neighborFinset, mem_N2_iff, mem_filter, mem_univ, true_and, adj_comm]
      tauto
    rw [heq]
    exact hno_th x w hnxw
  let W : Finset V := (N3 M x).filter fun w => 2 ≤ (D M x w).card
  have hW_card2 : ∀ w ∈ W, (D M x w).card = 2 := fun w hw =>
    le_antisymm (hD_le2 w (mem_filter.mp hw).1) (mem_filter.mp hw).2
  have hc6_eq : c6Ord M x = 2 * W.card := by
    rw [c6Ord, ← sum_filter_add_sum_filter_not (N3 M x) (fun w => 2 ≤ (D M x w).card)]
    have h0 : ∑ w ∈ (N3 M x).filter (fun w => ¬ 2 ≤ (D M x w).card),
        (D M x w).card * ((D M x w).card - 1) = 0 := by
      apply sum_eq_zero; intro w hw
      have hlt : (D M x w).card < 2 := Nat.lt_of_not_le (mem_filter.mp hw).2
      have : (D M x w).card = 0 ∨ (D M x w).card = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [h0, add_zero]
    have h2 : ∑ w ∈ W, (D M x w).card * ((D M x w).card - 1) = ∑ _ ∈ W, (2 : ℕ) :=
      sum_congr rfl fun w hw => by rw [hW_card2 w hw]
    rw [h2, sum_const, smul_eq_mul, mul_comm]
  have hW_ge5 : 5 ≤ W.card := by omega
  -- Branch sets S p and pair sets W_bp p₁ p₂
  let S (p : V) : Finset V := (M.neighborFinset p).erase x
  have hS_sub : ∀ {p}, p ∈ M.neighborFinset x → S p ⊆ N2 M x := by
    intro p hp z hz
    obtain ⟨hzx, hpz⟩ := mem_erase.mp hz
    exact (mem_N2_iff x z).mpr ⟨hzx, p, (M.mem_neighborFinset _ _).mp hp, (M.mem_neighborFinset _ _).mp hpz⟩
  have hS_par : ∀ {p z}, p ∈ M.neighborFinset x → z ∈ S p → par z = p := fun hp hz =>
    par_eq (hS_sub hp hz) ((M.mem_neighborFinset _ _).mp hp)
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz).2)
  have hS_ne : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      ∀ {z₁ z₂}, z₁ ∈ S p₁ → z₂ ∈ S p₂ → z₁ ≠ z₂ := by
    intro p₁ p₂ hp₁ hp₂ hp12 z₁ z₂ hz₁ hz₂ h
    exact hp12 ((hS_par hp₁ hz₁).symm.trans (h ▸ hS_par hp₂ hz₂))
  let W_bp (p₁ p₂ : V) : Finset V :=
    W.filter fun w => (∃ z₁ ∈ S p₁, z₁ ∈ D M x w) ∧ (∃ z₂ ∈ S p₂, z₂ ∈ D M x w)
  have hW_bp_D : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      ∀ {w}, w ∈ W_bp p₁ p₂ → ∃ z₁ ∈ S p₁, ∃ z₂ ∈ S p₂, D M x w = {z₁, z₂} := by
    intro p₁ p₂ hp₁ hp₂ hp12 w hw
    obtain ⟨hwW, ⟨z₁, hz₁S, hz₁D⟩, ⟨z₂, hz₂S, hz₂D⟩⟩ := mem_filter.mp hw
    have hne : z₁ ≠ z₂ := hS_ne hp₁ hp₂ hp12 hz₁S hz₂S
    have hsub : ({z₁, z₂} : Finset V) ⊆ D M x w := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact hz₁D
      · rw [mem_singleton.mp hz]; exact hz₂D
    exact ⟨z₁, hz₁S, z₂, hz₂S, (eq_of_subset_of_card_le hsub (by rw [hW_card2 w hwW, card_pair hne])).symm⟩
  -- Under hno_th, every branch pair has |W_bp p₁ p₂| ≤ 1 (no star of size ≥ 2)
  have hW_bp_le1 : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      (W_bp p₁ p₂).card ≤ 1 := by
    intro p₁ p₂ hp₁ hp₂ hp12
    refine card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    by_contra hw12
    obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D hp₁ hp₂ hp12 hw₁
    obtain ⟨a₂, ha₂S, b₂, hb₂S, hD₂⟩ := hW_bp_D hp₁ hp₂ hp12 hw₂
    have hw₁3 := (mem_filter.mp (mem_filter.mp hw₁).1).1
    have hw₂3 := (mem_filter.mp (mem_filter.mp hw₂).1).1
    have hshare := type1 hw₁3 hw₂3 hw12
      (hD₁ ▸ mem_insert_self a₁ {b₁}) (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
      (hD₂ ▸ mem_insert_self a₂ {b₂}) (hD₂ ▸ mem_insert_of_mem (mem_singleton_self b₂))
      (hS_ne hp₁ hp₂ hp12 ha₁S hb₁S)
      ((hS_par hp₁ ha₁S).trans (hS_par hp₁ ha₂S).symm)
      ((hS_par hp₂ hb₁S).trans (hS_par hp₂ hb₂S).symm)
    -- Helper: if center z0 ∈ S q1 has two W-vertices to distinct z1, z2 ∈ S q2, then |D(z0, q2)| ≥ 3!
    have no_star : ∀ {q₁ q₂ z₀ z₁ z₂ u₁ u₂},
        q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₁ ≠ q₂ →
        z₀ ∈ S q₁ → z₁ ∈ S q₂ → z₂ ∈ S q₂ → u₁ ≠ u₂ →
        M.Adj z₀ u₁ → M.Adj u₁ z₁ → M.Adj z₀ u₂ → M.Adj u₂ z₂ → False := by
      intro q₁ q₂ z₀ z₁ z₂ u₁ u₂ hq₁ hq₂ hq12 hz₀ hz₁ hz₂ hu12 hz0u1 hu1z1 hz0u2 hu2z2
      have hxq1 : M.Adj x q₁ := (M.mem_neighborFinset _ _).mp hq₁
      have hxq2 : M.Adj x q₂ := (M.mem_neighborFinset _ _).mp hq₂
      have hq1z0 : M.Adj q₁ z₀ := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz₀).2
      have hq2z1 : M.Adj q₂ z₁ := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz₁).2
      have hq2z2 : M.Adj q₂ z₂ := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz₂).2
      have hz0x : z₀ ≠ x := (mem_erase.mp hz₀).1
      have hz1x : z₁ ≠ x := (mem_erase.mp hz₁).1
      have hz2x : z₂ ≠ x := (mem_erase.mp hz₂).1
      have hz12 : z₁ ≠ z₂ := fun h => no4 (shortSquare hz0u1 hu1z1 (h ▸ hu2z2).symm hz0u2.symm
        (hS_ne hq₁ hq₂ hq12 hz₀ hz₁) hu12)
      have hnz0q2 : ¬ M.Adj z₀ q₂ := fun h =>
        no4 (shortSquare hxq1 hq1z0 h hxq2.symm hz0x.symm hq12)
      let T := univ.filter fun z => z ≠ z₀ ∧ (∃ p, M.Adj z₀ p ∧ M.Adj p z) ∧ M.Adj z q₂
      have hsub : ({x, z₁, z₂} : Finset V) ⊆ T := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_univ _, hz0x.symm, ⟨q₁, hq1z0.symm, hxq1.symm⟩, hxq2⟩
        · rcases mem_insert.mp hz with rfl | hz
          · exact mem_filter.mpr ⟨mem_univ _, (hS_ne hq₁ hq₂ hq12 hz₀ hz₁).symm, ⟨u₁, hz0u1, hu1z1⟩, hq2z1.symm⟩
          · rw [mem_singleton.mp hz]
            exact mem_filter.mpr ⟨mem_univ _, (hS_ne hq₁ hq₂ hq12 hz₀ hz₂).symm, ⟨u₂, hz0u2, hu2z2⟩, hq2z2.symm⟩
      have h3 : 3 ≤ T.card := by
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hz1x.symm, hz2x.symm]), card_pair hz12] at hc
        exact hc
      exact absurd h3 (not_le.mpr (Nat.lt_succ_of_le (hno_th z₀ q₂ hnz0q2)))
    have ha1w1 : M.Adj a₁ w₁ := ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hD₁ ▸ mem_insert_self a₁ {b₁})).1).symm
    have hb1w1 : M.Adj w₁ b₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))).1
    have ha2w2 : M.Adj a₂ w₂ := ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hD₂ ▸ mem_insert_self a₂ {b₂})).1).symm
    have hb2w2 : M.Adj w₂ b₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp (hD₂ ▸ mem_insert_of_mem (mem_singleton_self b₂))).1
    rcases hshare with rfl | rfl
    · exact no_star hp₁ hp₂ hp12 ha₁S hb₁S hb₂S hw12 ha1w1 hb1w1 ha2w2 hb2w2
    · exact no_star hp₂ hp₁ hp12.symm hb₁S ha₁S ha₂S hw12 hb1w1.symm ha1w1.symm hb2w2.symm ha2w2.symm
  -- Enumerate M.neighborFinset x = {p0, p1, p2, p3}
  have hn1 : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
  obtain ⟨p0, p1, p2, p3, h01, h02, h03, h12, h13, h23, hN1_eq⟩ :
      ∃ p0 p1 p2 p3 : V, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
        M.neighborFinset x = {p0, p1, p2, p3} := by
    have h4 : (M.neighborFinset x).card = 4 := hn1
    obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < (M.neighborFinset x).card)
    have h3 : ((M.neighborFinset x).erase p0).card = 3 := by rw [card_erase_of_mem hp0, h4]
    obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < ((M.neighborFinset x).erase p0).card)
    have h2 : (((M.neighborFinset x).erase p0).erase p1).card = 2 := by rw [card_erase_of_mem hp1, h3]
    obtain ⟨p2, hp2⟩ := card_pos.mp (by omega : 0 < (((M.neighborFinset x).erase p0).erase p1).card)
    have h1 : ((((M.neighborFinset x).erase p0).erase p1).erase p2).card = 1 := by rw [card_erase_of_mem hp2, h2]
    obtain ⟨p3, hp3⟩ := card_eq_one.mp h1
    have hp3m : p3 ∈ (((M.neighborFinset x).erase p0).erase p1).erase p2 := hp3 ▸ mem_singleton_self p3
    have h01' : p1 ≠ p0 := (mem_erase.mp hp1).1
    have h02' : p2 ≠ p0 := (mem_erase.mp (mem_erase.mp hp2).2).1
    have h12' : p2 ≠ p1 := (mem_erase.mp hp2).1
    have h23' : p3 ≠ p2 := (mem_erase.mp hp3m).1
    have h13' : p3 ≠ p1 := (mem_erase.mp (mem_erase.mp hp3m).2).1
    have h03' : p3 ≠ p0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp3m).2).2).1
    have hsub : ({p0, p1, p2, p3} : Finset V) ⊆ M.neighborFinset x := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hp0
      · rcases mem_insert.mp hu with rfl | hu
        · exact (mem_erase.mp hp1).2
        · rcases mem_insert.mp hu with rfl | hu
          · exact (mem_erase.mp (mem_erase.mp hp2).2).2
          · rw [mem_singleton.mp hu]
            exact (mem_erase.mp (mem_erase.mp (mem_erase.mp hp3m).2).2).2
    have hcard4 : ({p0, p1, p2, p3} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [h01'.symm, h02'.symm, h03'.symm]),
          card_insert_of_notMem (by simp [h12'.symm, h13'.symm]),
          card_pair h23'.symm]
    exact ⟨p0, p1, p2, p3, h01'.symm, h02'.symm, h03'.symm, h12'.symm, h13'.symm, h23'.symm,
      (eq_of_subset_of_card_le hsub (by rw [hcard4, h4])).symm⟩
  have hp0 : p0 ∈ M.neighborFinset x := hN1_eq ▸ by simp
  have hp1 : p1 ∈ M.neighborFinset x := hN1_eq ▸ by simp
  have hp2 : p2 ∈ M.neighborFinset x := hN1_eq ▸ by simp
  have hp3 : p3 ∈ M.neighborFinset x := hN1_eq ▸ by simp
  -- Every w ∈ W belongs to one of the 6 branch-pair sets
  have hW_cover : W ⊆ W_bp p0 p1 ∪ W_bp p0 p2 ∪ W_bp p0 p3 ∪ W_bp p1 p2 ∪ W_bp p1 p3 ∪ W_bp p2 p3 := by
    intro w hw
    have hw3 := (mem_filter.mp hw).1
    have hw2 : 1 < (D M x w).card := by rw [hW_card2 w hw]; omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := one_lt_card.mp hw2
    have hpar_mem : ∀ {z}, z ∈ D M x w → z ∈ S (par z) ∧ par z ∈ M.neighborFinset x := by
      intro z hz
      have hz2' := (mem_inter.mp hz).2
      exact ⟨mem_erase.mpr ⟨((mem_N2_iff x z).mp hz2').1, (M.mem_neighborFinset _ _).mpr (hpar z hz2').2⟩,
             (M.mem_neighborFinset _ _).mpr (hpar z hz2').1⟩
    obtain ⟨hz₁S, hpz₁⟩ := hpar_mem hz₁
    obtain ⟨hz₂S, hpz₂⟩ := hpar_mem hz₂
    have hpne : par z₁ ≠ par z₂ := par_inj hw3 hz₁ hz₂ hz12
    rw [hN1_eq] at hpz₁ hpz₂
    simp only [mem_insert, mem_singleton] at hpz₁ hpz₂
    have mk : ∀ {a b}, par z₁ = a → par z₂ = b → w ∈ W_bp a b := fun ha hb =>
      mem_filter.mpr ⟨hw, ⟨z₁, ha ▸ hz₁S, hz₁⟩, ⟨z₂, hb ▸ hz₂S, hz₂⟩⟩
    have mk' : ∀ {a b}, par z₁ = b → par z₂ = a → w ∈ W_bp a b := fun hb ha =>
      mem_filter.mpr ⟨hw, ⟨z₂, ha ▸ hz₂S, hz₂⟩, ⟨z₁, hb ▸ hz₁S, hz₁⟩⟩
    simp only [mem_union]
    rcases hpz₁ with h1 | h1 | h1 | h1 <;> rcases hpz₂ with h2 | h2 | h2 | h2
    · exact (hpne (h1.trans h2.symm)).elim
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mk h1 h2)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mk h1 h2)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mk h1 h2))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mk' h1 h2)))))
    · exact (hpne (h1.trans h2.symm)).elim
    · exact Or.inl (Or.inl (Or.inr (mk h1 h2)))
    · exact Or.inl (Or.inr (mk h1 h2))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mk' h1 h2)))))
    · exact Or.inl (Or.inl (Or.inr (mk' h1 h2)))
    · exact (hpne (h1.trans h2.symm)).elim
    · exact Or.inr (mk h1 h2)
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mk' h1 h2))))
    · exact Or.inl (Or.inr (mk' h1 h2))
    · exact Or.inr (mk' h1 h2)
    · exact (hpne (h1.trans h2.symm)).elim
  -- Sum of the 6 cardinalities ≥ 5, each ≤ 1 => at least 5 are ≥ 1 => one of the 3 C4s has all 4 nonempty!
  have hsum5 : 5 ≤ (W_bp p0 p1).card + (W_bp p0 p2).card + (W_bp p0 p3).card +
      (W_bp p1 p2).card + (W_bp p1 p3).card + (W_bp p2 p3).card := by
    have hc := card_le_card hW_cover
    have hu1 := card_union_le (W_bp p0 p1 ∪ W_bp p0 p2 ∪ W_bp p0 p3 ∪ W_bp p1 p2 ∪ W_bp p1 p3) (W_bp p2 p3)
    have hu2 := card_union_le (W_bp p0 p1 ∪ W_bp p0 p2 ∪ W_bp p0 p3 ∪ W_bp p1 p2) (W_bp p1 p3)
    have hu3 := card_union_le (W_bp p0 p1 ∪ W_bp p0 p2 ∪ W_bp p0 p3) (W_bp p1 p2)
    have hu4 := card_union_le (W_bp p0 p1 ∪ W_bp p0 p2) (W_bp p0 p3)
    have hu5 := card_union_le (W_bp p0 p1) (W_bp p0 p2)
    omega
  have hc01 := hW_bp_le1 hp0 hp1 h01
  have hc02 := hW_bp_le1 hp0 hp2 h02
  have hc03 := hW_bp_le1 hp0 hp3 h03
  have hc12 := hW_bp_le1 hp1 hp2 h12
  have hc13 := hW_bp_le1 hp1 hp3 h13
  have hc23 := hW_bp_le1 hp2 hp3 h23
  -- Helper: build explicit C16 from a 4-cycle (a, b, c, d) of distinct vertices in N1(x)
  have c16_of_c4 : ∀ {a b c d : V},
      a ∈ M.neighborFinset x → b ∈ M.neighborFinset x → c ∈ M.neighborFinset x → d ∈ M.neighborFinset x →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (W_bp a b).Nonempty → (W_bp b c).Nonempty → (W_bp c d).Nonempty → (W_bp d a).Nonempty →
      cycleGraph 16 ⊑ M := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd ⟨w1, hw1⟩ ⟨w2, hw2⟩ ⟨w3, hw3⟩ ⟨w4, hw4⟩
    obtain ⟨za1, hza1S, zb1, hzb1S, hD1⟩ := hW_bp_D ha hb hab hw1
    obtain ⟨zb2, hzb2S, zc1, hzc1S, hD2⟩ := hW_bp_D hb hc hbc hw2
    obtain ⟨zc2, hzc2S, zd1, hzd1S, hD3⟩ := hW_bp_D hc hd hcd hw3
    obtain ⟨zd2, hzd2S, za2, hza2S, hD4⟩ := hW_bp_D hd ha had.symm hw4
    have hw1W := (mem_filter.mp hw1).1
    have hw2W := (mem_filter.mp hw2).1
    have hw3W := (mem_filter.mp hw3).1
    have hw4W := (mem_filter.mp hw4).1
    have hw1_3 := (mem_filter.mp hw1W).1
    have hw2_3 := (mem_filter.mp hw2W).1
    have hw3_3 := (mem_filter.mp hw3W).1
    have hw4_3 := (mem_filter.mp hw4W).1
    -- Distinctness of w1, w2, w3, w4 via their unique branch pairs
    have hw_ne_of_not_mem : ∀ {w w' p q r s},
        p ∈ M.neighborFinset x → q ∈ M.neighborFinset x → r ∈ M.neighborFinset x → s ∈ M.neighborFinset x →
        r ≠ p → r ≠ q →
        (∃ u ∈ S p, ∃ v ∈ S q, D M x w = {u, v}) → (∃ u ∈ S r, ∃ v ∈ S s, D M x w' = {u, v}) →
        w ≠ w' := by
      intro w w' p q r s hp hq hr _ hrp hrq ⟨u, hu, v, hv, hDw⟩ ⟨u', hu', _, _, hDw'⟩ hEq
      subst hEq
      have hmem : u' ∈ ({u, v} : Finset V) := hDw ▸ hDw' ▸ mem_insert_self u' _
      rcases mem_insert.mp hmem with h | h
      · exact hS_ne hr hp hrp hu' hu h
      · exact hS_ne hr hq hrq hu' hv (mem_singleton.mp h)
    have hw12 : w1 ≠ w2 := hw_ne_of_not_mem ha hb hc hb hac.symm hbc.symm ⟨za1, hza1S, zb1, hzb1S, hD1⟩ ⟨zc1, hzc1S, zb2, hzb2S, by rw [hD2, pair_comm]⟩
    have hw13 : w1 ≠ w3 := hw_ne_of_not_mem ha hb hc hd hac.symm hbc.symm ⟨za1, hza1S, zb1, hzb1S, hD1⟩ ⟨zc2, hzc2S, zd1, hzd1S, hD3⟩
    have hw14 : w1 ≠ w4 := hw_ne_of_not_mem ha hb hd ha had.symm hbd.symm ⟨za1, hza1S, zb1, hzb1S, hD1⟩ ⟨zd2, hzd2S, za2, hza2S, hD4⟩
    have hw23 : w2 ≠ w3 := hw_ne_of_not_mem hb hc hd hc hbd.symm hcd.symm ⟨zb2, hzb2S, zc1, hzc1S, hD2⟩ ⟨zd1, hzd1S, zc2, hzc2S, by rw [hD3, pair_comm]⟩
    have hw24 : w2 ≠ w4 := hw_ne_of_not_mem hb hc hd ha hbd.symm hcd.symm ⟨zb2, hzb2S, zc1, hzc1S, hD2⟩ ⟨zd2, hzd2S, za2, hza2S, hD4⟩
    have hw34 : w3 ≠ w4 := hw_ne_of_not_mem hc hd ha hd hac had ⟨zc2, hzc2S, zd1, hzd1S, hD3⟩ ⟨za2, hza2S, zd2, hzd2S, by rw [hD4, pair_comm]⟩
    -- Distinctness of pairs within each branch via type2
    have hza12 : za1 ≠ za2 := fun h => by
      subst h
      have ht := type2 hw1_3 hw4_3 hw14
        (hD1 ▸ mem_insert_of_mem (mem_singleton_self zb1)) (hD1 ▸ mem_insert_self za1 {zb1})
        (hD4 ▸ mem_insert_of_mem (mem_singleton_self za1)) (hD4 ▸ mem_insert_self zd2 {za1})
        (hS_ne ha hb hab hza1S hzb1S).symm (hS_ne hd ha had.symm hzd2S hza1S)
      rw [hS_par hb hzb1S, hS_par hd hzd2S] at ht; exact hbd ht
    have hzb12 : zb1 ≠ zb2 := fun h => by
      subst h
      have ht := type2 hw1_3 hw2_3 hw12
        (hD1 ▸ mem_insert_self za1 {zb1}) (hD1 ▸ mem_insert_of_mem (mem_singleton_self zb1))
        (hD2 ▸ mem_insert_self zb1 {zc1}) (hD2 ▸ mem_insert_of_mem (mem_singleton_self zc1))
        (hS_ne ha hb hab hza1S hzb1S) (hS_ne hb hc hbc hzb1S hzc1S).symm
      rw [hS_par ha hza1S, hS_par hc hzc1S] at ht; exact hac ht
    have hzc12 : zc1 ≠ zc2 := fun h => by
      subst h
      have ht := type2 hw2_3 hw3_3 hw23
        (hD2 ▸ mem_insert_self zb2 {zc1}) (hD2 ▸ mem_insert_of_mem (mem_singleton_self zc1))
        (hD3 ▸ mem_insert_self zc1 {zd1}) (hD3 ▸ mem_insert_of_mem (mem_singleton_self zd1))
        (hS_ne hb hc hbc hzb2S hzc1S) (hS_ne hc hd hcd hzc1S hzd1S).symm
      rw [hS_par hb hzb2S, hS_par hd hzd1S] at ht; exact hbd ht
    have hzd12 : zd1 ≠ zd2 := fun h => by
      subst h
      have ht := type2 hw3_3 hw4_3 hw34
        (hD3 ▸ mem_insert_self zc2 {zd1}) (hD3 ▸ mem_insert_of_mem (mem_singleton_self zd1))
        (hD4 ▸ mem_insert_self zd1 {za2}) (hD4 ▸ mem_insert_of_mem (mem_singleton_self za2))
        (hS_ne hc hd hcd hzc2S hzd1S) (hS_ne hd ha had.symm hzd1S hza2S).symm
      rw [hS_par hc hzc2S, hS_par ha hza2S] at ht; exact hac ht.symm
    -- Layer memberships
    have hN2N1 := N2_disjoint_N1 tri x
    have hN3N1 := N3_disjoint_N1 no4 x
    have hw1_notN2 := hW_not_N2 w1 hw1_3 (mem_filter.mp hw1W).2
    have hw2_notN2 := hW_not_N2 w2 hw2_3 (mem_filter.mp hw2W).2
    have hw3_notN2 := hW_not_N2 w3 hw3_3 (mem_filter.mp hw3W).2
    have hw4_notN2 := hW_not_N2 w4 hw4_3 (mem_filter.mp hw4W).2
    -- Adjacencies along the 16-cycle
    have e_a_za1 : M.Adj a za1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hza1S).2
    have e_za1_w1 : M.Adj za1 w1 := ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hD1 ▸ mem_insert_self za1 {zb1})).1).symm
    have e_w1_zb1 : M.Adj w1 zb1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp (hD1 ▸ mem_insert_of_mem (mem_singleton_self zb1))).1
    have e_zb1_b : M.Adj zb1 b := ((M.mem_neighborFinset _ _).mp (mem_erase.mp hzb1S).2).symm
    have e_b_zb2 : M.Adj b zb2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb2S).2
    have e_zb2_w2 : M.Adj zb2 w2 := ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hD2 ▸ mem_insert_self zb2 {zc1})).1).symm
    have e_w2_zc1 : M.Adj w2 zc1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp (hD2 ▸ mem_insert_of_mem (mem_singleton_self zc1))).1
    have e_zc1_c : M.Adj zc1 c := ((M.mem_neighborFinset _ _).mp (mem_erase.mp hzc1S).2).symm
    have e_c_zc2 : M.Adj c zc2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzc2S).2
    have e_zc2_w3 : M.Adj zc2 w3 := ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hD3 ▸ mem_insert_self zc2 {zd1})).1).symm
    have e_w3_zd1 : M.Adj w3 zd1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp (hD3 ▸ mem_insert_of_mem (mem_singleton_self zd1))).1
    have e_zd1_d : M.Adj zd1 d := ((M.mem_neighborFinset _ _).mp (mem_erase.mp hzd1S).2).symm
    have e_d_zd2 : M.Adj d zd2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzd2S).2
    have e_zd2_w4 : M.Adj zd2 w4 := ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hD4 ▸ mem_insert_self zd2 {za2})).1).symm
    have e_w4_za2 : M.Adj w4 za2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp (hD4 ▸ mem_insert_of_mem (mem_singleton_self za2))).1
    have e_za2_a : M.Adj za2 a := ((M.mem_neighborFinset _ _).mp (mem_erase.mp hza2S).2).symm
    let v : Fin 16 → V := ![a, za1, w1, zb1, b, zb2, w2, zc1, c, zc2, w3, zd1, d, zd2, w4, za2]
    have hedge : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
      intro i
      fin_cases i
      · exact e_a_za1
      · exact e_za1_w1
      · exact e_w1_zb1
      · exact e_zb1_b
      · exact e_b_zb2
      · exact e_zb2_w2
      · exact e_w2_zc1
      · exact e_zc1_c
      · exact e_c_zc2
      · exact e_zc2_w3
      · exact e_w3_zd1
      · exact e_zd1_d
      · exact e_d_zd2
      · exact e_zd2_w4
      · exact e_w4_za2
      · exact e_za2_a
    have h0_cases : ∀ i : Fin 16, i.val % 4 = 0 → i = 0 ∨ i = 4 ∨ i = 8 ∨ i = 12 := by decide
    have h2_cases : ∀ i : Fin 16, i.val % 4 = 2 → i = 2 ∨ i = 6 ∨ i = 10 ∨ i = 14 := by decide
    have hodd_cases : ∀ i : Fin 16, i.val % 2 = 1 →
        (i = 1 ∨ i = 15) ∨ (i = 3 ∨ i = 5) ∨ (i = 7 ∨ i = 9) ∨ (i = 11 ∨ i = 13) := by decide
    have hlayer0 : ∀ i : Fin 16, i.val % 4 = 0 → v i ∈ M.neighborFinset x := by
      intro i hi; rcases h0_cases i hi with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have hlayer1 : ∀ i : Fin 16, i.val % 2 = 1 → v i ∈ N2 M x := by
      intro i hi; rcases hodd_cases i hi with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
      · exact hS_sub ha hza1S
      · exact hS_sub ha hza2S
      · exact hS_sub hb hzb1S
      · exact hS_sub hb hzb2S
      · exact hS_sub hc hzc1S
      · exact hS_sub hc hzc2S
      · exact hS_sub hd hzd1S
      · exact hS_sub hd hzd2S
    have hlayer2 : ∀ i : Fin 16, i.val % 4 = 2 → v i ∈ N3 M x ∧ v i ∉ N2 M x := by
      intro i hi; rcases h2_cases i hi with rfl | rfl | rfl | rfl
      · exact ⟨hw1_3, hw1_notN2⟩
      · exact ⟨hw2_3, hw2_notN2⟩
      · exact ⟨hw3_3, hw3_notN2⟩
      · exact ⟨hw4_3, hw4_notN2⟩
    have h01_disj : ∀ p q, p ∈ M.neighborFinset x → q ∈ N2 M x → p ≠ q := fun p q hp hq heq =>
      disjoint_left.mp hN2N1 hq (heq ▸ hp)
    have h02_disj : ∀ p q, p ∈ M.neighborFinset x → q ∈ N3 M x → p ≠ q := fun p q hp hq heq =>
      disjoint_left.mp hN3N1 hq (heq ▸ hp)
    have h12_disj : ∀ p q, p ∈ N2 M x → q ∉ N2 M x → p ≠ q := fun p q hp hq heq => hq (heq ▸ hp)
    -- Fast injectivity on N1 (4 cases), W (4 cases), and N2 (via par, 4 pairs!)
    have hinj0 : ∀ i j : Fin 16, i.val % 4 = 0 → j.val % 4 = 0 → v i = v j → i = j := by
      intro i j hi hj hij
      rcases h0_cases i hi with rfl | rfl | rfl | rfl <;>
        rcases h0_cases j hj with rfl | rfl | rfl | rfl
      · rfl
      · exact (hab hij).elim
      · exact (hac hij).elim
      · exact (had hij).elim
      · exact (hab hij.symm).elim
      · rfl
      · exact (hbc hij).elim
      · exact (hbd hij).elim
      · exact (hac hij.symm).elim
      · exact (hbc hij.symm).elim
      · rfl
      · exact (hcd hij).elim
      · exact (had hij.symm).elim
      · exact (hbd hij.symm).elim
      · exact (hcd hij.symm).elim
      · rfl
    have hinj2 : ∀ i j : Fin 16, i.val % 4 = 2 → j.val % 4 = 2 → v i = v j → i = j := by
      intro i j hi hj hij
      rcases h2_cases i hi with rfl | rfl | rfl | rfl <;>
        rcases h2_cases j hj with rfl | rfl | rfl | rfl
      · rfl
      · exact (hw12 hij).elim
      · exact (hw13 hij).elim
      · exact (hw14 hij).elim
      · exact (hw12 hij.symm).elim
      · rfl
      · exact (hw23 hij).elim
      · exact (hw24 hij).elim
      · exact (hw13 hij.symm).elim
      · exact (hw23 hij.symm).elim
      · rfl
      · exact (hw34 hij).elim
      · exact (hw14 hij.symm).elim
      · exact (hw24 hij.symm).elim
      · exact (hw34 hij.symm).elim
      · rfl
    have hpar_v : ∀ i : Fin 16, i.val % 2 = 1 →
        (i = 1 ∨ i = 15 → par (v i) = a) ∧ (i = 3 ∨ i = 5 → par (v i) = b) ∧
        (i = 7 ∨ i = 9 → par (v i) = c) ∧ (i = 11 ∨ i = 13 → par (v i) = d) := by
      intro i _; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases h with rfl | rfl; exact hS_par ha hza1S; exact hS_par ha hza2S
      · rcases h with rfl | rfl; exact hS_par hb hzb1S; exact hS_par hb hzb2S
      · rcases h with rfl | rfl; exact hS_par hc hzc1S; exact hS_par hc hzc2S
      · rcases h with rfl | rfl; exact hS_par hd hzd1S; exact hS_par hd hzd2S
    have hinj1 : ∀ i j : Fin 16, i.val % 2 = 1 → j.val % 2 = 1 → v i = v j → i = j := by
      intro i j hi hj hij
      have hpeq : par (v i) = par (v j) := congrArg par hij
      rcases hodd_cases i hi with hia | hib | hic | hid <;>
        rcases hodd_cases j hj with hja | hjb | hjc | hjd
      · rcases hia with rfl | rfl <;> rcases hja with rfl | rfl
        · rfl
        · exact (hza12 hij).elim
        · exact (hza12 hij.symm).elim
        · rfl
      · exact (hab (((hpar_v i hi).1 hia).symm.trans (hpeq.trans ((hpar_v j hj).2.1 hjb)))).elim
      · exact (hac (((hpar_v i hi).1 hia).symm.trans (hpeq.trans ((hpar_v j hj).2.2.1 hjc)))).elim
      · exact (had (((hpar_v i hi).1 hia).symm.trans (hpeq.trans ((hpar_v j hj).2.2.2 hjd)))).elim
      · exact (hab.symm (((hpar_v i hi).2.1 hib).symm.trans (hpeq.trans ((hpar_v j hj).1 hja)))).elim
      · rcases hib with rfl | rfl <;> rcases hjb with rfl | rfl
        · rfl
        · exact (hzb12 hij).elim
        · exact (hzb12 hij.symm).elim
        · rfl
      · exact (hbc (((hpar_v i hi).2.1 hib).symm.trans (hpeq.trans ((hpar_v j hj).2.2.1 hjc)))).elim
      · exact (hbd (((hpar_v i hi).2.1 hib).symm.trans (hpeq.trans ((hpar_v j hj).2.2.2 hjd)))).elim
      · exact (hac.symm (((hpar_v i hi).2.2.1 hic).symm.trans (hpeq.trans ((hpar_v j hj).1 hja)))).elim
      · exact (hbc.symm (((hpar_v i hi).2.2.1 hic).symm.trans (hpeq.trans ((hpar_v j hj).2.1 hjb)))).elim
      · rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl
        · rfl
        · exact (hzc12 hij).elim
        · exact (hzc12 hij.symm).elim
        · rfl
      · exact (hcd (((hpar_v i hi).2.2.1 hic).symm.trans (hpeq.trans ((hpar_v j hj).2.2.2 hjd)))).elim
      · exact (had.symm (((hpar_v i hi).2.2.2 hid).symm.trans (hpeq.trans ((hpar_v j hj).1 hja)))).elim
      · exact (hbd.symm (((hpar_v i hi).2.2.2 hid).symm.trans (hpeq.trans ((hpar_v j hj).2.1 hjb)))).elim
      · exact (hcd.symm (((hpar_v i hi).2.2.2 hid).symm.trans (hpeq.trans ((hpar_v j hj).2.2.1 hjc)))).elim
      · rcases hid with rfl | rfl <;> rcases hjd with rfl | rfl
        · rfl
        · exact (hzd12 hij).elim
        · exact (hzd12 hij.symm).elim
        · rfl
    have hinj : Function.Injective v := by
      intro i j hij
      by_cases hi0 : i.val % 4 = 0
      · by_cases hj0 : j.val % 4 = 0
        · exact hinj0 i j hi0 hj0 hij
        · by_cases hj1 : j.val % 2 = 1
          · exact (h01_disj _ _ (hlayer0 i hi0) (hlayer1 j hj1) hij).elim
          · exact (h02_disj _ _ (hlayer0 i hi0) (hlayer2 j (by omega)).1 hij).elim
      · by_cases hi1 : i.val % 2 = 1
        · by_cases hj0 : j.val % 4 = 0
          · exact (h01_disj _ _ (hlayer0 j hj0) (hlayer1 i hi1) hij.symm).elim
          · by_cases hj1 : j.val % 2 = 1
            · exact hinj1 i j hi1 hj1 hij
            · exact (h12_disj _ _ (hlayer1 i hi1) (hlayer2 j (by omega)).2 hij).elim
        · have hi2 : i.val % 4 = 2 := by omega
          by_cases hj0 : j.val % 4 = 0
          · exact (h02_disj _ _ (hlayer0 j hj0) (hlayer2 i hi2).1 hij.symm).elim
          · by_cases hj1 : j.val % 2 = 1
            · exact (h12_disj _ _ (hlayer1 j hj1) (hlayer2 i hi2).2 hij.symm).elim
            · exact hinj2 i j hi2 (by omega) hij
    have numerical : ∀ i j : Fin 16, (cycleGraph 16).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
    let hom : cycleGraph 16 →g M := ⟨v, fun {i j} h => by
      rcases numerical i j h with rfl | rfl
      · exact hedge i
      · exact (hedge j).symm⟩
    exact ⟨hom.toCopy hinj⟩
  -- Symmetry helper for W_bp
  have hW_bp_symm : ∀ a b, W_bp a b = W_bp b a := fun a b => by ext w; simp [W_bp, and_comm]
  -- Pick one of the 3 C4s on {p0, p1, p2, p3}
  by_cases h_c1 : (W_bp p0 p1).Nonempty ∧ (W_bp p1 p2).Nonempty ∧ (W_bp p2 p3).Nonempty ∧ (W_bp p3 p0).Nonempty
  · exact c16_of_c4 hp0 hp1 hp2 hp3 h01 h02 h03 h12 h13 h23 h_c1.1 h_c1.2.1 h_c1.2.2.1 h_c1.2.2.2
  · by_cases h_c2 : (W_bp p0 p1).Nonempty ∧ (W_bp p1 p3).Nonempty ∧ (W_bp p3 p2).Nonempty ∧ (W_bp p2 p0).Nonempty
    · exact c16_of_c4 hp0 hp1 hp3 hp2 h01 h03 h02 h13 h12 h23.symm h_c2.1 h_c2.2.1 h_c2.2.2.1 h_c2.2.2.2
    · have h_c3 : (W_bp p0 p2).Nonempty ∧ (W_bp p2 p1).Nonempty ∧ (W_bp p1 p3).Nonempty ∧ (W_bp p3 p0).Nonempty := by
        rw [hW_bp_symm p3 p0] at h_c1
        rw [hW_bp_symm p3 p2, hW_bp_symm p2 p0] at h_c2
        rw [hW_bp_symm p2 p1, hW_bp_symm p3 p0]
        simp only [← Finset.card_pos] at h_c1 h_c2 ⊢
        omega
      exact c16_of_c4 hp0 hp2 hp1 hp3 h02 h01 h03 h12.symm h23 h13 h_c3.1 h_c3.2.1 h_c3.2.2.1 h_c3.2.2.2

end H3Proof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ M _ hlo _ hreg hno4 hno8 _ htri _ hno5 _ _ _ hsum hno_th
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsum' : 8 * Fintype.card V < ∑ x : V, c6Ord M x := by
    have heq : (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
        (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
        M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) = ∑ x : V, c6Ord M x :=
      sum_congr rfl fun x _ => c6Ord_eq_triple_card hno4 x
    omega
  -- By pigeonhole, some x satisfies 8 < c6Ord M x
  have hex : ∃ x : V, 8 < c6Ord M x := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ x : V, c6Ord M x ≤ ∑ _ : V, (8 : ℕ) := sum_le_sum fun x _ => hnone x
    simp only [sum_const, card_univ, smul_eq_mul] at hle
    omega
  obtain ⟨x, hx⟩ := hex
  have hW_not_N2 : ∀ w ∈ N3 M x, 2 ≤ (D M x w).card → w ∉ N2 M x := fun w hw _ =>
    disjoint_left.mp (N3_disjoint_N2 htri hno5 x) hw
  exact .inl (c16_of_no_theta333_and_c6Ord_gt_8 hreg htri hno4 hno8 hno_th x hW_not_N2 hx)
