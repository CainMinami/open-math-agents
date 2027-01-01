import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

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

private lemma sum_D_eq_36 (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    ∑ w ∈ N3 M x, (D M x w).card = 36 := by
  have hrel : ∀ w ∈ N3 M x, (D M x w).card = ((N2 M x).bipartiteBelow M.Adj w).card := by
    intro w _
    congr 1; ext z
    simp [D, Finset.bipartiteBelow, M.mem_neighborFinset, adj_comm, and_comm]
  rw [sum_congr rfl hrel, ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow M.Adj]
  have hdeg : ∀ z ∈ N2 M x, ((N3 M x).bipartiteAbove M.Adj z).card = 3 := by
    intro z hz
    obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
    have heq : (N3 M x).bipartiteAbove M.Adj z = (M.neighborFinset z).erase p := by
      ext w
      simp only [Finset.bipartiteAbove, mem_filter, mem_erase, M.mem_neighborFinset]
      constructor
      · rintro ⟨hw3, zw⟩
        refine ⟨?_, zw⟩
        intro rfl
        exact (disjoint_left.mp (N3_disjoint_N1 no4 x) hw3) ((M.mem_neighborFinset _ _).mpr xp)
      · rintro ⟨wp, zw⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _, z, hz, zw, fun q xq qz => ?_⟩, zw⟩
        have : q = p := uniqueCommon no4 zx.symm xq qz.symm xp pz.symm
        exact this ▸ wp
    rw [heq, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pz.symm),
      card_neighborFinset_eq_degree, reg z]
  rw [sum_const_nat hdeg, N2_card reg no4 x]

private lemma N3_card_lower (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    72 ≤ 2 * (N3 M x).card + c6Ord M x := by
  have hsum := sum_D_eq_36 reg no4 x
  have hpt : ∀ w ∈ N3 M x, 2 * (D M x w).card ≤ 2 + (D M x w).card * ((D M x w).card - 1) := by
    intro w _
    rcases Nat.eq_zero_or_pos (D M x w).card with h0 | hpos
    · rw [h0]; omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
      · omega
      · have h2' : 2 ≤ (D M x w).card := h2
        have hmul : 2 * ((D M x w).card - 1) ≤ (D M x w).card * ((D M x w).card - 1) :=
          Nat.mul_le_mul_right _ h2'
        omega
  have htot := sum_le_sum hpt
  rw [← mul_sum, hsum, sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl)] at htot
  rw [c6Ord]
  omega

private lemma sum_evenReach_lower (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    218 * Fintype.card V ≤
      2 * (∑ x : V, (evenReach M x).card) + 4 * (∑ x : V, c6Ord M x) := by
  -- For each x, let Coll x be the Finset of ordered colliding triples (z₁, z₂, y)
  let route (x z y : V) := ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
    x ≠ z ∧ p ≠ q ∧ z ≠ y
  let Coll (x : V) : Finset (V × V × V) :=
    ((N2 M x) ×ˢ ((N2 M x) ×ˢ ((evenReach M x).erase x))).filter fun t =>
      t.1 ≠ t.2.1 ∧ route x t.1 t.2.2 ∧ route x t.2.1 t.2.2
  -- Step 1: 218 ≤ 2 * |evenReach M x| + |Coll x| for every x
  have per_x : ∀ x : V, 218 ≤ 2 * (evenReach M x).card + (Coll x).card := by
    intro x
    let T := (evenReach M x).erase x
    have many : ∀ z ∈ N2 M x, 9 ≤ (T.bipartiteAbove (route x) z).card := by
      intro z hz
      obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
      have hpz := (M.mem_neighborFinset z p).mpr pz.symm
      obtain ⟨Y, hy, finish⟩ := branches reg no4 z ((M.neighborFinset z).erase p) (erase_subset _ _)
      rw [card_erase_of_mem hpz, card_neighborFinset_eq_degree, reg z] at hy
      refine le_trans hy.ge (card_le_card ?_)
      intro y h
      obtain ⟨yz, q, hq, qy⟩ := finish y h
      obtain ⟨qp, hq⟩ := mem_erase.mp hq
      have zq := (M.mem_neighborFinset _ _).mp hq
      have yx := apart no4 zq pz.symm qy xp.symm qp yz
      exact mem_filter.mpr
        ⟨mem_erase.mpr ⟨yx, mem_filter.mpr ⟨mem_univ _, .inr ⟨p, z, q, xp, pz, zq, qy⟩⟩⟩,
         p, q, xp, pz, zq, qy, zx.symm, qp.symm, yz.symm⟩
    have h108 : 108 ≤ ∑ y ∈ T, ((N2 M x).bipartiteBelow (route x) y).card := by
      calc
        108 = ∑ _ ∈ N2 M x, (9 : ℕ) := by simp [N2_card reg no4 x]
        _ ≤ ∑ z ∈ N2 M x, (T.bipartiteAbove (route x) z).card := sum_le_sum many
        _ = ∑ y ∈ T, ((N2 M x).bipartiteBelow (route x) y).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (route x)
    -- |Coll x| = ∑ y ∈ T, m(y) * (m(y) - 1)
    have hColl : (Coll x).card =
        ∑ y ∈ T, ((N2 M x).bipartiteBelow (route x) y).card *
          (((N2 M x).bipartiteBelow (route x) y).card - 1) := by
      let B (y : V) := (N2 M x).bipartiteBelow (route x) y
      have hbi : Coll x = T.biUnion fun y =>
          ((B y).offDiag).image fun p => (p.1, p.2, y) := by
        ext ⟨z₁, z₂, y⟩
        simp only [Coll, B, mem_filter, mem_product, mem_biUnion, mem_image, mem_offDiag,
          Finset.bipartiteBelow, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hz₁, hz₂, hy⟩, hne, hr₁, hr₂⟩
          exact ⟨y, hy, z₁, z₂, ⟨⟨hz₁, hr₁⟩, ⟨hz₂, hr₂⟩, hne⟩, rfl, rfl, rfl⟩
        · rintro ⟨y', hy', a, b, ⟨⟨ha, hra⟩, ⟨hb, hrb⟩, hne⟩, rfl, rfl, rfl⟩
          exact ⟨⟨ha, hb, hy'⟩, hne, hra, hrb⟩
      have hdisj : (T : Set V).PairwiseDisjoint fun y =>
          ((B y).offDiag).image fun p => (p.1, p.2, y) := by
        intro y₁ _ y₂ _ hne
        refine disjoint_left.mpr fun t ht₁ ht₂ => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp ht₁
        obtain ⟨_, _, h2⟩ := mem_image.mp ht₂
        exact hne (congrArg (fun u => u.2.2) h2).symm
      rw [hbi, card_biUnion hdisj]
      refine sum_congr rfl fun y _ => ?_
      rw [card_image_of_injective _ (fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hpt : ∀ y ∈ T, 2 * ((N2 M x).bipartiteBelow (route x) y).card ≤
        2 + ((N2 M x).bipartiteBelow (route x) y).card *
          (((N2 M x).bipartiteBelow (route x) y).card - 1) := by
      intro y _
      set m := ((N2 M x).bipartiteBelow (route x) y).card
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]; omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
        · omega
        · have : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right _ h2
          omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl), ← hColl] at hsum
    have hx_mem : x ∈ evenReach M x := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
    have hT : T.card = (evenReach M x).card - 1 := card_erase_of_mem hx_mem
    have hEpos : 1 ≤ (evenReach M x).card := card_pos.mpr ⟨x, hx_mem⟩
    omega
  -- Step 2: Split Coll x into Col-type (q₁ = q₂) and Row-type (p₁ = p₂)
  let isCol (x : V) (t : V × V × V) :=
    ∃ q ∈ N3 M x, t.1 ∈ D M x q ∧ t.2.1 ∈ D M x q ∧ M.Adj q t.2.2 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
  let isRow (x : V) (t : V × V × V) :=
    ∃ p ∈ M.neighborFinset x, M.Adj p t.1 ∧ M.Adj p t.2.1 ∧
      ∃ q₁ q₂, q₁ ≠ q₂ ∧ q₁ ∈ D M p t.2.2 ∧ q₂ ∈ D M p t.2.2 ∧
        M.Adj t.1 q₁ ∧ M.Adj t.2.1 q₂ ∧ t.2.2 ∈ N3 M p
  have hcover : ∀ x : V, ∀ t ∈ Coll x, isCol x t ∨ isRow x t := by
    intro x ⟨z₁, z₂, y⟩ ht
    obtain ⟨hmem, hne, ⟨p₁, q₁, xp₁, p₁z₁, z₁q₁, q₁y, xz₁, p₁q₁, z₁y⟩,
      ⟨p₂, q₂, xp₂, p₂z₂, z₂q₂, q₂y, xz₂, p₂q₂, z₂y⟩⟩ := mem_filter.mp ht
    have hz₁ : z₁ ∈ N2 M x := (mem_product.mp hmem).1
    have hz₂ : z₂ ∈ N2 M x := (mem_product.mp (mem_product.mp hmem).2).1
    by_cases hq : q₁ = q₂
    · left
      subst hq
      have hqN3 : q₁ ∈ N3 M x := mem_filter.mpr ⟨mem_univ _, z₁, hz₁, z₁q₁, fun p xp pz => by
        have : p = p₁ := uniqueCommon no4 xz₁ xp pz.symm xp₁ p₁z₁.symm
        exact this ▸ p₁q₁.symm⟩
      exact ⟨q₁, hqN3, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr z₁q₁.symm, hz₁⟩,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr z₂q₂.symm, hz₂⟩, q₁y, z₁y.symm, z₂y.symm⟩
    · right
      have hp : p₁ = p₂ := by
        by_contra hp
        exact noTrace tri no4 no8 xp₁ p₁z₁ z₁q₁ q₁y q₂y.symm z₂q₂.symm p₂z₂.symm xp₂.symm
          xz₁ p₁q₁ z₁y hq z₂y.symm p₂q₂.symm xz₂.symm (Ne.symm hp)
      subst hp
      have hq1_N2 : q₁ ∈ N2 M p₁ := (mem_N2_iff p₁ q₁).mpr ⟨p₁q₁.symm, z₁, p₁z₁, z₁q₁⟩
      have hq2_N2 : q₂ ∈ N2 M p₁ := (mem_N2_iff p₁ q₂).mpr ⟨p₂q₂.symm, z₂, p₂z₂, z₂q₂⟩
      have hy_N3 : y ∈ N3 M p₁ := mem_filter.mpr ⟨mem_univ _, q₁, hq1_N2, q₁y, fun z pz zq => by
        have : z = z₁ := uniqueCommon no4 p₁q₁ pz zq.symm p₁z₁ z₁q₁.symm
        exact this ▸ z₁y.symm⟩
      exact ⟨p₁, (M.mem_neighborFinset _ _).mpr xp₁, p₁z₁, p₂z₂, q₁, q₂, hq,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr q₁y.symm, hq1_N2⟩,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr q₂y.symm, hq2_N2⟩, z₁q₁, z₂q₂, hy_N3⟩
  -- Step 3: Bound Col-type at each x by 2 * c6Ord M x
  have hCol_le : ∀ x : V, ((Coll x).filter (isCol x)).card ≤ 2 * c6Ord M x := by
    intro x
    let ColSet := (N3 M x).biUnion fun q =>
      ((D M x q).offDiag).biUnion fun p =>
        (((M.neighborFinset q).erase p.1).erase p.2).image fun y => (p.1, p.2, y)
    have hsub : (Coll x).filter (isCol x) ⊆ ColSet := by
      intro ⟨z₁, z₂, y⟩ ht
      obtain ⟨htC, q, hqN3, hz₁D, hz₂D, qy, yz₁, yz₂⟩ := mem_filter.mp ht
      have hne : z₁ ≠ z₂ := (mem_filter.mp htC).2.1
      refine mem_biUnion.mpr ⟨q, hqN3, mem_biUnion.mpr ⟨(z₁, z₂),
        mem_offDiag.mpr ⟨hz₁D, hz₂D, hne⟩, mem_image.mpr ⟨y,
          mem_erase.mpr ⟨yz₂, mem_erase.mpr ⟨yz₁, (M.mem_neighborFinset _ _).mpr qy⟩⟩, rfl⟩⟩⟩
    calc
      ((Coll x).filter (isCol x)).card ≤ ColSet.card := card_le_card hsub
      _ ≤ ∑ q ∈ N3 M x, (((D M x q).offDiag).biUnion fun p =>
            (((M.neighborFinset q).erase p.1).erase p.2).image fun y => (p.1, p.2, y)).card :=
        card_biUnion_le
      _ ≤ ∑ q ∈ N3 M x, ∑ p ∈ (D M x q).offDiag,
            ((((M.neighborFinset q).erase p.1).erase p.2).image fun y => (p.1, p.2, y)).card :=
        sum_le_sum fun q _ => card_biUnion_le
      _ ≤ ∑ q ∈ N3 M x, ∑ _ ∈ (D M x q).offDiag, (2 : ℕ) := by
        refine sum_le_sum fun q _ => sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2, hpne⟩ := mem_offDiag.mp hp
        have h1 : p.1 ∈ M.neighborFinset q := (mem_inter.mp hp1).1
        have h2 : p.2 ∈ (M.neighborFinset q).erase p.1 :=
          mem_erase.mpr ⟨hpne.symm, (mem_inter.mp hp2).1⟩
        refine card_image_le.trans ?_
        rw [card_erase_of_mem h2, card_erase_of_mem h1, card_neighborFinset_eq_degree, reg q]
      _ = 2 * c6Ord M x := by
        rw [c6Ord, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_const_nat (m := 2) (fun _ _ => rfl), offDiag_card, Nat.mul_sub_left_distrib, mul_one, mul_comm]
  -- Step 4: Bound ∑ x, |Row x| by 2 * ∑ p, c6Ord M p
  have hRow_sum : ∑ x : V, ((Coll x).filter (isRow x)).card ≤ 2 * ∑ p : V, c6Ord M p := by
    let AllRow : Finset (V × V × V × V) :=
      univ.biUnion fun x => ((Coll x).filter (isRow x)).image fun t => (x, t)
    have hAll_card : AllRow.card = ∑ x : V, ((Coll x).filter (isRow x)).card := by
      have hd : ((univ : Finset V) : Set V).PairwiseDisjoint fun x =>
          ((Coll x).filter (isRow x)).image fun t => (x, t) := by
        intro x₁ _ x₂ _ hne
        refine disjoint_left.mpr fun u hu₁ hu₂ => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hu₁
        obtain ⟨_, _, h2⟩ := mem_image.mp hu₂
        exact hne (congrArg Prod.fst h2).symm
      rw [card_biUnion hd]
      exact sum_congr rfl fun x _ =>
        card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
    -- Map AllRow injectively into Target5 : Finset (V × V × V × V × V)
    let Target5 : Finset (V × V × V × V × V) :=
      univ.biUnion fun p =>
        (N3 M p).biUnion fun y =>
          ((D M p y).offDiag).biUnion fun q =>
            ((M.neighborFinset p).filter fun x =>
              (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
              (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                (x, p, y, q.1, q.2)
    have hmem_map : ∀ u ∈ AllRow, ∃ v ∈ Target5,
        v.1 = u.1 ∧ v.2.2.1 = u.2.2.2 ∧
        M.Adj v.2.1 u.2.1 ∧ M.Adj v.2.1 u.2.2.1 ∧
        M.Adj u.2.1 v.2.2.2.1 ∧ M.Adj u.2.2.1 v.2.2.2.2 := by
      intro ⟨x, z₁, z₂, y⟩ hu
      obtain ⟨x', _, hx'⟩ := mem_biUnion.mp hu
      obtain ⟨⟨z₁', z₂', y'⟩, hrow, heq⟩ := mem_image.mp hx'
      have heq' := heq.symm
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      obtain ⟨htC, p, hpN1, pz₁, pz₂, q₁, q₂, hqne, hq₁D, hq₂D, z₁q₁, z₂q₂, hyN3⟩ := mem_filter.mp hrow
      have hmemC := (mem_filter.mp htC).1
      have hz₁ : z₁ ∈ N2 M x := (mem_product.mp hmemC).1
      have hz₂ : z₂ ∈ N2 M x := (mem_product.mp (mem_product.mp hmemC).2).1
      have xp : M.Adj x p := (M.mem_neighborFinset _ _).mp hpN1
      have hxz₁ : x ≠ z₁ := ((mem_N2_iff x z₁).mp hz₁).1.symm
      have hxz₂ : x ≠ z₂ := ((mem_N2_iff x z₂).mp hz₂).1.symm
      have hq₁p : p ≠ q₁ := ((mem_N2_iff p q₁).mp (mem_inter.mp hq₁D).2).1.symm
      have hq₂p : p ≠ q₂ := ((mem_N2_iff p q₂).mp (mem_inter.mp hq₂D).2).1.symm
      have hx_filt : x ∈ (M.neighborFinset p).filter fun x =>
          (∀ z, M.Adj p z → M.Adj z q₁ → x ≠ z) ∧ (∀ z, M.Adj p z → M.Adj z q₂ → x ≠ z) := by
        refine mem_filter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm, ?_, ?_⟩
        · intro z pz zq; rw [uniqueCommon no4 hq₁p pz zq.symm pz₁ z₁q₁.symm]; exact hxz₁
        · intro z pz zq; rw [uniqueCommon no4 hq₂p pz zq.symm pz₂ z₂q₂.symm]; exact hxz₂
      refine ⟨(x, p, y, q₁, q₂), mem_biUnion.mpr ⟨p, mem_univ _, mem_biUnion.mpr ⟨y, hyN3,
        mem_biUnion.mpr ⟨(q₁, q₂), mem_offDiag.mpr ⟨hq₁D, hq₂D, hqne⟩,
          mem_image.mpr ⟨x, hx_filt, rfl⟩⟩⟩⟩, rfl, rfl, pz₁, pz₂, z₁q₁, z₂q₂⟩
    choose! g hg using hmem_map
    have hginj : Set.InjOn g AllRow := by
      intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨hv₁, hx₁, hy₁, pz₁1, pz₂1, z₁q₁1, z₂q₂1⟩ := hg u₁ hu₁
      obtain ⟨hv₂, hx₂, hy₂, pz₁2, pz₂2, z₁q₁2, z₂q₂2⟩ := hg u₂ hu₂
      rw [← heq] at hx₂ hy₂ pz₁2 pz₂2 z₁q₁2 z₂q₂2
      -- p ≠ q₁ and p ≠ q₂ from hv₁ ∈ Target5
      obtain ⟨p, _, hp'⟩ := mem_biUnion.mp hv₁
      obtain ⟨y, _, hy'⟩ := mem_biUnion.mp hp'
      obtain ⟨⟨q₁, q₂⟩, hq', hxq⟩ := mem_biUnion.mp hy'
      obtain ⟨x, _, hveq⟩ := mem_image.mp hxq
      have hq₁p : (g u₁).2.1 ≠ (g u₁).2.2.2.1 := by
        rw [← hveq]; exact ((mem_N2_iff p q₁).mp (mem_inter.mp (mem_offDiag.mp hq').1).2).1.symm
      have hq₂p : (g u₁).2.1 ≠ (g u₁).2.2.2.2 := by
        rw [← hveq]; exact ((mem_N2_iff p q₂).mp (mem_inter.mp (mem_offDiag.mp hq').2.1).2).1.symm
      have hz1 : u₁.2.1 = u₂.2.1 := uniqueCommon no4 hq₁p pz₁1 z₁q₁1.symm pz₁2 z₁q₁2.symm
      have hz2 : u₁.2.2.1 = u₂.2.2.1 := uniqueCommon no4 hq₂p pz₂1 z₂q₂1.symm pz₂2 z₂q₂2.symm
      rcases u₁ with ⟨a1, b1, c1, d1⟩; rcases u₂ with ⟨a2, b2, c2, d2⟩
      simp only at hx₁ hx₂ hy₁ hy₂ hz1 hz2
      simp [hx₁.symm.trans hx₂, hz1, hz2, hy₁.symm.trans hy₂]
    have hsub5 : AllRow.image g ⊆ Target5 := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := mem_image.mp hv; exact (hg u hu).1
    -- Bound Target5.card ≤ 2 * ∑ p, c6Ord M p
    have hT5_le : Target5.card ≤ 2 * ∑ p : V, c6Ord M p := by
      calc
        Target5.card ≤ ∑ p : V, ((N3 M p).biUnion fun y =>
            ((D M p y).offDiag).biUnion fun q =>
              ((M.neighborFinset p).filter fun x =>
                (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
                (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                  (x, p, y, q.1, q.2)).card := card_biUnion_le
        _ ≤ ∑ p : V, ∑ y ∈ N3 M p, (((D M p y).offDiag).biUnion fun q =>
              ((M.neighborFinset p).filter fun x =>
                (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
                (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                  (x, p, y, q.1, q.2)).card := sum_le_sum fun p _ => card_biUnion_le
        _ ≤ ∑ p : V, ∑ y ∈ N3 M p, ∑ q ∈ (D M p y).offDiag,
              (((M.neighborFinset p).filter fun x =>
                (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
                (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                  (x, p, y, q.1, q.2)).card :=
          sum_le_sum fun p _ => sum_le_sum fun y _ => card_biUnion_le
        _ ≤ ∑ p : V, ∑ y ∈ N3 M p, ∑ _ ∈ (D M p y).offDiag, (2 : ℕ) := by
          refine sum_le_sum fun p _ => sum_le_sum fun y hy => sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hq2, hqne⟩ := mem_offDiag.mp hq
          obtain ⟨_, z₁, pz₁, z₁q₁⟩ := (mem_N2_iff p q.1).mp (mem_inter.mp hq1).2
          obtain ⟨_, z₂, pz₂, z₂q₂⟩ := (mem_N2_iff p q.2).mp (mem_inter.mp hq2).2
          have hz12 : z₁ ≠ z₂ := by
            intro rfl
            have q1y := (M.mem_neighborFinset _ _).mp (mem_inter.mp hq1).1
            have q2y := (M.mem_neighborFinset _ _).mp (mem_inter.mp hq2).1
            have hz1y : z₁ ≠ y := fun h => by
              subst h
              exact (disjoint_left.mp (N3_disjoint_N1 no4 p) hy) ((M.mem_neighborFinset _ _).mpr pz₁)
            exact no4 (shortSquare z₁q₁ q1y.symm q2y z₂q₂.symm hz1y hqne)
          have hsub_x : ((M.neighborFinset p).filter fun x =>
              (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
              (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)) ⊆ ((M.neighborFinset p).erase z₁).erase z₂ := by
            intro x hx
            obtain ⟨hxN1, h1, h2⟩ := mem_filter.mp hx
            exact mem_erase.mpr ⟨h2 z₂ pz₂ z₂q₂, mem_erase.mpr ⟨h1 z₁ pz₁ z₁q₁, hxN1⟩⟩
          refine card_image_le.trans ((card_le_card hsub_x).trans ?_)
          have hz1m : z₁ ∈ M.neighborFinset p := (M.mem_neighborFinset _ _).mpr pz₁
          have hz2m : z₂ ∈ (M.neighborFinset p).erase z₁ :=
            mem_erase.mpr ⟨hz12.symm, (M.mem_neighborFinset _ _).mpr pz₂⟩
          rw [card_erase_of_mem hz2m, card_erase_of_mem hz1m, card_neighborFinset_eq_degree, reg p]
        _ = 2 * ∑ p : V, c6Ord M p := by
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [c6Ord, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_const_nat (m := 2) (fun _ _ => rfl), offDiag_card, Nat.mul_sub_left_distrib, mul_one, mul_comm]
    rw [← hAll_card, ← card_image_of_injOn hginj]
    exact (card_le_card hsub5).trans hT5_le
  -- Step 5: Combine per_x, hcover, hCol_le, hRow_sum
  have hColl_le : ∀ x : V, (Coll x).card ≤
      ((Coll x).filter (isCol x)).card + ((Coll x).filter (isRow x)).card := by
    intro x
    have hsub : Coll x ⊆ (Coll x).filter (isCol x) ∪ (Coll x).filter (isRow x) := by
      intro t ht
      rcases hcover x t ht with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsum_all := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per_x x)
  simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at hsum_all
  have hsum_coll : ∑ x : V, (Coll x).card ≤
      2 * (∑ x : V, c6Ord M x) + 2 * (∑ x : V, c6Ord M x) := by
    calc
      ∑ x : V, (Coll x).card ≤ ∑ x : V, (((Coll x).filter (isCol x)).card +
          ((Coll x).filter (isRow x)).card) := sum_le_sum fun x _ => hColl_le x
      _ = (∑ x : V, ((Coll x).filter (isCol x)).card) +
          (∑ x : V, ((Coll x).filter (isRow x)).card) := sum_add_distrib
      _ ≤ (∑ x : V, 2 * c6Ord M x) + 2 * (∑ p : V, c6Ord M p) :=
        Nat.add_le_add (sum_le_sum fun x _ => hCol_le x) hRow_sum
      _ = 2 * (∑ x : V, c6Ord M x) + 2 * (∑ x : V, c6Ord M x) := by rw [← mul_sum]
  omega



-- =============================================================================
-- New lemmas by Odysseus for the no-C9 leaf (|V| >= 101)
-- =============================================================================

private lemma noNine {V : Type} {G : SimpleGraph V} (no9 : ¬ cycleGraph 9 ⊑ G)
    (v : Fin 9 → V) (edge : ∀ i : Fin 9, G.Adj (v i) (v (i + 1)))
    (inj : Function.Injective v) : False := by
  have numerical : ∀ i j : Fin 9, (cycleGraph 9).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
  let hom : cycleGraph 9 →g G := ⟨v, fun {i j} h => by
    rcases numerical i j h with hj | hi
    · exact hj ▸ edge i
    · exact hi ▸ (edge j).symm⟩
  exact no9 ⟨hom.toCopy inj⟩

private lemma N2_disjoint_N1 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    Disjoint (N2 M x) (M.neighborFinset x) := by
  refine disjoint_left.mpr fun z hz2 hz1 => ?_
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  exact tri x p z xp pz ((M.mem_neighborFinset _ _).mp hz1).symm

private lemma N3_disjoint_N2 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M) (x : V) :
    Disjoint (N3 M x) (N2 M x) := by
  refine disjoint_left.mpr fun w hw3 hw2 => ?_
  obtain ⟨z, hz2, zw, _⟩ := (mem_filter.mp hw3).2
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  obtain ⟨_, q, xq, qw⟩ := (mem_N2_iff x w).mp hw2
  exact no_odd_le5 tri no5
    (.cons xp (.cons pz (.cons zw (.cons qw.symm (.cons xq.symm .nil)))))
    (by simp; decide) (by simp)

private lemma has_N3_adj_of_mem_evenReach_N3
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (x u : V)
    (huE : u ∈ evenReach M x) (hu3 : u ∈ N3 M x) :
    ∃ v ∈ N3 M x, M.Adj u v := by
  rcases (mem_filter.mp huE).2 with rfl | ⟨p, z, q, xp, pz, zq, qu⟩
  · exact (x_not_mem_N3 tri u hu3).elim
  · have hzx : z ≠ x := by
      intro hzx
      by_cases hux : u = x
      · exact x_not_mem_N3 tri x (hux ▸ hu3)
      · exact disjoint_left.mp (N3_disjoint_N2 tri no5 x) hu3
          ((mem_N2_iff x u).mpr ⟨hux, q, hzx ▸ zq, qu⟩)
    have hz2 : z ∈ N2 M x := (mem_N2_iff x z).mpr ⟨hzx, p, xp, pz⟩
    have hqp : q ≠ p := by
      intro hqp
      by_cases hux : u = x
      · exact x_not_mem_N3 tri x (hux ▸ hu3)
      · exact disjoint_left.mp (N3_disjoint_N2 tri no5 x) hu3
          ((mem_N2_iff x u).mpr ⟨hux, p, xp, hqp ▸ qu⟩)
    have hq3 : q ∈ N3 M x := by
      refine mem_filter.mpr ⟨mem_univ _, z, hz2, zq, fun r xr rz => ?_⟩
      have hrp : r = p := uniqueCommon no4 hzx.symm xr rz.symm xp pz.symm
      exact hrp ▸ hqp
    exact ⟨q, hq3, qu.symm⟩

-- Finite arithmetic checks for Case 2 (triple + stars) and Case 3 (vertex-disjoint stars)
private def c2Star : Fin 5 → ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (1, 1, 1)
  | ⟨2, _⟩ => (1, 2, 2)
  | ⟨3, _⟩ => (2, 1, 2)
  | ⟨4, _⟩ => (3, 1, 3)

private def c2Ok (s1 s2 s3 : Fin 5) : Bool :=
  let (c01, cb1, sz1) := c2Star s1
  let (c02, cb2, sz2) := c2Star s2
  let (c03, cb3, sz3) := c2Star s3
  let u0 := c01 + c02 + c03
  if u0 > 3 then true else
  let k := sz1 + sz2 + sz3
  let d (c0 cb sz : ℕ) : ℕ :=
    if sz == 0 then 0
    else (if cb >= 2 || u0 == 3 then 3 * cb - sz else 0) +
         (if c0 >= 2 then 3 * c0 - sz else 0)
  4 * k <= 6 + k + d c01 cb1 sz1 + d c02 cb2 sz2 + d c03 cb3 sz3

private theorem case2_arith : ∀ s1 s2 s3 : Fin 5, c2Ok s1 s2 s3 = true := by decide

private def c3Star : Fin 6 → ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (1, 1, 1)
  | ⟨2, _⟩ => (1, 2, 2)
  | ⟨3, _⟩ => (1, 3, 3)
  | ⟨4, _⟩ => (2, 1, 2)
  | ⟨5, _⟩ => (3, 1, 3)

private def c3Ok (s01 s02 s03 s12 s13 s23 : Fin 6) : Bool :=
  let (a01, b01, k01) := c3Star s01
  let (a02, b02, k02) := c3Star s02
  let (a03, b03, k03) := c3Star s03
  let u0 := a01 + a02 + a03
  if u0 > 3 then true else
  let (a12, b12, k12) := c3Star s12
  let (a13, b13, k13) := c3Star s13
  let u1 := b01 + a12 + a13
  if u1 > 3 then true else
  let (a23, b23, k23) := c3Star s23
  let u2 := b02 + b12 + a23
  let u3 := b03 + b13 + b23
  if u2 > 3 || u3 > 3 then true else
  let k := k01 + k02 + k03 + k12 + k13 + k23
  if 4 * k <= 12 then true else
  let e01 := k01 > 0; let e02 := k02 > 0; let e03 := k03 > 0
  let e12 := k12 > 0; let e13 := k13 > 0; let e23 := k23 > 0
  let wDead (ex1 ex2 ux ey1 ey2 uy exy : Bool) (sz : ℕ) : ℕ :=
    if sz == 0 then 0 else
    let aliveX := !ex1 && !ex2 && (!ux || (exy && !ey1 && !ey2))
    let aliveY := !ey1 && !ey2 && (!uy || (exy && !ex1 && !ex2))
    if aliveX || aliveY then 0 else sz
  let sDead (c1 c2 sz : ℕ) (u1full u2full : Bool) : ℕ :=
    if sz == 0 then 0 else
    (if c1 >= 2 || u2full then 3 * c1 - sz else 0) +
    (if c2 >= 2 || u1full then 3 * c2 - sz else 0)
  let f0 := u0 == 3; let f1 := u1 == 3; let f2 := u2 == 3; let f3 := u3 == 3
  let dead :=
    wDead e02 e12 f2 e03 e13 f3 e23 k01 + sDead a01 b01 k01 f0 f1 +
    wDead e01 e12 f1 e03 e23 f3 e13 k02 + sDead a02 b02 k02 f0 f2 +
    wDead e01 e13 f1 e02 e23 f2 e12 k03 + sDead a03 b03 k03 f0 f3 +
    wDead e01 e02 f0 e13 e23 f3 e03 k12 + sDead a12 b12 k12 f1 f2 +
    wDead e01 e03 f0 e12 e23 f2 e02 k13 + sDead a13 b13 k13 f1 f3 +
    wDead e02 e03 f0 e12 e13 f1 e01 k23 + sDead a23 b23 k23 f2 f3
  4 * k <= 12 + dead

private def allFin6 (f : Fin 6 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private theorem allFin6_iff {f : Fin 6 → Bool} :
    allFin6 f = true ↔ ∀ x : Fin 6, f x = true := by
  constructor
  · intro h x; fin_cases x <;> simp_all [allFin6]
  · intro h; simp [allFin6, h]

private def c3Pruned : Bool :=
  allFin6 fun s01 =>
  allFin6 fun s02 =>
  allFin6 fun s03 =>
    if (c3Star s01).1 + (c3Star s02).1 + (c3Star s03).1 > 3 then true else
    allFin6 fun s12 =>
    allFin6 fun s13 =>
      if (c3Star s01).2.1 + (c3Star s12).1 + (c3Star s13).1 > 3 then true else
      allFin6 fun s23 => c3Ok s01 s02 s03 s12 s13 s23

private theorem c3Pruned_eq : c3Pruned = true := by decide

private theorem case3_arith (s01 s02 s03 s12 s13 s23 : Fin 6) :
    c3Ok s01 s02 s03 s12 s13 s23 = true := by
  have h := c3Pruned_eq
  unfold c3Pruned at h
  rw [allFin6_iff] at h; specialize h s01
  rw [allFin6_iff] at h; specialize h s02
  rw [allFin6_iff] at h; specialize h s03
  split_ifs at h with hu0
  · unfold c3Ok; simp [hu0]
  · rw [allFin6_iff] at h; specialize h s12
    rw [allFin6_iff] at h; specialize h s13
    split_ifs at h with hu1
    · unfold c3Ok; simp [hu0, hu1]
    · rw [allFin6_iff] at h; exact h s23

-- Helper to classify a star's (c1, c2, sz) into Fin 6
private lemma star_code_c3 {c1 c2 sz : ℕ}
    (h : (c1 = 0 ∧ c2 = 0 ∧ sz = 0) ∨
         (c1 = 1 ∧ c2 = sz ∧ 1 ≤ sz ∧ sz ≤ 3) ∨
         (c2 = 1 ∧ c1 = sz ∧ 2 ≤ sz ∧ sz ≤ 3)) :
    ∃ s : Fin 6, c3Star s = (c1, c2, sz) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hc2, h1, h3⟩ | ⟨rfl, hc1, h2, h3⟩
  · exact ⟨0, rfl⟩
  · interval_cases sz <;> subst hc2
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · interval_cases sz <;> subst hc1
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

-- Helper to classify a Case-2 star's (c0, cb, sz) into Fin 5 (where cb <= 2)
private lemma star_code_c2 {c0 cb sz : ℕ}
    (h : (c0 = 0 ∧ cb = 0 ∧ sz = 0) ∨
         (c0 = 1 ∧ cb = sz ∧ 1 ≤ sz ∧ sz ≤ 2) ∨
         (cb = 1 ∧ c0 = sz ∧ 2 ≤ sz ∧ sz ≤ 3)) :
    ∃ s : Fin 5, c2Star s = (c0, cb, sz) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hcb, h1, h2⟩ | ⟨rfl, hc0, h2, h3⟩
  · exact ⟨0, rfl⟩
  · interval_cases sz <;> subst hcb
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · interval_cases sz <;> subst hc0
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

set_option maxHeartbeats 800000 in
/-- Key local bound under ¬C3, ¬C4, ¬C5, ¬C8, ¬C9:
    2 * c6Ord M x ≤ 12 + |N3(x) \ evenReach(x)|. -/
private lemma c6Ord_dead_bound (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no9 : ¬ cycleGraph 9 ⊑ M) (x : V) :
    2 * c6Ord M x ≤ 12 + (N3 M x \ evenReach M x).card := by
  let _ : Nonempty V := ⟨x⟩
  -- Unique parent function par : V → V on N2 M x
  have hex : ∀ z : V, z ∈ N2 M x → ∃ p, M.Adj x p ∧ M.Adj p z := fun z hz =>
    ((mem_N2_iff x z).mp hz).2
  choose! par hpar using hex
  have par_eq : ∀ {z p}, z ∈ N2 M x → M.Adj x p → M.Adj p z → par z = p := by
    intro z p hz xp pz
    have zx := ((mem_N2_iff x z).mp hz).1
    exact uniqueCommon no4 zx.symm (hpar z hz).1 (hpar z hz).2.symm xp pz.symm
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
  -- Lemma 1 (Type-2 C8): shared vertex b ∈ D w1 ∩ D w2 forces par a = par c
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
  -- Lemma 2 (Type-1 C8): w1 ≠ w2 connecting same pair of branches must share an endpoint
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
  -- Lemma 3: If d(w₀) ≥ 3 then D(w₀) is disjoint from D(w₁) for any w₁ ∈ W  {w₀}
  have disj_of_ge3 : ∀ {w₀ w₁}, w₀ ∈ N3 M x → w₁ ∈ N3 M x → w₀ ≠ w₁ →
      3 ≤ (D M x w₀).card → 2 ≤ (D M x w₁).card → Disjoint (D M x w₀) (D M x w₁) := by
    intro w₀ w₁ hw₀ hw₁ hne h3 h2
    refine disjoint_left.mpr fun b hb₀ hb₁ => ?_
    have hpos1 : 0 < ((D M x w₁).erase b).card := by rw [card_erase_of_mem hb₁]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos1
    obtain ⟨hcb, hc₁⟩ := mem_erase.mp hc
    have h2' : 1 < ((D M x w₀).erase b).card := by rw [card_erase_of_mem hb₀]; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp h2'
    obtain ⟨ha₁b, ha₁₀⟩ := mem_erase.mp ha₁
    obtain ⟨ha₂b, ha₂₀⟩ := mem_erase.mp ha₂
    have h1 := type2 hw₀ hw₁ hne ha₁₀ hb₀ hb₁ hc₁ ha₁b hcb
    have h2 := type2 hw₀ hw₁ hne ha₂₀ hb₀ hb₁ hc₁ ha₂b hcb
    exact par_inj hw₀ ha₁₀ ha₂₀ ha12 (h1.trans h2.symm)
  -- At most one vertex in N3 M x has d ≥ 3 (via tripleUnique)
  let W := (N3 M x).filter fun w => 2 ≤ (D M x w).card
  let W3 := (N3 M x).filter fun w => 3 ≤ (D M x w).card
  have hW3 : W3.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro w₁ hw₁ w₂ hw₂
    have getP (w : V) (hw : w ∈ W3) :
        ∃ P : Finset V, 3 ≤ P.card ∧
          ∀ p ∈ P, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w := by
      have hw3 := (mem_filter.mp hw).1
      have h3 := (mem_filter.mp hw).2
      have hinj : Set.InjOn par (D M x w) := fun a ha b hb heq => by
        by_contra hne; exact par_inj hw3 ha hb hne heq
      refine ⟨(D M x w).image par, by rwa [card_image_of_injOn hinj], ?_⟩
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      have hz2 := (mem_inter.mp hz).2
      have zw := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm
      exact ⟨(hpar z hz2).1, par_ne_w hw3 hz, z, ((mem_N2_iff x z).mp hz2).1, (hpar z hz2).2, zw⟩
    obtain ⟨P₁, hP₁, s₁⟩ := getP w₁ hw₁
    obtain ⟨P₂, hP₂, s₂⟩ := getP w₂ hw₂
    exact tripleUnique reg tri no4 no8 hP₁ hP₂ s₁ s₂
  have hc6_W : c6Ord M x = ∑ w ∈ W, (D M x w).card * ((D M x w).card - 1) := by
    rw [c6Ord, ← sum_filter_add_sum_filter_not (N3 M x) (fun w => 2 ≤ (D M x w).card)]
    have hzero : ∑ w ∈ (N3 M x).filter (fun w => ¬ 2 ≤ (D M x w).card),
        (D M x w).card * ((D M x w).card - 1) = 0 := by
      apply sum_eq_zero; intro w hw
      have hlt : (D M x w).card < 2 := Nat.lt_of_not_le (mem_filter.mp hw).2
      have : (D M x w).card = 0 ∨ (D M x w).card = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hzero, add_zero]
  have d_le_4 : ∀ w ∈ N3 M x, (D M x w).card ≤ 4 := fun w _ =>
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
  -- Layer disjointness helpers
  have hN2N1 := N2_disjoint_N1 tri x
  have hN3N1 := N3_disjoint_N1 no4 x
  have hN3N2 := N3_disjoint_N2 tri no5 x
  have hxN1 : x ∉ M.neighborFinset x := by simp [M.mem_neighborFinset]
  have hxN2 : x ∉ N2 M x := fun h => ((mem_N2_iff x x).mp h).1 rfl
  have hxN3 := x_not_mem_N3 tri x
  -- Basic branch sets S p = (N(p)).erase x
  let S (p : V) : Finset V := (M.neighborFinset p).erase x
  have hS_sub : ∀ {p}, p ∈ M.neighborFinset x → S p ⊆ N2 M x := by
    intro p hp z hz
    obtain ⟨hzx, hpz⟩ := mem_erase.mp hz
    exact (mem_N2_iff x z).mpr ⟨hzx, p, (M.mem_neighborFinset _ _).mp hp, (M.mem_neighborFinset _ _).mp hpz⟩
  have hS_par : ∀ {p z}, p ∈ M.neighborFinset x → z ∈ S p → par z = p := by
    intro p z hp hz
    exact par_eq (hS_sub hp hz) ((M.mem_neighborFinset _ _).mp hp)
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz).2)
  have hS_ne : ∀ {p₁ p₂ a b}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      a ∈ S p₁ → b ∈ S p₂ → a ≠ b :=
    fun hp₁ hp₂ hp12 ha hb h => hp12 (by rw [← hS_par hp₁ ha, ← hS_par hp₂ hb, h])
  have hmem_S_par : ∀ {z}, z ∈ N2 M x → z ∈ S (par z) := by
    intro z hz
    exact mem_erase.mpr ⟨((mem_N2_iff x z).mp hz).1, (M.mem_neighborFinset _ _).mpr (hpar z hz).2⟩
  have hpar_mem_N1 : ∀ {z}, z ∈ N2 M x → par z ∈ M.neighborFinset x := by
    intro z hz; exact (M.mem_neighborFinset _ _).mpr (hpar z hz).1
  have hS_card : ∀ {p}, p ∈ M.neighborFinset x → (S p).card = 3 := by
    intro p hp
    have hxp := (M.mem_neighborFinset _ _).mp hp
    rw [show S p = _ from rfl, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hxp.symm),
        card_neighborFinset_eq_degree, reg p]
  have hS_disj : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      Disjoint (S p₁) (S p₂) := by
    intro p₁ p₂ hp₁ hp₂ hne
    refine disjoint_left.mpr fun z hz₁ hz₂ => hne ((hS_par hp₁ hz₁).symm.trans (hS_par hp₂ hz₂))
  -- Every w ∈ N3 M x has nonempty D M x w
  have hD_nonempty : ∀ {w}, w ∈ N3 M x → (D M x w).Nonempty := by
    intro w hw
    obtain ⟨z, hz2, zw, _⟩ := (mem_filter.mp hw).2
    exact ⟨z, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr zw.symm, hz2⟩⟩
  -- Rule 0: Adjacent vertices in N3 M x must have all D-parents in distinct branches
  have N3_adj_diff_branch : ∀ {u v}, u ∈ N3 M x → v ∈ N3 M x → M.Adj u v →
      ∀ {zu zv}, zu ∈ D M x u → zv ∈ D M x v → par zu ≠ par zv := by
    intro u v _ _ huv zu zv hzu hzv hpeq
    have hzu2 := (mem_inter.mp hzu).2
    have hzv2 := (mem_inter.mp hzv).2
    have uzu := (M.mem_neighborFinset _ _).mp (mem_inter.mp hzu).1
    have vzv := (M.mem_neighborFinset _ _).mp (mem_inter.mp hzv).1
    have pzu := (hpar zu hzu2).2
    have pzv : M.Adj (par zu) zv := hpeq ▸ (hpar zv hzv2).2
    exact no_odd_le5 tri no5
      (.cons pzu (.cons uzu.symm (.cons huv (.cons vzv (.cons pzv.symm .nil)))))
      (by simp; decide) (by simp)
  -- Rule C5: No edge u~v in N3(x) connecting two D-parents of the same w ∈ N3(x)
  have rule_C5 : ∀ {w}, w ∈ N3 M x → ∀ {z₁ z₂}, z₁ ∈ D M x w → z₂ ∈ D M x w → z₁ ≠ z₂ →
      ∀ {u v}, u ∈ N3 M x → v ∈ N3 M x → M.Adj u v → z₁ ∈ D M x u → z₂ ∈ D M x v → False := by
    intro w _ z₁ z₂ hz₁w hz₂w _ u v _ _ huv hz₁u hz₂v
    have wz₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁w).1
    have wz₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₂w).1
    have uz₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁u).1
    have vz₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₂v).1
    exact no_odd_le5 tri no5
      (.cons uz₁.symm (.cons huv (.cons vz₂ (.cons wz₂.symm (.cons wz₁ .nil)))))
      (by simp; decide) (by simp)
  -- Rule C9-A: No edge u~v in N3(x) between the same branch-pair as w ∈ W avoiding both endpoints of w
  have rule_C9_A : ∀ {w}, w ∈ N3 M x → ∀ {z₁ z₂}, z₁ ∈ D M x w → z₂ ∈ D M x w → z₁ ≠ z₂ →
      ∀ {u v}, u ∈ N3 M x → v ∈ N3 M x → M.Adj u v →
      ∀ {zu zv}, zu ∈ D M x u → zv ∈ D M x v →
        par zu = par z₁ → zu ≠ z₁ → par zv = par z₂ → zv ≠ z₂ → False := by
    intro w hw z₁ z₂ hz₁w hz₂w hz12 u v hu hv huv zu zv hzu hzv hpu hzu1 hpv hzv2
    have hz₁2 := (mem_inter.mp hz₁w).2
    have hz₂2 := (mem_inter.mp hz₂w).2
    have hzu2 := (mem_inter.mp hzu).2
    have hzv2' := (mem_inter.mp hzv).2
    have hp12 : par z₁ ≠ par z₂ := par_inj hw hz₁w hz₂w hz12
    have hp₁N1 : par z₁ ∈ M.neighborFinset x := hpar_mem_N1 hz₁2
    have hp₂N1 : par z₂ ∈ M.neighborFinset x := hpar_mem_N1 hz₂2
    have hzu_ne_z2 : zu ≠ z₂ := fun h => hp12 (hpu.symm.trans (congrArg par h))
    have hzu_ne_zv : zu ≠ zv := fun h => hp12 (hpu.symm.trans ((congrArg par h).trans hpv))
    have hz1_ne_zv : z₁ ≠ zv := fun h => hp12 ((congrArg par h).trans hpv)
    have hu_ne_w : u ≠ w := by
      intro rfl
      exact par_inj hw hzu hz₁w hzu1 hpu
    have hv_ne_w : v ≠ w := by
      intro rfl
      exact par_inj hw hzv hz₂w hzv2 hpv
    have hu_ne_v : u ≠ v := huv.ne
    let seq : Fin 9 → V
      | ⟨0, _⟩ => u | ⟨1, _⟩ => zu | ⟨2, _⟩ => par z₁ | ⟨3, _⟩ => z₁ | ⟨4, _⟩ => w
      | ⟨5, _⟩ => z₂ | ⟨6, _⟩ => par z₂ | ⟨7, _⟩ => zv | ⟨8, _⟩ => v
    have hedge : ∀ i : Fin 9, M.Adj (seq i) (seq (i + 1)) := by
      intro i; fin_cases i
      · exact (M.mem_neighborFinset _ _).mp (mem_inter.mp hzu).1
      · simpa [seq, hpu] using (hpar zu hzu2).2.symm
      · exact (hpar z₁ hz₁2).2
      · exact ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁w).1).symm
      · exact (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₂w).1
      · exact (hpar z₂ hz₂2).2.symm
      · simpa [seq, hpv] using (hpar zv hzv2').2
      · exact ((M.mem_neighborFinset _ _).mp (mem_inter.mp hzv).1).symm
      · exact huv.symm
    have hinj : Function.Injective seq := by
      let layer : V → ℕ := fun v =>
        if v = x then 0 else if v ∈ M.neighborFinset x then 1 else if v ∈ N2 M x then 2 else 3
      have hl1 : ∀ v ∈ M.neighborFinset x, layer v = 1 := fun v hv => by
        have h0 : v ≠ x := fun h => hxN1 (h ▸ hv)
        dsimp only [layer]; rw [if_neg h0, if_pos hv]
      have hl2 : ∀ v ∈ N2 M x, layer v = 2 := fun v hv => by
        have h0 : v ≠ x := fun h => hxN2 (h ▸ hv)
        have h1 : v ∉ M.neighborFinset x := fun h => Finset.disjoint_left.mp hN2N1 hv h
        dsimp only [layer]; rw [if_neg h0, if_neg h1, if_pos hv]
      have hl3 : ∀ v ∈ N3 M x, layer v = 3 := fun v hv => by
        have h0 : v ≠ x := fun h => hxN3 (h ▸ hv)
        have h1 : v ∉ M.neighborFinset x := fun h => Finset.disjoint_left.mp hN3N1 hv h
        have h2 : v ∉ N2 M x := fun h => Finset.disjoint_left.mp hN3N2 hv h
        dsimp only [layer]; rw [if_neg h0, if_neg h1, if_neg h2]
      let L : Fin 9 → ℕ
        | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3
        | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 3
      have hlayer : ∀ i : Fin 9, layer (seq i) = L i := fun i => by
        fin_cases i
        · exact hl3 u hu
        · exact hl2 zu hzu2
        · exact hl1 _ hp₁N1
        · exact hl2 z₁ hz₁2
        · exact hl3 w hw
        · exact hl2 z₂ hz₂2
        · exact hl1 _ hp₂N1
        · exact hl2 zv hzv2'
        · exact hl3 v hv
      have hlt : ∀ i j : Fin 9, i < j → seq i ≠ seq j := by
        intro i j hij heq
        have hLeq : L i = L j := by rw [← hlayer i, ← hlayer j, heq]
        fin_cases i <;> fin_cases j <;> dsimp only [L, seq] at hLeq heq <;>
          first
          | exact absurd hLeq (by decide)
          | exact absurd hij (by decide)
          | exact hu_ne_w heq | exact hu_ne_v heq | exact hv_ne_w heq.symm
          | exact hp12 heq
          | exact hzu1 heq | exact hzu_ne_z2 heq | exact hzu_ne_zv heq
          | exact hz12 heq | exact hz1_ne_zv heq | exact hzv2 heq.symm
      intro i j hij
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hlt i j h hij).elim
      · rfl
      · exact (hlt j i h hij.symm).elim
    exact noNine no9 seq hedge hinj
  -- Rule C9-B: No edge u~v in N3(x) from u != w under z₁ ∈ D(w) to a third branch p₃ ∉ {par z₁, par z₂}
  have rule_C9_B : ∀ {w}, w ∈ N3 M x → ∀ {z₁ z₂}, z₁ ∈ D M x w → z₂ ∈ D M x w → z₁ ≠ z₂ →
      ∀ {u v}, u ∈ N3 M x → v ∈ N3 M x → M.Adj u v → u ≠ w →
      z₁ ∈ D M x u → ∀ {zv}, zv ∈ D M x v →
        par zv ≠ par z₁ → par zv ≠ par z₂ → False := by
    intro w hw z₁ z₂ hz₁w hz₂w hz12 u v hu hv huv huw hz₁u zv hzv hpv1 hpv2
    have hz₁2 := (mem_inter.mp hz₁w).2
    have hz₂2 := (mem_inter.mp hz₂w).2
    have hzv2 := (mem_inter.mp hzv).2
    have hp₂N1 : par z₂ ∈ M.neighborFinset x := hpar_mem_N1 hz₂2
    have hpvN1 : par zv ∈ M.neighborFinset x := hpar_mem_N1 hzv2
    have hz₁_ne_zv : z₁ ≠ zv := fun h => hpv1 (congrArg par h).symm
    have hz₂_ne_zv : z₂ ≠ zv := fun h => hpv2 (congrArg par h).symm
    have hv_ne_w : v ≠ w := by
      intro rfl
      exact tri z₁ u v ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁u).1).symm huv
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁w).1)
    have hu_ne_v : u ≠ v := huv.ne
    let seq : Fin 9 → V
      | ⟨0, _⟩ => x | ⟨1, _⟩ => par z₂ | ⟨2, _⟩ => z₂ | ⟨3, _⟩ => w | ⟨4, _⟩ => z₁
      | ⟨5, _⟩ => u | ⟨6, _⟩ => v | ⟨7, _⟩ => zv | ⟨8, _⟩ => par zv
    have hedge : ∀ i : Fin 9, M.Adj (seq i) (seq (i + 1)) := by
      intro i; fin_cases i
      · exact (hpar z₂ hz₂2).1
      · exact (hpar z₂ hz₂2).2
      · exact ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₂w).1).symm
      · exact (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁w).1
      · exact ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁u).1).symm
      · exact huv
      · exact (M.mem_neighborFinset _ _).mp (mem_inter.mp hzv).1
      · exact (hpar zv hzv2).2.symm
      · exact (hpar zv hzv2).1.symm
    have hinj : Function.Injective seq := by
      let layer : V → ℕ := fun v =>
        if v = x then 0 else if v ∈ M.neighborFinset x then 1 else if v ∈ N2 M x then 2 else 3
      have hl0 : layer x = 0 := by simp [layer]
      have hl1 : ∀ v ∈ M.neighborFinset x, layer v = 1 := fun v hv => by
        have h0 : v ≠ x := fun h => hxN1 (h ▸ hv)
        dsimp only [layer]; rw [if_neg h0, if_pos hv]
      have hl2 : ∀ v ∈ N2 M x, layer v = 2 := fun v hv => by
        have h0 : v ≠ x := fun h => hxN2 (h ▸ hv)
        have h1 : v ∉ M.neighborFinset x := fun h => Finset.disjoint_left.mp hN2N1 hv h
        dsimp only [layer]; rw [if_neg h0, if_neg h1, if_pos hv]
      have hl3 : ∀ v ∈ N3 M x, layer v = 3 := fun v hv => by
        have h0 : v ≠ x := fun h => hxN3 (h ▸ hv)
        have h1 : v ∉ M.neighborFinset x := fun h => Finset.disjoint_left.mp hN3N1 hv h
        have h2 : v ∉ N2 M x := fun h => Finset.disjoint_left.mp hN3N2 hv h
        dsimp only [layer]; rw [if_neg h0, if_neg h1, if_neg h2]
      let L : Fin 9 → ℕ
        | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 2
        | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 1
      have hlayer : ∀ i : Fin 9, layer (seq i) = L i := fun i => by
        fin_cases i
        · exact hl0
        · exact hl1 _ hp₂N1
        · exact hl2 z₂ hz₂2
        · exact hl3 w hw
        · exact hl2 z₁ hz₁2
        · exact hl3 u hu
        · exact hl3 v hv
        · exact hl2 zv hzv2
        · exact hl1 _ hpvN1
      have hlt : ∀ i j : Fin 9, i < j → seq i ≠ seq j := by
        intro i j hij heq
        have hLeq : L i = L j := by rw [← hlayer i, ← hlayer j, heq]
        fin_cases i <;> fin_cases j <;> dsimp only [L, seq] at hLeq heq <;>
          first
          | exact absurd hLeq (by decide)
          | exact absurd hij (by decide)
          | exact hpv2 heq.symm
          | exact hz12 heq.symm | exact hz₂_ne_zv heq | exact hz₁_ne_zv heq
          | exact huw heq.symm | exact hv_ne_w heq.symm | exact hu_ne_v heq
      intro i j hij
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hlt i j h hij).elim
      · rfl
      · exact (hlt j i h hij.symm).elim
    exact noNine no9 seq hedge hinj
  -- Singleton children of z ∈ N2(x)
  let singles (z : V) : Finset V := (N3 M x \ W).filter fun u => z ∈ D M x u
  have hsing_sub : ∀ z, singles z ⊆ N3 M x := fun z u hu => (mem_sdiff.mp (mem_filter.mp hu).1).1
  have hsing_disj_W : ∀ z, Disjoint (singles z) W := fun z =>
    disjoint_left.mpr fun u hu hw => (mem_sdiff.mp (mem_filter.mp hu).1).2 hw
  have hsing_disj : ∀ {z₁ z₂}, z₁ ≠ z₂ → Disjoint (singles z₁) (singles z₂) := by
    intro z₁ z₂ hne
    refine disjoint_left.mpr fun u hu₁ hu₂ => ?_
    have hu3 := (mem_sdiff.mp (mem_filter.mp hu₁).1).1
    have huNotW := (mem_sdiff.mp (mem_filter.mp hu₁).1).2
    have hlt : (D M x u).card < 2 := by
      by_contra hge; exact huNotW (mem_filter.mpr ⟨hu3, Nat.le_of_not_lt hge⟩)
    have h2 : 2 ≤ (D M x u).card :=
      one_lt_card.mpr ⟨z₁, (mem_filter.mp hu₁).2, z₂, (mem_filter.mp hu₂).2, hne⟩
    omega
  have hsing_card : ∀ {z}, z ∈ N2 M x →
      (singles z).card + (W.filter fun w => z ∈ D M x w).card = 3 := by
    intro z hz
    obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
    have heq : (N3 M x).filter (fun w => z ∈ D M x w) = (M.neighborFinset z).erase p := by
      ext w
      simp only [mem_filter, mem_erase, D, mem_inter, M.mem_neighborFinset]
      constructor
      · rintro ⟨hw3, wz, _⟩
        refine ⟨?_, wz.symm⟩
        intro rfl
        exact (disjoint_left.mp hN3N1 hw3) ((M.mem_neighborFinset _ _).mpr xp)
      · rintro ⟨wp, zw⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _, z, hz, zw, fun q xq qz => ?_⟩, zw.symm, hz⟩
        have : q = p := uniqueCommon no4 zx.symm xq qz.symm xp pz.symm
        exact this ▸ wp
    have hcard3 : ((N3 M x).filter (fun w => z ∈ D M x w)).card = 3 := by
      rw [heq, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pz.symm),
          card_neighborFinset_eq_degree, reg z]
    have hunion : (N3 M x).filter (fun w => z ∈ D M x w) =
        singles z ∪ W.filter (fun w => z ∈ D M x w) := by
      ext w
      simp only [singles, mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hw3, hzw⟩
        by_cases hwW : w ∈ W
        · exact Or.inr ⟨hwW, hzw⟩
        · exact Or.inl ⟨⟨hw3, hwW⟩, hzw⟩
      · rintro (⟨⟨hw3, _⟩, hzw⟩ | ⟨hwW, hzw⟩)
        · exact ⟨hw3, hzw⟩
        · exact ⟨(mem_filter.mp hwW).1, hzw⟩
    have hdisj : Disjoint (singles z) (W.filter fun w => z ∈ D M x w) :=
      Disjoint.mono_right (filter_subset _ _) (hsing_disj_W z)
    rw [← card_union_of_disjoint hdisj, ← hunion, hcard3]
  -- Dead lemma 1: Every singleton child of z ∈ D(w₀) (when |D(w₀)| ≥ 3) is dead
  have dead_of_triple_child : ∀ {w₀}, w₀ ∈ W3 → ∀ {z}, z ∈ D M x w₀ →
      singles z ⊆ N3 M x \ evenReach M x := by
    intro w₀ hw₀ z hz u hu
    have hw₀3 := (mem_filter.mp hw₀).1
    have hw₀c := (mem_filter.mp hw₀).2
    have hu3 := hsing_sub z hu
    have huNotW := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hzu := (mem_filter.mp hu).2
    have hu_ne_w0 : u ≠ w₀ := fun h => huNotW (h ▸ mem_filter.mpr ⟨hw₀3, by omega⟩)
    refine mem_sdiff.mpr ⟨hu3, fun huE => ?_⟩
    obtain ⟨v, hv3, huv⟩ := has_N3_adj_of_mem_evenReach_N3 tri no4 no5 x u huE hu3
    obtain ⟨zv, hzv⟩ := hD_nonempty hv3
    have hpvz : par zv ≠ par z := (N3_adj_diff_branch hu3 hv3 huv hzu hzv).symm
    have h2 : 1 < ((D M x w₀).erase z).card := by rw [card_erase_of_mem hz]; omega
    obtain ⟨z₂, hz₂, z₃, hz₃, hz23⟩ := one_lt_card.mp h2
    obtain ⟨hz₂ne, hz₂w⟩ := mem_erase.mp hz₂
    obtain ⟨hz₃ne, hz₃w⟩ := mem_erase.mp hz₃
    have hp23 : par z₂ ≠ par z₃ := par_inj hw₀3 hz₂w hz₃w hz23
    by_cases h : par zv = par z₂
    · exact rule_C9_B hw₀3 hz hz₃w hz₃ne.symm hu3 hv3 huv hu_ne_w0 hzu hzv hpvz (h ▸ hp23)
    · exact rule_C9_B hw₀3 hz hz₂w hz₂ne.symm hu3 hv3 huv hu_ne_w0 hzu hzv hpvz h
  -- Pair-vertices between two branches p₁, p₂
  let W_bp (p₁ p₂ : V) : Finset V :=
    (W \ W3).filter fun w => (∃ z₁ ∈ S p₁, z₁ ∈ D M x w) ∧ (∃ z₂ ∈ S p₂, z₂ ∈ D M x w)
  let A_bp (p₁ p₂ : V) : Finset V :=
    (S p₁).filter fun z => ∃ w ∈ W_bp p₁ p₂, z ∈ D M x w
  have hW_bp_symm : ∀ p₁ p₂, W_bp p₁ p₂ = W_bp p₂ p₁ := by
    intro p₁ p₂; ext w; simp [W_bp, and_comm]
  have hW_bp_card2 : ∀ {p₁ p₂ w}, w ∈ W_bp p₁ p₂ → (D M x w).card = 2 := by
    intro p₁ p₂ w hw
    have hs := (mem_filter.mp hw).1
    have hge2 := (mem_filter.mp (mem_sdiff.mp hs).1).2
    have hnot3 := (mem_sdiff.mp hs).2
    have hw3 := (mem_filter.mp (mem_sdiff.mp hs).1).1
    have hlt3 : (D M x w).card < 3 := by
      by_contra h; exact hnot3 (mem_filter.mpr ⟨hw3, Nat.le_of_not_lt h⟩)
    omega
  have hW_bp_mem_W : ∀ {p₁ p₂ w}, w ∈ W_bp p₁ p₂ → w ∈ W := fun hw =>
    (mem_sdiff.mp (mem_filter.mp hw).1).1
  have hW_bp_mem_N3 : ∀ {p₁ p₂ w}, w ∈ W_bp p₁ p₂ → w ∈ N3 M x := fun hw =>
    (mem_filter.mp (hW_bp_mem_W hw)).1
  have hW_bp_D_eq : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      ∀ {w}, w ∈ W_bp p₁ p₂ → ∃ z₁ ∈ S p₁, ∃ z₂ ∈ S p₂, D M x w = {z₁, z₂} := by
    intro p₁ p₂ hp₁ hp₂ hp12 w hw
    obtain ⟨⟨z₁, hz₁S, hz₁D⟩, ⟨z₂, hz₂S, hz₂D⟩⟩ := (mem_filter.mp hw).2
    have hne : z₁ ≠ z₂ := fun h => hp12 ((hS_par hp₁ hz₁S).symm.trans (h ▸ hS_par hp₂ hz₂S))
    have hsub : ({z₁, z₂} : Finset V) ⊆ D M x w := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact hz₁D
      · rw [mem_singleton.mp hz]; exact hz₂D
    have heq : D M x w = {z₁, z₂} :=
      (eq_of_subset_of_card_le hsub (by rw [hW_bp_card2 hw, card_pair hne])).symm
    exact ⟨z₁, hz₁S, z₂, hz₂S, heq⟩
  -- Disjointness of A_bp p q₁ and A_bp p q₂ for q₁ ≠ q₂
  have hA_bp_disj : ∀ {p q₁ q₂}, p ∈ M.neighborFinset x → q₁ ∈ M.neighborFinset x →
      q₂ ∈ M.neighborFinset x → q₁ ≠ p → q₂ ≠ p → q₁ ≠ q₂ →
      Disjoint (A_bp p q₁) (A_bp p q₂) := by
    intro p q₁ q₂ hp hq₁ hq₂ hq1p hq2p hq12
    refine disjoint_left.mpr fun z hz₁ hz₂ => ?_
    obtain ⟨w₁, hw₁, hzw₁⟩ := (mem_filter.mp hz₁).2
    obtain ⟨w₂, hw₂, hzw₂⟩ := (mem_filter.mp hz₂).2
    obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hp hq₁ hq1p.symm hw₁
    obtain ⟨a₂, ha₂S, b₂, hb₂S, hD₂⟩ := hW_bp_D_eq hp hq₂ hq2p.symm hw₂
    have hza₁ : z = a₁ := by
      have hmem : z ∈ ({a₁, b₁} : Finset V) := hD₁ ▸ hzw₁
      rcases mem_insert.mp hmem with rfl | hmem
      · rfl
      · exfalso; have hzb := mem_singleton.mp hmem
        exact hq1p ((hS_par hq₁ hb₁S).symm.trans (hzb ▸ hS_par hp (mem_filter.mp hz₁).1))
    have hza₂ : z = a₂ := by
      have hmem : z ∈ ({a₂, b₂} : Finset V) := hD₂ ▸ hzw₂
      rcases mem_insert.mp hmem with rfl | hmem
      · rfl
      · exfalso; have hzb := mem_singleton.mp hmem
        exact hq2p ((hS_par hq₂ hb₂S).symm.trans (hzb ▸ hS_par hp (mem_filter.mp hz₂).1))
    have hb₁_ne : b₁ ≠ z := fun h => hq1p ((hS_par hq₁ hb₁S).symm.trans (h ▸ hS_par hp (mem_filter.mp hz₁).1))
    have hb₂_ne : b₂ ≠ z := fun h => hq2p ((hS_par hq₂ hb₂S).symm.trans (h ▸ hS_par hp (mem_filter.mp hz₂).1))
    have hw12 : w₁ ≠ w₂ := by
      intro rfl
      have h1 : b₁ ∈ ({a₂, b₂} : Finset V) := hD₂ ▸ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
      rcases mem_insert.mp h1 with h | h
      · exact hb₁_ne (h.trans hza₂.symm)
      · exact hq12 ((hS_par hq₁ hb₁S).symm.trans ((mem_singleton.mp h) ▸ hS_par hq₂ hb₂S))
    have hpeq := type2 (hW_bp_mem_N3 hw₁) (hW_bp_mem_N3 hw₂) hw12
      (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁)) hzw₁ hzw₂
      (hD₂ ▸ mem_insert_of_mem (mem_singleton_self b₂)) hb₁_ne hb₂_ne
    exact hq12 ((hS_par hq₁ hb₁S).symm.trans (hpeq.trans (hS_par hq₂ hb₂S)))
  -- Uniqueness of W-vertex for a pair {z₁, z₂} (no C4)
  have hW_bp_uniq : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      ∀ {w₁ w₂}, w₁ ∈ W_bp p₁ p₂ → w₂ ∈ W_bp p₁ p₂ →
      ∀ {z₁ z₂}, z₁ ∈ D M x w₁ → z₂ ∈ D M x w₁ → z₁ ∈ D M x w₂ → z₂ ∈ D M x w₂ →
      z₁ ≠ z₂ → w₁ = w₂ := by
    intro p₁ p₂ _ _ _ w₁ w₂ _ _ z₁ z₂ hz11 hz21 hz12 hz22 hne
    by_contra hwne
    exact no4 (shortSquare
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz11).1)
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz12).1).symm
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz22).1)
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz21).1).symm
      hwne hne)
  -- Star structure of W_bp p₁ p₂
  have star_of_W_bp : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      ((A_bp p₁ p₂).card = 0 ∧ (A_bp p₂ p₁).card = 0 ∧ (W_bp p₁ p₂).card = 0) ∨
      ((A_bp p₁ p₂).card = 1 ∧ (A_bp p₂ p₁).card = (W_bp p₁ p₂).card ∧
        1 ≤ (W_bp p₁ p₂).card ∧ (W_bp p₁ p₂).card ≤ 3) ∨
      ((A_bp p₂ p₁).card = 1 ∧ (A_bp p₁ p₂).card = (W_bp p₁ p₂).card ∧
        2 ≤ (W_bp p₁ p₂).card ∧ (W_bp p₁ p₂).card ≤ 3) := by
    intro p₁ p₂ hp₁ hp₂ hp12
    by_cases hE : W_bp p₁ p₂ = ∅
    · left
      refine ⟨?_, ?_, by simp [hE]⟩
      · rw [card_eq_zero]; ext z; simp [A_bp, hE]
      · rw [card_eq_zero]; ext z; simp [A_bp, hW_bp_symm, hE]
    · obtain ⟨w₀, hw₀⟩ := nonempty_iff_ne_empty.mpr hE
      obtain ⟨a₀, ha₀S, b₀, hb₀S, hD₀⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw₀
      by_cases hallA : ∀ w ∈ W_bp p₁ p₂, a₀ ∈ D M x w
      · -- Star centered at a₀ ∈ S p₁
        right; left
        have hA1 : A_bp p₁ p₂ = {a₀} := by
          ext z; simp only [A_bp, mem_filter, mem_singleton]
          constructor
          · rintro ⟨hzS, w, hw, hzw⟩
            obtain ⟨a, haS, b, hbS, hD⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw
            have ha0 : a₀ ∈ ({a, b} : Finset V) := hD ▸ hallA w hw
            have hza : z ∈ ({a, b} : Finset V) := hD ▸ hzw
            have ha0_eq : a₀ = a := by
              rcases mem_insert.mp ha0 with h | h
              · exact h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 ha₀S hbS (mem_singleton.mp h)
            rcases mem_insert.mp hza with h | h
            · exact h.trans ha0_eq.symm
            · exfalso; exact hS_ne hp₁ hp₂ hp12 hzS hbS (mem_singleton.mp h)
          · rintro rfl; exact ⟨ha₀S, w₀, hw₀, hD₀ ▸ mem_insert_self _ {b₀}⟩
        have hBcard : (A_bp p₂ p₁).card = (W_bp p₁ p₂).card := by
          have hexB : ∀ w ∈ W_bp p₁ p₂, ∃ b, b ∈ (D M x w).erase a₀ := fun w hw => by
            rw [← Finset.Nonempty, ← card_pos, card_erase_of_mem (hallA w hw), hW_bp_card2 hw]; omega
          symm
          refine card_bij (fun w hw => Classical.choose (hexB w hw)) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hne_a, hD⟩ := mem_erase.mp (Classical.choose_spec (hexB w hw))
            obtain ⟨a, haS, b, hbS, hDw⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw
            have ha0_eq : a₀ = a := by
              rcases mem_insert.mp (hDw ▸ hallA w hw) with h | h
              · exact h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 ha₀S hbS (mem_singleton.mp h)
            have hcb : Classical.choose (hexB w hw) = b := by
              have hD' : Classical.choose (hexB w hw) ∈ ({a, b} : Finset V) := by rw [← hDw]; exact hD
              rcases mem_insert.mp hD' with h | h
              · exact (hne_a (h.trans ha0_eq.symm)).elim
              · exact mem_singleton.mp h
            exact mem_filter.mpr ⟨hcb ▸ hbS, w, hW_bp_symm p₂ p₁ ▸ hw, hD⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            obtain ⟨hne_a1, hD1⟩ := mem_erase.mp (Classical.choose_spec (hexB w₁ hw₁))
            obtain ⟨_, hD2⟩ := mem_erase.mp (Classical.choose_spec (hexB w₂ hw₂))
            exact hW_bp_uniq hp₁ hp₂ hp12 hw₁ hw₂ (hallA w₁ hw₁) hD1 (hallA w₂ hw₂) (heq ▸ hD2) hne_a1.symm
          · intro b hb
            obtain ⟨hbS, w, hw, hbw⟩ := mem_filter.mp hb
            have hw' : w ∈ W_bp p₁ p₂ := hW_bp_symm p₂ p₁ ▸ hw
            refine ⟨w, hw', ?_⟩
            obtain ⟨hne_a, hD⟩ := mem_erase.mp (Classical.choose_spec (hexB w hw'))
            obtain ⟨a, haS, b', hb'S, hDw⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw'
            have ha0_eq : a₀ = a := by
              rcases mem_insert.mp (hDw ▸ hallA w hw') with h | h
              · exact h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 ha₀S hb'S (mem_singleton.mp h)
            have hbb' : b = b' := by
              rcases mem_insert.mp (hDw ▸ hbw) with h | h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 haS hbS h.symm
              · exact mem_singleton.mp h
            have hD' : Classical.choose (hexB w hw') ∈ ({a, b'} : Finset V) := by rw [← hDw]; exact hD
            rcases mem_insert.mp hD' with h | h
            · exact (hne_a (h.trans ha0_eq.symm)).elim
            · exact (mem_singleton.mp h).trans hbb'.symm
        have hle3 : (W_bp p₁ p₂).card ≤ 3 := by
          rw [← hBcard]; exact (card_le_card (filter_subset _ _)).trans (hS_card hp₂).le
        exact ⟨by simp [hA1], hBcard, card_pos.mpr ⟨w₀, hw₀⟩, hle3⟩
      · -- Some w₁ ∈ W_bp p₁ p₂ does not contain a₀, so by type1 ALL w ∈ W_bp p₁ p₂ contain b₀!
        push Not at hallA
        obtain ⟨w₁, hw₁, ha₀_not⟩ := hallA
        obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw₁
        have hw01 : w₀ ≠ w₁ := fun h => ha₀_not (h ▸ (hD₀ ▸ mem_insert_self a₀ {b₀}))
        have ha01 : a₀ ≠ a₁ := fun h => ha₀_not (h ▸ (hD₁ ▸ mem_insert_self a₁ {b₁}))
        have hb01 : b₀ = b₁ := by
          have h := type1 (hW_bp_mem_N3 hw₀) (hW_bp_mem_N3 hw₁) hw01
            (hD₀ ▸ mem_insert_self a₀ {b₀}) (hD₀ ▸ mem_insert_of_mem (mem_singleton_self b₀))
            (hD₁ ▸ mem_insert_self a₁ {b₁}) (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
            (hS_ne hp₁ hp₂ hp12 ha₀S hb₀S)
            ((hS_par hp₁ ha₀S).trans (hS_par hp₁ ha₁S).symm)
            ((hS_par hp₂ hb₀S).trans (hS_par hp₂ hb₁S).symm)
          rcases h with h | h
          · exact (ha01 h).elim
          · exact h
        have hallB : ∀ w ∈ W_bp p₁ p₂, b₀ ∈ D M x w := by
          intro w hw
          obtain ⟨a, haS, b, hbS, hD⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw
          by_cases hww0 : w = w₀
          · exact hww0 ▸ (hD₀ ▸ mem_insert_of_mem (mem_singleton_self b₀))
          · by_cases hww1 : w = w₁
            · exact hww1 ▸ (hb01 ▸ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁)))
            · have h0 := type1 (hW_bp_mem_N3 hw₀) (hW_bp_mem_N3 hw) (Ne.symm hww0)
                (hD₀ ▸ mem_insert_self a₀ {b₀}) (hD₀ ▸ mem_insert_of_mem (mem_singleton_self b₀))
                (hD ▸ mem_insert_self a {b}) (hD ▸ mem_insert_of_mem (mem_singleton_self b))
                (hS_ne hp₁ hp₂ hp12 ha₀S hb₀S)
                ((hS_par hp₁ ha₀S).trans (hS_par hp₁ haS).symm)
                ((hS_par hp₂ hb₀S).trans (hS_par hp₂ hbS).symm)
              have h1 := type1 (hW_bp_mem_N3 hw₁) (hW_bp_mem_N3 hw) (Ne.symm hww1)
                (hD₁ ▸ mem_insert_self a₁ {b₁}) (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
                (hD ▸ mem_insert_self a {b}) (hD ▸ mem_insert_of_mem (mem_singleton_self b))
                (hS_ne hp₁ hp₂ hp12 ha₁S hb₁S)
                ((hS_par hp₁ ha₁S).trans (hS_par hp₁ haS).symm)
                ((hS_par hp₂ hb₁S).trans (hS_par hp₂ hbS).symm)
              rcases h0 with ha0a | hb0b
              · rcases h1 with ha1a | hb1b
                · exact (ha01 (ha0a.trans ha1a.symm)).elim
                · exact (hb01.trans hb1b) ▸ (hD ▸ mem_insert_of_mem (mem_singleton_self b))
              · exact hb0b ▸ (hD ▸ mem_insert_of_mem (mem_singleton_self b))
        right; right
        have hB1 : A_bp p₂ p₁ = {b₀} := by
          ext z; simp only [A_bp, mem_filter, mem_singleton]
          constructor
          · rintro ⟨hzS, w, hw, hzw⟩
            have hw' : w ∈ W_bp p₁ p₂ := hW_bp_symm p₂ p₁ ▸ hw
            obtain ⟨a, haS, b, hbS, hD⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw'
            have hb0_eq : b₀ = b := by
              rcases mem_insert.mp (hD ▸ hallB w hw') with h | h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 haS hb₀S h.symm
              · exact mem_singleton.mp h
            rcases mem_insert.mp (hD ▸ hzw) with h | h
            · exfalso; exact hS_ne hp₁ hp₂ hp12 haS hzS h.symm
            · exact (mem_singleton.mp h).trans hb0_eq.symm
          · rintro rfl; exact ⟨hb₀S, w₀, hW_bp_symm p₂ p₁ ▸ hw₀, hD₀ ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        have hAcard : (A_bp p₁ p₂).card = (W_bp p₁ p₂).card := by
          have hexA : ∀ w ∈ W_bp p₁ p₂, ∃ a, a ∈ (D M x w).erase b₀ := fun w hw => by
            rw [← Finset.Nonempty, ← card_pos, card_erase_of_mem (hallB w hw), hW_bp_card2 hw]; omega
          symm
          refine card_bij (fun w hw => Classical.choose (hexA w hw)) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hne_b, hD⟩ := mem_erase.mp (Classical.choose_spec (hexA w hw))
            obtain ⟨a, haS, b, hbS, hDw⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw
            have hb0_eq : b₀ = b := by
              rcases mem_insert.mp (hDw ▸ hallB w hw) with h | h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 haS hb₀S h.symm
              · exact mem_singleton.mp h
            have hca : Classical.choose (hexA w hw) = a := by
              have hD' : Classical.choose (hexA w hw) ∈ ({a, b} : Finset V) := by rw [← hDw]; exact hD
              rcases mem_insert.mp hD' with h | h
              · exact h
              · exact (hne_b ((mem_singleton.mp h).trans hb0_eq.symm)).elim
            exact mem_filter.mpr ⟨hca ▸ haS, w, hw, hD⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            obtain ⟨hne_b1, hD1⟩ := mem_erase.mp (Classical.choose_spec (hexA w₁ hw₁))
            obtain ⟨_, hD2⟩ := mem_erase.mp (Classical.choose_spec (hexA w₂ hw₂))
            exact hW_bp_uniq hp₁ hp₂ hp12 hw₁ hw₂ hD1 (hallB w₁ hw₁) (heq ▸ hD2) (hallB w₂ hw₂) hne_b1
          · intro a ha
            obtain ⟨haS, w, hw, haw⟩ := mem_filter.mp ha
            refine ⟨w, hw, ?_⟩
            obtain ⟨hne_b, hD⟩ := mem_erase.mp (Classical.choose_spec (hexA w hw))
            obtain ⟨a', ha'S, b, hbS, hDw⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw
            have hb0_eq : b₀ = b := by
              rcases mem_insert.mp (hDw ▸ hallB w hw) with h | h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 ha'S hb₀S h.symm
              · exact mem_singleton.mp h
            have haa' : a = a' := by
              rcases mem_insert.mp (hDw ▸ haw) with h | h
              · exact h
              · exfalso; exact hS_ne hp₁ hp₂ hp12 haS hbS (mem_singleton.mp h)
            have hD' : Classical.choose (hexA w hw) ∈ ({a', b} : Finset V) := by rw [← hDw]; exact hD
            rcases mem_insert.mp hD' with h | h
            · exact h.trans haa'.symm
            · exact (hne_b ((mem_singleton.mp h).trans hb0_eq.symm)).elim
        have hge2 : 2 ≤ (W_bp p₁ p₂).card := one_lt_card.mpr ⟨w₀, hw₀, w₁, hw₁, hw01⟩
        have hle3 : (W_bp p₁ p₂).card ≤ 3 := by
          rw [← hAcard]; exact (card_le_card (filter_subset _ _)).trans (hS_card hp₁).le
        exact ⟨by simp [hB1], hAcard, hge2, hle3⟩
  -- Singleton count of A_bp p₁ p₂: |(A_bp p₁ p₂).biUnion singles| = 3 * |A_bp p₁ p₂| - |W_bp p₁ p₂|
  have hA_bp_sing_card : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      ((A_bp p₁ p₂).biUnion singles).card + (W_bp p₁ p₂).card = 3 * (A_bp p₁ p₂).card := by
    intro p₁ p₂ hp₁ hp₂ hp12
    have hpd : ((A_bp p₁ p₂ : Finset V) : Set V).PairwiseDisjoint singles :=
      fun z₁ _ z₂ _ hne => hsing_disj hne
    rw [card_biUnion hpd]
    -- For every z ∈ A_bp p₁ p₂, W.filter (z ∈ D M x ·) = (W_bp p₁ p₂).filter (z ∈ D M x ·)
    have hW_eq : ∀ z ∈ A_bp p₁ p₂,
        (W.filter fun w => z ∈ D M x w) = (W_bp p₁ p₂).filter fun w => z ∈ D M x w := by
      intro z hz
      obtain ⟨hzS, w₁, hw₁, hzw₁⟩ := mem_filter.mp hz
      ext w; simp only [mem_filter]
      constructor
      · rintro ⟨hwW, hzw⟩
        refine ⟨?_, hzw⟩
        have hwNot3 : w ∉ W3 := by
          intro hw3
          have hne : w ≠ w₁ := fun h => by
            have := (mem_sdiff.mp (mem_filter.mp hw₁).1).2
            exact this (h ▸ hw3)
          exact disjoint_left.mp
            (disj_of_ge3 (mem_filter.mp hw3).1 (hW_bp_mem_N3 hw₁) hne (mem_filter.mp hw3).2
              (mem_filter.mp (hW_bp_mem_W hw₁)).2) hzw hzw₁
        have hpos : 0 < ((D M x w).erase z).card := by
          rw [card_erase_of_mem hzw]; have := (mem_filter.mp hwW).2; omega
        obtain ⟨z', hz'⟩ := card_pos.mp hpos
        obtain ⟨hz'ne, hz'D⟩ := mem_erase.mp hz'
        have hw3 := (mem_filter.mp hwW).1
        have hp' : par z' = p₂ := by
          obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw₁
          have hza : z = a₁ := by
            rcases mem_insert.mp (hD₁ ▸ hzw₁) with h | h
            · exact h
            · exfalso; exact hp12 ((hS_par hp₁ hzS).symm.trans ((mem_singleton.mp h) ▸ hS_par hp₂ hb₁S))
          have hb₁ne : b₁ ≠ z := fun h => hS_ne hp₁ hp₂ hp12 hzS hb₁S h.symm
          by_cases hww : w = w₁
          · rw [hww] at hz'D
            rcases mem_insert.mp (hD₁ ▸ hz'D) with h | h
            · exact (hz'ne (h.trans hza.symm)).elim
            · exact (mem_singleton.mp h) ▸ hS_par hp₂ hb₁S
          · exact (type2 hw3 (hW_bp_mem_N3 hw₁) hww hz'D hzw hzw₁
              (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁)) hz'ne hb₁ne).trans (hS_par hp₂ hb₁S)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwW, hwNot3⟩, ⟨z, hzS, hzw⟩,
          ⟨z', hp' ▸ hmem_S_par (mem_inter.mp hz'D).2, hz'D⟩⟩
      · rintro ⟨hw, hzw⟩; exact ⟨hW_bp_mem_W hw, hzw⟩
    -- Sum of (W_bp p₁ p₂).filter (z ∈ D M x ·) over z ∈ A_bp p₁ p₂ equals (W_bp p₁ p₂).card
    have hsumW : ∑ z ∈ A_bp p₁ p₂, ((W_bp p₁ p₂).filter fun w => z ∈ D M x w).card = (W_bp p₁ p₂).card := by
      have h1 : ∑ z ∈ A_bp p₁ p₂, ((W_bp p₁ p₂).filter fun w => z ∈ D M x w).card =
          ∑ w ∈ W_bp p₁ p₂, ((A_bp p₁ p₂).filter fun z => z ∈ D M x w).card := by
        simp_rw [card_filter]
        exact sum_comm
      rw [h1]
      have h2 : ∀ w ∈ W_bp p₁ p₂, ((A_bp p₁ p₂).filter fun z => z ∈ D M x w).card = 1 := by
        intro w hw
        obtain ⟨a, haS, b, hbS, hD⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw
        have heq : (A_bp p₁ p₂).filter (fun z => z ∈ D M x w) = {a} := by
          ext z; simp only [A_bp, mem_filter, mem_singleton]
          constructor
          · rintro ⟨⟨hzS, _⟩, hzw⟩
            rcases mem_insert.mp (hD ▸ hzw) with h | h
            · exact h
            · exfalso; exact hS_ne hp₁ hp₂ hp12 hzS hbS (mem_singleton.mp h)
          · rintro rfl
            exact ⟨⟨haS, w, hw, hD ▸ mem_insert_self _ {b}⟩, hD ▸ mem_insert_self _ {b}⟩
        rw [heq, card_singleton]
      rw [sum_const_nat h2, mul_one]
    have hsum3 : ∑ z ∈ A_bp p₁ p₂, ((singles z).card + (W.filter fun w => z ∈ D M x w).card) =
        3 * (A_bp p₁ p₂).card := by
      rw [sum_const_nat (fun z hz => hsing_card (hS_sub hp₁ (mem_filter.mp hz).1)), mul_comm]
    rw [sum_add_distrib] at hsum3
    have hcongr : ∑ z ∈ A_bp p₁ p₂, (W.filter fun w => z ∈ D M x w).card = (W_bp p₁ p₂).card := by
      rw [sum_congr rfl (fun z hz => by rw [hW_eq z hz]), hsumW]
    omega
  -- Dead lemma 2: Every singleton child of a star leaf (|A_bp p₁ p₂| ≥ 2) is dead
  have dead_of_star_leaf : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      2 ≤ (A_bp p₁ p₂).card → (A_bp p₁ p₂).biUnion singles ⊆ N3 M x \ evenReach M x := by
    intro p₁ p₂ hp₁ hp₂ hp12 hge2 u hu
    obtain ⟨z₁, hz₁A, huS⟩ := mem_biUnion.mp hu
    have hu3 := hsing_sub z₁ huS
    have huNotW := (mem_sdiff.mp (mem_filter.mp huS).1).2
    have hz₁u := (mem_filter.mp huS).2
    refine mem_sdiff.mpr ⟨hu3, fun huE => ?_⟩
    obtain ⟨v, hv3, huv⟩ := has_N3_adj_of_mem_evenReach_N3 tri no4 no5 x u huE hu3
    obtain ⟨zv, hzv⟩ := hD_nonempty hv3
    -- By star_of_W_bp and hge2, |A_bp p₂ p₁| = 1, so there is a unique center z_c ∈ S p₂
    obtain ⟨z₂, hz₂A, hz12⟩ : ∃ z₂ ∈ A_bp p₁ p₂, z₂ ≠ z₁ := by
      have hpos : 0 < ((A_bp p₁ p₂).erase z₁).card := by rw [card_erase_of_mem hz₁A]; omega
      obtain ⟨z₂, hz₂⟩ := card_pos.mp hpos
      exact ⟨z₂, (mem_erase.mp hz₂).2, (mem_erase.mp hz₂).1⟩
    obtain ⟨hz₁S, w₁, hw₁, hz₁w₁⟩ := mem_filter.mp hz₁A
    obtain ⟨hz₂S, w₂, hw₂, hz₂w₂⟩ := mem_filter.mp hz₂A
    obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw₁
    obtain ⟨a₂, ha₂S, b₂, hb₂S, hD₂⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw₂
    have hza1 : z₁ = a₁ := by
      rcases mem_insert.mp (hD₁ ▸ hz₁w₁) with h | h
      · exact h
      · exfalso; exact hS_ne hp₁ hp₂ hp12 hz₁S hb₁S (mem_singleton.mp h)
    have hza2 : z₂ = a₂ := by
      rcases mem_insert.mp (hD₂ ▸ hz₂w₂) with h | h
      · exact h
      · exfalso; exact hS_ne hp₁ hp₂ hp12 hz₂S hb₂S (mem_singleton.mp h)
    have hw12 : w₁ ≠ w₂ := fun h => by
      have : z₁ ∈ ({a₂, b₂} : Finset V) := hD₂ ▸ (h ▸ hz₁w₁)
      rcases mem_insert.mp this with h1 | h1
      · exact hz12 (hza2.trans h1.symm)
      · exact hS_ne hp₁ hp₂ hp12 hz₁S hb₂S (mem_singleton.mp h1)
    have hb12 : b₁ = b₂ := by
      have h := type1 (hW_bp_mem_N3 hw₁) (hW_bp_mem_N3 hw₂) hw12
        (hD₁ ▸ mem_insert_self a₁ {b₁}) (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
        (hD₂ ▸ mem_insert_self a₂ {b₂}) (hD₂ ▸ mem_insert_of_mem (mem_singleton_self b₂))
        (hS_ne hp₁ hp₂ hp12 ha₁S hb₁S)
        ((hS_par hp₁ ha₁S).trans (hS_par hp₁ ha₂S).symm)
        ((hS_par hp₂ hb₁S).trans (hS_par hp₂ hb₂S).symm)
      rcases h with h | h
      · exact (hz12 (hza2.trans (h.symm.trans hza1.symm))).elim
      · exact h
    have hu_ne_w1 : u ≠ w₁ := fun h => huNotW (h ▸ hW_bp_mem_W hw₁)
    have hpv_ne_p1 : par zv ≠ p₁ := by
      have := N3_adj_diff_branch hu3 hv3 huv hz₁u hzv
      rw [hS_par hp₁ hz₁S] at this; exact this.symm
    have hpv_eq_p2 : par zv = p₂ := by
      by_contra hpv2
      exact rule_C9_B (hW_bp_mem_N3 hw₁) hz₁w₁ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
        (hS_ne hp₁ hp₂ hp12 hz₁S hb₁S)
        hu3 hv3 huv hu_ne_w1 hz₁u hzv (hS_par hp₁ hz₁S ▸ hpv_ne_p1) (hS_par hp₂ hb₁S ▸ hpv2)
    have hzv_ne_b1 : zv ≠ b₁ := by
      intro h
      exact rule_C5 (hW_bp_mem_N3 hw₁) hz₁w₁ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
        (hS_ne hp₁ hp₂ hp12 hz₁S hb₁S)
        hu3 hv3 huv hz₁u (h ▸ hzv)
    exact rule_C9_A (hW_bp_mem_N3 hw₂) hz₂w₂ (hD₂ ▸ mem_insert_of_mem (mem_singleton_self b₂))
      (hS_ne hp₁ hp₂ hp12 hz₂S hb₂S)
      hu3 hv3 huv hz₁u hzv ((hS_par hp₁ hz₁S).trans (hS_par hp₁ hz₂S).symm) hz12.symm
      (hpv_eq_p2.trans (hS_par hp₂ hb₂S).symm) (hb12 ▸ hzv_ne_b1)
  -- Dead lemma 3: Singletons of A_bp p₁ p₂ are dead if every vertex of S p₂ is touched by W  W3
  have dead_of_full_partner : ∀ {p₁ p₂}, p₁ ∈ M.neighborFinset x → p₂ ∈ M.neighborFinset x → p₁ ≠ p₂ →
      (∀ z ∈ S p₂, ∃ w ∈ W \ W3, z ∈ D M x w) →
      (A_bp p₁ p₂).biUnion singles ⊆ N3 M x \ evenReach M x := by
    intro p₁ p₂ hp₁ hp₂ hp12 hfull u hu
    obtain ⟨z₁, hz₁A, huS⟩ := mem_biUnion.mp hu
    have hu3 := hsing_sub z₁ huS
    have huNotW := (mem_sdiff.mp (mem_filter.mp huS).1).2
    have hz₁u := (mem_filter.mp huS).2
    obtain ⟨hz₁S, w₁, hw₁, hz₁w₁⟩ := mem_filter.mp hz₁A
    obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hp₁ hp₂ hp12 hw₁
    have hza1 : z₁ = a₁ := by
      rcases mem_insert.mp (hD₁ ▸ hz₁w₁) with h | h
      · exact h
      · exfalso; exact hS_ne hp₁ hp₂ hp12 hz₁S hb₁S (mem_singleton.mp h)
    refine mem_sdiff.mpr ⟨hu3, fun huE => ?_⟩
    obtain ⟨v, hv3, huv⟩ := has_N3_adj_of_mem_evenReach_N3 tri no4 no5 x u huE hu3
    obtain ⟨zv, hzv⟩ := hD_nonempty hv3
    have hu_ne_w1 : u ≠ w₁ := fun h => huNotW (h ▸ hW_bp_mem_W hw₁)
    have hpar_all_v : ∀ {z}, z ∈ D M x v → par z = p₂ := by
      intro z hz
      have hne1 : par z ≠ p₁ := by
        have := N3_adj_diff_branch hu3 hv3 huv hz₁u hz
        rw [hS_par hp₁ hz₁S] at this; exact this.symm
      by_contra hne2
      exact rule_C9_B (hW_bp_mem_N3 hw₁) hz₁w₁ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
        (hS_ne hp₁ hp₂ hp12 hz₁S hb₁S)
        hu3 hv3 huv hu_ne_w1 hz₁u hz (hS_par hp₁ hz₁S ▸ hne1) (hS_par hp₂ hb₁S ▸ hne2)
    have hzvS : zv ∈ S p₂ := hpar_all_v hzv ▸ hmem_S_par (mem_inter.mp hzv).2
    have hzv_ne_b1 : zv ≠ b₁ := by
      intro h
      exact rule_C5 (hW_bp_mem_N3 hw₁) hz₁w₁ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
        (hS_ne hp₁ hp₂ hp12 hz₁S hb₁S)
        hu3 hv3 huv hz₁u (h ▸ hzv)
    obtain ⟨w', hw', hzvw'⟩ := hfull zv hzvS
    have hw'W := (mem_sdiff.mp hw').1
    have hw'3 := (mem_filter.mp hw'W).1
    have hpos : 0 < ((D M x w').erase zv).card := by
      rw [card_erase_of_mem hzvw']; have := (mem_filter.mp hw'W).2; omega
    obtain ⟨z', hz'⟩ := card_pos.mp hpos
    obtain ⟨hz'ne, hz'D⟩ := mem_erase.mp hz'
    have hp'_ne_p2 : par z' ≠ p₂ := by
      have := par_inj hw'3 hz'D hzvw' hz'ne
      rwa [hS_par hp₂ hzvS] at this
    have hv_ne_w' : v ≠ w' := fun h => hp'_ne_p2 (hpar_all_v (h ▸ hz'D))
    by_cases hp'1 : par z' = p₁
    · have hw1w' : w₁ ≠ w' := fun h => by
        have : zv ∈ ({a₁, b₁} : Finset V) := hD₁ ▸ (h ▸ hzvw')
        rcases mem_insert.mp this with h1 | h1
        · exact hS_ne hp₁ hp₂ hp12 ha₁S hzvS h1.symm
        · exact hzv_ne_b1 (mem_singleton.mp h1)
      have ht := type1 (hW_bp_mem_N3 hw₁) hw'3 hw1w'
        hz₁w₁ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁)) hz'D hzvw'
        (hS_ne hp₁ hp₂ hp12 hz₁S hb₁S)
        ((hS_par hp₁ hz₁S).trans hp'1.symm)
        ((hS_par hp₂ hb₁S).trans (hS_par hp₂ hzvS).symm)
      rcases ht with hz1z' | hb1zv
      · exact rule_C5 hw'3 (hz1z' ▸ hz'D) hzvw' (hz1z' ▸ hz'ne) hu3 hv3 huv hz₁u hzv
      · exact hzv_ne_b1 hb1zv.symm
    · exact rule_C9_B hw'3 hzvw' hz'D hz'ne.symm hv3 hu3 huv.symm hv_ne_w' hzv hz₁u
        (by rw [hS_par hp₁ hz₁S, hS_par hp₂ hzvS]; exact hp12)
        (by rw [hS_par hp₁ hz₁S]; exact Ne.symm hp'1)
  -- =========================================================================
  -- Now split on W3: Case 1 (|D(w₀)| = 4), Case 2 (|D(w₀)| = 3), Case 3 (W3 = ∅)
  -- =========================================================================
  by_cases hW3e : W3.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hW3e
    have hW3_eq : W3 = {w₀} := by
      ext w; simp only [mem_singleton]
      exact ⟨fun hw => card_le_one.mp hW3 w hw w₀ hw₀, fun h => h ▸ hw₀⟩
    have hw₀3 := (mem_filter.mp hw₀).1
    have hw₀_ge3 := (mem_filter.mp hw₀).2
    have hw₀_le4 := d_le_4 w₀ hw₀3
    have hd4_or_3 : (D M x w₀).card = 4 ∨ (D M x w₀).card = 3 := by omega
    rcases hd4_or_3 with hd4 | hd3
    · -- ========================= CASE 1: Quadruple (|D(w₀)| = 4) =========================
      have hP4 : (D M x w₀).image par = M.neighborFinset x := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro p hp; obtain ⟨z, hz, rfl⟩ := mem_image.mp hp; exact hpar_mem_N1 (mem_inter.mp hz).2
        · have hinj : Set.InjOn par (D M x w₀) := fun a ha b hb h => by
            by_contra hne; exact par_inj hw₀3 ha hb hne h
          rw [card_image_of_injOn hinj, hd4, card_neighborFinset_eq_degree, reg x]
      have hW_eq : W = {w₀} := by
        ext w; simp only [mem_singleton]
        constructor
        · intro hw
          by_contra hne
          have hw3 := (mem_filter.mp hw).1
          have hw2 := (mem_filter.mp hw).2
          have hdisj := disj_of_ge3 hw₀3 hw3 (Ne.symm hne) hw₀_ge3 hw2
          obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (D M x w).card)
          have hpa : par a ∈ (D M x w₀).image par := hP4 ▸ hpar_mem_N1 (mem_inter.mp ha).2
          have hpb : par b ∈ (D M x w₀).image par := hP4 ▸ hpar_mem_N1 (mem_inter.mp hb).2
          obtain ⟨a₀, ha₀, hpa0⟩ := mem_image.mp hpa
          obtain ⟨b₀, hb₀, hpb0⟩ := mem_image.mp hpb
          rcases type1 hw₀3 hw3 (Ne.symm hne) ha₀ hb₀ ha hb
            (fun h => par_inj hw3 ha hb hab (hpa0.symm.trans ((congrArg par h).trans hpb0)))
            hpa0 hpb0 with h | h
          · exact disjoint_left.mp hdisj ha₀ (h ▸ ha)
          · exact disjoint_left.mp hdisj hb₀ (h ▸ hb)
        · rintro rfl; exact mem_filter.mpr ⟨hw₀3, by omega⟩
      have hc6_12 : c6Ord M x = 12 := by rw [hc6_W, hW_eq, sum_singleton, hd4]
      -- Show EVERY u ∈ N3 M x is dead!
      have hall_dead : N3 M x ⊆ N3 M x \ evenReach M x := by
        intro u hu3
        refine mem_sdiff.mpr ⟨hu3, fun huE => ?_⟩
        obtain ⟨v, hv3, huv⟩ := has_N3_adj_of_mem_evenReach_N3 tri no4 no5 x u huE hu3
        -- w₀ has 0 neighbors in N3 M x because all 4 neighbors are in N2 M x
        have hno_w0 : ∀ t ∈ N3 M x, ¬ M.Adj w₀ t := by
          intro t ht hwt
          have hsub : D M x w₀ ⊆ M.neighborFinset w₀ := inter_subset_left
          have heq : D M x w₀ = M.neighborFinset w₀ :=
            eq_of_subset_of_card_le hsub (by rw [hd4, card_neighborFinset_eq_degree, reg w₀])
          have ht2 : t ∈ N2 M x := (mem_inter.mp (heq ▸ (M.mem_neighborFinset _ _).mpr hwt)).2
          exact disjoint_left.mp hN3N2 ht ht2
        have hu_ne_w0 : u ≠ w₀ := fun h => hno_w0 v hv3 (h ▸ huv)
        have hv_ne_w0 : v ≠ w₀ := fun h => hno_w0 u hu3 (h ▸ huv.symm)
        obtain ⟨zu, hzu⟩ := hD_nonempty hu3
        obtain ⟨zv, hzv⟩ := hD_nonempty hv3
        have hpu : par zu ∈ (D M x w₀).image par := hP4 ▸ hpar_mem_N1 (mem_inter.mp hzu).2
        have hpv : par zv ∈ (D M x w₀).image par := hP4 ▸ hpar_mem_N1 (mem_inter.mp hzv).2
        obtain ⟨z₁, hz₁, hp1⟩ := mem_image.mp hpu
        obtain ⟨z₂, hz₂, hp2⟩ := mem_image.mp hpv
        have hz12 : z₁ ≠ z₂ := fun h =>
          N3_adj_diff_branch hu3 hv3 huv hzu hzv (hp1.symm.trans ((congrArg par h).trans hp2))
        by_cases hzu1 : zu = z₁
        · have huS : u ∈ singles z₁ :=
            mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu3, by rw [hW_eq, mem_singleton]; exact hu_ne_w0⟩, hzu1 ▸ hzu⟩
          exact (mem_sdiff.mp (dead_of_triple_child hw₀ hz₁ huS)).2 huE
        · by_cases hzv2 : zv = z₂
          · have hvS : v ∈ singles z₂ :=
              mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv3, by rw [hW_eq, mem_singleton]; exact hv_ne_w0⟩, hzv2 ▸ hzv⟩
            have hvE : v ∈ evenReach M x := by
              -- u ∈ N3 M x and M.Adj u v gives a 4-walk x -> p -> z -> u -> v
              obtain ⟨z, hz2, zu', _⟩ := (mem_filter.mp hu3).2
              obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
              exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨p, z, u, xp, pz, zu', huv⟩⟩
            exact (mem_sdiff.mp (dead_of_triple_child hw₀ hz₂ hvS)).2 hvE
          · exact rule_C9_A hw₀3 hz₁ hz₂ hz12 hu3 hv3 huv hzu hzv hp1.symm hzu1 hp2.symm hzv2
      have hN3_ge := N3_card_lower reg no4 x
      have hcard_dead := card_le_card hall_dead
      omega
    · -- ========================= CASE 2: Triple (|D(w₀)| = 3) + pairs =========================
      have hinj0 : Set.InjOn par (D M x w₀) := fun a ha b hb h => by
        by_contra hne; exact par_inj hw₀3 ha hb hne h
      let P3 := (D M x w₀).image par
      have hP3_sub : P3 ⊆ M.neighborFinset x := fun p hp => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hp; exact hpar_mem_N1 (mem_inter.mp hz).2
      have hP3_card : P3.card = 3 := by rw [card_image_of_injOn hinj0, hd3]
      have hN1_card : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
      have hP0_card : (M.neighborFinset x \ P3).card = 1 := by
        rw [card_sdiff_of_subset hP3_sub, hN1_card, hP3_card]
      obtain ⟨p₀, hp₀_eq⟩ := card_eq_one.mp hP0_card
      have hp₀N1 : p₀ ∈ M.neighborFinset x := (mem_sdiff.mp (hp₀_eq ▸ mem_singleton_self p₀)).1
      have hp₀NotP3 : p₀ ∉ P3 := (mem_sdiff.mp (hp₀_eq ▸ mem_singleton_self p₀)).2
      obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, hP3_eq⟩ := card_eq_three.mp hP3_card
      have hp₁N1 : p₁ ∈ M.neighborFinset x := hP3_sub (hP3_eq ▸ by simp)
      have hp₂N1 : p₂ ∈ M.neighborFinset x := hP3_sub (hP3_eq ▸ by simp)
      have hp₃N1 : p₃ ∈ M.neighborFinset x := hP3_sub (hP3_eq ▸ by simp)
      have hp01 : p₀ ≠ p₁ := fun h => hp₀NotP3 (h ▸ hP3_eq ▸ by simp)
      have hp02 : p₀ ≠ p₂ := fun h => hp₀NotP3 (h ▸ hP3_eq ▸ by simp)
      have hp03 : p₀ ≠ p₃ := fun h => hp₀NotP3 (h ▸ hP3_eq ▸ by simp)
      have hN1_eq : M.neighborFinset x = {p₀, p₁, p₂, p₃} := by
        have h := sdiff_union_of_subset hP3_sub
        rw [hp₀_eq, hP3_eq, singleton_union] at h
        exact h.symm
      -- Every w ∈ W \ {w₀} lies in W_bp p₀ p₁ ∪ W_bp p₀ p₂ ∪ W_bp p₀ p₃
      have hW_split : W \ W3 = W_bp p₀ p₁ ∪ W_bp p₀ p₂ ∪ W_bp p₀ p₃ := by
        ext w; simp only [mem_union]
        constructor
        · intro hw
          have hwW := (mem_sdiff.mp hw).1
          have hwNot3 := (mem_sdiff.mp hw).2
          have hw3 := (mem_filter.mp hwW).1
          have hw2 := (mem_filter.mp hwW).2
          have hw_ne_w0 : w ≠ w₀ := fun h => hwNot3 (h ▸ hw₀)
          have hdisj := disj_of_ge3 hw₀3 hw3 hw_ne_w0.symm hw₀_ge3 hw2
          have hlt3 : (D M x w).card < 3 := by
            by_contra h; exact hwNot3 (mem_filter.mpr ⟨hw3, Nat.le_of_not_lt h⟩)
          obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (D M x w).card)
          have hpa_ne_pb : par a ≠ par b := par_inj hw3 ha hb hab
          -- Cannot have both par a ∈ P3 and par b ∈ P3 (else type1 with w₀ contradicts hdisj)
          have hnot_both : ¬ (par a ∈ P3 ∧ par b ∈ P3) := by
            rintro ⟨hpa, hpb⟩
            obtain ⟨a₀, ha₀, hpa0⟩ := mem_image.mp hpa
            obtain ⟨b₀, hb₀, hpb0⟩ := mem_image.mp hpb
            rcases type1 hw₀3 hw3 hw_ne_w0.symm ha₀ hb₀ ha hb
              (fun h => hpa_ne_pb (hpa0.symm.trans ((congrArg par h).trans hpb0)))
              hpa0 hpb0 with h | h
            · exact disjoint_left.mp hdisj ha₀ (h ▸ ha)
            · exact disjoint_left.mp hdisj hb₀ (h ▸ hb)
          have hpaN1 := hN1_eq ▸ hpar_mem_N1 (mem_inter.mp ha).2
          have hpbN1 := hN1_eq ▸ hpar_mem_N1 (mem_inter.mp hb).2
          have hmem_bp : ∀ {q}, q ∈ M.neighborFinset x →
              ((par a = p₀ ∧ par b = q) ∨ (par b = p₀ ∧ par a = q)) → w ∈ W_bp p₀ q := by
            intro q _ h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mem_filter.mpr ⟨hw, ⟨a, h1 ▸ hmem_S_par (mem_inter.mp ha).2, ha⟩,
                ⟨b, h2 ▸ hmem_S_par (mem_inter.mp hb).2, hb⟩⟩
            · exact mem_filter.mpr ⟨hw, ⟨b, h1 ▸ hmem_S_par (mem_inter.mp hb).2, hb⟩,
                ⟨a, h2 ▸ hmem_S_par (mem_inter.mp ha).2, ha⟩⟩
          simp only [mem_insert, mem_singleton] at hpaN1 hpbN1
          rcases hpaN1 with hpa | hpa | hpa | hpa <;> rcases hpbN1 with hpb | hpb | hpb | hpb
          · exact (hpa_ne_pb (hpa.trans hpb.symm)).elim
          · exact Or.inl (Or.inl (hmem_bp hp₁N1 (Or.inl ⟨hpa, hpb⟩)))
          · exact Or.inl (Or.inr (hmem_bp hp₂N1 (Or.inl ⟨hpa, hpb⟩)))
          · exact Or.inr (hmem_bp hp₃N1 (Or.inl ⟨hpa, hpb⟩))
          · exact Or.inl (Or.inl (hmem_bp hp₁N1 (Or.inr ⟨hpb, hpa⟩)))
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact Or.inl (Or.inr (hmem_bp hp₂N1 (Or.inr ⟨hpb, hpa⟩)))
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact Or.inr (hmem_bp hp₃N1 (Or.inr ⟨hpb, hpa⟩))
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
          · exact (hnot_both ⟨hpa ▸ hP3_eq ▸ by simp, hpb ▸ hP3_eq ▸ by simp⟩).elim
        · rintro ((h | h) | h) <;> exact (mem_filter.mp h).1
      -- Pairwise disjointness of W_bp p₀ p_i
      have hW_bp_disj : ∀ {q₁ q₂}, q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x →
          q₁ ≠ p₀ → q₂ ≠ p₀ → q₁ ≠ q₂ → Disjoint (W_bp p₀ q₁) (W_bp p₀ q₂) := by
        intro q₁ q₂ hq₁ hq₂ hq10 hq20 hq12
        refine disjoint_left.mpr fun w hw₁ hw₂ => ?_
        obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hp₀N1 hq₁ hq10.symm hw₁
        obtain ⟨a₂, ha₂S, b₂, hb₂S, hD₂⟩ := hW_bp_D_eq hp₀N1 hq₂ hq20.symm hw₂
        have hb₁_mem : b₁ ∈ ({a₂, b₂} : Finset V) := hD₂ ▸ (hD₁ ▸ mem_insert_of_mem (mem_singleton_self b₁))
        rcases mem_insert.mp hb₁_mem with h | h
        · exact hq10 ((hS_par hq₁ hb₁S).symm.trans (h ▸ hS_par hp₀N1 ha₂S))
        · exact hq12 ((hS_par hq₁ hb₁S).symm.trans ((mem_singleton.mp h) ▸ hS_par hq₂ hb₂S))
      -- Every w ∈ W \ W3 is DEAD in Case 2!
      have hW_dead_c2 : W \ W3 ⊆ N3 M x \ evenReach M x := by
        intro w hw
        have hwW := (mem_sdiff.mp hw).1
        have hw3 := (mem_filter.mp hwW).1
        refine mem_sdiff.mpr ⟨hw3, fun hwE => ?_⟩
        obtain ⟨v, hv3, hwv⟩ := has_N3_adj_of_mem_evenReach_N3 tri no4 no5 x w hwE hw3
        obtain ⟨zv, hzv⟩ := hD_nonempty hv3
        -- w ∈ W_bp p₀ q for some q ∈ P3
        have hmem_u : w ∈ W_bp p₀ p₁ ∪ W_bp p₀ p₂ ∪ W_bp p₀ p₃ := hW_split ▸ hw
        have hq_ex : ∃ q ∈ P3, w ∈ W_bp p₀ q := by
          rcases mem_union.mp hmem_u with h | h
          · rcases mem_union.mp h with h | h
            · exact ⟨p₁, hP3_eq ▸ by simp, h⟩
            · exact ⟨p₂, hP3_eq ▸ by simp, h⟩
          · exact ⟨p₃, hP3_eq ▸ by simp, h⟩
        obtain ⟨q, hqP3, hwq⟩ := hq_ex
        have hqN1 := hP3_sub hqP3
        have hq0 : q ≠ p₀ := fun h => hp₀NotP3 (h ▸ hqP3)
        obtain ⟨a, haS, b, hbS, hDw⟩ := hW_bp_D_eq hp₀N1 hqN1 hq0.symm hwq
        have hpv0 : par zv ≠ p₀ := by
          have := N3_adj_diff_branch hw3 hv3 hwv (hDw ▸ mem_insert_self a {b}) hzv
          rw [hS_par hp₀N1 haS] at this; exact this.symm
        have hpvq : par zv ≠ q := by
          have := N3_adj_diff_branch hw3 hv3 hwv (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) hzv
          rw [hS_par hqN1 hbS] at this; exact this.symm
        have hpvP3 : par zv ∈ P3 := by
          have h1 := hN1_eq ▸ hpar_mem_N1 (mem_inter.mp hzv).2
          simp only [mem_insert, mem_singleton] at h1
          rcases h1 with h | h | h | h
          · exact (hpv0 h).elim
          · exact h ▸ hP3_eq ▸ by simp
          · exact h ▸ hP3_eq ▸ by simp
          · exact h ▸ hP3_eq ▸ by simp
        obtain ⟨zq, hzq0, hpzq⟩ := mem_image.mp hqP3
        obtain ⟨zp, hzp0, hpzp⟩ := mem_image.mp hpvP3
        have hzqp : zq ≠ zp := fun h => hpvq (hpzp.symm.trans ((congrArg par h).symm.trans hpzq))
        have hb_ne_zq : b ≠ zq := by
          intro h
          have hne : w ≠ w₀ := fun e => (mem_sdiff.mp hw).2 (e ▸ hw₀)
          exact disjoint_left.mp (disj_of_ge3 hw₀3 hw3 hne.symm hw₀_ge3 (mem_filter.mp hwW).2)
            hzq0 (h ▸ (hDw ▸ mem_insert_of_mem (mem_singleton_self b)))
        by_cases hzv_eq : zv = zp
        · -- If zv = zp, v ≠ w₀ (since q ∈ D(w) ∩ D(w₀)), so v is a singleton of zp -> dead!
          have hv_ne_w0 : v ≠ w₀ := fun h =>
            N3_adj_diff_branch hw3 hv3 hwv (hDw ▸ mem_insert_of_mem (mem_singleton_self b))
              (h ▸ hzq0) ((hS_par hqN1 hbS).trans hpzq.symm)
          have hvNotW : v ∉ W := by
            intro hvW
            exact disjoint_left.mp (disj_of_ge3 hw₀3 hv3 hv_ne_w0.symm hw₀_ge3 (mem_filter.mp hvW).2)
              hzp0 (hzv_eq ▸ hzv)
          have hvS : v ∈ singles zp := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv3, hvNotW⟩, hzv_eq ▸ hzv⟩
          have hvE : v ∈ evenReach M x := by
            obtain ⟨z, hz2, zw', _⟩ := (mem_filter.mp hw3).2
            obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
            exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨p, z, w, xp, pz, zw', hwv⟩⟩
          exact (mem_sdiff.mp (dead_of_triple_child hw₀ hzp0 hvS)).2 hvE
        · exact rule_C9_A hw₀3 hzq0 hzp0 hzqp hw3 hv3 hwv
            (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) hzv
            ((hS_par hqN1 hbS).trans hpzq.symm) hb_ne_zq hpzp.symm hzv_eq
      -- Bound |A_bp p_i p₀| ≤ 2 (since A_bp p_i p₀ ⊆ S p_i \ D(w₀))
      have hAb_le2 : ∀ {q}, q ∈ P3 → (A_bp q p₀).card ≤ 2 := by
        intro q hqP3
        obtain ⟨zq, hzq0, hpzq⟩ := mem_image.mp hqP3
        have hqN1 := hP3_sub hqP3
        have hzqS : zq ∈ S q := hpzq ▸ hmem_S_par (mem_inter.mp hzq0).2
        have hsub : A_bp q p₀ ⊆ (S q).erase zq := by
          intro z hz
          refine mem_erase.mpr ⟨?_, (mem_filter.mp hz).1⟩
          rintro rfl
          obtain ⟨w, hw, hzw⟩ := (mem_filter.mp hz).2
          have hne : w ≠ w₀ := fun e => (mem_sdiff.mp (mem_filter.mp hw).1).2 (e ▸ hw₀)
          exact disjoint_left.mp (disj_of_ge3 hw₀3 (hW_bp_mem_N3 hw) hne.symm hw₀_ge3
            (mem_filter.mp (hW_bp_mem_W hw)).2) hzq0 hzw
        calc (A_bp q p₀).card ≤ ((S q).erase zq).card := card_le_card hsub
          _ = 2 := by rw [card_erase_of_mem hzqS, hS_card hqN1]
      -- Get Fin 5 star codes s1, s2, s3 for (p₀, p₁), (p₀, p₂), (p₀, p₃)
      have get_s : ∀ {q}, q ∈ P3 → q ≠ p₀ →
          ∃ s : Fin 5, c2Star s = ((A_bp p₀ q).card, (A_bp q p₀).card, (W_bp p₀ q).card) := by
        intro q hqP3 hq0
        have hst := star_of_W_bp hp₀N1 (hP3_sub hqP3) hq0.symm
        have hle := hAb_le2 hqP3
        apply star_code_c2
        rcases hst with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h1, h2, h3, by omega⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
      obtain ⟨s1, hs1⟩ := get_s (hP3_eq ▸ by simp) hp01.symm
      obtain ⟨s2, hs2⟩ := get_s (hP3_eq ▸ by simp) hp02.symm
      obtain ⟨s3, hs3⟩ := get_s (hP3_eq ▸ by simp) hp03.symm
      -- u0 = |A_bp p₀ p₁| + |A_bp p₀ p₂| + |A_bp p₀ p₃| ≤ 3
      have hd012 := hA_bp_disj hp₀N1 hp₁N1 hp₂N1 hp01.symm hp02.symm hp12
      have hd013 := hA_bp_disj hp₀N1 hp₁N1 hp₃N1 hp01.symm hp03.symm hp13
      have hd023 := hA_bp_disj hp₀N1 hp₂N1 hp₃N1 hp02.symm hp03.symm hp23
      have hu0_union : (A_bp p₀ p₁ ∪ A_bp p₀ p₂ ∪ A_bp p₀ p₃).card =
          (A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd013, hd023⟩),
            card_union_of_disjoint hd012]
      have hu0_sub : A_bp p₀ p₁ ∪ A_bp p₀ p₂ ∪ A_bp p₀ p₃ ⊆ S p₀ :=
        union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      have hu0_le : (A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card ≤ 3 := by
        rw [← hu0_union]; exact (card_le_card hu0_sub).trans (hS_card hp₀N1).le
      have hfull_p0 : (A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card = 3 →
          ∀ z ∈ S p₀, ∃ w ∈ W \ W3, z ∈ D M x w := by
        intro heq z hz
        have hEq : A_bp p₀ p₁ ∪ A_bp p₀ p₂ ∪ A_bp p₀ p₃ = S p₀ :=
          eq_of_subset_of_card_le hu0_sub (by rw [hS_card hp₀N1, hu0_union, heq])
        have hz' := hEq ▸ hz
        rcases mem_union.mp hz' with h | h
        · rcases mem_union.mp h with h | h
          · obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h).2; exact ⟨w, (mem_filter.mp hw).1, hzw⟩
          · obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h).2; exact ⟨w, (mem_filter.mp hw).1, hzw⟩
        · obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h).2; exact ⟨w, (mem_filter.mp hw).1, hzw⟩
      -- Compute c6Ord M x = 6 + 2 * k
      have hW_card_split : (W \ W3).card =
          (W_bp p₀ p₁).card + (W_bp p₀ p₂).card + (W_bp p₀ p₃).card := by
        rw [hW_split,
            card_union_of_disjoint (disjoint_union_left.mpr ⟨hW_bp_disj hp₁N1 hp₃N1 hp01.symm hp03.symm hp13,
              hW_bp_disj hp₂N1 hp₃N1 hp02.symm hp03.symm hp23⟩),
            card_union_of_disjoint (hW_bp_disj hp₁N1 hp₂N1 hp01.symm hp02.symm hp12)]
      have hc6_eq : c6Ord M x = 6 + 2 * ((W_bp p₀ p₁).card + (W_bp p₀ p₂).card + (W_bp p₀ p₃).card) := by
        rw [hc6_W, ← sum_sdiff (show W3 ⊆ W from fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, by have := (mem_filter.mp hw).2; omega⟩)]
        rw [hW3_eq, sum_singleton, hd3]
        have h2 : ∀ w ∈ W \ W3, (D M x w).card * ((D M x w).card - 1) = 2 := by
          intro w hw
          have hw3 := (mem_filter.mp (mem_sdiff.mp hw).1).1
          have hge := (mem_filter.mp (mem_sdiff.mp hw).1).2
          have hlt : (D M x w).card < 3 := by
            by_contra h; exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hw3, Nat.le_of_not_lt h⟩)
          have : (D M x w).card = 2 := by omega
          rw [this]
        rw [← hW3_eq, sum_const_nat h2, hW_card_split]; ring
      -- Collect pairwise disjoint dead sets in N3 M x \ evenReach M x!
      let u0 := (A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card
      let Zdead : Finset V :=
        D M x w₀ ∪
        (if (A_bp p₁ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₁ p₀ else ∅) ∪
        (if (A_bp p₀ p₁).card ≥ 2 then A_bp p₀ p₁ else ∅) ∪
        (if (A_bp p₂ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₂ p₀ else ∅) ∪
        (if (A_bp p₀ p₂).card ≥ 2 then A_bp p₀ p₂ else ∅) ∪
        (if (A_bp p₃ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₃ p₀ else ∅) ∪
        (if (A_bp p₀ p₃).card ≥ 2 then A_bp p₀ p₃ else ∅)
      -- Each piece of Zdead.biUnion singles is dead, and Zdead.biUnion singles is disjoint from W \ W3
      have hZ_dead : Zdead.biUnion singles ⊆ N3 M x \ evenReach M x := by
        intro u hu
        obtain ⟨z, hz, huS⟩ := mem_biUnion.mp hu
        have hmem_piece : ∀ {q}, q ∈ M.neighborFinset x → q ≠ p₀ →
            ((z ∈ if (A_bp q p₀).card ≥ 2 ∨ u0 = 3 then A_bp q p₀ else ∅) → u ∈ N3 M x \ evenReach M x) ∧
            ((z ∈ if (A_bp p₀ q).card ≥ 2 then A_bp p₀ q else ∅) → u ∈ N3 M x \ evenReach M x) := by
          intro q hq hq0
          constructor
          · intro h; split_ifs at h with hc
            · rcases hc with h2 | h3
              · exact dead_of_star_leaf hq hp₀N1 hq0 h2 (mem_biUnion.mpr ⟨z, h, huS⟩)
              · exact dead_of_full_partner hq hp₀N1 hq0 (hfull_p0 h3) (mem_biUnion.mpr ⟨z, h, huS⟩)
            · exact (notMem_empty z h).elim
          · intro h; split_ifs at h with hc
            · exact dead_of_star_leaf hp₀N1 hq hq0.symm hc (mem_biUnion.mpr ⟨z, h, huS⟩)
            · exact (notMem_empty z h).elim
        simp only [Zdead, mem_union] at hz
        rcases hz with (((((hz | hz) | hz) | hz) | hz) | hz) | hz
        · exact dead_of_triple_child hw₀ hz huS
        · exact (hmem_piece hp₁N1 hp01.symm).1 hz
        · exact (hmem_piece hp₁N1 hp01.symm).2 hz
        · exact (hmem_piece hp₂N1 hp02.symm).1 hz
        · exact (hmem_piece hp₂N1 hp02.symm).2 hz
        · exact (hmem_piece hp₃N1 hp03.symm).1 hz
        · exact (hmem_piece hp₃N1 hp03.symm).2 hz
      have hdisj_ZW : Disjoint (Zdead.biUnion singles) (W \ W3) :=
        disjoint_left.mpr fun u hu hw => by
          obtain ⟨z, _, huz⟩ := mem_biUnion.mp hu
          exact disjoint_left.mp (hsing_disj_W z) huz (mem_sdiff.mp hw).1
      -- Disjointness of the 7 pieces of Zdead
      have hDw0_disj_A : ∀ {q₁ q₂}, Disjoint (D M x w₀) (A_bp q₁ q₂) := fun {q₁ q₂} =>
        disjoint_left.mpr fun z hz0 hzA => by
          obtain ⟨w, hw, hzw⟩ := (mem_filter.mp hzA).2
          have hne : w ≠ w₀ := fun e => (mem_sdiff.mp (mem_filter.mp hw).1).2 (e ▸ hw₀)
          exact disjoint_left.mp (disj_of_ge3 hw₀3 (hW_bp_mem_N3 hw) hne.symm hw₀_ge3
            (mem_filter.mp (hW_bp_mem_W hw)).2) hz0 hzw
      have hS_disj_A : ∀ {a b c d}, a ∈ M.neighborFinset x → c ∈ M.neighborFinset x → a ≠ c →
          Disjoint (A_bp a b) (A_bp c d) := fun ha hc hne =>
        Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hS_disj ha hc hne)
      have hite_disj : ∀ {A B : Finset V} {P : Prop} [Decidable P],
          Disjoint A B → Disjoint A (if P then B else ∅) := fun h => by split_ifs <;> simp [h]
      have hite_disj_l : ∀ {A B : Finset V} {P : Prop} [Decidable P],
          Disjoint A B → Disjoint (if P then A else ∅) B := fun h => by split_ifs <;> simp [h]
      have hDw0_sing : ((D M x w₀).biUnion singles).card = 6 := by
        rw [card_biUnion (fun z₁ _ z₂ _ h => hsing_disj h)]
        have h2 : ∀ z ∈ D M x w₀, (singles z).card = 2 := by
          intro z hz
          have h3 := hsing_card (mem_inter.mp hz).2
          have hW1 : W.filter (fun w => z ∈ D M x w) = {w₀} := by
            ext w; simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hwW, hzw⟩
              by_contra hne
              exact disjoint_left.mp (disj_of_ge3 hw₀3 (mem_filter.mp hwW).1 (Ne.symm hne) hw₀_ge3
                (mem_filter.mp hwW).2) hz hzw
            · rintro rfl; exact ⟨mem_filter.mpr ⟨hw₀3, by omega⟩, hz⟩
          rw [hW1, card_singleton] at h3; omega
        rw [sum_const_nat h2, hd3]
      have hpiece_card : ∀ {q₁ q₂ : V} {P : Prop} [Decidable P],
          q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₁ ≠ q₂ →
          ((if P then A_bp q₁ q₂ else ∅).biUnion singles).card =
            if P then 3 * (A_bp q₁ q₂).card - (W_bp q₁ q₂).card else 0 := by
        intro q₁ q₂ P _ hq₁ hq₂ hne
        split_ifs
        · have := hA_bp_sing_card hq₁ hq₂ hne; omega
        · simp
      have hZ_card : (Zdead.biUnion singles).card =
          6 +
          (if (A_bp p₁ p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp p₁ p₀).card - (W_bp p₀ p₁).card else 0) +
          (if (A_bp p₀ p₁).card ≥ 2 then 3 * (A_bp p₀ p₁).card - (W_bp p₀ p₁).card else 0) +
          (if (A_bp p₂ p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp p₂ p₀).card - (W_bp p₀ p₂).card else 0) +
          (if (A_bp p₀ p₂).card ≥ 2 then 3 * (A_bp p₀ p₂).card - (W_bp p₀ p₂).card else 0) +
          (if (A_bp p₃ p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp p₃ p₀).card - (W_bp p₀ p₃).card else 0) +
          (if (A_bp p₀ p₃).card ≥ 2 then 3 * (A_bp p₀ p₃).card - (W_bp p₀ p₃).card else 0) := by
        have hbiU : ∀ {X Y : Finset V}, Disjoint X Y →
            ((X ∪ Y).biUnion singles).card = (X.biUnion singles).card + (Y.biUnion singles).card := by
          intro X Y hXY
          rw [union_biUnion, card_union_of_disjoint]
          exact disjoint_left.mpr fun u huX huY => by
            obtain ⟨a, ha, hua⟩ := mem_biUnion.mp huX
            obtain ⟨b, hb, hub⟩ := mem_biUnion.mp huY
            exact Finset.disjoint_left.mp (hsing_disj (fun (h : a = b) => Finset.disjoint_left.mp hXY ha (h ▸ hb))) hua hub
        simp only [Zdead]
        rw [hbiU (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨⟨hite_disj hDw0_disj_A,
              hite_disj (hite_disj_l (hS_disj_A hp₁N1 hp₀N1 hp01.symm))⟩,
              hite_disj (hite_disj_l hd013)⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₂N1 hp₀N1 hp02.symm))⟩,
              hite_disj (hite_disj_l hd023)⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₃N1 hp₀N1 hp03.symm))⟩),
            hbiU (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨hite_disj hDw0_disj_A,
              hite_disj (hite_disj_l (hS_disj_A hp₁N1 hp₃N1 hp13))⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₀N1 hp₃N1 hp03))⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₂N1 hp₃N1 hp23))⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₀N1 hp₃N1 hp03))⟩),
            hbiU (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hite_disj hDw0_disj_A,
              hite_disj (hite_disj_l (hS_disj_A hp₁N1 hp₀N1 hp01.symm))⟩,
              hite_disj (hite_disj_l hd012)⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₂N1 hp₀N1 hp02.symm))⟩),
            hbiU (by simp only [Finset.disjoint_union_left]; exact ⟨⟨hite_disj hDw0_disj_A,
              hite_disj (hite_disj_l (hS_disj_A hp₁N1 hp₂N1 hp12))⟩,
              hite_disj (hite_disj_l (hS_disj_A hp₀N1 hp₂N1 hp02))⟩),
            hbiU (by simp only [Finset.disjoint_union_left]; exact ⟨hite_disj hDw0_disj_A,
              hite_disj (hite_disj_l (hS_disj_A hp₁N1 hp₀N1 hp01.symm))⟩),
            hbiU (hite_disj hDw0_disj_A),
            hDw0_sing,
            hpiece_card hp₁N1 hp₀N1 hp01.symm, hpiece_card hp₀N1 hp₁N1 hp01,
            hpiece_card hp₂N1 hp₀N1 hp02.symm, hpiece_card hp₀N1 hp₂N1 hp02,
            hpiece_card hp₃N1 hp₀N1 hp03.symm, hpiece_card hp₀N1 hp₃N1 hp03,
            hW_bp_symm p₁ p₀, hW_bp_symm p₂ p₀, hW_bp_symm p₃ p₀]
      have hdead_ge : (Zdead.biUnion singles).card + (W \ W3).card ≤ (N3 M x \ evenReach M x).card := by
        rw [← card_union_of_disjoint hdisj_ZW]
        exact card_le_card (union_subset hZ_dead hW_dead_c2)
      -- Apply case2_arith!
      have harith := case2_arith s1 s2 s3
      unfold c2Ok at harith
      rw [hs1, hs2, hs3] at harith
      dsimp only at harith
      have hu0_not_gt : ¬ ((A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card > 3) := by omega
      simp only [hu0_not_gt, ↓reduceIte, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at harith
      -- Notice when sz = 0, c0 = 0 and cb = 0 so 3*cb - sz = 0 and 3*c0 - sz = 0
      have h0_eq : ∀ {q}, q ∈ P3 → q ≠ p₀ →
          (if (W_bp p₀ q).card = 0 then 0
           else (if (A_bp q p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp q p₀).card - (W_bp p₀ q).card else 0) +
                (if (A_bp p₀ q).card ≥ 2 then 3 * (A_bp p₀ q).card - (W_bp p₀ q).card else 0)) ≤
          (if (A_bp q p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp q p₀).card - (W_bp p₀ q).card else 0) +
          (if (A_bp p₀ q).card ≥ 2 then 3 * (A_bp p₀ q).card - (W_bp p₀ q).card else 0) := by
        intro q _ _; split_ifs <;> omega
      have h01 := h0_eq (hP3_eq ▸ by simp) hp01.symm
      have h02 := h0_eq (hP3_eq ▸ by simp) hp02.symm
      have h03 := h0_eq (hP3_eq ▸ by simp) hp03.symm
      rw [hc6_eq]
      dsimp only [u0] at hZ_card h01 h02 h03
      rw [hZ_card, hW_card_split] at hdead_ge
      linarith
  · -- ========================= CASE 3: Pairs only (W3 = ∅) =========================
    have hW3_empty : W3 = ∅ := not_nonempty_iff_eq_empty.mp hW3e
    have hW_sdiff : W \ W3 = W := by rw [hW3_empty, sdiff_empty]
    have hN1_card : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
    obtain ⟨p₀, p₁, p₂, p₃, hp01, hp02, hp03, hp12, hp13, hp23, hN1_eq⟩ := card_eq_four.mp hN1_card
    have hp₀N1 : p₀ ∈ M.neighborFinset x := hN1_eq ▸ by simp
    have hp₁N1 : p₁ ∈ M.neighborFinset x := hN1_eq ▸ by simp
    have hp₂N1 : p₂ ∈ M.neighborFinset x := hN1_eq ▸ by simp
    have hp₃N1 : p₃ ∈ M.neighborFinset x := hN1_eq ▸ by simp
    -- Every w ∈ W lies in one of the 6 W_bp sets
    have hW_split : W = W_bp p₀ p₁ ∪ W_bp p₀ p₂ ∪ W_bp p₀ p₃ ∪ W_bp p₁ p₂ ∪ W_bp p₁ p₃ ∪ W_bp p₂ p₃ := by
      ext w; simp only [mem_union]
      constructor
      · intro hwW
        have hw : w ∈ W \ W3 := hW_sdiff.symm ▸ hwW
        have hw3 := (mem_filter.mp hwW).1
        have hw2 := (mem_filter.mp hwW).2
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (D M x w).card)
        have hpa_ne_pb : par a ≠ par b := par_inj hw3 ha hb hab
        have hpaN1 := hN1_eq ▸ hpar_mem_N1 (mem_inter.mp ha).2
        have hpbN1 := hN1_eq ▸ hpar_mem_N1 (mem_inter.mp hb).2
        have hmk : ∀ {q₁ q₂}, ((par a = q₁ ∧ par b = q₂) ∨ (par b = q₁ ∧ par a = q₂)) → w ∈ W_bp q₁ q₂ := by
          intro q₁ q₂ h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mem_filter.mpr ⟨hw, ⟨a, h1 ▸ hmem_S_par (mem_inter.mp ha).2, ha⟩,
              ⟨b, h2 ▸ hmem_S_par (mem_inter.mp hb).2, hb⟩⟩
          · exact mem_filter.mpr ⟨hw, ⟨b, h1 ▸ hmem_S_par (mem_inter.mp hb).2, hb⟩,
              ⟨a, h2 ▸ hmem_S_par (mem_inter.mp ha).2, ha⟩⟩
        simp only [mem_insert, mem_singleton] at hpaN1 hpbN1
        rcases hpaN1 with hpa | hpa | hpa | hpa <;> rcases hpbN1 with hpb | hpb | hpb | hpb
        · exact (hpa_ne_pb (hpa.trans hpb.symm)).elim
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hmk (Or.inl ⟨hpa, hpb⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmk (Or.inl ⟨hpa, hpb⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (hmk (Or.inl ⟨hpa, hpb⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hmk (Or.inr ⟨hpb, hpa⟩))))))
        · exact (hpa_ne_pb (hpa.trans hpb.symm)).elim
        · exact Or.inl (Or.inl (Or.inr (hmk (Or.inl ⟨hpa, hpb⟩))))
        · exact Or.inl (Or.inr (hmk (Or.inl ⟨hpa, hpb⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmk (Or.inr ⟨hpb, hpa⟩))))))
        · exact Or.inl (Or.inl (Or.inr (hmk (Or.inr ⟨hpb, hpa⟩))))
        · exact (hpa_ne_pb (hpa.trans hpb.symm)).elim
        · exact Or.inr (hmk (Or.inl ⟨hpa, hpb⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (hmk (Or.inr ⟨hpb, hpa⟩)))))
        · exact Or.inl (Or.inr (hmk (Or.inr ⟨hpb, hpa⟩)))
        · exact Or.inr (hmk (Or.inr ⟨hpb, hpa⟩))
        · exact (hpa_ne_pb (hpa.trans hpb.symm)).elim
      · rintro (((((h | h) | h) | h) | h) | h) <;> exact hW_bp_mem_W h
    -- General disjointness of W_bp q₁ q₂ and W_bp q₃ q₄ when {q₁, q₂} ≠ {q₃, q₄}
    have hW_bp_disj_gen : ∀ {q₁ q₂ q₃ q₄},
        q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₃ ∈ M.neighborFinset x → q₄ ∈ M.neighborFinset x →
        q₁ ≠ q₂ → q₃ ≠ q₄ → ({q₁, q₂} : Finset V) ≠ {q₃, q₄} →
        Disjoint (W_bp q₁ q₂) (W_bp q₃ q₄) := by
      intro q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ h12 h34 hne
      refine disjoint_left.mpr fun w hw1 hw2 => hne ?_
      obtain ⟨a₁, ha₁S, b₁, hb₁S, hD₁⟩ := hW_bp_D_eq hq₁ hq₂ h12 hw1
      obtain ⟨a₂, ha₂S, b₂, hb₂S, hD₂⟩ := hW_bp_D_eq hq₃ hq₄ h34 hw2
      have h1 : (D M x w).image par = {q₁, q₂} := by
        rw [hD₁, image_insert, image_singleton, hS_par hq₁ ha₁S, hS_par hq₂ hb₁S]
      have h2 : (D M x w).image par = {q₃, q₄} := by
        rw [hD₂, image_insert, image_singleton, hS_par hq₃ ha₂S, hS_par hq₄ hb₂S]
      exact h1.symm.trans h2
    -- Compute c6Ord M x = 2 * k
    have hW_card : W.card = (W_bp p₀ p₁).card + (W_bp p₀ p₂).card + (W_bp p₀ p₃).card +
        (W_bp p₁ p₂).card + (W_bp p₁ p₃).card + (W_bp p₂ p₃).card := by
      have hne_pair : ∀ {a b c d : V}, (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → ({a, b} : Finset V) ≠ {c, d} := by
        intro a b c d h heq
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : a ∈ ({c, d} : Finset V) := heq ▸ mem_insert_self a {b}
          rcases mem_insert.mp this with rfl | h3; exact h1 rfl; exact h2 (mem_singleton.mp h3)
        · have : b ∈ ({c, d} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
          rcases mem_insert.mp this with rfl | h3; exact h1 rfl; exact h2 (mem_singleton.mp h3)
      rw [hW_split,
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨
            hW_bp_disj_gen hp₀N1 hp₁N1 hp₂N1 hp₃N1 hp01 hp23 (hne_pair (Or.inl ⟨hp02, hp03⟩)),
            hW_bp_disj_gen hp₀N1 hp₂N1 hp₂N1 hp₃N1 hp02 hp23 (hne_pair (Or.inl ⟨hp02, hp03⟩))⟩,
            hW_bp_disj_gen hp₀N1 hp₃N1 hp₂N1 hp₃N1 hp03 hp23 (hne_pair (Or.inl ⟨hp02, hp03⟩))⟩,
            hW_bp_disj_gen hp₁N1 hp₂N1 hp₂N1 hp₃N1 hp12 hp23 (hne_pair (Or.inl ⟨hp12, hp13⟩))⟩,
            hW_bp_disj_gen hp₁N1 hp₃N1 hp₂N1 hp₃N1 hp13 hp23 (hne_pair (Or.inl ⟨hp12, hp13⟩))⟩),
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨
            hW_bp_disj_gen hp₀N1 hp₁N1 hp₁N1 hp₃N1 hp01 hp13 (hne_pair (Or.inl ⟨hp01, hp03⟩)),
            hW_bp_disj_gen hp₀N1 hp₂N1 hp₁N1 hp₃N1 hp02 hp13 (hne_pair (Or.inl ⟨hp01, hp03⟩))⟩,
            hW_bp_disj_gen hp₀N1 hp₃N1 hp₁N1 hp₃N1 hp03 hp13 (hne_pair (Or.inl ⟨hp01, hp03⟩))⟩,
            hW_bp_disj_gen hp₁N1 hp₂N1 hp₁N1 hp₃N1 hp12 hp13 (hne_pair (Or.inr ⟨hp12.symm, hp23⟩))⟩),
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨
            hW_bp_disj_gen hp₀N1 hp₁N1 hp₁N1 hp₂N1 hp01 hp12 (hne_pair (Or.inl ⟨hp01, hp02⟩)),
            hW_bp_disj_gen hp₀N1 hp₂N1 hp₁N1 hp₂N1 hp02 hp12 (hne_pair (Or.inl ⟨hp01, hp02⟩))⟩,
            hW_bp_disj_gen hp₀N1 hp₃N1 hp₁N1 hp₂N1 hp03 hp12 (hne_pair (Or.inl ⟨hp01, hp02⟩))⟩),
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨
            hW_bp_disj_gen hp₀N1 hp₁N1 hp₀N1 hp₃N1 hp01 hp03 (hne_pair (Or.inr ⟨hp01.symm, hp13⟩)),
            hW_bp_disj_gen hp₀N1 hp₂N1 hp₀N1 hp₃N1 hp02 hp03 (hne_pair (Or.inr ⟨hp02.symm, hp23⟩))⟩),
          card_union_of_disjoint (hW_bp_disj_gen hp₀N1 hp₁N1 hp₀N1 hp₂N1 hp01 hp02 (hne_pair (Or.inr ⟨hp01.symm, hp12⟩)))]
    have hc6_eq : c6Ord M x = 2 * W.card := by
      rw [hc6_W]
      have h2 : ∀ w ∈ W, (D M x w).card * ((D M x w).card - 1) = 2 := by
        intro w hw
        have hw3 := (mem_filter.mp hw).1
        have hge := (mem_filter.mp hw).2
        have hlt : (D M x w).card < 3 := by
          by_contra h
          have : w ∈ W3 := mem_filter.mpr ⟨hw3, Nat.le_of_not_lt h⟩
          rw [hW3_empty] at this; exact notMem_empty w this
        have : (D M x w).card = 2 := by omega
        rw [this]
      rw [sum_const_nat h2, mul_comm]
    -- Early exit if 4 * W.card <= 12
    by_cases hsmall : 4 * W.card ≤ 12
    · rw [hc6_eq]; omega
    -- Fullness helper for any branch q with other 3 branches r1, r2, r3
    have hbranch_u : ∀ {q r₁ r₂ r₃}, q ∈ M.neighborFinset x → r₁ ∈ M.neighborFinset x →
        r₂ ∈ M.neighborFinset x → r₃ ∈ M.neighborFinset x →
        r₁ ≠ q → r₂ ≠ q → r₃ ≠ q → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
        (A_bp q r₁).card + (A_bp q r₂).card + (A_bp q r₃).card ≤ 3 ∧
        ((A_bp q r₁).card + (A_bp q r₂).card + (A_bp q r₃).card = 3 →
          ∀ z ∈ S q, ∃ w ∈ W \ W3, z ∈ D M x w) := by
      intro q r₁ r₂ r₃ hq hr₁ hr₂ hr₃ h1q h2q h3q h12 h13 h23
      have hd12 := hA_bp_disj hq hr₁ hr₂ h1q h2q h12
      have hd13 := hA_bp_disj hq hr₁ hr₃ h1q h3q h13
      have hd23 := hA_bp_disj hq hr₂ hr₃ h2q h3q h23
      have hU : (A_bp q r₁ ∪ A_bp q r₂ ∪ A_bp q r₃).card =
          (A_bp q r₁).card + (A_bp q r₂).card + (A_bp q r₃).card := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩),
            card_union_of_disjoint hd12]
      have hsub : A_bp q r₁ ∪ A_bp q r₂ ∪ A_bp q r₃ ⊆ S q :=
        union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
      refine ⟨by rw [← hU]; exact (card_le_card hsub).trans (hS_card hq).le, fun heq z hz => ?_⟩
      have hEq : A_bp q r₁ ∪ A_bp q r₂ ∪ A_bp q r₃ = S q :=
        eq_of_subset_of_card_le hsub (by rw [hS_card hq, hU, heq])
      rcases mem_union.mp (hEq ▸ hz) with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h).2; exact ⟨w, (mem_filter.mp hw).1, hzw⟩
        · obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h).2; exact ⟨w, (mem_filter.mp hw).1, hzw⟩
      · obtain ⟨w, hw, hzw⟩ := (mem_filter.mp h).2; exact ⟨w, (mem_filter.mp hw).1, hzw⟩
    -- Dead lemma 4 for Case 3: W_bp q₁ q₂ is dead when neither q₃ nor q₄ is an alive third branch!
    have dead_of_W_c3 : ∀ {q₁ q₂ q₃ q₄},
        q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₃ ∈ M.neighborFinset x → q₄ ∈ M.neighborFinset x →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₁ ≠ q₄ → q₂ ≠ q₃ → q₂ ≠ q₄ → q₃ ≠ q₄ →
        M.neighborFinset x = {q₁, q₂, q₃, q₄} →
        (¬ ((W_bp q₃ q₁).card = 0 ∧ (W_bp q₃ q₂).card = 0 ∧
            ((∃ z ∈ S q₃, ∀ w ∈ W \ W3, z ∉ D M x w) ∨
             ((W_bp q₃ q₄).card > 0 ∧ (W_bp q₄ q₁).card = 0 ∧ (W_bp q₄ q₂).card = 0)))) →
        (¬ ((W_bp q₄ q₁).card = 0 ∧ (W_bp q₄ q₂).card = 0 ∧
            ((∃ z ∈ S q₄, ∀ w ∈ W \ W3, z ∉ D M x w) ∨
             ((W_bp q₄ q₃).card > 0 ∧ (W_bp q₃ q₁).card = 0 ∧ (W_bp q₃ q₂).card = 0)))) →
        W_bp q₁ q₂ ⊆ N3 M x \ evenReach M x := by
      intro q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ h12 h13 h14 h23 h24 h34 hEqN1 hno3 hno4 w hw
      have hw3 := hW_bp_mem_N3 hw
      refine mem_sdiff.mpr ⟨hw3, fun hwE => ?_⟩
      obtain ⟨v, hv3, hwv⟩ := has_N3_adj_of_mem_evenReach_N3 tri no4 no5 x w hwE hw3
      obtain ⟨a, haS, b, hbS, hDw⟩ := hW_bp_D_eq hq₁ hq₂ h12 hw
      -- Helper: for any zv ∈ D(v) in branch r ∉ {q₁, q₂}, W_bp r q₁ = ∅ and W_bp r q₂ = ∅
      have hhalf : ∀ {r c d zc zd : V}, r ∈ M.neighborFinset x → c ∈ M.neighborFinset x →
          d ∈ M.neighborFinset x → c ≠ d → r ≠ c → r ≠ d →
          w ∈ W_bp c d → zc ∈ S c → zd ∈ S d → zc ∈ D M x w → zd ∈ D M x w →
          ∀ {zv}, zv ∈ D M x v → par zv = r → (W_bp r c).card = 0 := by
        intro r c d zc zd hr hc hd hcd hrc hrd hwcd hzcS hzdS hzcw hzdw zv hzv hpr
        by_contra hne0
        obtain ⟨w', hw'⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
        obtain ⟨a', ha'S, b', hb'S, hDw'⟩ := hW_bp_D_eq hr hc hrc hw'
        have hzc_ne_b' : zc ≠ b' := fun h =>
          disjoint_left.mp (hA_bp_disj hc hd hr hcd.symm hrc hrd.symm)
            (mem_filter.mpr ⟨hzcS, w, hwcd, hzcw⟩)
            (mem_filter.mpr ⟨h ▸ hb'S, w', hW_bp_symm c r ▸ hw',
              h ▸ (hDw' ▸ mem_insert_of_mem (mem_singleton_self b'))⟩)
        have ha'b' : a' ≠ b' := fun h => hrc ((hS_par hr ha'S).symm.trans (h ▸ hS_par hc hb'S))
        by_cases hzv_eq : zv = a'
        · have hv_ne_w' : v ≠ w' := fun h =>
            N3_adj_diff_branch hw3 hv3 hwv hzcw
              (h ▸ (hDw' ▸ mem_insert_of_mem (mem_singleton_self b')))
              ((hS_par hc hzcS).trans (hS_par hc hb'S).symm)
          exact rule_C9_B (hW_bp_mem_N3 hw') (hDw' ▸ mem_insert_self a' {b'})
            (hDw' ▸ mem_insert_of_mem (mem_singleton_self b')) ha'b'
            hv3 hw3 hwv.symm hv_ne_w' (hzv_eq ▸ hzv) hzdw
            (by rw [hS_par hd hzdS, hS_par hr ha'S]; exact hrd.symm)
            (by rw [hS_par hd hzdS, hS_par hc hb'S]; exact hcd.symm)
        · exact rule_C9_A (hW_bp_mem_N3 hw') (hDw' ▸ mem_insert_self a' {b'})
            (hDw' ▸ mem_insert_of_mem (mem_singleton_self b')) ha'b'
            hv3 hw3 hwv.symm hzv hzcw
            (hpr.trans (hS_par hr ha'S).symm) hzv_eq
            ((hS_par hc hzcS).trans (hS_par hc hb'S).symm) hzc_ne_b'
      -- Now apply to any zv ∈ D(v): par zv ∈ {q₃, q₄}
      obtain ⟨zv, hzv⟩ := hD_nonempty hv3
      have hpv1 : par zv ≠ q₁ := by
        have := N3_adj_diff_branch hw3 hv3 hwv (hDw ▸ mem_insert_self a {b}) hzv
        rw [hS_par hq₁ haS] at this; exact this.symm
      have hpv2 : par zv ≠ q₂ := by
        have := N3_adj_diff_branch hw3 hv3 hwv (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) hzv
        rw [hS_par hq₂ hbS] at this; exact this.symm
      have hclose : ∀ {r s}, r ∈ M.neighborFinset x → s ∈ M.neighborFinset x →
          r ≠ q₁ → r ≠ q₂ → s ≠ q₁ → s ≠ q₂ → r ≠ s →
          M.neighborFinset x = {q₁, q₂, r, s} →
          par zv = r →
          (¬ ((W_bp r q₁).card = 0 ∧ (W_bp r q₂).card = 0 ∧
              ((∃ z ∈ S r, ∀ w ∈ W \ W3, z ∉ D M x w) ∨
               ((W_bp r s).card > 0 ∧ (W_bp s q₁).card = 0 ∧ (W_bp s q₂).card = 0)))) → False := by
        intro r s hr hs hr1 hr2 hs1 hs2 hrs hEqrs hpr hno
        have hrq1 : (W_bp r q₁).card = 0 :=
          hhalf hr hq₁ hq₂ h12 hr1 hr2 hw haS hbS (hDw ▸ mem_insert_self a {b})
            (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) hzv hpr
        have hrq2 : (W_bp r q₂).card = 0 :=
          hhalf hr hq₂ hq₁ h12.symm hr2 hr1 (hW_bp_symm q₂ q₁ ▸ hw) hbS haS
            (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) (hDw ▸ mem_insert_self a {b}) hzv hpr
        apply hno; refine ⟨hrq1, hrq2, ?_⟩
        by_cases hunt : ∃ z ∈ S r, ∀ w ∈ W \ W3, z ∉ D M x w
        · exact Or.inl hunt
        · right
          push Not at hunt
          have hzvS : zv ∈ S r := hpr ▸ hmem_S_par (mem_inter.mp hzv).2
          obtain ⟨w', hw', hzvw'⟩ := hunt zv hzvS
          have hw'W := (mem_sdiff.mp hw').1
          have hw'3 := (mem_filter.mp hw'W).1
          have hpos : 0 < ((D M x w').erase zv).card := by
            rw [card_erase_of_mem hzvw']; have := (mem_filter.mp hw'W).2; omega
          obtain ⟨z', hz'⟩ := card_pos.mp hpos
          obtain ⟨hz'ne, hz'D⟩ := mem_erase.mp hz'
          have hp'r : par z' ≠ r := by
            have := par_inj hw'3 hz'D hzvw' hz'ne; rwa [hpr] at this
          -- par z' cannot be q₁ or q₂ since W_bp r q₁ = ∅ and W_bp r q₂ = ∅
          have hp'1 : par z' ≠ q₁ := by
            intro h
            have hm : w' ∈ W_bp r q₁ := mem_filter.mpr ⟨hw', ⟨zv, hzvS, hzvw'⟩,
              ⟨z', h ▸ hmem_S_par (mem_inter.mp hz'D).2, hz'D⟩⟩
            have := card_pos.mpr ⟨w', hm⟩; omega
          have hp'2 : par z' ≠ q₂ := by
            intro h
            have hm : w' ∈ W_bp r q₂ := mem_filter.mpr ⟨hw', ⟨zv, hzvS, hzvw'⟩,
              ⟨z', h ▸ hmem_S_par (mem_inter.mp hz'D).2, hz'D⟩⟩
            have := card_pos.mpr ⟨w', hm⟩; omega
          have hp's : par z' = s := by
            have hm := hEqrs ▸ hpar_mem_N1 (mem_inter.mp hz'D).2
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h | h | h
            · exact (hp'1 h).elim
            · exact (hp'2 h).elim
            · exact (hp'r h).elim
            · exact h
          have hw'rs : w' ∈ W_bp r s := mem_filter.mpr ⟨hw', ⟨zv, hzvS, hzvw'⟩,
            ⟨z', hp's ▸ hmem_S_par (mem_inter.mp hz'D).2, hz'D⟩⟩
          -- v MUST equal w', else rule_C9_B on (v, w', zv, z') with a ∈ D(w) (branch q₁ ∉ {r, s})!
          have hv_eq_w' : v = w' := by
            by_contra hne
            exact rule_C9_B hw'3 hzvw' hz'D hz'ne.symm hv3 hw3 hwv.symm hne hzv
              (hDw ▸ mem_insert_self a {b})
              (by rw [hS_par hq₁ haS, hpr]; exact hr1.symm)
              (by rw [hS_par hq₁ haS, hp's]; exact hs1.symm)
          have hsq1 : (W_bp s q₁).card = 0 :=
            hhalf hs hq₁ hq₂ h12 hs1 hs2 hw haS hbS (hDw ▸ mem_insert_self a {b})
              (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) (hv_eq_w' ▸ hz'D) hp's
          have hsq2 : (W_bp s q₂).card = 0 :=
            hhalf hs hq₂ hq₁ h12.symm hs2 hs1 (hW_bp_symm q₂ q₁ ▸ hw) hbS haS
              (hDw ▸ mem_insert_of_mem (mem_singleton_self b)) (hDw ▸ mem_insert_self a {b})
              (hv_eq_w' ▸ hz'D) hp's
          exact ⟨card_pos.mpr ⟨w', hw'rs⟩, hsq1, hsq2⟩
      have hm := hEqN1 ▸ hpar_mem_N1 (mem_inter.mp hzv).2
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact hpv1 h
      · exact hpv2 h
      · exact hclose hq₃ hq₄ h13.symm h23.symm h14.symm h24.symm h34 hEqN1 h hno3
      · have hEq43 : M.neighborFinset x = {q₁, q₂, q₄, q₃} := by
          rw [hEqN1]; ext t; simp [or_comm, or_left_comm, or_assoc]
        exact hclose hq₄ hq₃ h14.symm h24.symm h13.symm h23.symm h34.symm hEq43 h hno4
    -- Obtain Fin 6 codes for all 6 branch pairs
    obtain ⟨s01, hs01⟩ := star_code_c3 (star_of_W_bp hp₀N1 hp₁N1 hp01)
    obtain ⟨s02, hs02⟩ := star_code_c3 (star_of_W_bp hp₀N1 hp₂N1 hp02)
    obtain ⟨s03, hs03⟩ := star_code_c3 (star_of_W_bp hp₀N1 hp₃N1 hp03)
    obtain ⟨s12, hs12⟩ := star_code_c3 (star_of_W_bp hp₁N1 hp₂N1 hp12)
    obtain ⟨s13, hs13⟩ := star_code_c3 (star_of_W_bp hp₁N1 hp₃N1 hp13)
    obtain ⟨s23, hs23⟩ := star_code_c3 (star_of_W_bp hp₂N1 hp₃N1 hp23)
    have ⟨hu0_le, hfull0⟩ := hbranch_u hp₀N1 hp₁N1 hp₂N1 hp₃N1 hp01.symm hp02.symm hp03.symm hp12 hp13 hp23
    have ⟨hu1_le, hfull1⟩ := hbranch_u hp₁N1 hp₀N1 hp₂N1 hp₃N1 hp01 hp12.symm hp13.symm hp02 hp03 hp23
    have ⟨hu2_le, hfull2⟩ := hbranch_u hp₂N1 hp₀N1 hp₁N1 hp₃N1 hp02 hp12 hp23.symm hp01 hp03 hp13
    have ⟨hu3_le, hfull3⟩ := hbranch_u hp₃N1 hp₀N1 hp₁N1 hp₂N1 hp03 hp13 hp23 hp01 hp02 hp12
    -- Define the 4 branch usage counts u0, u1, u2, u3
    let u0 := (A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card
    let u1 := (A_bp p₁ p₀).card + (A_bp p₁ p₂).card + (A_bp p₁ p₃).card
    let u2 := (A_bp p₂ p₀).card + (A_bp p₂ p₁).card + (A_bp p₂ p₃).card
    let u3 := (A_bp p₃ p₀).card + (A_bp p₃ p₁).card + (A_bp p₃ p₂).card
    -- Helper: u = 3 iff no untouched vertex in S q (needed to connect Bool flag to dead_of_W_c3)
    have hnot_unt : ∀ {q r₁ r₂ r₃}, q ∈ M.neighborFinset x → r₁ ∈ M.neighborFinset x →
        r₂ ∈ M.neighborFinset x → r₃ ∈ M.neighborFinset x →
        r₁ ≠ q → r₂ ≠ q → r₃ ≠ q → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
        (A_bp q r₁).card + (A_bp q r₂).card + (A_bp q r₃).card = 3 →
        ¬ (∃ z ∈ S q, ∀ w ∈ W \ W3, z ∉ D M x w) := by
      intro q r₁ r₂ r₃ hq hr₁ hr₂ hr₃ h1q h2q h3q h12 h13 h23 heq ⟨z, hz, hno⟩
      obtain ⟨w, hw, hzw⟩ := (hbranch_u hq hr₁ hr₂ hr₃ h1q h2q h3q h12 h13 h23).2 heq z hz
      exact hno w hw hzw
    -- Helper for W-dead predicate matching c3Ok's wDead
    let wDeadP (ex1 ex2 ux ey1 ey2 uy exy : Bool) : Prop :=
      ¬ ((!ex1 && !ex2 && (!ux || (exy && !ey1 && !ey2))) ||
         (!ey1 && !ey2 && (!uy || (exy && !ex1 && !ex2)))) = true
    let e01 : Bool := decide ((W_bp p₀ p₁).card > 0)
    let e02 : Bool := decide ((W_bp p₀ p₂).card > 0)
    let e03 : Bool := decide ((W_bp p₀ p₃).card > 0)
    let e12 : Bool := decide ((W_bp p₁ p₂).card > 0)
    let e13 : Bool := decide ((W_bp p₁ p₃).card > 0)
    let e23 : Bool := decide ((W_bp p₂ p₃).card > 0)
    let f0 : Bool := (u0 == 3)
    let f1 : Bool := (u1 == 3)
    let f2 : Bool := (u2 == 3)
    let f3 : Bool := (u3 == 3)
    -- Bridge from wDeadP to dead_of_W_c3
    have hwDead_sub : ∀ {q₁ q₂ q₃ q₄ : V} {ex1 ex2 ux ey1 ey2 uy exy : Bool},
        q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₃ ∈ M.neighborFinset x → q₄ ∈ M.neighborFinset x →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₁ ≠ q₄ → q₂ ≠ q₃ → q₂ ≠ q₄ → q₃ ≠ q₄ →
        M.neighborFinset x = {q₁, q₂, q₃, q₄} →
        (ex1 = true ↔ (W_bp q₃ q₁).card > 0) →
        (ex2 = true ↔ (W_bp q₃ q₂).card > 0) →
        (ey1 = true ↔ (W_bp q₄ q₁).card > 0) →
        (ey2 = true ↔ (W_bp q₄ q₂).card > 0) →
        (exy = true ↔ (W_bp q₃ q₄).card > 0) →
        (ux = true → ¬ (∃ z ∈ S q₃, ∀ w ∈ W \ W3, z ∉ D M x w)) →
        (uy = true → ¬ (∃ z ∈ S q₄, ∀ w ∈ W \ W3, z ∉ D M x w)) →
        wDeadP ex1 ex2 ux ey1 ey2 uy exy →
        W_bp q₁ q₂ ⊆ N3 M x \ evenReach M x := by
      intro q₁ q₂ q₃ q₄ ex1 ex2 ux ey1 ey2 uy exy hq₁ hq₂ hq₃ hq₄ h12 h13 h14 h23 h24 h34 hEq
        hx1 hx2 hy1 hy2 hxy hux huy hwd
      refine dead_of_W_c3 hq₁ hq₂ hq₃ hq₄ h12 h13 h14 h23 h24 h34 hEq ?_ ?_
      · rintro ⟨h1, h2, h3 | ⟨h4, h5, h6⟩⟩
        · apply hwd; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          left; refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
          · cases ex1; rfl; exact absurd (hx1.mp rfl) (by omega)
          · cases ex2; rfl; exact absurd (hx2.mp rfl) (by omega)
          · cases ux; rfl; exact absurd h3 (hux rfl)
        · apply hwd; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          left; refine ⟨⟨?_, ?_⟩, Or.inr ⟨⟨hxy.mpr h4, ?_⟩, ?_⟩⟩
          · cases ex1; rfl; exact absurd (hx1.mp rfl) (by omega)
          · cases ex2; rfl; exact absurd (hx2.mp rfl) (by omega)
          · cases ey1; rfl; exact absurd (hy1.mp rfl) (by omega)
          · cases ey2; rfl; exact absurd (hy2.mp rfl) (by omega)
      · rintro ⟨h1, h2, h3 | ⟨h4, h5, h6⟩⟩
        · apply hwd; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          right; refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
          · cases ey1; rfl; exact absurd (hy1.mp rfl) (by omega)
          · cases ey2; rfl; exact absurd (hy2.mp rfl) (by omega)
          · cases uy; rfl; exact absurd h3 (huy rfl)
        · apply hwd; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          right; refine ⟨⟨?_, ?_⟩, Or.inr ⟨⟨hxy.mpr (hW_bp_symm q₄ q₃ ▸ h4), ?_⟩, ?_⟩⟩
          · cases ey1; rfl; exact absurd (hy1.mp rfl) (by omega)
          · cases ey2; rfl; exact absurd (hy2.mp rfl) (by omega)
          · cases ex1; rfl; exact absurd (hx1.mp rfl) (by omega)
          · cases ex2; rfl; exact absurd (hx2.mp rfl) (by omega)
    -- Build Wdead (subset of W) and Zdead (subset of N2)
    let Wdead : Finset V :=
      (if wDeadP e02 e12 f2 e03 e13 f3 e23 then W_bp p₀ p₁ else ∅) ∪
      (if wDeadP e01 e12 f1 e03 e23 f3 e13 then W_bp p₀ p₂ else ∅) ∪
      (if wDeadP e01 e13 f1 e02 e23 f2 e12 then W_bp p₀ p₃ else ∅) ∪
      (if wDeadP e01 e02 f0 e13 e23 f3 e03 then W_bp p₁ p₂ else ∅) ∪
      (if wDeadP e01 e03 f0 e12 e23 f2 e02 then W_bp p₁ p₃ else ∅) ∪
      (if wDeadP e02 e03 f0 e12 e13 f1 e01 then W_bp p₂ p₃ else ∅)
    let Zdead : Finset V :=
      (if (A_bp p₀ p₁).card ≥ 2 ∨ u1 = 3 then A_bp p₀ p₁ else ∅) ∪
      (if (A_bp p₁ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₁ p₀ else ∅) ∪
      (if (A_bp p₀ p₂).card ≥ 2 ∨ u2 = 3 then A_bp p₀ p₂ else ∅) ∪
      (if (A_bp p₂ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₂ p₀ else ∅) ∪
      (if (A_bp p₀ p₃).card ≥ 2 ∨ u3 = 3 then A_bp p₀ p₃ else ∅) ∪
      (if (A_bp p₃ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₃ p₀ else ∅) ∪
      (if (A_bp p₁ p₂).card ≥ 2 ∨ u2 = 3 then A_bp p₁ p₂ else ∅) ∪
      (if (A_bp p₂ p₁).card ≥ 2 ∨ u1 = 3 then A_bp p₂ p₁ else ∅) ∪
      (if (A_bp p₁ p₃).card ≥ 2 ∨ u3 = 3 then A_bp p₁ p₃ else ∅) ∪
      (if (A_bp p₃ p₁).card ≥ 2 ∨ u1 = 3 then A_bp p₃ p₁ else ∅) ∪
      (if (A_bp p₂ p₃).card ≥ 2 ∨ u3 = 3 then A_bp p₂ p₃ else ∅) ∪
      (if (A_bp p₃ p₂).card ≥ 2 ∨ u2 = 3 then A_bp p₃ p₂ else ∅)
    -- Prove Wdead ⊆ N3 \ evenReach
    have hWdead_sub : Wdead ⊆ N3 M x \ evenReach M x := by
      have hite_sub : ∀ {A : Finset V} {P : Prop} [Decidable P],
          (P → A ⊆ N3 M x \ evenReach M x) → (if P then A else ∅) ⊆ N3 M x \ evenReach M x := by
        intro A P _ h; split_ifs with hp; exact h hp; exact empty_subset _
      have heq_set : ∀ a b c d : V, ({a, b, c, d} : Finset V) = {p₀, p₁, p₂, p₃} →
          M.neighborFinset x = {a, b, c, d} := fun a b c d h => hN1_eq.trans h.symm
      have hu0_nu : f0 = true → ¬ (∃ z ∈ S p₀, ∀ w ∈ W \ W3, z ∉ D M x w) := fun h =>
        hnot_unt hp₀N1 hp₁N1 hp₂N1 hp₃N1 hp01.symm hp02.symm hp03.symm hp12 hp13 hp23 (beq_iff_eq.mp h)
      have hu1_nu : f1 = true → ¬ (∃ z ∈ S p₁, ∀ w ∈ W \ W3, z ∉ D M x w) := fun h =>
        hnot_unt hp₁N1 hp₀N1 hp₂N1 hp₃N1 hp01 hp12.symm hp13.symm hp02 hp03 hp23 (beq_iff_eq.mp h)
      have hu2_nu : f2 = true → ¬ (∃ z ∈ S p₂, ∀ w ∈ W \ W3, z ∉ D M x w) := fun h =>
        hnot_unt hp₂N1 hp₀N1 hp₁N1 hp₃N1 hp02 hp12 hp23.symm hp01 hp03 hp13 (beq_iff_eq.mp h)
      have hu3_nu : f3 = true → ¬ (∃ z ∈ S p₃, ∀ w ∈ W \ W3, z ∉ D M x w) := fun h =>
        hnot_unt hp₃N1 hp₀N1 hp₁N1 hp₂N1 hp03 hp13 hp23 hp01 hp02 hp12 (beq_iff_eq.mp h)
      refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
      · exact hite_sub fun h => hwDead_sub hp₀N1 hp₁N1 hp₂N1 hp₃N1 hp01 hp02 hp03 hp12 hp13 hp23 hN1_eq
          (by rw [hW_bp_symm p₂ p₀]; exact decide_eq_true_iff)
          (by rw [hW_bp_symm p₂ p₁]; exact decide_eq_true_iff)
          (by rw [hW_bp_symm p₃ p₀]; exact decide_eq_true_iff)
          (by rw [hW_bp_symm p₃ p₁]; exact decide_eq_true_iff)
          decide_eq_true_iff hu2_nu hu3_nu h
      · exact hite_sub fun h => hwDead_sub hp₀N1 hp₂N1 hp₁N1 hp₃N1 hp02 hp01 hp03 hp12.symm hp23 hp13
          (heq_set _ _ _ _ (by ext t; simp [or_comm, or_left_comm, or_assoc]))
          (by rw [hW_bp_symm p₁ p₀]; exact decide_eq_true_iff)
          decide_eq_true_iff
          (by rw [hW_bp_symm p₃ p₀]; exact decide_eq_true_iff)
          (by rw [hW_bp_symm p₃ p₂]; exact decide_eq_true_iff)
          decide_eq_true_iff hu1_nu hu3_nu h
      · exact hite_sub fun h => hwDead_sub hp₀N1 hp₃N1 hp₁N1 hp₂N1 hp03 hp01 hp02 hp13.symm hp23.symm hp12
          (heq_set _ _ _ _ (by ext t; simp [or_comm, or_left_comm, or_assoc]))
          (by rw [hW_bp_symm p₁ p₀]; exact decide_eq_true_iff)
          decide_eq_true_iff
          (by rw [hW_bp_symm p₂ p₀]; exact decide_eq_true_iff)
          decide_eq_true_iff
          decide_eq_true_iff hu1_nu hu2_nu h
      · exact hite_sub fun h => hwDead_sub hp₁N1 hp₂N1 hp₀N1 hp₃N1 hp12 hp01.symm hp13 hp02.symm hp23 hp03
          (heq_set _ _ _ _ (by ext t; simp [or_comm, or_left_comm, or_assoc]))
          decide_eq_true_iff
          decide_eq_true_iff
          (by rw [hW_bp_symm p₃ p₁]; exact decide_eq_true_iff)
          (by rw [hW_bp_symm p₃ p₂]; exact decide_eq_true_iff)
          decide_eq_true_iff hu0_nu hu3_nu h
      · exact hite_sub fun h => hwDead_sub hp₁N1 hp₃N1 hp₀N1 hp₂N1 hp13 hp01.symm hp12 hp03.symm hp23.symm hp02
          (heq_set _ _ _ _ (by ext t; simp [or_comm, or_left_comm, or_assoc]))
          decide_eq_true_iff
          decide_eq_true_iff
          (by rw [hW_bp_symm p₂ p₁]; exact decide_eq_true_iff)
          decide_eq_true_iff
          decide_eq_true_iff hu0_nu hu2_nu h
      · exact hite_sub fun h => hwDead_sub hp₂N1 hp₃N1 hp₀N1 hp₁N1 hp23 hp02.symm hp12.symm hp03.symm hp13.symm hp01
          (heq_set _ _ _ _ (by ext t; simp [or_comm, or_left_comm, or_assoc]))
          decide_eq_true_iff
          decide_eq_true_iff
          decide_eq_true_iff
          decide_eq_true_iff
          decide_eq_true_iff hu0_nu hu1_nu h
    -- Prove Zdead.biUnion singles ⊆ N3 \ evenReach
    have hZdead_sub : Zdead.biUnion singles ⊆ N3 M x \ evenReach M x := by
      have hp_dead : ∀ {q₁ q₂ : V} {uq2 : ℕ}, q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₁ ≠ q₂ →
          (uq2 = 3 → ∀ z ∈ S q₂, ∃ w ∈ W \ W3, z ∈ D M x w) →
          ((if (A_bp q₁ q₂).card ≥ 2 ∨ uq2 = 3 then A_bp q₁ q₂ else ∅).biUnion singles) ⊆
            N3 M x \ evenReach M x := by
        intro q₁ q₂ uq2 hq₁ hq₂ hne hfull
        split_ifs with h
        · rcases h with h2 | h3
          · exact dead_of_star_leaf hq₁ hq₂ hne h2
          · exact dead_of_full_partner hq₁ hq₂ hne (hfull h3)
        · simp
      simp only [Zdead, union_biUnion]
      refine union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
        (union_subset (union_subset (union_subset (union_subset (union_subset
        (hp_dead hp₀N1 hp₁N1 hp01 hfull1) (hp_dead hp₁N1 hp₀N1 hp01.symm hfull0))
        (hp_dead hp₀N1 hp₂N1 hp02 hfull2)) (hp_dead hp₂N1 hp₀N1 hp02.symm hfull0))
        (hp_dead hp₀N1 hp₃N1 hp03 hfull3)) (hp_dead hp₃N1 hp₀N1 hp03.symm hfull0))
        (hp_dead hp₁N1 hp₂N1 hp12 hfull2)) (hp_dead hp₂N1 hp₁N1 hp12.symm hfull1))
        (hp_dead hp₁N1 hp₃N1 hp13 hfull3)) (hp_dead hp₃N1 hp₁N1 hp13.symm hfull1))
        (hp_dead hp₂N1 hp₃N1 hp23 hfull3)) (hp_dead hp₃N1 hp₂N1 hp23.symm hfull2)
    -- Disjointness of Wdead and Zdead.biUnion singles
    have hWdead_sub_W : Wdead ⊆ W := by
      have hi : ∀ {A : Finset V} {P : Prop} [Decidable P], A ⊆ W → (if P then A else ∅) ⊆ W :=
        fun h => by split_ifs; exact h; exact empty_subset _
      refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_ <;>
        exact hi (fun w hw => hW_bp_mem_W hw)
    have hdisj_WZ : Disjoint Wdead (Zdead.biUnion singles) :=
      disjoint_left.mpr fun u hw hu => by
        obtain ⟨z, _, huz⟩ := mem_biUnion.mp hu
        exact disjoint_left.mp (hsing_disj_W z) huz (hWdead_sub_W hw)
    -- Cardinality of Wdead
    have hWdead_card : Wdead.card =
        (if wDeadP e02 e12 f2 e03 e13 f3 e23 then (W_bp p₀ p₁).card else 0) +
        (if wDeadP e01 e12 f1 e03 e23 f3 e13 then (W_bp p₀ p₂).card else 0) +
        (if wDeadP e01 e13 f1 e02 e23 f2 e12 then (W_bp p₀ p₃).card else 0) +
        (if wDeadP e01 e02 f0 e13 e23 f3 e03 then (W_bp p₁ p₂).card else 0) +
        (if wDeadP e01 e03 f0 e12 e23 f2 e02 then (W_bp p₁ p₃).card else 0) +
        (if wDeadP e02 e03 f0 e12 e13 f1 e01 then (W_bp p₂ p₃).card else 0) := by
      have hi_d : ∀ {A B : Finset V} {P Q : Prop} [Decidable P] [Decidable Q],
          Disjoint A B → Disjoint (if P then A else ∅) (if Q then B else ∅) := fun h => by
        split_ifs <;> simp [h]
      have hne_p : ∀ {a b c d : V}, (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → ({a, b} : Finset V) ≠ {c, d} := by
        intro a b c d h heq
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : a ∈ ({c, d} : Finset V) := heq ▸ mem_insert_self a {b}
          rcases mem_insert.mp this with rfl | h3; exact h1 rfl; exact h2 (mem_singleton.mp h3)
        · have : b ∈ ({c, d} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
          rcases mem_insert.mp this with rfl | h3; exact h1 rfl; exact h2 (mem_singleton.mp h3)
      have hic : ∀ {A : Finset V} {P : Prop} [Decidable P],
          (if P then A else ∅).card = if P then A.card else 0 := fun {A P _} => by split_ifs <;> simp
      simp only [Wdead]
      rw [card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨
            hi_d (hW_bp_disj_gen hp₀N1 hp₁N1 hp₂N1 hp₃N1 hp01 hp23 (hne_p (Or.inl ⟨hp02, hp03⟩))),
            hi_d (hW_bp_disj_gen hp₀N1 hp₂N1 hp₂N1 hp₃N1 hp02 hp23 (hne_p (Or.inl ⟨hp02, hp03⟩)))⟩,
            hi_d (hW_bp_disj_gen hp₀N1 hp₃N1 hp₂N1 hp₃N1 hp03 hp23 (hne_p (Or.inl ⟨hp02, hp03⟩)))⟩,
            hi_d (hW_bp_disj_gen hp₁N1 hp₂N1 hp₂N1 hp₃N1 hp12 hp23 (hne_p (Or.inl ⟨hp12, hp13⟩)))⟩,
            hi_d (hW_bp_disj_gen hp₁N1 hp₃N1 hp₂N1 hp₃N1 hp13 hp23 (hne_p (Or.inl ⟨hp12, hp13⟩)))⟩),
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨
            hi_d (hW_bp_disj_gen hp₀N1 hp₁N1 hp₁N1 hp₃N1 hp01 hp13 (hne_p (Or.inl ⟨hp01, hp03⟩))),
            hi_d (hW_bp_disj_gen hp₀N1 hp₂N1 hp₁N1 hp₃N1 hp02 hp13 (hne_p (Or.inl ⟨hp01, hp03⟩)))⟩,
            hi_d (hW_bp_disj_gen hp₀N1 hp₃N1 hp₁N1 hp₃N1 hp03 hp13 (hne_p (Or.inl ⟨hp01, hp03⟩)))⟩,
            hi_d (hW_bp_disj_gen hp₁N1 hp₂N1 hp₁N1 hp₃N1 hp12 hp13 (hne_p (Or.inr ⟨hp12.symm, hp23⟩)))⟩),
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨
            hi_d (hW_bp_disj_gen hp₀N1 hp₁N1 hp₁N1 hp₂N1 hp01 hp12 (hne_p (Or.inl ⟨hp01, hp02⟩))),
            hi_d (hW_bp_disj_gen hp₀N1 hp₂N1 hp₁N1 hp₂N1 hp02 hp12 (hne_p (Or.inl ⟨hp01, hp02⟩)))⟩,
            hi_d (hW_bp_disj_gen hp₀N1 hp₃N1 hp₁N1 hp₂N1 hp03 hp12 (hne_p (Or.inl ⟨hp01, hp02⟩)))⟩),
          card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨
            hi_d (hW_bp_disj_gen hp₀N1 hp₁N1 hp₀N1 hp₃N1 hp01 hp03 (hne_p (Or.inr ⟨hp01.symm, hp13⟩))),
            hi_d (hW_bp_disj_gen hp₀N1 hp₂N1 hp₀N1 hp₃N1 hp02 hp03 (hne_p (Or.inr ⟨hp02.symm, hp23⟩)))⟩),
          card_union_of_disjoint (hi_d (hW_bp_disj_gen hp₀N1 hp₁N1 hp₀N1 hp₂N1 hp01 hp02 (hne_p (Or.inr ⟨hp01.symm, hp12⟩)))),
          hic, hic, hic, hic, hic, hic]
    -- Cardinality of Zdead.biUnion singles (grouped by branch S p₀, S p₁, S p₂, S p₃: instant!)
    have hZdead_card : (Zdead.biUnion singles).card =
        (if (A_bp p₀ p₁).card ≥ 2 ∨ u1 = 3 then 3 * (A_bp p₀ p₁).card - (W_bp p₀ p₁).card else 0) +
        (if (A_bp p₁ p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp p₁ p₀).card - (W_bp p₀ p₁).card else 0) +
        (if (A_bp p₀ p₂).card ≥ 2 ∨ u2 = 3 then 3 * (A_bp p₀ p₂).card - (W_bp p₀ p₂).card else 0) +
        (if (A_bp p₂ p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp p₂ p₀).card - (W_bp p₀ p₂).card else 0) +
        (if (A_bp p₀ p₃).card ≥ 2 ∨ u3 = 3 then 3 * (A_bp p₀ p₃).card - (W_bp p₀ p₃).card else 0) +
        (if (A_bp p₃ p₀).card ≥ 2 ∨ u0 = 3 then 3 * (A_bp p₃ p₀).card - (W_bp p₀ p₃).card else 0) +
        (if (A_bp p₁ p₂).card ≥ 2 ∨ u2 = 3 then 3 * (A_bp p₁ p₂).card - (W_bp p₁ p₂).card else 0) +
        (if (A_bp p₂ p₁).card ≥ 2 ∨ u1 = 3 then 3 * (A_bp p₂ p₁).card - (W_bp p₁ p₂).card else 0) +
        (if (A_bp p₁ p₃).card ≥ 2 ∨ u3 = 3 then 3 * (A_bp p₁ p₃).card - (W_bp p₁ p₃).card else 0) +
        (if (A_bp p₃ p₁).card ≥ 2 ∨ u1 = 3 then 3 * (A_bp p₃ p₁).card - (W_bp p₁ p₃).card else 0) +
        (if (A_bp p₂ p₃).card ≥ 2 ∨ u3 = 3 then 3 * (A_bp p₂ p₃).card - (W_bp p₂ p₃).card else 0) +
        (if (A_bp p₃ p₂).card ≥ 2 ∨ u2 = 3 then 3 * (A_bp p₃ p₂).card - (W_bp p₂ p₃).card else 0) := by
      have hi_d : ∀ {A B : Finset V} {P Q : Prop} [Decidable P] [Decidable Q],
          Disjoint A B → Disjoint (if P then A else ∅) (if Q then B else ∅) := fun h => by
        split_ifs <;> simp [h]
      have hbiU : ∀ {X Y : Finset V}, Disjoint X Y →
          ((X ∪ Y).biUnion singles).card = (X.biUnion singles).card + (Y.biUnion singles).card := by
        intro X Y hXY
        rw [union_biUnion, card_union_of_disjoint]
        exact disjoint_left.mpr fun u huX huY => by
          obtain ⟨a, ha, hua⟩ := mem_biUnion.mp huX
          obtain ⟨b, hb, hub⟩ := mem_biUnion.mp huY
          exact Finset.disjoint_left.mp (hsing_disj (fun (h : a = b) => Finset.disjoint_left.mp hXY ha (h ▸ hb))) hua hub
      have hpc : ∀ {q₁ q₂ : V} {P : Prop} [Decidable P],
          q₁ ∈ M.neighborFinset x → q₂ ∈ M.neighborFinset x → q₁ ≠ q₂ →
          ((if P then A_bp q₁ q₂ else ∅).biUnion singles).card =
            if P then 3 * (A_bp q₁ q₂).card - (W_bp q₁ q₂).card else 0 := by
        intro q₁ q₂ P _ hq₁ hq₂ hne
        split_ifs
        · have := hA_bp_sing_card hq₁ hq₂ hne; omega
        · simp
      have hbranch3 : ∀ {q r₁ r₂ r₃ : V} {P₁ P₂ P₃ : Prop} [Decidable P₁] [Decidable P₂] [Decidable P₃],
          q ∈ M.neighborFinset x → r₁ ∈ M.neighborFinset x → r₂ ∈ M.neighborFinset x → r₃ ∈ M.neighborFinset x →
          r₁ ≠ q → r₂ ≠ q → r₃ ≠ q → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
          (((if P₁ then A_bp q r₁ else ∅) ∪ (if P₂ then A_bp q r₂ else ∅) ∪ (if P₃ then A_bp q r₃ else ∅)).biUnion singles).card =
            (if P₁ then 3 * (A_bp q r₁).card - (W_bp q r₁).card else 0) +
            (if P₂ then 3 * (A_bp q r₂).card - (W_bp q r₂).card else 0) +
            (if P₃ then 3 * (A_bp q r₃).card - (W_bp q r₃).card else 0) := by
        intro q r₁ r₂ r₃ P₁ P₂ P₃ _ _ _ hq hr₁ hr₂ hr₃ h1q h2q h3q h12 h13 h23
        rw [hbiU (Finset.disjoint_union_left.mpr ⟨hi_d (hA_bp_disj hq hr₁ hr₃ h1q h3q h13),
              hi_d (hA_bp_disj hq hr₂ hr₃ h2q h3q h23)⟩),
            hbiU (hi_d (hA_bp_disj hq hr₁ hr₂ h1q h2q h12)),
            hpc hq hr₁ h1q.symm, hpc hq hr₂ h2q.symm, hpc hq hr₃ h3q.symm]
      let Z0 := (if (A_bp p₀ p₁).card ≥ 2 ∨ u1 = 3 then A_bp p₀ p₁ else ∅) ∪
                (if (A_bp p₀ p₂).card ≥ 2 ∨ u2 = 3 then A_bp p₀ p₂ else ∅) ∪
                (if (A_bp p₀ p₃).card ≥ 2 ∨ u3 = 3 then A_bp p₀ p₃ else ∅)
      let Z1 := (if (A_bp p₁ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₁ p₀ else ∅) ∪
                (if (A_bp p₁ p₂).card ≥ 2 ∨ u2 = 3 then A_bp p₁ p₂ else ∅) ∪
                (if (A_bp p₁ p₃).card ≥ 2 ∨ u3 = 3 then A_bp p₁ p₃ else ∅)
      let Z2 := (if (A_bp p₂ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₂ p₀ else ∅) ∪
                (if (A_bp p₂ p₁).card ≥ 2 ∨ u1 = 3 then A_bp p₂ p₁ else ∅) ∪
                (if (A_bp p₂ p₃).card ≥ 2 ∨ u3 = 3 then A_bp p₂ p₃ else ∅)
      let Z3 := (if (A_bp p₃ p₀).card ≥ 2 ∨ u0 = 3 then A_bp p₃ p₀ else ∅) ∪
                (if (A_bp p₃ p₁).card ≥ 2 ∨ u1 = 3 then A_bp p₃ p₁ else ∅) ∪
                (if (A_bp p₃ p₂).card ≥ 2 ∨ u2 = 3 then A_bp p₃ p₂ else ∅)
      have hsub_S : ∀ {q r : V} {P : Prop} [Decidable P], (if P then A_bp q r else ∅) ⊆ S q := by
        intro q r P _; split_ifs; exact filter_subset _ _; exact empty_subset _
      have hZ0S : Z0 ⊆ S p₀ := union_subset (union_subset hsub_S hsub_S) hsub_S
      have hZ1S : Z1 ⊆ S p₁ := union_subset (union_subset hsub_S hsub_S) hsub_S
      have hZ2S : Z2 ⊆ S p₂ := union_subset (union_subset hsub_S hsub_S) hsub_S
      have hZ3S : Z3 ⊆ S p₃ := union_subset (union_subset hsub_S hsub_S) hsub_S
      have hZ_eq : Zdead = Z0 ∪ Z1 ∪ Z2 ∪ Z3 := by
        dsimp only [Zdead, Z0, Z1, Z2, Z3]; ac_rfl
      rw [hZ_eq,
          hbiU (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono hZ0S hZ3S (hS_disj hp₀N1 hp₃N1 hp03),
             Disjoint.mono hZ1S hZ3S (hS_disj hp₁N1 hp₃N1 hp13)⟩,
            Disjoint.mono hZ2S hZ3S (hS_disj hp₂N1 hp₃N1 hp23)⟩),
          hbiU (Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono hZ0S hZ2S (hS_disj hp₀N1 hp₂N1 hp02),
             Disjoint.mono hZ1S hZ2S (hS_disj hp₁N1 hp₂N1 hp12)⟩),
          hbiU (Disjoint.mono hZ0S hZ1S (hS_disj hp₀N1 hp₁N1 hp01)),
          hbranch3 hp₀N1 hp₁N1 hp₂N1 hp₃N1 hp01.symm hp02.symm hp03.symm hp12 hp13 hp23,
          hbranch3 hp₁N1 hp₀N1 hp₂N1 hp₃N1 hp01 hp12.symm hp13.symm hp02 hp03 hp23,
          hbranch3 hp₂N1 hp₀N1 hp₁N1 hp₃N1 hp02 hp12 hp23.symm hp01 hp03 hp13,
          hbranch3 hp₃N1 hp₀N1 hp₁N1 hp₂N1 hp03 hp13 hp23 hp01 hp02 hp12,
          hW_bp_symm p₁ p₀, hW_bp_symm p₂ p₀, hW_bp_symm p₃ p₀,
          hW_bp_symm p₂ p₁, hW_bp_symm p₃ p₁, hW_bp_symm p₃ p₂]
      ring
    -- Combine Wdead and Zdead with case3_arith!
    have hdead_ge : Wdead.card + (Zdead.biUnion singles).card ≤ (N3 M x \ evenReach M x).card := by
      rw [← card_union_of_disjoint hdisj_WZ]
      exact card_le_card (union_subset hWdead_sub hZdead_sub)
    have harith := case3_arith s01 s02 s03 s12 s13 s23
    unfold c3Ok at harith
    rw [hs01, hs02, hs03, hs12, hs13, hs23] at harith
    dsimp only at harith
    have hu0_ng : ¬ ((A_bp p₀ p₁).card + (A_bp p₀ p₂).card + (A_bp p₀ p₃).card > 3) := by omega
    have hu1_ng : ¬ ((A_bp p₁ p₀).card + (A_bp p₁ p₂).card + (A_bp p₁ p₃).card > 3) := by omega
    have hu23_ng : ¬ ((decide ((A_bp p₂ p₀).card + (A_bp p₂ p₁).card + (A_bp p₂ p₃).card > 3) ||
        decide ((A_bp p₃ p₀).card + (A_bp p₃ p₁).card + (A_bp p₃ p₂).card > 3)) = true) := by
      simp; omega
    have hk_ng : ¬ (4 * ((W_bp p₀ p₁).card + (W_bp p₀ p₂).card + (W_bp p₀ p₃).card +
        (W_bp p₁ p₂).card + (W_bp p₁ p₃).card + (W_bp p₂ p₃).card) ≤ 12) := by
      rw [← hW_card]; exact hsmall
    simp only [hu0_ng, hu1_ng, hu23_ng, hk_ng, Bool.false_eq_true, ↓reduceIte] at harith
    rw [decide_eq_true_eq] at harith
    -- Connect each wDead / sDead term in harith to Wdead.card and Zdead.card WITHOUT case-splitting ifs in omega!
    have h1 : ∀ (b : Bool) (n : ℕ), (if n = 0 then 0 else if b = true then 0 else n) ≤
        (if ¬ b = true then n else 0) := fun b n => by cases b <;> split_ifs <;> omega
    have h2 : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a b n : ℕ),
        (if n = 0 then 0 else (if P then a else 0) + (if Q then b else 0)) ≤
        (if P then a else 0) + (if Q then b else 0) := fun P Q _ _ a b n => by split_ifs <;> omega
    -- Apply h1 and h2 to bound the 6 wDead terms and 6 sDead terms in harith
    have hw01 := h1 ((!e02 && !e12 && (!f2 || e23 && !e03 && !e13)) || (!e03 && !e13 && (!f3 || e23 && !e02 && !e12))) (W_bp p₀ p₁).card
    have hw02 := h1 ((!e01 && !e12 && (!f1 || e13 && !e03 && !e23)) || (!e03 && !e23 && (!f3 || e13 && !e01 && !e12))) (W_bp p₀ p₂).card
    have hw03 := h1 ((!e01 && !e13 && (!f1 || e12 && !e02 && !e23)) || (!e02 && !e23 && (!f2 || e12 && !e01 && !e13))) (W_bp p₀ p₃).card
    have hw12 := h1 ((!e01 && !e02 && (!f0 || e03 && !e13 && !e23)) || (!e13 && !e23 && (!f3 || e03 && !e01 && !e02))) (W_bp p₁ p₂).card
    have hw13 := h1 ((!e01 && !e03 && (!f0 || e02 && !e12 && !e23)) || (!e12 && !e23 && (!f2 || e02 && !e01 && !e03))) (W_bp p₁ p₃).card
    have hw23 := h1 ((!e02 && !e03 && (!f0 || e01 && !e12 && !e13)) || (!e12 && !e13 && (!f1 || e01 && !e02 && !e03))) (W_bp p₂ p₃).card
    have hs01' := h2 ((A_bp p₀ p₁).card ≥ 2 ∨ u1 = 3) ((A_bp p₁ p₀).card ≥ 2 ∨ u0 = 3)
      (3 * (A_bp p₀ p₁).card - (W_bp p₀ p₁).card) (3 * (A_bp p₁ p₀).card - (W_bp p₀ p₁).card) (W_bp p₀ p₁).card
    have hs02' := h2 ((A_bp p₀ p₂).card ≥ 2 ∨ u2 = 3) ((A_bp p₂ p₀).card ≥ 2 ∨ u0 = 3)
      (3 * (A_bp p₀ p₂).card - (W_bp p₀ p₂).card) (3 * (A_bp p₂ p₀).card - (W_bp p₀ p₂).card) (W_bp p₀ p₂).card
    have hs03' := h2 ((A_bp p₀ p₃).card ≥ 2 ∨ u3 = 3) ((A_bp p₃ p₀).card ≥ 2 ∨ u0 = 3)
      (3 * (A_bp p₀ p₃).card - (W_bp p₀ p₃).card) (3 * (A_bp p₃ p₀).card - (W_bp p₀ p₃).card) (W_bp p₀ p₃).card
    have hs12' := h2 ((A_bp p₁ p₂).card ≥ 2 ∨ u2 = 3) ((A_bp p₂ p₁).card ≥ 2 ∨ u1 = 3)
      (3 * (A_bp p₁ p₂).card - (W_bp p₁ p₂).card) (3 * (A_bp p₂ p₁).card - (W_bp p₁ p₂).card) (W_bp p₁ p₂).card
    have hs13' := h2 ((A_bp p₁ p₃).card ≥ 2 ∨ u3 = 3) ((A_bp p₃ p₁).card ≥ 2 ∨ u1 = 3)
      (3 * (A_bp p₁ p₃).card - (W_bp p₁ p₃).card) (3 * (A_bp p₃ p₁).card - (W_bp p₁ p₃).card) (W_bp p₁ p₃).card
    have hs23' := h2 ((A_bp p₂ p₃).card ≥ 2 ∨ u3 = 3) ((A_bp p₃ p₂).card ≥ 2 ∨ u2 = 3)
      (3 * (A_bp p₂ p₃).card - (W_bp p₂ p₃).card) (3 * (A_bp p₃ p₂).card - (W_bp p₂ p₃).card) (W_bp p₂ p₃).card
    rw [hc6_eq, hW_card]
    rw [hWdead_card, hZdead_card] at hdead_ge
    simp only [wDeadP] at hdead_ge
    dsimp only [u0, u1, u2, u3, e01, e02, e03, e12, e13, e23, f0, f1, f2, f3] at hdead_ge hw01 hw02 hw03 hw12 hw13 hw23 hs01' hs02' hs03' hs12' hs13' hs23'
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hdead_ge harith hw01 hw02 hw03 hw12 hw13 hw23
    -- Pure linear combination of inequalities — ZERO if-splitting!
    linarith

/-- Main closure theorem for the no-C9 leaf:
    any finite 4-regular triangle-free C4-free C5-free C8-free C9-free graph has |V| ≥ 101. -/
private theorem card_ge_101 (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no9 : ¬ cycleGraph 9 ⊑ M) :
    101 ≤ Fintype.card V := by
  have per_x : ∀ x : V,
      (evenReach M x).card + 4 + (N3 M x \ evenReach M x).card ≤ Fintype.card V := by
    intro x
    have hn1 : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
    have d_EN1 : Disjoint (evenReach M x) (M.neighborFinset x) := by
      refine disjoint_left.mpr fun w hwx hwn => ?_
      have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hwn
      rcases (mem_filter.mp hwx).2 with rfl | ⟨p, z, q, xp, pz, zq, qw⟩
      · exact xw.ne rfl
      · exact no_odd_le5 tri no5
          (.cons xp (.cons pz (.cons zq (.cons qw (.cons xw.symm .nil)))))
          (by simp; decide) (by simp)
    have d_N3E_N1 : Disjoint (N3 M x \ evenReach M x) (M.neighborFinset x) :=
      Disjoint.mono_left sdiff_subset (N3_disjoint_N1 no4 x)
    have d_E_N3E : Disjoint (evenReach M x) (N3 M x \ evenReach M x) := disjoint_sdiff_self_right
    have h := card_le_univ (evenReach M x ∪ M.neighborFinset x ∪ (N3 M x \ evenReach M x))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d_E_N3E, d_N3E_N1.symm⟩),
        card_union_of_disjoint d_EN1, hn1] at h
    exact h
  have h1 : 2 * ((∑ x : V, (evenReach M x).card) + 4 * Fintype.card V +
      ∑ x : V, (N3 M x \ evenReach M x).card) ≤ 2 * (Fintype.card V * Fintype.card V) := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per_x x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
    omega
  have h2 := sum_evenReach_lower hne reg tri no4 no8
  have h3 : 4 * (∑ x : V, c6Ord M x) ≤
      24 * Fintype.card V + 2 * (∑ x : V, (N3 M x \ evenReach M x).card) := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) =>
      c6Ord_dead_bound reg tri no4 no5 no8 no9 x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hs
    omega
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
  have hquad : 202 * Fintype.card V ≤ 2 * Fintype.card V * Fintype.card V := by
    have : 2 * (Fintype.card V * Fintype.card V) = 2 * Fintype.card V * Fintype.card V := by ring
    omega
  nlinarith

end H3Proof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro V _ M _ hlo hhi hreg hno4 hno8 _ htri _ hno5 _ hno9 _
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h101 := card_ge_101 hne hreg htri hno4 hno5 hno8 hno9
  omega
