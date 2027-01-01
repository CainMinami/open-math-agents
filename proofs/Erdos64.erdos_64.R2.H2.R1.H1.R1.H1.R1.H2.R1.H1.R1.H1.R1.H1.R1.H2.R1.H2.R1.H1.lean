import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Proof of `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`.

Credits: Builds directly on Odysseus's `routeReach` and `N2 \ A` dead-space proof
(`429d193f`, `a8add998`), sharpened by retaining the non-C5 neighbors `N1(x) \ bN1(x)`
to obtain `125 * |V| ≤ |V|^2 + ∑ |bN1| + 2 * ∑ c6Ord + ∑ |A|` without `¬C5` or `¬C7`.
-/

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

private lemma sum_routeReach_lower (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    216 * Fintype.card V ≤
      2 * (∑ x : V, (routeReach M x).card) + 4 * (∑ x : V, c6Ord M x) := by
  -- For each x, let Coll x be the Finset of ordered colliding triples (z₁, z₂, y)
  let route (x z y : V) := ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
    x ≠ z ∧ p ≠ q ∧ z ≠ y
  let Coll (x : V) : Finset (V × V × V) :=
    ((N2 M x) ×ˢ ((N2 M x) ×ˢ (routeReach M x))).filter fun t =>
      t.1 ≠ t.2.1 ∧ route x t.1 t.2.2 ∧ route x t.2.1 t.2.2
  -- Step 1: 216 ≤ 2 * |routeReach M x| + |Coll x| for every x
  have per_x : ∀ x : V, 216 ≤ 2 * (routeReach M x).card + (Coll x).card := by
    intro x
    let T := routeReach M x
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
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨yx, mem_filter.mpr ⟨mem_univ _, .inr ⟨p, z, q, xp, pz, zq, qy⟩⟩⟩,
           z, hz, p, q, xp, pz, zq, qy, zx.symm, qp.symm, yz.symm⟩,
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
    have hT : T.card = (routeReach M x).card := rfl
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


private noncomputable def bN1set (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun y : V => M.Adj x y ∧
    ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧ z ≠ x ∧ q ≠ p

private noncomputable def Aset (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun z : V => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧
    ∃ w z', z' ≠ z ∧ z' ≠ x ∧ ¬ M.Adj x w ∧ (∃ p', M.Adj x p' ∧ M.Adj p' z') ∧
      M.Adj z w ∧ M.Adj z' w

private theorem card_ge_101_of_sum_le (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (hsum : (∑ x : V, (bN1set M x).card) + 2 * (∑ x : V, c6Ord M x) +
      (∑ x : V, (Aset M x).card) ≤ 24 * Fintype.card V) :
    101 ≤ Fintype.card V := by
  have per_x : ∀ x : V, (routeReach M x).card + 17 ≤
      Fintype.card V + (bN1set M x).card + (Aset M x).card := by
    intro x
    let W : Finset V := (N3 M x).filter fun w => 2 ≤ (D M x w).card
    let Ax : Finset V := W.biUnion (D M x)
    have hAx_sub : Ax ⊆ N2 M x := by
      intro y hy
      obtain ⟨w, _, hyw⟩ := mem_biUnion.mp hy
      exact (mem_inter.mp hyw).2
    have hAx_sub_A : Ax ⊆ Aset M x := by
      intro z hz
      obtain ⟨w, hwW, hzw⟩ := mem_biUnion.mp hz
      obtain ⟨hw3, hw2⟩ := mem_filter.mp hwW
      obtain ⟨hzx, hp⟩ := (mem_N2_iff x z).mp (mem_inter.mp hzw).2
      have hzw_adj : M.Adj z w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hzw).1).symm
      have hnxw : ¬ M.Adj x w := fun h =>
        (disjoint_left.mp (N3_disjoint_N1 no4 x) hw3) ((M.mem_neighborFinset _ _).mpr h)
      obtain ⟨z', hz'D, hz'ne⟩ : ∃ z' ∈ D M x w, z' ≠ z := by
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D M x w).card)
        by_cases huz : u = z
        · exact ⟨v, hv, fun hvz => huv (huz.trans hvz.symm)⟩
        · exact ⟨u, hu, huz⟩
      obtain ⟨hz'x, hp'⟩ := (mem_N2_iff x z').mp (mem_inter.mp hz'D).2
      have hz'w_adj : M.Adj z' w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz'D).1).symm
      exact mem_filter.mpr ⟨mem_univ _, hzx, hp, w, z', hz'ne, hz'x, hnxw, hp', hzw_adj, hz'w_adj⟩
    have hAx_le_A : Ax.card ≤ (Aset M x).card := card_le_card hAx_sub_A
    have hbN1_sub : bN1set M x ⊆ M.neighborFinset x := by
      intro y hy
      exact (M.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2.1
    have hRN1 : Disjoint (routeReach M x) (M.neighborFinset x \ bN1set M x) := by
      refine disjoint_left.mpr fun y hyR hy1 => ?_
      obtain ⟨hyN1, hyNotB⟩ := mem_sdiff.mp hy1
      obtain ⟨_, z, _, p, q, xp, pz, zq, qy, xz, pq, _⟩ := mem_filter.mp hyR
      exact hyNotB (mem_filter.mpr ⟨mem_univ _, (M.mem_neighborFinset _ _).mp hyN1,
        p, z, q, xp, pz, zq, qy, xz.symm, pq.symm⟩)
    have hRN2 : Disjoint (routeReach M x) (N2 M x \ Ax) := by
      refine disjoint_left.mpr fun y hyR hy2 => ?_
      obtain ⟨hyN2, hyNotA⟩ := mem_sdiff.mp hy2
      obtain ⟨_, z, hz2, p, q, xp, pz, zq, qy, xz, pq, zy⟩ := mem_filter.mp hyR
      have hq3 : q ∈ N3 M x := mem_filter.mpr ⟨mem_univ _, z, hz2, zq, fun r xr rz => by
        have hrp : r = p := uniqueCommon no4 xz xr rz.symm xp pz.symm
        exact hrp ▸ pq.symm⟩
      have hzD : z ∈ D M x q := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr zq.symm, hz2⟩
      have hyD : y ∈ D M x q := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr qy, hyN2⟩
      have hqW : q ∈ W := mem_filter.mpr ⟨hq3, by
        have hsub : ({z, y} : Finset V) ⊆ D M x q := by
          intro u hu; rcases mem_insert.mp hu with rfl | hu
          · exact hzD
          · rw [mem_singleton.mp hu]; exact hyD
        have := card_le_card hsub
        rwa [card_pair zy] at this⟩
      exact hyNotA (mem_biUnion.mpr ⟨q, hqW, hyD⟩)
    have hN1N2 : Disjoint (M.neighborFinset x \ bN1set M x) (N2 M x \ Ax) := by
      refine disjoint_left.mpr fun y hy1 hy2 => ?_
      have xy : M.Adj x y := (M.mem_neighborFinset _ _).mp (mem_sdiff.mp hy1).1
      obtain ⟨_, p, xp, py⟩ := (mem_N2_iff x y).mp (mem_sdiff.mp hy2).1
      exact tri x p y xp py xy.symm
    have hx_not_U : x ∉ (routeReach M x ∪ (M.neighborFinset x \ bN1set M x) ∪ (N2 M x \ Ax)) := by
      intro hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact (mem_erase.mp (mem_filter.mp hx).1).1 rfl
        · exact ((M.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1).ne rfl
      · exact ((mem_N2_iff x x).mp (mem_sdiff.mp hx).1).1 rfl
    have hcard_U : (insert x (routeReach M x ∪ (M.neighborFinset x \ bN1set M x) ∪ (N2 M x \ Ax))).card ≤
        Fintype.card V := card_le_univ _
    rw [card_insert_of_notMem hx_not_U,
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hRN2, hN1N2⟩),
        card_union_of_disjoint hRN1,
        card_sdiff_of_subset hbN1_sub,
        card_neighborFinset_eq_degree, reg x,
        card_sdiff_of_subset hAx_sub, N2_card reg no4 x] at hcard_U
    have hbN1_4 : (bN1set M x).card ≤ 4 := by
      have := card_le_card hbN1_sub
      rwa [card_neighborFinset_eq_degree, reg x] at this
    have hAx12 : Ax.card ≤ 12 := (card_le_card hAx_sub).trans (N2_card reg no4 x).le
    omega
  have h1 : 2 * (∑ x : V, (routeReach M x).card) + 34 * Fintype.card V ≤
      2 * (Fintype.card V * Fintype.card V) + 2 * (∑ x : V, (bN1set M x).card) +
      2 * (∑ x : V, (Aset M x).card) := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per_x x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
    omega
  have h2 := sum_routeReach_lower hne reg tri no4 no8
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
  have hquad : 101 * Fintype.card V ≤ Fintype.card V * Fintype.card V := by omega
  nlinarith

end H3Proof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ M _ c6 bN1 A hlo hhi hreg hno4 hno8 _ htri _ _ _ _ _ hsum
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsum' : (∑ x : V, (bN1set M x).card) + 2 * (∑ x : V, c6Ord M x) +
      (∑ x : V, (Aset M x).card) ≤ 24 * Fintype.card V := by
    have heq : (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
        (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
        M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) = ∑ x : V, c6Ord M x :=
      sum_congr rfl fun x _ => c6Ord_eq_triple_card hno4 x
    simpa only [bN1set, Aset, bN1, A, c6, heq] using hsum
  have h101 := card_ge_101_of_sum_le hne hreg htri hno4 hno8 hsum'
  omega
