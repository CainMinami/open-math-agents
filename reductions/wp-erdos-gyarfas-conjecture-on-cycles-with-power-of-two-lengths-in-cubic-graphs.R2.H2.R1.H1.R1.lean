import OMAReductions.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1
-- Credit: @Qwert-ly

/-!
# Triangle structure and the order of a cubic block

At a vertex outside all triangles, the first two layers already account
for ten vertices. In case of equality, edges between different branches
give two disjoint four-edge paths. If every vertex belongs to a triangle,
the three external neighbors of one triangle lie in three more disjoint
triangles.
-/

namespace OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1_H1_R1

open SimpleGraph
open scoped Classical

/-- The case of disjoint triangles with independent external neighbors. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ z, (G.induce {v | v ≠ z}).Preconnected) →
    (∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    (∀ x y (p : G.Walk x y) (q : G.Walk y x), p.IsPath → q.IsPath →
      p.length = 4 → q.length = 4 → ¬ p.support.tail.Disjoint q.support.tail) →
    Even (Fintype.card V) → 12 ≤ Fintype.card V →
    (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) →
    (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      ∃ x y z, G.Adj a x ∧ G.Adj b y ∧ G.Adj c z ∧
        x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ c ∧ z ≠ a ∧ z ≠ b ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ a b c d e, G.Adj a b → G.Adj a c → G.Adj b c →
      G.Adj a d → G.Adj a e → G.Adj d e →
      (b = d ∧ c = e) ∨ (b = e ∧ c = d)) →
    ∃ (x y : V) (p : G.Walk x y) (q : G.Walk y x) (m : ℕ),
      3 ≤ m ∧ p.IsPath ∧ q.IsPath ∧ p.support.tail.Disjoint q.support.tail ∧
      p.length = 2 ^ m ∧ q.length = 2 ^ m

/-- The case of girth at least five. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ z, (G.induce {v | v ≠ z}).Preconnected) →
    (∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    (∀ x y (p : G.Walk x y) (q : G.Walk y x), p.IsPath → q.IsPath →
      p.length = 4 → q.length = 4 → ¬ p.support.tail.Disjoint q.support.tail) →
    Even (Fintype.card V) → 12 ≤ Fintype.card V →
    (∀ a b c, G.Adj a b → G.Adj a c → ¬ G.Adj b c) →
    ∃ (x y : V) (p : G.Walk x y) (q : G.Walk y x) (m : ℕ),
      3 ≤ m ∧ p.IsPath ∧ q.IsPath ∧ p.support.tail.Disjoint q.support.tail ∧
      p.length = 2 ^ m ∧ q.length = 2 ^ m

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem even_order (deg : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

private theorem other_two (deg : ∀ v, G.degree v = 3) {a v : V} (ha : G.Adj v a) :
    ∃ d e, G.Adj a d ∧ G.Adj a e ∧ d ≠ v ∧ e ≠ v ∧ d ≠ e ∧
      ∀ t, G.Adj a t → t ≠ v → t = d ∨ t = e := by
  have hv : v ∈ G.neighborFinset a := by
    simpa only [mem_neighborFinset] using ha.symm
  have hc : ((G.neighborFinset a).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv, card_neighborFinset_eq_degree, deg]
  obtain ⟨d, e, hde, heq⟩ := Finset.card_eq_two.mp hc
  have mem (t : V) : (t ≠ v ∧ G.Adj a t) ↔ t = d ∨ t = e := by
    simpa only [Finset.mem_erase, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton] using (show t ∈ (G.neighborFinset a).erase v ↔ t ∈ ({d, e} : Finset V)
        from by rw [heq])
  obtain ⟨hd, had⟩ := (mem d).mpr (.inl rfl)
  obtain ⟨he, hae⟩ := (mem e).mpr (.inr rfl)
  exact ⟨d, e, had, hae, hd, he, hde, fun t ht hn => (mem t).mp ⟨hn, ht⟩⟩

private theorem third (deg : ∀ v, G.degree v = 3) {a b : V} (hab : G.Adj a b) (c : V) :
    ∃ x, G.Adj a x ∧ x ≠ b ∧ x ≠ c := by
  obtain ⟨d, e, hd, he, hdb, heb, hde, _⟩ := other_two deg hab.symm
  by_cases h : d = c
  · exact ⟨e, he, heb, fun hec => hde (h.trans hec.symm)⟩
  · exact ⟨d, hd, hdb, h⟩

private def UniqueCommon (G : SimpleGraph V) : Prop :=
  ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

omit [Fintype V] [DecidableRel G.Adj] in
private theorem separated (uc : UniqueCommon G) {a b c x y : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (ax : G.Adj a x) (by' : G.Adj b y) (xb : x ≠ b) (xc : x ≠ c) (yb : y ≠ a) :
    x ≠ y ∧ ¬ G.Adj x y := by
  constructor
  · intro h
    subst y
    exact xc (uc a b x c ab.ne ax by' ac bc)
  · intro xy
    exact yb (uc b x y a (Ne.symm xb) by' xy ab.symm ax.symm)

private theorem ports (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G) :
    (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      ∃ x y z, G.Adj a x ∧ G.Adj b y ∧ G.Adj c z ∧
        x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ c ∧ z ≠ a ∧ z ≠ b ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) := by
  intro a b c ab ac bc
  obtain ⟨x, ax, xb, xc⟩ := third deg ab c
  obtain ⟨y, by', ya, yc⟩ := third deg ab.symm c
  obtain ⟨z, cz, za, zb⟩ := third deg ac.symm b
  obtain ⟨xy, nxy⟩ := separated uc ab ac bc ax by' xb xc ya
  obtain ⟨xz, nxz⟩ := separated uc ac ab bc.symm ax cz xc xb za
  obtain ⟨yz, nyz⟩ := separated uc bc ab.symm ac.symm by' cz yc ya zb
  exact ⟨x, y, z, ax, by', cz, xb, xc, ya, yc, za, zb, xy, xz, yz, nxy, nxz, nyz⟩

private theorem triangles (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G) :
    (∀ a b c d e, G.Adj a b → G.Adj a c → G.Adj b c →
      G.Adj a d → G.Adj a e → G.Adj d e →
      (b = d ∧ c = e) ∨ (b = e ∧ c = d)) := by
  intro a b c d e ab ac bc ad ae de
  by_cases h : b = d
  · subst d
    exact Or.inl ⟨rfl, uc a b c e ab.ne ac bc ae de⟩
  by_cases k : b = e
  · subst e
    exact Or.inr ⟨rfl, uc a b c d ab.ne ac bc ad de.symm⟩
  obtain ⟨x, y, _, _, _, _, _, cover⟩ := other_two deg ab.symm
  have hd := cover d ad (Ne.symm h)
  have he := cover e ae (Ne.symm k)
  have hc := cover c ac bc.ne'
  have hcd : c ≠ d := by
    intro hcd
    subst d
    exact k (uc a c b e ac.ne ab bc.symm ae de)
  have hce : c ≠ e := by
    intro hce
    subst e
    exact h (uc a c b d ac.ne ab bc.symm ad de.symm)
  have hne := de.ne
  grind only

private theorem apart (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G)
    {a b c x y z : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) :
    (x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (y ≠ a ∧ y ≠ b ∧ y ≠ c) ∧ (z ≠ a ∧ z ≠ b ∧ z ≠ c) := by
  have aux (u w : V) (xu : G.Adj x u) (xw : G.Adj x w) (uw : G.Adj u w) :
      u ≠ a ∧ u ≠ b ∧ u ≠ c := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      subst u
      exact (triangles deg uc a x w b c xu.symm uw xw ab ac bc).elim
        (fun t => xb t.1) (fun t => xc t.1)
    · intro h
      subst u
      exact (triangles deg uc b x w a c xu.symm uw xw ab.symm bc ac).elim
        (fun t => xa t.1) (fun t => xc t.1)
    · intro h
      subst u
      exact (triangles deg uc c x w a b xu.symm uw xw ac.symm bc.symm ab).elim
        (fun t => xa t.1) (fun t => xb t.1)
  exact ⟨⟨xa, xb, xc⟩, aux y z xy xz yz, aux z y xz xy yz.symm⟩

private theorem covered_order (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G)
    (ne : Nonempty V) (allTri : ∀ a, ∃ b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :
    12 ≤ Fintype.card V := by
  obtain ⟨a⟩ := ne
  obtain ⟨b, c, ab, ac, bc⟩ := allTri a
  obtain ⟨x, y, z, ax, by', cz, xb, xc, ya, yc, za, zb, xy, xz, yz, nxy, nxz, nyz⟩ :=
    ports deg uc a b c ab ac bc
  obtain ⟨d, e, xd, xe, de⟩ := allTri x
  obtain ⟨f, g, yf, yg, fg⟩ := allTri y
  obtain ⟨h, i, zh, zi, hi⟩ := allTri z
  have tx := apart deg uc ab ac bc xd xe de ax.ne' xb xc
  have ty := apart deg uc ab ac bc yf yg fg ya by'.ne' yc
  have tz := apart deg uc ab ac bc zh zi hi za zb cz.ne'
  have txy := apart deg uc yf yg fg xd xe de xy
    (fun t => nxy (t.symm ▸ yf.symm)) (fun t => nxy (t.symm ▸ yg.symm))
  have txz := apart deg uc zh zi hi xd xe de xz
    (fun t => nxz (t.symm ▸ zh.symm)) (fun t => nxz (t.symm ▸ zi.symm))
  have tyz := apart deg uc zh zi hi yf yg fg yz
    (fun t => nyz (t.symm ▸ zh.symm)) (fun t => nyz (t.symm ▸ zi.symm))
  have nd : [x, d, e, y, f, g, z, h, i, a, b, c].Nodup := by
    simp [tx, ty, tz, txy, txz, tyz, xd.ne, xe.ne, de.ne, yf.ne, yg.ne, fg.ne,
      zh.ne, zi.ne, hi.ne, ab.ne, ac.ne, bc.ne]
  have hu := Finset.card_le_univ [x, d, e, y, f, g, z, h, i, a, b, c].toFinset
  rw [List.toFinset_card_of_nodup nd] at hu
  exact hu

private def NoEight (G : SimpleGraph V) : Prop :=
  ∀ x y (p : G.Walk x y) (q : G.Walk y x), p.IsPath → q.IsPath →
    p.length = 4 → q.length = 4 → ¬ p.support.tail.Disjoint q.support.tail

private structure Leaf (G : SimpleGraph V) (v a d : V) : Prop where
  rootAdj : G.Adj v a
  childAdj : G.Adj a d
  back : d ≠ v
  outside : ¬ G.Adj v d

omit [Fintype V] [DecidableRel G.Adj] in
private theorem distinct (uc : UniqueCommon G) {v a b d f : V}
    (hd : Leaf G v a d) (hf : Leaf G v b f) (ab : a ≠ b) : d ≠ f := by
  intro h
  subst f
  exact hd.back (uc a b d v ab hd.childAdj hf.childAdj hd.rootAdj.symm hf.rootAdj.symm)

-- Edges between the second layers of two branches.
private def Link (G : SimpleGraph V) (v a b : V) : Prop :=
  ∃ d f, Leaf G v a d ∧ Leaf G v b f ∧ G.Adj d f

omit [Fintype V] [DecidableRel G.Adj] in
private theorem fork (uc : UniqueCommon G) (short : NoEight G)
    {v a b c d e f g : V} (hd : Leaf G v a d) (he : Leaf G v a e)
    (hf : Leaf G v b f) (hg : Leaf G v c g)
    (ab : a ≠ b) (ac : a ≠ c) (de : d ≠ e) (df : G.Adj d f) (eg : G.Adj e g) :
    b = c := by
  by_contra bc
  have dg := distinct uc hd hg ac
  have ef := distinct uc he hf ab
  have fg := distinct uc hf hg bc
  obtain ⟨va, ad, dv, nd⟩ := hd
  obtain ⟨_, ae, ev, ne⟩ := he
  obtain ⟨vb, bf, fv, nf⟩ := hf
  obtain ⟨vc, cg, gv, ng⟩ := hg
  have hv := And.intro va.ne (And.intro vb.ne vc.ne)
  have hcross := And.intro df.ne eg.ne
  let p : G.Walk v a := .cons vb (.cons bf (.cons df.symm (.cons ad.symm .nil)))
  let q : G.Walk a v := .cons ae (.cons eg (.cons cg.symm (.cons vc.symm .nil)))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    change [v, b, f, d, a].Nodup
    simp
    grind only
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    change [a, e, g, c, v].Nodup
    simp
    grind only
  apply short v a p q hp hq rfl rfl
  change [b, f, d, a].Disjoint [e, g, c, v]
  rw [List.disjoint_left]
  intro t ht hu
  simp at ht hu
  grind only

private theorem full_layers (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G)
    {v : V} (free : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b)
    (small : Fintype.card V ≤ 10) (a b c : V)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ t, t ≠ v → ¬ G.Adj v t → ∃ u, Leaf G v u t := by
  obtain ⟨d, e, ad, ae, dv, ev, de, _⟩ := other_two deg va
  obtain ⟨f, g, bf, bg, fv, gv, fg, _⟩ := other_two deg vb
  obtain ⟨h, i, ch, ci, hv, iv, hi, _⟩ := other_two deg vc
  have leaf {u w : V} (vu : G.Adj v u) (uw : G.Adj u w) (wv : w ≠ v) :
      Leaf G v u w := ⟨vu, uw, wv, fun vw => free u w vu vw uw⟩
  have ld := leaf va ad dv
  have le := leaf va ae ev
  have lf := leaf vb bf fv
  have lg := leaf vb bg gv
  have lh := leaf vc ch hv
  have li := leaf vc ci iv
  have nd : [v, a, b, c, d, e, f, g, h, i].Nodup := by
    have roots := And.intro va.ne (And.intro vb.ne vc.ne)
    have od := ld.outside
    have oe := le.outside
    have of' := lf.outside
    have og := lg.outside
    have oh := lh.outside
    have oi := li.outside
    have df := distinct uc ld lf ab
    have dg := distinct uc ld lg ab
    have dh := distinct uc ld lh ac
    have di := distinct uc ld li ac
    have ef := distinct uc le lf ab
    have eg := distinct uc le lg ab
    have eh := distinct uc le lh ac
    have ei := distinct uc le li ac
    have fh := distinct uc lf lh bc
    have fi := distinct uc lf li bc
    have gh := distinct uc lg lh bc
    have gi := distinct uc lg li bc
    have ne_adj {x y : V} (hx : G.Adj v x) (hy : ¬ G.Adj v y) : x ≠ y := fun e => hy (e ▸ hx)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨roots.1, roots.2.1, roots.2.2, Ne.symm dv, Ne.symm ev, Ne.symm fv, Ne.symm gv, Ne.symm hv, Ne.symm iv⟩,
      ⟨ab, ac, ne_adj va od, ne_adj va oe, ne_adj va of', ne_adj va og, ne_adj va oh, ne_adj va oi⟩,
      ⟨bc, ne_adj vb od, ne_adj vb oe, ne_adj vb of', ne_adj vb og, ne_adj vb oh, ne_adj vb oi⟩,
      ⟨ne_adj vc od, ne_adj vc oe, ne_adj vc of', ne_adj vc og, ne_adj vc oh, ne_adj vc oi⟩,
      ⟨de, df, dg, dh, di⟩,
      ⟨ef, eg, eh, ei⟩,
      ⟨fg, fh, fi⟩,
      ⟨gh, gi⟩,
      hi⟩
  intro t tv nt
  have cover : t ∈ [v, a, b, c, d, e, f, g, h, i] := by
    by_contra ht
    have more := List.nodup_cons.mpr ⟨ht, nd⟩
    have hu := Finset.card_le_univ [t, v, a, b, c, d, e, f, g, h, i].toFinset
    rw [List.toFinset_card_of_nodup more] at hu
    exact (by decide : ¬ 11 ≤ 10) (le_trans hu small)
  simp at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (tv rfl).elim
  · exact (nt va).elim
  · exact (nt vb).elim
  · exact (nt vc).elim
  · exact ⟨a, ld⟩
  · exact ⟨a, le⟩
  · exact ⟨b, lf⟩
  · exact ⟨b, lg⟩
  · exact ⟨c, lh⟩
  · exact ⟨c, li⟩

private theorem matching (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G)
    (short : NoEight G) {v : V}
    (free : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b)
    (full : ∀ t, t ≠ v → ¬ G.Adj v t → ∃ u, Leaf G v u t)
    (a : V) (va : G.Adj v a) :
    ∃ b, G.Adj v b ∧ a ≠ b ∧ Link G v a b ∧ ∀ c, a ≠ c → Link G v a c → b = c := by
  obtain ⟨d, e, ad, ae, dv, ev, de, cover⟩ := other_two deg va
  have hd : Leaf G v a d := ⟨va, ad, dv, fun vd => free a d va vd ad⟩
  have he : Leaf G v a e := ⟨va, ae, ev, fun ve => free a e va ve ae⟩
  have cross (u w : V) (hu : Leaf G v a u)
      (all : ∀ t, G.Adj a t → t ≠ v → t = u ∨ t = w) :
      ∃ b f, a ≠ b ∧ Leaf G v b f ∧ G.Adj u f := by
    obtain ⟨f, uf, fa, fw⟩ := third deg hu.childAdj.symm w
    have fv : f ≠ v := by
      intro h
      subst f
      exact hu.outside uf.symm
    have nf : ¬ G.Adj v f := fun vf =>
      fa (uc v u f a (Ne.symm hu.back) vf uf va hu.childAdj.symm)
    obtain ⟨b, hf⟩ := full f fv nf
    refine ⟨b, f, ?_, hf, uf⟩
    intro h
    subst b
    exact (all f hf.childAdj fv).elim uf.ne' fw
  obtain ⟨b, f, ab, hf, df⟩ := cross d e hd cover
  obtain ⟨b', g, ab', hg, eg⟩ := cross e d he (fun t ht hn => Or.symm (cover t ht hn))
  have same := fork uc short hd he hf hg ab ab' de df eg
  subst b'
  refine ⟨b, hf.rootAdj, ab, ⟨d, f, hd, hf, df⟩, ?_⟩
  rintro c ac ⟨u, w, hu, hw, uw⟩
  by_cases h : d = u
  · subst u
    exact fork uc short he hd hg hw ab ac (Ne.symm de) eg uw
  · exact fork uc short hd hu hf hw ab ac h df uw

private theorem large_star (deg : ∀ v, G.degree v = 3) (uc : UniqueCommon G)
    (short : NoEight G) {v : V}
    (free : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) :
    10 < Fintype.card V := by
  by_contra! small
  have pos : 0 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, deg]
    decide
  obtain ⟨a, ha⟩ := Finset.card_pos.mp pos
  have va : G.Adj v a := by simpa only [mem_neighborFinset] using ha
  obtain ⟨b, c, vb, vc, ba, ca, bc, cover⟩ := other_two deg va.symm
  have full := full_layers deg uc free small a b c va vb vc (Ne.symm ba) (Ne.symm ca) bc
  have partner := matching deg uc short free full
  have rev {x y : V} : Link G v x y → Link G v y x := by
    rintro ⟨u, w, hu, hw, uw⟩
    exact ⟨w, u, hw, hu, uw.symm⟩
  obtain ⟨x, vx, ax, lax, ua⟩ := partner a va
  obtain ⟨y, vy, by', lby, ub⟩ := partner b vb
  obtain ⟨z, vz, cz, lcz, uc'⟩ := partner c vc
  have layer (t : V) (vt : G.Adj v t) : t = a ∨ t = b ∨ t = c :=
    if h : t = a then Or.inl h else Or.inr (cover t vt h)
  have h₁ := layer x vx
  have h₂ := layer y vy
  have h₃ := layer z vz
  have hab : x = b → y = a := fun h => ub a ba (rev (h ▸ lax))
  have hac : x = c → z = a := fun h => uc' a ca (rev (h ▸ lax))
  have hba : y = a → x = b := fun h => ua b (Ne.symm ba) (rev (h ▸ lby))
  have hbc : y = c → z = b := fun h => uc' b (Ne.symm bc) (rev (h ▸ lby))
  have hca : z = a → x = c := fun h => ua c (Ne.symm ca) (rev (h ▸ lcz))
  have hcb : z = b → y = c := fun h => ub c bc (rev (h ▸ lcz))
  grind only

theorem main : H1 → H2 →
    OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1.H1 := by
  intro withTri withoutTri V _ G _ ne deg conn cycles uc short
  have evenN := even_order deg
  have size : 12 ≤ Fintype.card V := by
    by_cases allTri : ∀ a, ∃ b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · exact covered_order deg uc ne allTri
    · obtain ⟨v, hv⟩ := not_forall.mp allTri
      have free : ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b :=
        fun a b va vb ab => hv ⟨a, b, va, vb, ab⟩
      have gt := large_star deg uc short free
      obtain ⟨k, hk⟩ := evenN
      omega
  by_cases tri : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · exact withTri V G ne deg conn cycles uc short evenN size tri (ports deg uc) (triangles deg uc)
  · exact withoutTri V G ne deg conn cycles uc short evenN size
      (fun a b c ab ac bc => tri ⟨a, b, c, ab, ac, bc⟩)

end OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2_H2_R1_H1_R1
