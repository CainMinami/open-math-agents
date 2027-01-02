import OMAReductions.R_mo_109537_R1_H1_R1

/-!
This formalizes the known finite comparison (1) in ShortSpan.md, sections 1–5,
linked from the 2026-12-27 10:56 note at https://lefttosolve.com/p/mo-109537/agent.txt
(revision c17d956a5e5858e1d1a04864771f71c4ba91c552, Proofs/Percolation/ShortSpan.md).
We keep the pivotal test on the full board while restricting only the witness.

The proof uses signed flux for the order of the visits, the four functions
theorem for the weighted count, and a swap with independent bits to average
over the unexposed bonds. Growth and wider returns are separate hypotheses.
-/

namespace ShortCrossing
open OMA.S_mo_109537 SimpleGraph Finset

variable {w h : ℕ} {ω η : Configuration w h} {u v l r : Vertex w h}

private lemma exit_edge {X : Type} {G : SimpleGraph X} {x y : X}
    (p : G.Reachable x y) (P : X → Prop) (hx : P x) (hy : ¬ P y) :
    ∃ a b, P a ∧ G.Adj a b ∧ ¬ P b := by
  obtain ⟨q⟩ := p
  induction q with
  | nil => exact (hy hx).elim
  | @cons a b c e _ ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a, b, hx, e, hb⟩

private lemma subgraph (sub : η ⊆ ω) : openGraph η ≤ openGraph ω := by
  intro a b e
  rw [openGraph, fromEdgeSet_adj] at e ⊢
  exact ⟨sub e.1, e.2⟩

/-- Any path blocked by deleting one edge reaches an endpoint before that edge. -/
private lemma first_end (p : (openGraph η).Reachable l r)
    (fail : ¬ (openGraph (η.erase s(u,v))).Reachable l r) :
    (openGraph (η.erase s(u,v))).Reachable l u ∨
    (openGraph (η.erase s(u,v))).Reachable l v := by
  obtain ⟨a,b,ha,e,hb⟩ := exit_edge p ((openGraph (η.erase s(u,v))).Reachable l) .rfl fail
  have eq : s(a,b) = s(u,v) := by
    by_contra ne
    apply hb
    apply ha.trans
    apply Adj.reachable
    rw [openGraph, fromEdgeSet_adj] at e ⊢
    exact ⟨mem_erase.mpr ⟨ne, e.1⟩, e.2⟩
  rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl ha
  · exact Or.inr ha

/-- A witness may discard edges, but it cannot reverse the pivotal orientation. -/
private lemma split_witness (piv : OrientedPivotal ω v u)
    (sub : η ⊆ ω) (hl : l.1.val = 0) (hr : r.1.val = w)
    (p : (openGraph η).Reachable l r) :
    s(v,u) ∈ η ∧
    (openGraph (η.erase s(v,u))).Reachable l v ∧
    (openGraph (η.erase s(v,u))).Reachable u r := by
  obtain ⟨_,no,⟨a,ha,av⟩,⟨b,hb,ub⟩⟩ := piv
  have inc := subgraph (show η.erase s(v,u) ⊆ ω.erase s(v,u) from erase_subset_erase _ sub)
  have fail : ¬ (openGraph (η.erase s(v,u))).Reachable l r :=
    fun q => no ⟨l,r,hl,hr,q.mono inc⟩
  refine ⟨?_, (first_end p fail).resolve_right ?_, ?_⟩
  · by_contra hn
    exact fail (by rwa [erase_eq_of_notMem hn])
  · exact fun q => no ⟨l,b,hl,hb,(q.mono inc).trans ub⟩
  · have rev := first_end (u := v) (v := u) p.symm (fun q => fail q.symm)
    exact (rev.resolve_left fun q => no ⟨a,r,ha,hr,av.trans (q.mono inc).symm⟩).symm

/-- Keep all vertices but isolate those outside the specified side. -/
private def side {X : Type} (G : SimpleGraph X) (P : X → Prop) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ P x ∧ P y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private lemma side_le {X : Type} (G : SimpleGraph X) (P : X → Prop) : side G P ≤ G :=
  fun _ _ e => e.1

private lemma portal {X : Type} {G : SimpleGraph X} {x y : X}
    (p : G.Reachable x y) (P : X → Prop) (hx : P x) (hy : ¬ P y) :
    ∃ a b, (side G P).Reachable x a ∧ P a ∧ G.Adj a b ∧ ¬ P b := by
  obtain ⟨a,b,⟨q,ha⟩,e,hb⟩ := exit_edge p
    (fun z => (side G P).Reachable x z ∧ P z) ⟨.rfl,hx⟩ (fun h => hy h.2)
  refine ⟨a,b,q,ha,e,fun h => hb ⟨q.trans (Adj.reachable ?_),h⟩⟩
  exact ⟨e,ha,h⟩

private def LeftOf (i : ℕ) (x : Vertex w h) := x.1.val ≤ i
private def RightOf (i : ℕ) (x : Vertex w h) := i < x.1.val

private structure Lane (G : SimpleGraph (Vertex w h)) (i : ℕ) (x y : Vertex w h) : Prop where
  edge : G.Adj x y
  left : x.1.val = i
  right : y.1.val = i + 1
  row : x.2 = y.2

variable {G : SimpleGraph (Vertex w h)} {i : ℕ} {a b c d : Vertex w h}

private lemma lane_of_adj (sub : G ≤ grid w h) (e : G.Adj a b)
    (ha : a.1.val ≤ i) (hb : i < b.1.val) : Lane G i a b := by
  have g : Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val = 1 := sub e
  simp only [Nat.dist] at g
  exact ⟨e, by omega, by omega, Fin.ext (by omega)⟩

private lemma Lane.same {H : SimpleGraph (Vertex w h)}
    (p : Lane G i a b) (q : Lane H i c d) (e : a.2.val = c.2.val) :
    a = c ∧ b = d := by
  have ac := Fin.ext e
  exact ⟨Prod.ext (Fin.ext (p.left.trans q.left.symm)) ac,
    Prod.ext (Fin.ext (p.right.trans q.right.symm)) (p.row.symm.trans (ac.trans q.row))⟩

private lemma enter_left (sub : G ≤ grid w h) (p : G.Reachable l r)
    (hl : l.1.val ≤ i) (hr : i < r.1.val) :
    ∃ a b, Lane G i a b ∧ (side G (LeftOf i)).Reachable l a := by
  obtain ⟨a,b,q,ha,e,hb⟩ := portal p (LeftOf i) hl (Nat.not_le.mpr hr)
  exact ⟨a,b,lane_of_adj sub e ha (Nat.lt_of_not_ge hb),q⟩

private lemma enter_right (sub : G ≤ grid w h) (p : G.Reachable l r)
    (hl : l.1.val ≤ i) (hr : i < r.1.val) :
    ∃ a b, Lane G i a b ∧ (side G (RightOf i)).Reachable b r := by
  obtain ⟨b,a,q,hb,e,ha⟩ := portal p.symm (RightOf i) hr (Nat.not_lt.mpr hl)
  exact ⟨a,b,lane_of_adj sub e.symm (Nat.le_of_not_gt ha) hb,q.symm⟩

/-- Two disjoint connections in a strip with just two available rows.
The first and last cut edges on each connection must coincide. -/
private lemma pair_lanes (sub : G ≤ grid w h)
    (lv : G.Reachable l v) (ur : G.Reachable u r) (sep : ¬ G.Reachable l r)
    (hl : l.1.val ≤ i) (hu : u.1.val ≤ i) (hv : i < v.1.val) (hr : i < r.1.val)
    (few : ∀ {a b c d x y : Vertex w h}, Lane G i a b → Lane G i c d →
      Lane G i x y → a.2.val ≠ c.2.val → x.2.val = a.2.val ∨ x.2.val = c.2.val) :
    ∃ a b c d, Lane G i a b ∧ Lane G i c d ∧ a.2.val ≠ c.2.val ∧
      (side G (LeftOf i)).Reachable l a ∧ (side G (RightOf i)).Reachable b v ∧
      (side G (LeftOf i)).Reachable u c ∧ (side G (RightOf i)).Reachable d r := by
  obtain ⟨a,b,ab,la⟩ := enter_left sub lv hl hv
  obtain ⟨c,d,cd,dr⟩ := enter_right sub ur hu hr
  have to_a := la.mono (side_le G _)
  have from_d := dr.mono (side_le G _)
  have ne : a.2.val ≠ c.2.val := by
    intro eq
    obtain ⟨rfl,rfl⟩ := ab.same cd eq
    exact sep (to_a.trans (ab.edge.reachable.trans from_d))
  refine ⟨a,b,c,d,ab,cd,ne,la,?_,?_,dr⟩
  · obtain ⟨x,y,xy,yv⟩ := enter_right sub lv hl hv
    rcases few ab cd xy ne with e | e
    · rwa [← (xy.same ab e).2]
    · rw [(xy.same cd e).2] at yv
      exact (sep (lv.trans ((yv.mono (side_le G _)).symm.trans from_d))).elim
  · obtain ⟨x,y,xy,ux⟩ := enter_left sub ur hu hr
    rcases few ab cd xy ne with e | e
    · rw [(xy.same ab e).1] at ux
      exact (sep (to_a.trans ((ux.mono (side_le G _)).symm.trans ur))).elim
    · rwa [← (xy.same cd e).1]


private def Band (η : Configuration w h) (i k span : ℕ) :=
  ∀ x y : Vertex w h, s(x,y) ∈ η → x.1.val = i → x.1.val < y.1.val →
    k ≤ x.2.val ∧ x.2.val ≤ k + span

private lemma lane_rows {k span : ℕ} (band : Band η i k span)
    (mark : Lane (openGraph η) i u v)
    (p : Lane (openGraph (η.erase s(v,u))) i a b) :
    k ≤ a.2.val ∧ a.2.val ≤ k + span ∧ a.2.val ≠ u.2.val := by
  have he : s(a,b) ∈ η.erase s(v,u) := by have e := p.edge; rw [openGraph, fromEdgeSet_adj] at e; exact e.1
  obtain ⟨hne,hm⟩ := mem_erase.mp he
  have row := band a b hm p.left (by rw [p.left,p.right]; omega)
  refine ⟨row.1,row.2,fun eq => hne ?_⟩
  obtain ⟨rfl,rfl⟩ := p.same mark eq
  exact Sym2.eq_swap

private lemma four_rows {k m x y z : ℕ}
    (hm : k ≤ m ∧ m ≤ k + 2)
    (hx : k ≤ x ∧ x ≤ k + 2 ∧ x ≠ m)
    (hy : k ≤ y ∧ y ≤ k + 2 ∧ y ≠ m)
    (hz : k ≤ z ∧ z ≤ k + 2 ∧ z ≠ m)
    (ne : x ≠ y) : z = x ∨ z = y := by omega

/-- The four segments on the two sides of the cut, all still connected
after the pivotal is deleted. The terminal paths and the return paths in
each half belong to different components, even in the full deletion graph. -/
private structure ThreeVisits (ω : Configuration w h) (u v : Vertex w h)
    (k : ℕ) (l r a b c d : Vertex w h) : Prop where
  source : l.1.val = 0
  sink : r.1.val = w
  barrier : ¬ Crosses (ω.erase s(v,u))
  mark : Lane (openGraph ω) u.1.val u v
  first : Lane (openGraph ω) u.1.val a b
  last : Lane (openGraph ω) u.1.val c d
  markedRow : k ≤ u.2.val ∧ u.2.val ≤ k + 2
  firstRow : k ≤ a.2.val ∧ a.2.val ≤ k + 2 ∧ a.2.val ≠ u.2.val
  lastRow : k ≤ c.2.val ∧ c.2.val ≤ k + 2 ∧ c.2.val ≠ u.2.val
  distinct : a.2.val ≠ c.2.val
  start : (side (openGraph (ω.erase s(v,u))) (LeftOf u.1.val)).Reachable l a
  turnR : (side (openGraph (ω.erase s(v,u))) (RightOf u.1.val)).Reachable b v
  turnL : (side (openGraph (ω.erase s(v,u))) (LeftOf u.1.val)).Reachable u c
  finish : (side (openGraph (ω.erase s(v,u))) (RightOf u.1.val)).Reachable d r

section
variable [Fintype (grid w h).edgeSet]

private lemma grid_sub (valid : ω ⊆ (grid w h).edgeFinset) : openGraph ω ≤ grid w h := by
  intro x y e
  rw [openGraph, fromEdgeSet_adj] at e
  have mem := valid e.1
  rw [mem_edgeFinset, mem_edgeSet] at mem
  exact mem

private lemma west_visits (valid : ω ⊆ (grid w h).edgeFinset)
    (piv : OrientedPivotal ω v u) (west : u.1.val < v.1.val)
    {k : ℕ} (sub : η ⊆ ω) (cross : Crosses η) (band : Band η u.1.val k 2) :
    ∃ l r a b c d, ThreeVisits ω u v k l r a b c d := by
  obtain ⟨l,r,hl,hr,p⟩ := cross
  obtain ⟨mem,lv,ur⟩ := split_witness piv sub hl hr p
  have inc := subgraph (show η.erase s(v,u) ⊆ ω.erase s(v,u) from erase_subset_erase _ sub)
  have incl := subgraph (show η.erase s(v,u) ⊆ ω from (erase_subset _ _).trans sub)
  have m : (openGraph η).Adj u v := by
    rw [openGraph, fromEdgeSet_adj]
    exact ⟨by rw [Sym2.eq_swap]; exact mem,fun e => (Nat.ne_of_lt west) (congrArg (·.1.val) e)⟩
  have mark := lane_of_adj ((subgraph sub).trans (grid_sub valid)) m le_rfl west
  have rm := band u v (by rw [Sym2.eq_swap]; exact mem) rfl west
  have rows := fun {a b} (e : Lane (openGraph (η.erase s(v,u))) u.1.val a b) =>
    lane_rows band mark e
  obtain ⟨a,b,c,d,ab,cd,ne,la,bv,uc,dr⟩ := pair_lanes (incl.trans (grid_sub valid))
    lv ur (fun lr => piv.2.1 ⟨l,r,hl,hr,lr.mono inc⟩)
    (i := u.1.val) (by omega) le_rfl west (by omega)
    (fun ab cd xy => four_rows rm (rows ab) (rows cd) (rows xy))
  have lift (P : Vertex w h → Prop) :
      side (openGraph (η.erase s(v,u))) P ≤ side (openGraph (ω.erase s(v,u))) P :=
    fun _ _ e => ⟨inc e.1,e.2⟩
  exact ⟨l,r,a,b,c,d,hl,hr,piv.2.1,⟨subgraph sub m,rfl,mark.right,mark.row⟩,
    ⟨incl ab.edge,ab.left,ab.right,ab.row⟩,⟨incl cd.edge,cd.left,cd.right,cd.row⟩,
    rm,rows ab,rows cd,ne,la.mono (lift _),bv.mono (lift _),uc.mono (lift _),dr.mono (lift _)⟩

end

/- A discrete separation argument. Measure the signed vertical flux of
a walk through a horizontal ray pointing towards the terminal column.
Sliding the ray's base along a disjoint edge changes its flux by a
potential difference, which vanishes at the two frontier endpoints. -/

private structure Frame (G : SimpleGraph (Vertex w h)) (col : Vertex w h → ℕ) : Prop where
  coord : ∀ {x y}, col x = col y → x.2.val = y.2.val → x = y
  steps : ∀ {x y}, G.Adj x y →
    Nat.dist (col x) (col y) + Nat.dist x.2.val y.2.val = 1

private def above (x a : Vertex w h) : ℤ := if x.2.val < a.2.val then 1 else 0

private def flux (col : Vertex w h → ℕ) (x a b : Vertex w h) : ℤ :=
  if col a < col x ∧ col b < col x then above x b - above x a else 0

private def strip (col : Vertex w h → ℕ) (x y a : Vertex w h) : ℤ :=
  if col a < col x ∧ col a < col y then above x a - above y a else 0

variable {col : Vertex w h → ℕ} {x y z : Vertex w h}

private lemma unit_step {i j k l : ℕ} (s : Nat.dist i j + Nat.dist k l = 1) :
    (i = j ∧ k ≤ l + 1 ∧ l ≤ k + 1) ∨ (k = l ∧ i ≤ j + 1 ∧ j ≤ i + 1) := by
  simp only [Nat.dist] at s
  omega

private lemma same_test {i j k : ℕ} (hij : i ≤ j+1) (hji : j ≤ i+1)
    (hi : k ≠ i) (hj : k ≠ j) : i < k ↔ j < k := by omega

private lemma hit_row {i j k : ℕ} (hij : i ≤ j+1) (hji : j ≤ i+1)
    (diff : ¬ (i < k ↔ j < k)) : k = i ∨ k = j := by omega

private lemma flux_change (fr : Frame G col) (e : G.Adj x y) (f : G.Adj a b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    flux col x a b - flux col y a b = strip col x y b - strip col x y a := by
  rcases unit_step (fr.steps e) with ⟨hx,xy,yx⟩ | ⟨hxy,xy,yx⟩
  · rcases unit_step (fr.steps f) with ⟨ha,_,_⟩ | ⟨hab,ab,ba⟩
    · simp only [strip, flux, hx, ha, and_self]
      split
      · exact sub_sub_sub_comm _ _ _ _
      · rfl
    · simp only [strip, flux, above, hx, hab, and_self, sub_self, ite_self]
      by_cases he : x.2.val < b.2.val ↔ y.2.val < b.2.val
      · simp [he]
      · have hh : col a < col y ↔ col b < col y := by
          rcases hit_row xy yx he with eq | eq
          · exact same_test ab ba (fun h => xa (fr.coord (hx.trans h) (hab.trans eq).symm))
              (fun h => xb (fr.coord (hx.trans h) eq.symm))
          · exact same_test ab ba (fun h => ya (fr.coord h (hab.trans eq).symm))
              (fun h => yb (fr.coord h eq.symm))
        simp [hh]
  · simp only [strip, flux, above, hxy, sub_self, ite_self]
    rcases unit_step (fr.steps f) with ⟨ha,ab,ba⟩ | ⟨hab,_,_⟩
    · simp only [ha, and_self]
      by_cases he : y.2.val < a.2.val ↔ y.2.val < b.2.val
      · simp [he]
      · have hh : col b < col x ↔ col b < col y := by
          have row : y.2.val = a.2.val ∨ y.2.val = b.2.val := by omega
          rcases row with eq | eq
          · have h : col x ≠ col b := fun e => xa (fr.coord (e.trans ha.symm) (hxy.trans eq))
            have g : col y ≠ col b := fun e => ya (fr.coord (e.trans ha.symm) eq)
            omega
          · have h : col x ≠ col b := fun e => xb (fr.coord e (hxy.trans eq))
            have g : col y ≠ col b := fun e => yb (fr.coord e eq)
            omega
        simp [hh]
    · simp [hab]

private def flow (col : Vertex w h → ℕ) (x : Vertex w h) :
    ∀ {a b : Vertex w h}, G.Walk a b → ℤ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ q => flux col x a b + flow col x q

private lemma slide (fr : Frame G col) (e : G.Adj x y) (q : G.Walk a b)
    (sep : ¬ G.Reachable x a) :
    flow col x q - flow col y q = strip col x y b - strip col x y a := by
  induction q with
  | nil => simp [flow]
  | @cons a b c f q ih =>
    have next : ¬ G.Reachable x b := fun h => sep (h.trans f.symm.reachable)
    have ya : ¬ G.Reachable y a := fun h => sep (e.reachable.trans h)
    have yb : ¬ G.Reachable y b := fun h => next (e.reachable.trans h)
    have eq := flux_change fr e f (by rintro rfl; exact sep .rfl)
      (by rintro rfl; exact next .rfl) (by rintro rfl; exact ya .rfl)
      (by rintro rfl; exact yb .rfl)
    simp only [flow]
    rw [add_sub_add_comm,eq,ih next]
    rw [add_comm,sub_add_sub_cancel]

private lemma front_step (fr : Frame G col) (f : G.Adj a b)
    (_ha : col a ≤ col x) (hb : col b ≤ col x) (xa : x ≠ a) (xb : x ≠ b) :
    flux col x a b = above x b - above x a := by
  unfold flux
  split
  · rfl
  · rename_i hn
    rcases unit_step (fr.steps f) with ⟨eq,ab,ba⟩ | ⟨eq,_,_⟩
    · have ax : col x = col a := by omega
      have h : x.2.val ≠ a.2.val := fun e => xa (fr.coord ax e)
      have g : x.2.val ≠ b.2.val := fun e => xb (fr.coord (ax.trans eq) e)
      have iff : x.2.val < a.2.val ↔ x.2.val < b.2.val := by omega
      simp [above, iff]
    · simp [above, eq]

private lemma front_flow (fr : Frame G col) (q : G.Walk a b)
    (inside : ∀ {u v}, G.Adj u v → col u ≤ col x)
    (sep : ¬ G.Reachable x a) :
    flow col x q = above x b - above x a := by
  induction q with
  | nil => simp [flow]
  | @cons a b c f q ih =>
    have next : ¬ G.Reachable x b := fun h => sep (h.trans f.symm.reachable)
    rw [flow,front_step fr f (inside f) (inside f.symm)
      (by rintro rfl; exact sep .rfl) (by rintro rfl; exact next .rfl),ih next]
    rw [add_comm,sub_add_sub_cancel]

private lemma zero_flow (q : G.Walk a b) (hx : col x = 0) : flow col x q = 0 := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [flow, flux, hx, ih]

private lemma slide_path (fr : Frame G col) (q : G.Walk a b) (p : G.Reachable l x)
    (inside : ∀ {u v}, G.Adj u v → col u ≤ col a)
    (ends : col b = col a) (sep : ¬ G.Reachable l a) :
    flow col l q = flow col x q := by
  obtain ⟨s⟩ := p
  induction s with
  | nil => rfl
  | @cons l m x e s ih =>
    have small := inside e
    have step := slide fr e q sep
    have ea : ¬ col a < col l := Nat.not_lt.mpr small
    have eb : ¬ col b < col l := by rwa [ends]
    simp only [strip, ea, eb, false_and, if_false, sub_self, sub_eq_zero] at step
    exact step.trans (ih (fun ma => sep (e.reachable.trans ma)))

/-- A path from a terminal column to a frontier vertex cannot end strictly
between the two frontier endpoints of a disjoint walk. -/
private lemma no_between (fr : Frame G col) (p : G.Reachable l x) (q : G.Reachable a b)
    (inside : ∀ {u v}, G.Adj u v → col u ≤ col x)
    (start : col l = 0) (ha : col a = col x) (hb : col b = col x)
    (sep : ¬ G.Reachable l a) :
    x.2.val < a.2.val ↔ x.2.val < b.2.val := by
  obtain ⟨s⟩ := q
  have eq := slide_path fr s p (fun e => (inside e).trans_eq ha.symm)
    (hb.trans ha.symm) sep
  rw [zero_flow s start,front_flow fr s inside (fun h => sep (p.trans h))] at eq
  unfold above at eq
  split_ifs at eq <;> omega


private lemma frame_left (hg : G ≤ grid w h) (i : ℕ) :
    Frame (side G (LeftOf i)) (fun v => v.1.val) where
  coord := fun e f => Prod.ext (Fin.ext e) (Fin.ext f)
  steps := fun e => hg e.1

private lemma frame_right (hg : G ≤ grid w h) (i : ℕ) :
    Frame (side G (RightOf i)) (fun v => w - v.1.val) where
  coord := by
    intro a b e f
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext f)
  steps := by
    intro a b e
    have h : Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val = 1 := hg e.1
    have eq : Nat.dist (w - a.1.val) (w - b.1.val) = Nat.dist a.1.val b.1.val := by
      simp only [Nat.dist]
      omega
    rwa [eq]

private lemma Lane.survives (p : Lane (openGraph ω) i a b)
    (mark : Lane (openGraph ω) i u v) (ne : a.2.val ≠ u.2.val) :
    (openGraph (ω.erase s(v,u))).Adj a b := by
  have e := p.edge
  rw [openGraph, fromEdgeSet_adj] at e ⊢
  refine ⟨mem_erase.mpr ⟨?_,e.1⟩,e.2⟩
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨ha,_⟩ | ⟨ha,_⟩
  · exact ne (congrArg Fin.val ((congrArg Prod.snd ha).trans mark.row.symm))
  · exact ne (congrArg (·.2.val) ha)

variable {k : ℕ}

/-- The marked edge is strictly interior and separates the first row
from the last. The order of those two rows need not be fixed in advance. -/
private lemma ThreeVisits.order (t : ThreeVisits ω u v k l r a b c d)
    (valid : openGraph ω ≤ grid w h) :
    0 < u.1.val ∧ v.1.val < w ∧ u.2.val = k + 1 ∧
      ((a.2.val = k ∧ c.2.val = k + 2) ∨ (a.2.val = k + 2 ∧ c.2.val = k)) := by
  let G := openGraph (ω.erase s(v,u))
  have hg : G ≤ grid w h := (subgraph (erase_subset _ _)).trans valid
  have av : G.Reachable a v := (t.first.survives t.mark t.firstRow.2.2).reachable.trans
    (t.turnR.mono (side_le G _))
  have ud : G.Reachable u d := (t.turnL.mono (side_le G _)).trans
    (t.last.survives t.mark t.lastRow.2.2).reachable
  have lv := (t.start.mono (side_le G _)).trans av
  have ur := ud.trans (t.finish.mono (side_le G _))
  have left : 0 < u.1.val := Nat.pos_of_ne_zero fun e => t.barrier ⟨u,r,e,t.sink,ur⟩
  have right : v.1.val < w := by
    have ne : v.1.val ≠ w := fun e => t.barrier ⟨l,v,t.source,e,lv⟩
    omega
  have lhs : a.2.val < u.2.val ↔ a.2.val < c.2.val :=
    no_between (frame_left hg _) t.start t.turnL
      (fun e => Nat.le_trans e.2.1 t.first.left.ge) t.source t.first.left.symm
      (t.last.left.trans t.first.left.symm)
      (fun path => t.barrier ⟨l,r,t.source,t.sink,(path.mono (side_le G _)).trans ur⟩)
  have rhs : d.2.val < v.2.val ↔ d.2.val < b.2.val := by
    apply no_between (frame_right hg _) t.finish.symm t.turnR.symm
    · intro x y e
      have hx : u.1.val < x.1.val := e.2.1
      rw [t.last.right]
      exact Nat.sub_le_sub_left hx _
    · rw [t.sink,Nat.sub_self]
    · rw [t.mark.right,t.last.right]
    · rw [t.first.right,t.last.right]
    · exact fun path => t.barrier ⟨l,r,t.source,t.sink,lv.trans (path.mono (side_le G _)).symm⟩
  rw [← t.last.row, ← t.mark.row, ← t.first.row] at rhs
  have hm := t.markedRow
  have ha := t.firstRow
  have hc := t.lastRow
  have ne := t.distinct
  exact ⟨left,right,by omega,by omega⟩


/-- A cluster tested strictly inside a half after removing its marked endpoint. -/
private def cluster (G : SimpleGraph (Vertex w h)) (P T : Vertex w h → Prop)
    (u a : Vertex w h) : Prop :=
  ∃ l, T l ∧ (side G (fun x => P x ∧ x ≠ u)).Reachable l a

private lemma restrict_path {X : Type} {G : SimpleGraph X} {P : X → Prop}
    {u l a : X} (p : (side G P).Reachable l a) (sep : ¬ G.Reachable l u) :
    (side G (fun x => P x ∧ x ≠ u)).Reachable l a := by
  obtain ⟨s⟩ := p
  induction s with
  | nil => exact .rfl
  | @cons x y z e _ ih =>
    have h : ¬ G.Reachable y u := fun q => sep (e.1.reachable.trans q)
    apply Reachable.trans _ (ih h)
    apply Adj.reachable
    exact ⟨e.1,⟨e.2.1,fun eq => sep (eq ▸ Reachable.rfl)⟩,
      e.2.2,fun eq => h (eq ▸ Reachable.rfl)⟩

/-- A half contains only one endpoint of the marked edge. Thus the
whole half has the same internal edges before and after deletion. -/
private lemma half_le (P : Vertex w h → Prop) (apart : ¬ (P u ∧ P v)) :
    side (openGraph ω) P ≤ openGraph (ω.erase s(v,u)) := by
  intro x y e
  have h := e.1
  rw [openGraph,fromEdgeSet_adj] at h ⊢
  refine ⟨mem_erase.mpr ⟨?_,h.1⟩,h.2⟩
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact apart e.2.symm
  · exact apart e.2

private lemma expose_half {H : SimpleGraph (Vertex w h)}
    {P T : Vertex w h → Prop} (inc : G ≤ H) (keep : side H P ≤ G)
    (source : T l) (start : (side G P).Reachable l a)
    (turn : (side G P).Reachable u c) (pa : P a) (pu : P u)
    (sep : ∀ z, T z → ¬ G.Reachable z u) :
    cluster H P T u a ∧ ¬ cluster H P T u c ∧ ¬ H.Adj a u := by
  refine ⟨⟨l,source,(restrict_path start (sep l source)).mono ?_⟩,?_,?_⟩
  · exact fun _ _ e => ⟨inc e.1,e.2⟩
  · rintro ⟨z,hz,zc⟩
    apply sep z hz
    have m : side H (fun x => P x ∧ x ≠ u) ≤ side H P :=
      fun _ _ e => ⟨e.1,e.2.1.1,e.2.2.1⟩
    exact (zc.mono (m.trans keep)).trans (turn.mono (side_le G _)).symm
  · exact fun e => sep l source ((start.mono (side_le G _)).trans
      (keep (show (side H P).Adj a u from ⟨e,pa,pu⟩)).reachable)

/-- In the notation of the comparison, the first left and last right
vertices are in the exposed terminal clusters. Their partners are outside.
In particular the opposite order cannot share this exposure. -/
private lemma ThreeVisits.expose (t : ThreeVisits ω u v k l r a b c d) :
    let P := cluster (openGraph ω) (LeftOf u.1.val) (fun z => z.1.val = 0) u
    let Q := cluster (openGraph ω) (RightOf u.1.val) (fun z => z.1.val = w) v
    P a ∧ ¬ P c ∧ Q d ∧ ¬ Q b ∧ ¬ (openGraph ω).Adj a u ∧ ¬ (openGraph ω).Adj d v := by
  let G := openGraph (ω.erase s(v,u))
  have inc : G ≤ openGraph ω := subgraph (erase_subset _ _)
  have av := (t.first.survives t.mark t.firstRow.2.2).reachable.trans
    (t.turnR.mono (side_le G _))
  have ud := (t.turnL.mono (side_le G _)).trans
    (t.last.survives t.mark t.lastRow.2.2).reachable
  have lv := (t.start.mono (side_le G _)).trans av
  have ur := ud.trans (t.finish.mono (side_le G _))
  have hv : u.1.val < v.1.val := by rw [t.mark.right]; omega
  have hd : u.1.val < d.1.val := by rw [t.last.right]; omega
  obtain ⟨pa,pc,au⟩ := expose_half (T := fun z => z.1.val = 0) inc
    (half_le (LeftOf u.1.val) (fun h => Nat.not_le.mpr hv h.2))
    t.source t.start t.turnL t.first.left.le le_rfl
    (fun z hz zu => t.barrier ⟨z,r,hz,t.sink,zu.trans ur⟩)
  obtain ⟨qd,qb,dv⟩ := expose_half (T := fun z => z.1.val = w) inc
    (half_le (RightOf u.1.val) (fun h => (lt_irrefl _) h.1))
    t.sink t.finish.symm t.turnR.symm hd hv
    (fun z hz zv => t.barrier ⟨l,z,t.source,hz,lv.trans zv.symm⟩)
  exact ⟨pa,pc,qd,qb,au,dv⟩


/-- The exterior test restores both adjacent cut bonds and removes
all bonds incident to the two marked vertices. -/
private def outside (ω : Configuration w h) (u v a b c d : Vertex w h) :=
  (insert s(a,b) (insert s(c,d) ω)).filter fun e => u ∉ e ∧ v ∉ e

private lemma ThreeVisits.no_bypass (t : ThreeVisits ω u v k l r a b c d) :
    ¬ Crosses (outside ω u v a b c d) := by
  have ab := t.first.edge
  have cd := t.last.edge
  rw [openGraph,fromEdgeSet_adj] at ab cd
  have ha : s(a,b) ∈ ω := ab.1
  have hc : s(c,d) ∈ ω := cd.1
  have sub : outside ω u v a b c d ⊆ ω.erase s(v,u) := by
    unfold outside
    rw [insert_eq_of_mem hc,insert_eq_of_mem ha]
    intro e he
    obtain ⟨mem,hu,_⟩ := mem_filter.mp he
    exact mem_erase.mpr ⟨by rintro rfl; exact hu (by simp),mem⟩
  rintro ⟨x,y,hx,hy,p⟩
  exact t.barrier ⟨x,y,hx,hy,p.mono (subgraph sub)⟩

/-- Necessary conditions for the west summand of H2. The exposure
on each side uses only the half graph with its marked endpoint removed. -/
private theorem west_exposure [Fintype (grid w h).edgeSet]
    (valid : ω ⊆ (grid w h).edgeFinset)
    (piv : OrientedPivotal ω v u) (west : u.1.val < v.1.val)
    (witness : ∃ k : ℕ, ∃ η : Configuration w h, η ⊆ ω ∧ Crosses η ∧
      ∀ x y : Vertex w h, s(x,y) ∈ η → x.1.val = min v.1.val u.1.val →
        x.1.val < y.1.val → k ≤ x.2.val ∧ x.2.val ≤ k + 2) :
    let P := cluster (openGraph ω) (LeftOf u.1.val) (fun z => z.1.val = 0) u
    let Q := cluster (openGraph ω) (RightOf u.1.val) (fun z => z.1.val = w) v
    0 < u.1.val ∧ v.1.val < w ∧
    ∃ k l r a b c d, ThreeVisits ω u v k l r a b c d ∧ u.2.val = k + 1 ∧
      ((a.2.val = k ∧ c.2.val = k + 2) ∨ (a.2.val = k + 2 ∧ c.2.val = k)) ∧
      P a ∧ ¬ P c ∧ Q d ∧ ¬ Q b ∧ ¬ (openGraph ω).Adj a u ∧ ¬ (openGraph ω).Adj d v ∧
      ¬ Crosses (outside ω u v a b c d) := by
  obtain ⟨k,η,sub,cross,band⟩ := witness
  rw [min_eq_right west.le] at band
  obtain ⟨l,r,a,b,c,d,t⟩ := west_visits valid piv west sub cross (k := k) band
  obtain ⟨left,right,mid,rows⟩ := t.order (grid_sub valid)
  obtain ⟨pa,pc,qd,qb,au,dv⟩ := t.expose
  exact ⟨left,right,k,l,r,a,b,c,d,t,mid,rows,pa,pc,qd,qb,au,dv,t.no_bypass⟩


/- Delete the two endpoints, but keep the actual values of both adjacent
cut bonds. On this graph color the source component and every component
confined to the left half alike. This includes the isolated vertex u.
The two permissions in section 4 ensure that adding the attachments to
u and v respects the coloring. -/
private def core (G : SimpleGraph (Vertex w h)) (u v : Vertex w h) :=
  side G (fun z => z ≠ u ∧ z ≠ v)

private def residual (G : SimpleGraph (Vertex w h)) (P T : Vertex w h → Prop)
    (u : Vertex w h) :=
  side G (fun z => (P z ∧ z ≠ u) ∧ ¬ cluster G P T u z)

private def Safe (G : SimpleGraph (Vertex w h)) (P T : Vertex w h → Prop)
    (u x : Vertex w h) : Prop :=
  P x ∧ (cluster G P T u x ∨
    ∀ y, (residual G P T u).Reachable x y → ∀ z, G.Adj y z → P z)

private def Colored (H : SimpleGraph (Vertex w h)) (P T : Vertex w h → Prop)
    (x : Vertex w h) : Prop :=
  (∃ l, T l ∧ H.Reachable l x) ∨ ∀ y, H.Reachable x y → P y

variable {P T : Vertex w h → Prop} {x y z : Vertex w h}

private lemma cluster_step (p : cluster G P T u x) (e : G.Adj x y)
    (hx : P x ∧ x ≠ u) (hy : P y ∧ y ≠ u) : cluster G P T u y := by
  obtain ⟨l,hl,q⟩ := p
  exact ⟨l,hl,q.trans (Adj.reachable ⟨e,hx,hy⟩)⟩

private lemma Safe.color (s : Safe G P T u x) (hu : x ≠ u) (hv : ¬ P v) :
    Colored (core G u v) P T x := by
  obtain ⟨hx,s⟩ := s
  by_cases c : cluster G P T u x
  · obtain ⟨l,hl,q⟩ := c
    refine Or.inl ⟨l,hl,q.mono ?_⟩
    exact fun _ _ e => ⟨e.1,⟨e.2.1.2,fun h => hv (h ▸ e.2.1.1)⟩,
      e.2.2.2,fun h => hv (h ▸ e.2.2.1)⟩
  have closed := s.resolve_left c
  right
  intro y p
  by_contra h
  obtain ⟨a,b,⟨⟨pa,ha⟩,ca,xa⟩,e,bad⟩ := exit_edge p
    (fun a => (P a ∧ a ≠ u) ∧ ¬ cluster G P T u a ∧ (residual G P T u).Reachable x a)
    ⟨⟨hx,hu⟩,c,.rfl⟩ (fun t => h t.1.1)
  have pb := closed a xa b e.1
  have hb := e.2.2.1
  have cb : ¬ cluster G P T u b :=
    fun q => ca (cluster_step q e.1.symm ⟨pb,hb⟩ ⟨pa,ha⟩)
  exact bad ⟨⟨pb,hb⟩,cb,xa.trans (Adj.reachable ⟨e.1,⟨⟨pa,ha⟩,ca⟩,⟨pb,hb⟩,cb⟩)⟩

private lemma Colored.step (p : Colored G P T x) (e : G.Adj x y) :
    Colored G P T y := by
  rcases p with ⟨l,hl,q⟩ | q
  · exact Or.inl ⟨l,hl,q.trans e.reachable⟩
  · exact Or.inr (fun z h => q z (e.reachable.trans h))

private lemma core_color (hu : P u) :
    Colored (core G u v) P T u := by
  right
  rintro y ⟨p⟩
  cases p with
  | nil => exact hu
  | cons e _ => exact (e.2.1.1 rfl).elim

private lemma core_swap (G : SimpleGraph (Vertex w h)) (u v : Vertex w h) :
    core G u v = core G v u := by
  ext x y
  change (G.Adj x y ∧ (x ≠ u ∧ x ≠ v) ∧ y ≠ u ∧ y ≠ v) ↔
    G.Adj x y ∧ (x ≠ v ∧ x ≠ u) ∧ y ≠ v ∧ y ≠ u
  simp only [and_comm (a := _ ≠ u) (b := _ ≠ v)]

private lemma core_outside : core (openGraph ω) u v ≤ openGraph (outside ω u v a b c d) := by
  intro x y e
  have h := e.1
  rw [openGraph,fromEdgeSet_adj] at h ⊢
  obtain ⟨⟨xu,xv⟩,yu,yv⟩ := e.2
  exact ⟨mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem h.1),
    by simp [Ne.symm xu,Ne.symm yu],by simp [Ne.symm xv,Ne.symm yv]⟩,h.2⟩

private def L (x : Vertex w h) := x.1.val = 0
private def R (x : Vertex w h) := x.1.val = w

private lemma colors_disjoint (hw : i < w)
    (barrier : ¬ Crosses (outside ω u v a b c d))
    (p : Colored (core (openGraph ω) u v) (LeftOf i) L x)
    (q : Colored (core (openGraph ω) v u) (RightOf i) R x) : False := by
  rw [core_swap _ v u] at q
  rcases p with ⟨l,hl,pl⟩ | pl <;> rcases q with ⟨r,hr,qr⟩ | qr
  · exact barrier ⟨l,r,hl,hr,(pl.trans qr.symm).mono core_outside⟩
  · have e : i < l.1.val := qr l pl.symm
    unfold L at hl
    omega
  · have e : r.1.val ≤ i := pl r qr.symm
    unfold R at hr
    omega
  · exact Nat.not_lt.mpr (pl x .rfl) (qr x .rfl)

private lemma no_east_bypass (hu : LeftOf i u) (hv : RightOf i v) (hw : i < w)
    (barrier : ¬ Crosses (outside ω u v a b c d))
    (left : ∀ x, (openGraph ω).Adj u x → x ≠ v → Safe (openGraph ω) (LeftOf i) L u x)
    (right : ∀ x, (openGraph ω).Adj v x → x ≠ u → Safe (openGraph ω) (RightOf i) R v x) :
    ¬ Crosses (ω.erase s(u,v)) := by
  let A := Colored (core (openGraph ω) u v) (LeftOf i) L
  let B := Colored (core (openGraph ω) v u) (RightOf i) R
  have no : ∀ {x}, A x → B x → False := fun p q => colors_disjoint hw barrier p q
  have au : A u := core_color hu
  have bv : B v := core_color hv
  have ar : ∀ x, (openGraph ω).Adj u x → x ≠ v → A x :=
    fun x e h => (left x e h).color e.ne.symm (Nat.not_le.mpr hv)
  have br : ∀ x, (openGraph ω).Adj v x → x ≠ u → B x :=
    fun x e h => (right x e h).color e.ne.symm (Nat.not_lt.mpr hu)
  rintro ⟨l,r,hl,hr,p⟩
  obtain ⟨x,y,hx,e,hy⟩ := exit_edge p A (Or.inl ⟨l,hl,.rfl⟩)
    (fun h => no h (Or.inl ⟨r,hr,.rfl⟩))
  have f := subgraph (erase_subset _ _) e
  have xv : x ≠ v := by rintro rfl; exact no hx bv
  have yu : y ≠ u := by rintro rfl; exact hy au
  by_cases xu : x = u
  · subst x
    apply hy (ar y f ?_)
    rintro rfl
    rw [openGraph,fromEdgeSet_adj] at e
    exact (mem_erase.mp e.1).1 rfl
  by_cases yv : y = v
  · subst y
    exact no hx (br x f.symm xu)
  exact hy (Colored.step hx ⟨f,⟨xu,xv⟩,yu,yv⟩)


private lemma cluster_arm (c : cluster G P T u a) (pa : P a) (pu : P u)
    (e : G.Adj a u) : ∃ l, T l ∧ (side G P).Reachable l u := by
  obtain ⟨l,hl,q⟩ := c
  have m : side G (fun x => P x ∧ x ≠ u) ≤ side G P :=
    fun _ _ e => ⟨e.1,e.2.1.1,e.2.2.1⟩
  exact ⟨l,hl,(q.mono m).trans (Adj.reachable ⟨e,pa,pu⟩)⟩

/-- A direct witness can keep *all* bonds within each half. -/
private lemma direct_witness (mark : Lane (openGraph ω) u.1.val u v)
    (hl : L l) (hr : R r)
    (p : (side (openGraph ω) (LeftOf u.1.val)).Reachable l u)
    (q : (side (openGraph ω) (RightOf u.1.val)).Reachable r v) :
    ∃ η : Configuration w h, η ⊆ ω ∧ Crosses η ∧ Band η u.1.val u.2.val 0 := by
  classical
  let keep (e : Sym2 (Vertex w h)) :=
    ∀ x y : Vertex w h, e = s(x,y) → x.1.val = u.1.val → x.1.val < y.1.val → x.2.val = u.2.val
  let η := ω.filter keep
  have inc (P : Vertex w h → Prop) (ok : ∀ x y, P x → P y → keep s(x,y)) :
      side (openGraph ω) P ≤ openGraph η := by
    intro x y e
    have f := e.1
    rw [openGraph,fromEdgeSet_adj] at f ⊢
    exact ⟨mem_filter.mpr ⟨f.1,ok x y e.2.1 e.2.2⟩,f.2⟩
  have pl := p.mono (inc _ (by
    intro x y hx hy z t eq hz ht
    unfold LeftOf at hx hy
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega))
  have qr := q.mono (inc _ (by
    intro x y hx hy z t eq hz ht
    unfold RightOf at hx hy
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega))
  have uv : (openGraph η).Adj u v := by
    have f := mark.edge
    rw [openGraph,fromEdgeSet_adj] at f ⊢
    refine ⟨mem_filter.mpr ⟨f.1,?_⟩,f.2⟩
    intro x y eq _ _
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact congrArg Fin.val mark.row.symm
  refine ⟨η,filter_subset _ _,⟨l,r,hl,hr,pl.trans (uv.reachable.trans qr.symm)⟩,?_⟩
  intro x y e hx hy
  have eq := (mem_filter.mp e).2 x y rfl hx hy
  exact ⟨eq.ge,eq.le⟩

/-- Sufficient conditions for the direct east summand. These hold for
the resulting board, including any additional permitted attachments. -/
private theorem east_construction (mark : Lane (openGraph ω) u.1.val u v)
    (pa : LeftOf u.1.val a) (pd : RightOf u.1.val d)
    (start : cluster (openGraph ω) (LeftOf u.1.val) L u a)
    (finish : cluster (openGraph ω) (RightOf u.1.val) R v d)
    (au : (openGraph ω).Adj a u) (dv : (openGraph ω).Adj d v)
    (barrier : ¬ Crosses (outside ω u v a b c d))
    (left : ∀ x, (openGraph ω).Adj u x → x ≠ v → Safe (openGraph ω) (LeftOf u.1.val) L u x)
    (right : ∀ x, (openGraph ω).Adj v x → x ≠ u → Safe (openGraph ω) (RightOf u.1.val) R v x) :
    Crosses ω ∧ OrientedPivotal ω u v ∧ u.1.val < v.1.val ∧
      ∃ k : ℕ, ∃ η : Configuration w h, η ⊆ ω ∧ Crosses η ∧
        ∀ x y : Vertex w h, s(x,y) ∈ η → x.1.val = min u.1.val v.1.val →
          x.1.val < y.1.val → k ≤ x.2.val ∧ x.2.val ≤ k + 0 := by
  have hv : u.1.val < v.1.val := by rw [mark.right]; omega
  obtain ⟨l,hl,p⟩ := cluster_arm start pa le_rfl au
  obtain ⟨r,hr,q⟩ := cluster_arm finish pd hv dv
  obtain ⟨η,sub,cross,band⟩ := direct_witness mark hl hr p q
  have e := mark.edge
  rw [openGraph,fromEdgeSet_adj] at e
  have hl' := p.mono (half_le (u := v) (v := u) _ (fun h => Nat.not_le.mpr hv h.1))
  have hr' := q.mono (half_le (u := v) (v := u) (RightOf u.1.val) (fun h => (lt_irrefl _) h.2))
  refine ⟨⟨l,r,hl,hr,(p.mono (side_le _ _)).trans
    (mark.edge.reachable.trans (q.mono (side_le _ _)).symm)⟩,
    ⟨e.1,no_east_bypass le_rfl hv (by omega) barrier left right,
      ⟨l,hl,hl'⟩,⟨r,hr,hr'.symm⟩⟩,hv,u.2.val,η,sub,cross,?_⟩
  rw [min_eq_left hv.le]
  exact band

/-- Enter the marked endpoint for the first time from the return row.
The entire preceding path is in the residual half, even if it winds
around the protected cluster. -/
private lemma turn_entry (turn : (side G P).Reachable u c)
    (pc : P c) (ne : c ≠ u) (free : ¬ cluster G P T u c) :
    ∃ x, P x ∧ G.Adj u x ∧ (residual G P T u).Reachable c x := by
  let good := fun x => (P x ∧ x ≠ u) ∧ ¬ cluster G P T u x
  obtain ⟨x,y,⟨⟨⟨px,hx⟩,cx⟩,q⟩,e,bad⟩ := exit_edge turn.symm
    (fun x => good x ∧ (residual G P T u).Reachable c x)
    ⟨⟨⟨pc,ne⟩,free⟩,.rfl⟩ (fun t => t.1.1.2 rfl)
  have eq : y = u := by
    by_contra hy
    have py := e.2.2
    have cy : ¬ cluster G P T u y :=
      fun p => cx (cluster_step p e.1.symm ⟨py,hy⟩ ⟨px,hx⟩)
    exact bad ⟨⟨⟨py,hy⟩,cy⟩,q.trans (Adj.reachable
      ⟨e.1,⟨⟨px,hx⟩,cx⟩,⟨py,hy⟩,cy⟩)⟩
  subst y
  exact ⟨x,px,e.1.symm,q⟩

private lemma west_choice (turn : (side G P).Reachable u c)
    (pc : P c) (ne : c ≠ u) (free : ¬ cluster G P T u c)
    (closed : ¬ G.Adj a u)
    (neighbors : ∀ y, P y → G.Adj u y → y = a ∨ y = c ∨ y = x) :
    G.Adj u c ∨ G.Adj u x ∧ (residual G P T u).Reachable c x := by
  obtain ⟨y,py,e,q⟩ := turn_entry turn pc ne free
  rcases neighbors y py e with rfl | rfl | rfl
  · exact (closed e.symm).elim
  · exact Or.inl e
  · exact Or.inr ⟨e,q⟩


/- The nine residual bits on one side, in order b,h,a,j,k,p₁,p₂,q₁,q₂.
Only implications from actual edges to bits are needed. Missing edges
may therefore be represented by arbitrary bits. -/
private abbrev Bits := Fin 9 → Bool

namespace Bits
private abbrev p (t : Bits) := t 5 = true ∨ t 6 = true
private abbrev q (t : Bits) := t 7 = true ∨ t 8 = true
private abbrev Z (t : Bits) := (t 3 = true ∧ q t) ∨ t 4 = true
private abbrev link (t : Bits) := (t 2 = true ∧ t 1 = true) ∨
    ((t 0 = true ∨ (t 1 = true ∧ p t)) ∧ ((t 2 = true ∧ p t) ∨ Z t))
private abbrev loose (t : Bits) := ¬ ((t 2 = true ∧ (t 1 = true ∨ p t)) ∨ Z t)
private abbrev single (t : Bits) := ¬ (t 0 = true ∨
    (t 1 = true ∧ (p t ∨ (t 2 = true ∧ Z t))))
end Bits

/-- c,H,x,J stand for B,H,w,J in the left diagram. Each row lists
all possible steps from that vertex in the residual half. -/
private structure Chain (G : SimpleGraph (Vertex w h)) (c H x J : Vertex w h)
    (t : Bits) : Prop where
  fromC : ∀ y, G.Adj c y → t 0 = true ∨ (t 1 = true ∧ y = H)
  fromH : ∀ y, G.Adj H y → Bits.p t ∨ (t 1 = true ∧ y = c) ∨ (t 2 = true ∧ y = x)
  fromX : ∀ y, G.Adj x y → t 4 = true ∨ (t 2 = true ∧ y = H) ∨ (t 3 = true ∧ y = J)
  fromJ : ∀ y, G.Adj J y → Bits.q t ∨ (t 3 = true ∧ y = x)

variable {H J : Vertex w h} {t : Bits}

private lemma confined (p : G.Reachable x y) (P : Vertex w h → Prop) (hx : P x)
    (step : ∀ a b, P a → G.Adj a b → P b) : P y := by
  by_contra bad
  obtain ⟨a,b,ha,e,hb⟩ := exit_edge p P hx bad
  exact hb (step a b ha e)

/-- Failure to escape from the x end also excludes reaching c. -/
private lemma Chain.x_end (ch : Chain G c H x J t)
    (ha : t 2 = true → t 1 ≠ true ∧ ¬ Bits.p t) (hz : ¬ Bits.Z t)
    (path : G.Reachable x y) :
    y = x ∨ (t 2 = true ∧ y = H) ∨ (t 3 = true ∧ y = J) := by
  apply confined path (fun z => z = x ∨ (t 2 = true ∧ z = H) ∨ (t 3 = true ∧ z = J))
    (Or.inl rfl)
  rintro a b (rfl | ⟨ah,rfl⟩ | ⟨aj,rfl⟩) e
  · exact Or.inr ((ch.fromX b e).resolve_left fun k => hz (Or.inr k))
  · rcases ch.fromH b e with p | ⟨h,_⟩ | ⟨_,rfl⟩
    · exact ((ha ah).2 p).elim
    · exact ((ha ah).1 h).elim
    · exact Or.inl rfl
  · exact Or.inl (((ch.fromJ b e).resolve_left fun q => hz (Or.inl ⟨aj,q⟩)).2)

private lemma Chain.c_end (ch : Chain G c H x J t)
    (hb : t 0 ≠ true) (hh : t 1 = true → ¬ Bits.p t ∧ t 2 ≠ true)
    (path : G.Reachable c y) : y = c ∨ (t 1 = true ∧ y = H) := by
  apply confined path (fun z => z = c ∨ (t 1 = true ∧ z = H)) (Or.inl rfl)
  rintro a b (rfl | ⟨h,rfl⟩) e
  · exact Or.inr ((ch.fromC b e).resolve_left hb)
  · rcases ch.fromH b e with p | ⟨_,rfl⟩ | ⟨a,_⟩
    · exact ((hh h).1 p).elim
    · exact Or.inl rfl
    · exact ((hh h).2 a).elim

private lemma Chain.upper (ch : Chain G c H x J t) (xc : x ≠ c) (xh : x ≠ H)
    (ch' : c ≠ H) (cj : c ≠ J) (path : G.Reachable c x) : Bits.link t := by
  by_cases direct : t 2 = true ∧ t 1 = true
  · exact Or.inl direct
  right
  constructor
  · by_contra hn
    have tight := ch.c_end (fun b => hn (Or.inl b))
      (fun h => ⟨fun p => hn (Or.inr ⟨h,p⟩),fun a => direct ⟨a,h⟩⟩) path
    exact xh (tight.resolve_left xc).2
  · by_contra hn
    have tight := ch.x_end
      (fun a => ⟨fun h => direct ⟨a,h⟩,fun p => hn (Or.inl ⟨a,p⟩)⟩)
      (fun z => hn (Or.inr z)) path.symm
    rcases tight with rfl | ⟨_,e⟩ | ⟨_,e⟩
    · exact xc rfl
    · exact ch' e
    · exact cj e

private lemma Chain.loose_end (ch : Chain G c H x J t) (hl : Bits.loose t)
    (path : G.Reachable x y) : y = x ∨ y = H ∨ y = J := by
  have bound := ch.x_end
    (fun a => ⟨fun h => hl (Or.inl ⟨a,Or.inl h⟩),fun p => hl (Or.inl ⟨a,Or.inr p⟩)⟩)
    (fun z => hl (Or.inr z)) path
  exact bound.imp_right (fun q => q.imp And.right And.right)

private lemma Chain.single_end (ch : Chain G c H x J t) (hs : Bits.single t)
    (path : G.Reachable c y) : y = c ∨ y = x ∨ y = H ∨ y = J := by
  have hb : t 0 ≠ true := fun b => hs (Or.inl b)
  have hp : t 1 = true → ¬ Bits.p t := fun h p => hs (Or.inr ⟨h,Or.inl p⟩)
  by_cases full : t 1 = true ∧ t 2 = true
  · have hz : ¬ Bits.Z t := fun z => hs (Or.inr ⟨full.1,Or.inr ⟨full.2,z⟩⟩)
    refine (confined path (fun z => z = c ∨ z = x ∨ z = H ∨ (t 3 = true ∧ z = J))
      (Or.inl rfl) ?_).imp_right (fun q => q.imp_right
        (fun r => r.imp_right And.right))
    rintro a b (rfl | rfl | rfl | ⟨j,rfl⟩) e
    · exact Or.inr (Or.inr (Or.inl ((ch.fromC b e).resolve_left hb).2))
    · exact Or.inr (Or.inr (((ch.fromX b e).resolve_left
        (fun k => hz (Or.inr k))).imp_left And.right))
    · exact ((ch.fromH b e).resolve_left (hp full.1)).imp And.right (fun a => Or.inl a.2)
    · exact Or.inr (Or.inl ((ch.fromJ b e).resolve_left
        (fun q => hz (Or.inl ⟨j,q⟩))).2)
  · exact (ch.c_end hb (fun h => ⟨hp h,fun a => full ⟨h,a⟩⟩) path).imp_right
      fun a => Or.inr (Or.inl a.2)

/-- The closed bit conditions imply the two attachment permissions. -/
private lemma Chain.permissions (ch : Chain (residual G P T u) c H x J t)
    (px : P x) (pc : P c)
    (internal : ∀ a, a = x ∨ a = H ∨ a = J → ∀ b, G.Adj a b → P b) :
    (Bits.loose t → Safe G P T u x) ∧
    (Bits.single t → (∀ b, G.Adj c b → P b) → Safe G P T u c) := by
  constructor
  · exact fun hl => ⟨px,Or.inr fun y p => internal y (ch.loose_end hl p)⟩
  · refine fun hs hc => ⟨pc,Or.inr fun y p => ?_⟩
    rcases ch.single_end hs p with rfl | bound
    · exact hc
    · exact internal _ bound


private def U (t : Bits) : ℕ := if Bits.link t then 3 else 2
private def V (t : Bits) : ℕ :=
  (if Bits.loose t then 2 else 1) * (if Bits.single t then 3 else 2)

private def cubeSum : (n : ℕ) → ((Fin n → Bool) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | n + 1, f => cubeSum n (fun t => f (Fin.cons (α := fun _ => Bool) true t)) +
      cubeSum n (fun t => f (Fin.cons (α := fun _ => Bool) false t))

private lemma sum_bits {n : ℕ} (f : (Fin n → Bool) → ℕ) :
    ∑ t, f t = cubeSum n f := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, cubeSum]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp f,
      Fintype.sum_prod_type, Fintype.sum_bool, ih, ih]
    rfl

/-- Split off the first three bits to keep kernel evaluation small. -/
private def blockSum (f : Bits → ℕ) (b h a : Bool) :=
  cubeSum 6 fun t => f (Fin.cons (α := fun _ => Bool) b
    (Fin.cons (α := fun _ => Bool) h (Fin.cons (α := fun _ => Bool) a t)))

private lemma split_sum (f : Bits → ℕ) :
    ∑ t, f t =
      (((blockSum f true true true + blockSum f true true false) +
      (blockSum f true false true + blockSum f true false false)) +
      ((blockSum f false true true + blockSum f false true false) +
      (blockSum f false false true + blockSum f false false false))) := by
  rw [sum_bits]
  rfl

private lemma sum_U : ∑ t, U t = 1332 := by
  rw [split_sum,
    show blockSum U true true true = 192 by decide +kernel,
    show blockSum U true true false = 172 by decide +kernel,
    show blockSum U true false true = 187 by decide +kernel,
    show blockSum U true false false = 172 by decide +kernel,
    show blockSum U false true true = 192 by decide +kernel,
    show blockSum U false true false = 161 by decide +kernel,
    show blockSum U false false true = 128 by decide +kernel,
    show blockSum U false false false = 128 by decide +kernel]

private lemma sum_V : ∑ t, V t = 1383 := by
  rw [split_sum,
    show blockSum V true true true = 128 by decide +kernel,
    show blockSum V true true false = 168 by decide +kernel,
    show blockSum V true false true = 138 by decide +kernel,
    show blockSum V true false false = 168 by decide +kernel,
    show blockSum V false true true = 133 by decide +kernel,
    show blockSum V false true false = 189 by decide +kernel,
    show blockSum V false false true = 207 by decide +kernel,
    show blockSum V false false false = 252 by decide +kernel]

private lemma bits_mono {s t : Bits} (le : s ≤ t) :
    (Bits.link s → Bits.link t) ∧ (Bits.loose t → Bits.loose s) ∧
      (Bits.single t → Bits.single s) := by
  have e (i) := Bool.le_iff_imp.mp (le i)
  have p : Bits.p s → Bits.p t := Or.imp (e 5) (e 6)
  have q : Bits.q s → Bits.q t := Or.imp (e 7) (e 8)
  have z : Bits.Z s → Bits.Z t := Or.imp (And.imp (e 3) q) (e 4)
  exact ⟨Or.imp (And.imp (e 2) (e 1)) (And.imp
    (Or.imp (e 0) (And.imp (e 1) p)) (Or.imp (And.imp (e 2) p) z)),
    mt (Or.imp (And.imp (e 2) (Or.imp (e 1) p)) z),
    mt (Or.imp (e 0) (And.imp (e 1) (Or.imp p (And.imp (e 2) z))))⟩

private lemma mono_U : Monotone U := by
  intro s t le
  have h := (bits_mono le).1
  unfold U
  split_ifs with hs ht <;> first | decide | exact (ht (h hs)).elim

private lemma anti_V : Antitone V := by
  intro s t le
  obtain ⟨_,loose,single⟩ := bits_mono le
  unfold V
  apply Nat.mul_le_mul
  · split_ifs with ht hs <;> first | decide | exact (hs (loose ht)).elim
  · split_ifs with ht hs <;> first | decide | exact (hs (single ht)).elim

private abbrev PairBits := Bits × Bits

private def both (f : Bits → ℕ) (t : PairBits) := f t.1 * f t.2

private lemma both_sum (f : Bits → ℕ) : (∑ t, both f t) = (∑ t, f t) ^ 2 := by
  rw [Fintype.sum_prod_type, sq, sum_mul]
  simp only [both, mul_sum]

/-- Compare both counts directly by the four functions theorem.
Move the bypass weight and the east factors to the meet, and the
west factors to the join. The unweighted sums separate by side. -/
private lemma weighted_comparison (F : PairBits → ℕ) (decr : Antitone F) :
    461^2 * (∑ t, F t * both U t) ≤ 444^2 * (∑ t, F t * both V t) := by
  have bound := four_functions_theorem_univ (fun t => F t * both U t) (both V)
    (fun t => F t * both V t) (both U)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (by
      intro s t
      rw [mul_right_comm]
      have h : s ≤ s ⊔ t := le_sup_left
      have k : s ⊓ t ≤ t := inf_le_right
      exact Nat.mul_le_mul (Nat.mul_le_mul (decr inf_le_left)
        (Nat.mul_le_mul (anti_V k.1) (anti_V k.2)))
        (Nat.mul_le_mul (mono_U h.1) (mono_U h.2)))
  rw [both_sum, both_sum, sum_V, sum_U] at bound
  omega


/- Four variable bonds on each side: the terminal arm, the return
arm, the inward horizontal bond and the cut bond on the return row.
The marked bond itself stays open throughout. -/
private abbrev Arms := Fin 4 → Bool
private abbrev PairArms := Arms × Arms
private abbrev Choices := PairBits × PairArms

private abbrev WestArms (t : Bits) (a : Arms) :=
  a 0 = false ∧ a 3 = true ∧ (a 1 = true ∨ a 2 = true ∧ Bits.link t)
private abbrev EastArms (t : Bits) (a : Arms) :=
  a 0 = true ∧ (a 2 = true → Bits.loose t) ∧
    (a 1 = true → Bits.single t ∧ a 3 = false)

private def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

private lemma count_west (t : Bits) : ∑ a, ind (WestArms t a) = U t := by
  have calcW (l : Prop) [Decidable l] :
      cubeSum 4 (fun a => ind (a 0 = false ∧ a 3 = true ∧
        (a 1 = true ∨ a 2 = true ∧ l))) = if l then 3 else 2 := by
    cases ‹Decidable l› <;> rfl
  rw [sum_bits]
  exact calcW (Bits.link t)

private lemma count_east (t : Bits) : ∑ a, ind (EastArms t a) = V t := by
  have calcE (l s : Prop) [Decidable l] [Decidable s] :
      cubeSum 4 (fun a => ind (a 0 = true ∧ (a 2 = true → l) ∧
        (a 1 = true → s ∧ a 3 = false))) =
        (if l then 2 else 1) * (if s then 3 else 2) := by
    cases ‹Decidable l› <;> cases ‹Decidable s› <;> rfl
  rw [sum_bits]
  exact calcE (Bits.loose t) (Bits.single t)

private lemma factor_arms (f : Bits → Arms → ℕ) (g : Bits → ℕ)
    (count : ∀ t, ∑ a, f t a = g t) (t : PairBits) (m : ℕ) :
    (∑ a : PairArms, m * (f t.1 a.1 * f t.2 a.2)) = m * both g t := by
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [← mul_sum, count, ← sum_mul, both]

/-- Compare the full sets of completions, for arbitrary fixed exterior
edges and a fixed exposure. F is the no-bypass test. -/
private lemma local_comparison (W D : Choices → Prop) (F : PairBits → Prop)
    (decr : ∀ s t, s ≤ t → F t → F s)
    (upper : ∀ t a, W (t,a) → F t ∧ WestArms t.1 a.1 ∧ WestArms t.2 a.2)
    (lower : ∀ t a, F t → EastArms t.1 a.1 → EastArms t.2 a.2 → D (t,a)) :
    open scoped Classical in
    461^2 * (∑ z, ind (W z)) ≤ 444^2 * (∑ z, ind (D z)) := by
  classical
  have dec : Antitone (fun t => ind (F t)) := by
    intro s t le
    by_cases h : F t
    · simp [ind,h,decr s t le h]
    · simp [ind,h]
  rw [Fintype.sum_prod_type (fun z => ind (W z)), Fintype.sum_prod_type (fun z => ind (D z))]
  refine le_trans ?_ ((weighted_comparison _ dec).trans ?_)
  · apply Nat.mul_le_mul_left
    refine sum_le_sum fun t _ => ?_
    rw [← factor_arms (fun t a => ind (WestArms t a)) U count_west]
    refine sum_le_sum fun a _ => ?_
    by_cases h : W (t,a)
    · obtain ⟨f,l,r⟩ := upper t a h
      simp only [ind,if_pos h,if_pos f,if_pos l,if_pos r,one_mul,le_refl]
    · simp [ind,h]
  · apply Nat.mul_le_mul_left
    refine sum_le_sum fun t _ => ?_
    rw [← factor_arms (fun t a => ind (EastArms t a)) V count_east]
    refine sum_le_sum fun a _ => ?_
    by_cases f : F t
    · by_cases l : EastArms t.1 a.1
      · by_cases r : EastArms t.2 a.2
        · simp only [ind,if_pos f,if_pos l,if_pos r,if_pos (lower t a f l r),one_mul,le_refl]
        · simp [ind,r]
      · simp [ind,l]
    · simp [ind,f]


/- Resample by a partial matching of edges to positions. Swapping
the matched entries with independent bits is an involution, including
when some positions are missing or touch an exposed cluster. -/
private abbrev Slot := (Fin 9 ⊕ Fin 9) ⊕ (Fin 4 ⊕ Fin 4)
private def unpack : (Slot → Bool) ≃ Choices :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr
    (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.sumArrowEquivProdArrow _ _ _))

section Resample
open scoped Classical
variable {E : Type} {pool : Finset E} {M : E → Slot → Prop} {e : E} {j : Slot}

private structure Matching (pool : Finset E) (M : E → Slot → Prop) : Prop where
  valid : ∀ {e j}, M e j → e ∈ pool
  uniquePos : ∀ {e j i}, M e j → M e i → j = i
  uniqueEdge : ∀ {e d j}, M e j → M d j → e = d

variable [DecidableEq E]

private noncomputable def writeBits (pool : Finset E) (M : E → Slot → Prop)
    (ω : Finset E) (z : Choices) :=
  pool.filter (fun e => (e ∈ ω ∧ ¬ ∃ i, M e i) ∨ ∃ i, M e i ∧ unpack.symm z i = true)

private noncomputable def readBits (M : E → Slot → Prop) (ω : Finset E) (z : Choices) :=
  unpack fun i => decide ((unpack.symm z i = true ∧ ¬ ∃ e, M e i) ∨ ∃ e, M e i ∧ e ∈ ω)

private lemma Matching.write (m : Matching pool M) (ω : Finset E) (z : Choices)
    (h : M e j) : e ∈ writeBits pool M ω z ↔ unpack.symm z j = true := by
  rw [writeBits, mem_filter]
  refine ⟨?_,fun b => ⟨m.valid h,Or.inr ⟨j,h,b⟩⟩⟩
  rintro ⟨_,⟨_,none⟩ | ⟨i,hi,b⟩⟩
  · exact (none ⟨j,h⟩).elim
  · rwa [m.uniquePos h hi]

private lemma unchanged {ω' : Finset E} (sub : ω' ⊆ pool) (z : Choices) (h : ¬ ∃ i, M e i) :
    e ∈ writeBits pool M ω' z ↔ e ∈ ω' := by
  rw [writeBits,mem_filter]
  refine ⟨?_,fun he => ⟨sub he,Or.inl ⟨he,h⟩⟩⟩
  rintro ⟨_,⟨he,_⟩ | ⟨i,hi,_⟩⟩
  · exact he
  · exact (h ⟨i,hi⟩).elim

omit [DecidableEq E] in
private lemma Matching.read (m : Matching pool M) (ω : Finset E) (z : Choices)
    (h : M e j) : unpack.symm (readBits M ω z) j = true ↔ e ∈ ω := by
  rw [readBits, Equiv.symm_apply_apply, decide_eq_true_eq]
  refine ⟨?_,fun b => Or.inr ⟨e,h,b⟩⟩
  rintro (⟨_,none⟩ | ⟨d,hd,b⟩)
  · exact (none ⟨e,h⟩).elim
  · rwa [m.uniqueEdge h hd]

omit [DecidableEq E] in
private lemma unread (ω : Finset E) (z : Choices) (h : ¬ ∃ e, M e j) :
    unpack.symm (readBits M ω z) j = true ↔ unpack.symm z j = true := by
  rw [readBits, Equiv.symm_apply_apply, decide_eq_true_eq]
  refine ⟨?_,fun b => Or.inl ⟨b,h⟩⟩
  rintro (⟨b,_⟩ | ⟨d,hd,_⟩)
  · exact b
  · exact (h ⟨d,hd⟩).elim

private lemma Matching.restore (m : Matching pool M) {ω : Finset E}
    (sub : ω ⊆ pool) (z : Choices) :
    let η := writeBits pool M ω z
    let y := readBits M ω z
    (writeBits pool M η y, readBits M η y) = (ω,z) := by
  dsimp only
  apply Prod.ext
  · ext e
    by_cases he : ∃ i, M e i
    · obtain ⟨i,hi⟩ := he
      exact (m.write _ _ hi).trans (m.read _ _ hi)
    · exact (unchanged (filter_subset _ _) _ he).trans (unchanged sub _ he)
  · apply unpack.symm.injective
    funext i
    apply Bool.eq_iff_iff.mpr
    by_cases hi : ∃ e, M e i
    · obtain ⟨e,he⟩ := hi
      exact (m.read _ _ he).trans (m.write _ _ he)
    · exact (unread _ _ hi).trans (unread _ _ hi)

private lemma average_swap {X Y : Type} [Fintype Y] (S : Finset X)
    (swap : X × Y → X × Y)
    (into : ∀ x ∈ S, ∀ y, (swap (x,y)).1 ∈ S)
    (inv : ∀ x ∈ S, ∀ y, swap (swap (x,y)) = (x,y))
    (f : X → ℕ) :
    (∑ x ∈ S, ∑ y, f (swap (x,y)).1) = (∑ x ∈ S, f x) * Fintype.card Y := by
  let A := S ×ˢ (univ : Finset Y)
  have mem : ∀ p ∈ A, swap p ∈ A :=
    fun p hp => mem_product.mpr ⟨into p.1 (mem_product.mp hp).1 p.2,mem_univ _⟩
  have rev : ∀ p ∈ A, swap (swap p) = p :=
    fun p hp => inv p.1 (mem_product.mp hp).1 p.2
  have eq : (∑ p ∈ A, f (swap p).1) = ∑ p ∈ A, f p.1 :=
    sum_nbij' swap swap mem mem rev rev (fun _ _ => rfl)
  rw [show A = S ×ˢ univ from rfl, sum_product, sum_product] at eq
  simpa only [sum_const, card_univ, smul_eq_mul, ← sum_mul,
    mul_comm (Fintype.card Y)] using eq

private lemma resample_sum (S : Finset (Finset E)) (pool : Finset E)
    (M : Finset E → E → Slot → Prop)
    (ok : ∀ ω ∈ S, ω ⊆ pool ∧ Matching pool (M ω))
    (stable : ∀ ω ∈ S, ∀ z, let η := writeBits pool (M ω) ω z
                            η ∈ S ∧ M η = M ω)
    (f : Finset E → ℕ) :
    (∑ ω ∈ S, ∑ z, f (writeBits pool (M ω) ω z)) = (∑ ω ∈ S, f ω) * Fintype.card Choices := by
  let swap (p : Finset E × Choices) :=
    (writeBits pool (M p.1) p.1 p.2,readBits (M p.1) p.1 p.2)
  refine average_swap S swap (fun ω h z => (stable ω h z).1) ?_ f
  intro ω h z
  dsimp only [swap]
  rw [(stable ω h z).2]
  exact (ok ω h).2.restore (ok ω h).1 z



private lemma resample_comparison (S : Finset (Finset E)) (pool : Finset E)
    (M : Finset E → E → Slot → Prop)
    (ok : ∀ ω ∈ S, ω ⊆ pool ∧ Matching pool (M ω))
    (stable : ∀ ω ∈ S, ∀ z, let η := writeBits pool (M ω) ω z
                            η ∈ S ∧ M η = M ω)
    (W D : Finset E → Prop)
    (localBound : ∀ ω ∈ S, let board := writeBits pool (M ω) ω
                           461^2 * (∑ z, ind (W (board z))) ≤
                             444^2 * (∑ z, ind (D (board z)))) :
    461^2 * (∑ ω ∈ S, ind (W ω)) ≤ 444^2 * (∑ ω ∈ S, ind (D ω)) := by
  have bound := sum_le_sum (s := S) localBound
  rw [← mul_sum, ← mul_sum, resample_sum S pool M ok stable (fun ω => ind (W ω)),
    resample_sum S pool M ok stable (fun ω => ind (D ω)), ← mul_assoc, ← mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound Fintype.card_pos

end Resample

/-- Freezing exactly the bonds incident to a terminal cluster in
the punctured half makes that cluster invariant. This also proves
that a matching selected from those clusters survives the swap. -/
private lemma cluster_stable {G' : SimpleGraph (Vertex w h)}
    (same : ∀ x y, P x → x ≠ u → P y → y ≠ u → cluster G P T u x →
      (G.Adj x y ↔ G'.Adj x y)) :
    cluster G P T u = cluster G' P T u := by
  funext a
  apply propext
  let good := fun x => cluster G P T u x ∧ cluster G' P T u x
  have start : ∀ l, T l → good l := fun l h => ⟨⟨l,h,.rfl⟩,⟨l,h,.rfl⟩⟩
  constructor
  · rintro ⟨l,h,p⟩
    refine (confined p good (start l h) ?_).2
    rintro x y ⟨gx,gx'⟩ ⟨e,⟨px,hx⟩,py,hy⟩
    exact ⟨cluster_step gx e ⟨px,hx⟩ ⟨py,hy⟩,
      cluster_step gx' ((same x y px hx py hy gx).mp e) ⟨px,hx⟩ ⟨py,hy⟩⟩
  · rintro ⟨l,h,p⟩
    refine (confined p good (start l h) ?_).1
    rintro x y ⟨gx,gx'⟩ ⟨e,⟨px,hx⟩,py,hy⟩
    exact ⟨cluster_step gx ((same x y px hx py hy gx).mpr e) ⟨px,hx⟩ ⟨py,hy⟩,
      cluster_step gx' e ⟨px,hx⟩ ⟨py,hy⟩⟩


/- Interface between the coordinate calculation and the path argument.
Use a,c for the protected and return neighbours, respectively, on
either side. d is the opposite endpoint of the cut bond through c. -/
private structure HalfTest (G : SimpleGraph (Vertex w h)) (P T : Vertex w h → Prop)
    (u v a c d : Vertex w h) (t : Bits) (m : Arms) : Prop where
  pa : P a
  pc : P c
  pv : ¬ P v
  diff : c ≠ u
  protectedArm : cluster G P T u a
  returnFree : ¬ cluster G P T u c
  terminalBit : G.Adj a u ↔ m 0 = true
  returnBit : G.Adj u c ↔ m 1 = true
  cutBit : G.Adj c d ↔ m 3 = true
  cutOnly : ∀ y, G.Adj c y → ¬ P y → y = d
  diagram : ∃ x H J, P x ∧ x ≠ c ∧ x ≠ H ∧ c ≠ H ∧ c ≠ J ∧
    (∀ y, G.Adj u y → y ≠ v → y = a ∨ y = c ∨ y = x) ∧
    (G.Adj u x ↔ m 2 = true) ∧
    (∀ y, y = x ∨ y = H ∨ y = J → ∀ z, G.Adj y z → P z) ∧
    Chain (residual G P T u) c H x J t

variable {m : Arms}

private lemma HalfTest.west (half : HalfTest G P T u v a c d t m)
    (turn : (side G P).Reachable u c) (closed : ¬ G.Adj a u) (cut : G.Adj c d) :
    WestArms t m := by
  obtain ⟨x,H,J,_,xc,xh,ch,cj,neighbors,back,_,chain⟩ := half.diagram
  have zero : m 0 ≠ true := fun eq => closed (half.terminalBit.mpr eq)
  refine ⟨Bool.eq_false_iff.mpr zero,half.cutBit.mp cut,?_⟩
  rcases west_choice turn half.pc half.diff half.returnFree closed
      (fun y py e => neighbors y e (by rintro rfl; exact half.pv py)) with e | ⟨e,q⟩
  · exact Or.inl (half.returnBit.mp e)
  · exact Or.inr ⟨back.mp e, chain.upper xc xh ch cj q⟩

private lemma HalfTest.east (half : HalfTest G P T u v a c d t m) (bits : EastArms t m) :
    G.Adj a u ∧ ∀ y, G.Adj u y → y ≠ v → Safe G P T u y := by
  obtain ⟨x,H,J,px,_,_,_,_,neighbors,back,inside,chain⟩ := half.diagram
  obtain ⟨loose,single⟩ := chain.permissions px half.pc inside
  refine ⟨half.terminalBit.mpr bits.1,?_⟩
  intro y e ne
  rcases neighbors y e ne with rfl | rfl | rfl
  · exact ⟨half.pa,Or.inl half.protectedArm⟩
  · obtain ⟨hs,hc⟩ := bits.2.2 (half.returnBit.mp e)
    apply single hs
    intro z f
    by_contra hz
    have eq := half.cutOnly z f hz
    subst z
    exact Bool.false_ne_true (hc.symm.trans (half.cutBit.mp f))
  · exact loose (bits.2.1 (back.mp e))

private def WestEvent (ω : Configuration w h) (u v : Vertex w h) :=
  OrientedPivotal ω v u ∧ u.1.val < v.1.val ∧
    ∃ k : ℕ, ∃ η : Configuration w h, η ⊆ ω ∧ Crosses η ∧
      Band η (min v.1.val u.1.val) k 2

private def EastEvent (ω : Configuration w h) (u v : Vertex w h) :=
  OrientedPivotal ω u v ∧ u.1.val < v.1.val ∧
    ∃ k : ℕ, ∃ η : Configuration w h, η ⊆ ω ∧ Crosses η ∧
      Band η (min u.1.val v.1.val) k 0

private lemma lift_half {G G' : SimpleGraph (Vertex w h)} (inc : G ≤ G') :
    side G P ≤ side G' P := fun _ _ e => ⟨inc e.1,e.2⟩

private lemma visits_bits (vis : ThreeVisits ω u v k l r a b c d)
    {t : PairBits} {m : PairArms}
    (left : HalfTest (openGraph ω) (LeftOf u.1.val) L u v a c d t.1 m.1)
    (right : HalfTest (openGraph ω) (RightOf u.1.val) R v u d b a t.2 m.2) :
    ¬ Crosses (outside ω u v a b c d) ∧ WestArms t.1 m.1 ∧ WestArms t.2 m.2 := by
  have inc : openGraph (ω.erase s(v,u)) ≤ openGraph ω := subgraph (erase_subset _ _)
  obtain ⟨_,_,_,_,au,dv⟩ := vis.expose
  exact ⟨vis.no_bypass,left.west (vis.turnL.mono (lift_half inc)) au vis.last.edge,
    right.west (vis.turnR.symm.mono (lift_half inc)) dv vis.first.edge.symm⟩

private lemma bits_east (mark : Lane (openGraph ω) u.1.val u v)
    {t : PairBits} {m : PairArms}
    (left : HalfTest (openGraph ω) (LeftOf u.1.val) L u v a c d t.1 m.1)
    (right : HalfTest (openGraph ω) (RightOf u.1.val) R v u d b a t.2 m.2)
    (barrier : ¬ Crosses (outside ω u v a b c d))
    (le : EastArms t.1 m.1) (re : EastArms t.2 m.2) : EastEvent ω u v := by
  obtain ⟨au,ls⟩ := left.east le
  obtain ⟨dv,rs⟩ := right.east re
  exact (east_construction mark left.pa right.pa left.protectedArm right.protectedArm
    au dv barrier ls rs).2


/-- The ordered pair of neighbouring cut bonds. In a fixed board
there is at most one order compatible with the exposure. -/
private abbrev Layout (w h : ℕ) := (Vertex w h × Vertex w h) × (Vertex w h × Vertex w h)

private structure Exposed (ω : Configuration w h) (u v : Vertex w h)
    (p : Layout w h) : Prop where
  mark : Lane (openGraph ω) u.1.val u v
  left : 0 < u.1.val
  right : v.1.val < w
  first : Lane (grid w h) u.1.val p.1.1 p.1.2
  last : Lane (grid w h) u.1.val p.2.1 p.2.2
  rows : ∃ k : ℕ, u.2.val = k + 1 ∧
    ((p.1.1.2.val = k ∧ p.2.1.2.val = k + 2) ∨
     (p.1.1.2.val = k + 2 ∧ p.2.1.2.val = k))
  start : cluster (openGraph ω) (LeftOf u.1.val) L u p.1.1
  leftFree : ¬ cluster (openGraph ω) (LeftOf u.1.val) L u p.2.1
  finish : cluster (openGraph ω) (RightOf u.1.val) R v p.2.2
  rightFree : ¬ cluster (openGraph ω) (RightOf u.1.val) R v p.1.2

private lemma Exposed.unique {p q : Layout w h}
    (ep : Exposed ω u v p) (eq : Exposed ω u v q) : p = q := by
  obtain ⟨k,hk,pk⟩ := ep.rows
  obtain ⟨j,hj,qj⟩ := eq.rows
  have diff : p.1.1.2.val ≠ q.2.1.2.val := by
    intro e
    have same := (ep.first.same eq.last e).1
    exact eq.leftFree (same ▸ ep.start)
  have fst := ep.first.same eq.first (by omega)
  have snd := ep.last.same eq.last (by omega)
  exact Prod.ext (Prod.ext fst.1 fst.2) (Prod.ext snd.1 snd.2)

private lemma Lane.on_grid (e : Lane G i a b) (le : G ≤ grid w h) :
    Lane (grid w h) i a b := ⟨le e.edge,e.left,e.right,e.row⟩

section
variable [Fintype (grid w h).edgeSet]

private lemma WestEvent.layout (evt : WestEvent ω u v) (valid : ω ⊆ (grid w h).edgeFinset) :
    ∃ p : Layout w h, Exposed ω u v p ∧
      ∃ k l r, ThreeVisits ω u v k l r p.1.1 p.1.2 p.2.1 p.2.2 := by
  obtain ⟨left,right,k,l,r,a,b,c,d,vis,mid,rows,pa,pc,qd,qb,_⟩ :=
    west_exposure valid evt.1 evt.2.1 evt.2.2
  exact ⟨((a,b),(c,d)),⟨vis.mark,left,right,vis.first.on_grid (grid_sub valid),
    vis.last.on_grid (grid_sub valid),⟨k,mid,rows⟩,pa,pc,qd,qb⟩,k,l,r,vis⟩

/-- The only varying exterior test is deletion of the two endpoints
with both neighbouring cut bonds restored. -/
private def exterior (ω : Configuration w h) (u v : Vertex w h) (p : Layout w h) :=
  outside ω u v p.1.1 p.1.2 p.2.1 p.2.2

private lemma compare_completions {p : Layout w h} (B : Choices → Configuration w h)
    (valid : ∀ z, B z ⊆ (grid w h).edgeFinset)
    (active : ∀ z, Exposed (B z) u v p)
    (ext : ∀ s t : PairBits, s ≤ t → ∀ i j : PairArms,
      exterior (B (s,i)) u v p ⊆ exterior (B (t,j)) u v p)
    (left : ∀ t m, HalfTest (openGraph (B (t,m))) (LeftOf u.1.val) L
      u v p.1.1 p.2.1 p.2.2 t.1 m.1)
    (right : ∀ t m, HalfTest (openGraph (B (t,m))) (RightOf u.1.val) R
      v u p.2.2 p.1.2 p.1.1 t.2 m.2) :
    open scoped Classical in
    461^2 * (∑ z, ind (WestEvent (B z) u v)) ≤
      444^2 * (∑ z, ind (EastEvent (B z) u v)) := by
  have pull {s t : PairBits} (le : s ≤ t) (i j : PairArms) :
      ¬ Crosses (exterior (B (t,j)) u v p) → ¬ Crosses (exterior (B (s,i)) u v p) := by
    rintro no ⟨l,r,hl,hr,path⟩
    exact no ⟨l,r,hl,hr,path.mono (subgraph (ext s t le i j))⟩
  refine local_comparison (fun z => WestEvent (B z) u v) (fun z => EastEvent (B z) u v)
    (fun t => ¬ Crosses (exterior (B (t,default)) u v p))
    (fun _ _ le => pull le _ _) ?_ ?_
  · intro t m evt
    obtain ⟨q,eq,k,l,r,vis⟩ := evt.layout (valid _)
    have same := eq.unique (active (t,m))
    subst q
    obtain ⟨no,a,b⟩ := visits_bits vis (left t m) (right t m)
    exact ⟨pull le_rfl _ m no,a,b⟩
  · intro t m no a b
    exact bits_east (active (t,m)).mark (left t m) (right t m)
      (pull le_rfl m _ no) a b

end

section Totals
open scoped Classical
variable [Fintype (grid w h).edgeSet]

private noncomputable def boards (u v : Vertex w h) (p : Layout w h) :=
  (grid w h).edgeFinset.powerset.filter fun ω => Exposed ω u v p

private def PerLayout (u v : Vertex w h) (p : Layout w h) :=
  461^2 * (∑ ω ∈ boards u v p, ind (WestEvent ω u v)) ≤
    444^2 * (∑ ω ∈ boards u v p, ind (EastEvent ω u v))

private lemma layout_sum (f : Configuration w h → ℕ) (u v : Vertex w h) :
    (∑ p, ∑ ω ∈ boards u v p, f ω) =
      ∑ ω ∈ (grid w h).edgeFinset.powerset,
        if ∃ p, Exposed ω u v p then f ω else 0 := by
  simp only [boards,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases existsP : ∃ p, Exposed ω u v p
  · rw [if_pos existsP]
    obtain ⟨p,hp⟩ := existsP
    rw [sum_eq_single p,if_pos hp]
    · exact fun q _ ne => if_neg (fun h => ne (Exposed.unique h hp))
    · simp
  · rw [if_neg existsP]
    exact sum_eq_zero fun p _ => if_neg (fun h => existsP ⟨p,h⟩)

private lemma event_sum (f : Configuration w h → Prop)
    (cross : ∀ ω, f ω → Crosses ω) :
    (∑ ω ∈ (grid w h).edgeFinset.powerset.filter Crosses, ind (f ω)) =
      ∑ ω ∈ (grid w h).edgeFinset.powerset, ind (f ω) := by
  rw [sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  split
  · rfl
  · rename_i no
    exact (if_neg (mt (cross ω) no)).symm

private lemma per_edge (all : ∀ p, PerLayout u v p) :
    let C := (grid w h).edgeFinset.powerset.filter Crosses
    461^2 * (∑ ω ∈ C, ind (WestEvent ω u v)) ≤
      444^2 * (∑ ω ∈ C, ind (EastEvent ω u v)) := by
  have bound := sum_le_sum (s := univ) (fun p _ => all p)
  rw [← mul_sum, ← mul_sum, layout_sum, layout_sum] at bound
  dsimp only
  have witness {ω : Configuration w h} {i : ℕ}
      (p : ∃ k : ℕ, ∃ η : Configuration w h, η ⊆ ω ∧ Crosses η ∧ Band η i k 2) :
      Crosses ω := by
    obtain ⟨_,_,sub,⟨l,r,hl,hr,q⟩,_⟩ := p
    exact ⟨l,r,hl,hr,q.mono (subgraph sub)⟩
  rw [event_sum (fun ω => WestEvent ω u v) (fun _ h => witness h.2.2),
      event_sum (fun ω => EastEvent ω u v) (by
        rintro ω ⟨_,_,_,_,sub,⟨l,r,hl,hr,q⟩,_⟩
        exact ⟨l,r,hl,hr,q.mono (subgraph sub)⟩)]
  refine le_trans ?_ (bound.trans ?_)
  · apply Nat.mul_le_mul_left
    refine sum_le_sum fun ω hω => ?_
    by_cases evt : WestEvent ω u v
    · obtain ⟨p,hp,_⟩ := evt.layout (mem_powerset.mp hω)
      rw [if_pos (show ∃ p, Exposed ω u v p from ⟨p,hp⟩)]
    · simp [ind,evt]
  · apply Nat.mul_le_mul_left
    refine sum_le_sum fun ω _ => ?_
    split <;> simp

private lemma reorder {X Y : Type} [Fintype Y] (S : Finset X) (f : X → Y → Y → ℕ) :
    (∑ x ∈ S, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x ∈ S, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma total_comparison (all : ∀ u v : Vertex w h, ∀ p, PerLayout u v p) :
    let C := (grid w h).edgeFinset.powerset.filter Crosses
    461^2 * (∑ ω ∈ C, ∑ v, ∑ u, ind (WestEvent ω u v)) ≤
      444^2 * (∑ ω ∈ C, ∑ u, ∑ v, ind (EastEvent ω u v)) := by
  dsimp only
  rw [reorder, reorder _ (fun ω u v => ind (EastEvent ω u v)), sum_comm (s := univ)]
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun v _ => per_edge (all u v)

private lemma cast_ind (p : Prop) [Decidable p] :
    ((ind p : ℕ) : ℤ) = if p then 1 else 0 := by
  by_cases h : p <;> simp [ind,h]

private lemma cast_total {X Y : Type} [Fintype Y] (C : Finset X)
    (W D : X → Y → Y → Prop)
    (bound : 461^2 * (∑ ω ∈ C, ∑ u, ∑ v, ind (W ω u v)) ≤
      444^2 * (∑ ω ∈ C, ∑ u, ∑ v, ind (D ω u v))) :
    461^2 * (∑ ω ∈ C, ∑ u, ∑ v, if W ω u v then (1 : ℤ) else 0) ≤
      444^2 * (∑ ω ∈ C, ∑ u, ∑ v, if D ω u v then (1 : ℤ) else 0) := by
  have h : ((461^2 * (∑ ω ∈ C, ∑ u, ∑ v, ind (W ω u v)) : ℕ) : ℤ) ≤
      ((444^2 * (∑ ω ∈ C, ∑ u, ∑ v, ind (D ω u v)) : ℕ) : ℤ) := Int.ofNat_le.mpr bound
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,cast_ind] using h

private lemma same_ite {p : Prop} {d e : Decidable p} :
    @ite ℤ p d 1 0 = @ite ℤ p e 1 0 := by rw [Subsingleton.elim d e]

private theorem from_layouts
    (all : ∀ n : ℕ, ∀ u v : Vertex n n, ∀ p, PerLayout u v p) :
    OMA.R_mo_109537_R1_H1_R1.H2 := by
  intro n
  have h := cast_total ((grid n n).edgeFinset.powerset.filter Crosses)
    (fun ω u v => WestEvent ω v u) (fun ω u v => EastEvent ω u v) (total_comparison (all n))
  dsimp only [WestEvent,EastEvent,Band] at h ⊢
  refine le_trans ?_ (h.trans ?_)
  all_goals
    apply le_of_eq
    apply congrArg (fun x : ℤ => _ * x)
    apply sum_congr rfl
    intro ω _
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    exact same_ite

private abbrev Slots (w h : ℕ) := Sym2 (Vertex w h) → Slot → Prop
private noncomputable def written (M : Slots w h) (ω : Configuration w h) :=
  writeBits (grid w h).edgeFinset M ω

private def Hidden (M : Slots w h) (u v : Vertex w h) (p : Layout w h) :=
  ∀ e i, M e (.inr i) → u ∈ e ∨ v ∈ e ∨ e = s(p.1.1,p.1.2) ∨ e = s(p.2.1,p.2.2)

private lemma exterior_mono {p : Layout w h} {M : Slots w h}
    (hid : Hidden M u v p) (ω : Configuration w h) (s t : PairBits) (le : s ≤ t)
    (i j : PairArms) :
    exterior (written M ω (s,i)) u v p ⊆ exterior (written M ω (t,j)) u v p := by
  intro e he
  obtain ⟨mem,hu,hv⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨?_,hu,hv⟩
  simp only [mem_insert] at mem ⊢
  rcases mem with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  obtain ⟨valid,h⟩ := mem_filter.mp h
  rcases h with h | ⟨k,m,h⟩
  · exact Or.inr (Or.inr (mem_filter.mpr ⟨valid,Or.inl h⟩))
  rcases k with k | k
  · refine Or.inr (Or.inr (mem_filter.mpr ⟨valid,Or.inr ⟨.inl k,m,?_⟩⟩))
    cases k with
    | inl a => exact Bool.le_iff_imp.mp (le.1 a) h
    | inr a => exact Bool.le_iff_imp.mp (le.2 a) h
  · rcases hid e k m with h | h | h | h
    · exact (hu h).elim
    · exact (hv h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private lemma mem_boards {p : Layout w h} :
    ω ∈ boards u v p ↔ ω ⊆ (grid w h).edgeFinset ∧ Exposed ω u v p := by
  rw [boards, mem_filter, mem_powerset]

/-- Grid-specific obligations. The matching may depend on the protected
clusters, but must remain the same after any assignment to its positions. -/
private structure Realizes (u v : Vertex w h) (p : Layout w h)
    (M : Configuration w h → Slots w h) (ω : Configuration w h) : Prop where
  matchEdges : Matching (grid w h).edgeFinset (M ω)
  hidden : Hidden (M ω) u v p
  stable : ∀ z, let η := written (M ω) ω z
                Exposed η u v p ∧ M η = M ω
  left : ∀ t m, HalfTest (openGraph (written (M ω) ω (t,m))) (LeftOf u.1.val) L
    u v p.1.1 p.2.1 p.2.2 t.1 m.1
  right : ∀ t m, HalfTest (openGraph (written (M ω) ω (t,m))) (RightOf u.1.val) R
    v u p.2.2 p.1.2 p.1.1 t.2 m.2

private lemma layout_of_matching {p : Layout w h} (M : Configuration w h → Slots w h)
    (real : ∀ ω, ω ⊆ (grid w h).edgeFinset → Exposed ω u v p → Realizes u v p M ω) :
    PerLayout u v p := by
  have test : ∀ ω ∈ boards u v p, Realizes u v p M ω :=
    fun ω h => real ω (mem_boards.mp h).1 (mem_boards.mp h).2
  have sub : ∀ ω z, written (M ω) ω z ⊆ (grid w h).edgeFinset :=
    fun _ _ => filter_subset _ _
  refine resample_comparison (boards u v p) (grid w h).edgeFinset M
    (fun ω h => ⟨(mem_boards.mp h).1,(test ω h).matchEdges⟩) ?_
    (fun ω => WestEvent ω u v) (fun ω => EastEvent ω u v) ?_
  · intro ω h z
    have hz := (test ω h).stable z
    exact ⟨mem_boards.mpr ⟨sub ω z,hz.1⟩,hz.2⟩
  · intro ω h
    have r := test ω h
    exact compare_completions (written (M ω) ω) (sub ω) (fun z => (r.stable z).1)
      (exterior_mono r.hidden ω) r.left r.right

section Charts
omit [Fintype (grid w h).edgeSet]
/- Coordinates in the first half, reflected through the midpoint of the
marked bond for the second half. Only positions with actual bonds are used. -/
private abbrev Point := ℤ × ℤ
private def flipPt (p : Point) : Point := (1 - p.1, -p.2)
private def nine : Fin 9 → Sym2 Point :=
  ![s((0,-1),(0,-2)), s((0,-1),(-1,-1)), s((-1,0),(-1,-1)),
    s((-1,0),(-1,1)), s((-1,0),(-2,0)), s((-1,-1),(-2,-1)),
    s((-1,-1),(-1,-2)), s((-1,1),(-2,1)), s((-1,1),(-1,2))]
private def four : Fin 4 → Sym2 Point :=
  ![s((0,1),(0,0)), s((0,0),(0,-1)), s((0,0),(-1,0)), s((0,-1),(1,-1))]
private def pos : Slot → Sym2 Point
  | .inl (.inl i) => nine i
  | .inl (.inr i) => Sym2.map flipPt (nine i)
  | .inr (.inl i) => four i
  | .inr (.inr i) => Sym2.map flipPt (four i)

private lemma pos_miss : ∀ i, pos i ≠ s((0,0),(1,0)) := by decide +kernel
private lemma pos_inj : ∀ i j, pos i = pos j → i = j := by
  rintro ((i|i)|(i|i))
  all_goals revert i; decide +kernel

private lemma lift_inj {X Y : Type} {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simpa only [Sym2.map_mk,Sym2.eq_iff,hf.eq_iff] using e

private def Step (p q : Point) :=
  q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
  q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)

private def coords (u a y : Vertex w h) : Point :=
  (y.1.val - (u.1.val : ℤ), if u.2 < a.2 then y.2.val - (u.2.val : ℤ)
    else u.2.val - (y.2.val : ℤ))

private lemma coords_inj (u a : Vertex w h) : Function.Injective (coords u a) := by
  intro x y eq
  simp only [coords,Prod.mk.injEq] at eq
  apply Prod.ext <;> apply Fin.ext <;> split_ifs at eq <;> omega

private lemma flip_inj : Function.Injective flipPt := by
  intro x y e
  simp only [flipPt,Prod.mk.injEq] at e
  exact Prod.ext (by omega) (by omega)

private lemma grid_unit (i j k l : ℕ) :
    Nat.dist i j + Nat.dist k l = 1 ↔
      (j = i + 1 ∧ l = k) ∨ (i = j + 1 ∧ l = k) ∨
      (j = i ∧ l = k + 1) ∨ (j = i ∧ k = l + 1) := by
  have one (s t : ℕ) : Nat.dist s t = 1 ↔ t = s + 1 ∨ s = t + 1 := by
    unfold Nat.dist; omega
  have zero (s t : ℕ) : Nat.dist s t = 0 ↔ t = s := by
    unfold Nat.dist; omega
  have parts (a b : ℕ) : a + b = 1 ↔ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by omega
  rw [parts,one,one,zero,zero,or_and_right,and_or_left,or_assoc]

private lemma coords_step (u a x y : Vertex w h) :
    (grid w h).Adj x y ↔ Step (coords u a x) (coords u a y) := by
  change Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1 ↔ _
  rw [grid_unit]
  simp only [Step,coords,Prod.mk.injEq]
  split_ifs
  · repeat' first | apply or_congr | apply and_congr | omega
  · rw [@or_comm (y.1.val = x.1.val ∧ y.2.val = x.2.val + 1) _]
    repeat' first | apply or_congr | apply and_congr | omega

private lemma flip_step (x y : Point) : Step (flipPt x) (flipPt y) ↔ Step x y := by
  unfold Step
  rw [← or_assoc, ← @or_assoc (y = (x.1 + 1, x.2)) _ _]
  apply or_congr <;> rw [or_comm] <;> apply or_congr
  all_goals simp only [flipPt,Prod.ext_iff]; apply and_congr <;> omega

private structure Chart (f : Vertex w h → Point) (P : Vertex w h → Prop)
    (u v a c d : Vertex w h) : Prop where
  inj : Function.Injective f
  step : ∀ x y, (grid w h).Adj x y ↔ Step (f x) (f y)
  half : ∀ x, P x ↔ (f x).1 ≤ 0
  center : f u = (0,0)
  other : f v = (1,0)
  top : f a = (0,1)
  bot : f c = (0,-1)
  across : f d = (1,-1)
  inner : ∃ x H J, f x = (-1,0) ∧ f H = (-1,-1) ∧ f J = (-1,1)

private lemma charts {p : Layout w h} (ex : Exposed ω u v p) :
    let f := coords u p.1.1
    Chart f (LeftOf u.1.val) u v p.1.1 p.2.1 p.2.2 ∧
    Chart (flipPt ∘ f) (RightOf u.1.val) v u p.2.2 p.1.2 p.1.1 := by
  have vr := ex.mark.right
  have al := ex.first.left
  have br := ex.first.right
  have cl := ex.last.left
  have dr := ex.last.right
  have lu := ex.left
  have rv := ex.right
  let l : Fin (w+1) := ⟨u.1.val - 1, by omega⟩
  let r : Fin (w+1) := ⟨v.1.val + 1, by omega⟩
  obtain ⟨k,hk,rows⟩ := ex.rows
  have top : (coords u p.1.1 p.1.1).2 = 1 := by
    simp only [coords,Fin.lt_def]; split_ifs <;> omega
  have bot : (coords u p.1.1 p.2.1).2 = -1 := by
    simp only [coords,Fin.lt_def]; split_ifs <;> omega
  simp only [coords] at top bot
  clear rows hk k
  constructor
  · refine ⟨coords_inj _ _,coords_step _ _,fun x => ?_,?_,?_,?_,?_,?_,
      ⟨(l,u.2),(l,p.2.1.2),(l,p.1.1.2),?_,?_,?_⟩⟩
    all_goals simp only [LeftOf,coords,Prod.mk.injEq,l,← ex.mark.row,← ex.last.row,
      sub_self,ite_self,top,bot,and_true] <;> omega
  · refine ⟨flip_inj.comp (coords_inj _ _),
      fun x y => (coords_step _ _ x y).trans (flip_step _ _).symm,
      fun x => ?_,?_,?_,?_,?_,?_,⟨(r,u.2),(r,p.1.1.2),(r,p.2.1.2),?_,?_,?_⟩⟩
    all_goals simp only [RightOf,Function.comp_apply,flipPt,coords,Prod.mk.injEq,r,← ex.mark.row,
      ← ex.first.row,← ex.last.row,sub_self,ite_self,top,bot,and_true]; omega

variable {f : Vertex w h → Point}

private lemma Chart.chain (g : Chart f P u v a c d) (sub : G ≤ grid w h)
    (start : cluster G P T u a)
    (hx : f x = (-1,0)) (hh : f H = (-1,-1)) (hj : f J = (-1,1))
    (read : ∀ i y z, (residual G P T u).Adj y z → s(f y,f z) = nine i → t i = true) :
    Chain (residual G P T u) c H x J t := by
  constructor
  · intro y e
    have step := (g.step _ _).mp (sub e.1)
    have inside := (g.half y).mp e.2.2.1.1
    rw [g.bot] at step
    rcases step with eq | eq | eq | eq
    · rw [eq] at inside
      exact ((by decide : ¬ (0:ℤ)+1 ≤ 0) inside).elim
    · exact Or.inr ⟨read 1 _ _ e (by rw [g.bot,eq]; rfl),g.inj (eq.trans hh.symm)⟩
    · exact (e.2.2.1.2 (g.inj (eq.trans g.center.symm))).elim
    · exact Or.inl (read 0 _ _ e (by rw [g.bot,eq]; rfl))
  · intro y e
    have step := (g.step _ _).mp (sub e.1)
    rw [hh] at step
    rcases step with eq | eq | eq | eq
    · exact Or.inr (Or.inl ⟨read 1 _ _ e (by rw [hh,eq]; exact Sym2.eq_swap),
        g.inj (eq.trans g.bot.symm)⟩)
    · exact Or.inl (Or.inl (read 5 _ _ e (by rw [hh,eq]; rfl)))
    · exact Or.inr (Or.inr ⟨read 2 _ _ e (by rw [hh,eq]; exact Sym2.eq_swap),
        g.inj (eq.trans hx.symm)⟩)
    · exact Or.inl (Or.inr (read 6 _ _ e (by rw [hh,eq]; rfl)))
  · intro y e
    have step := (g.step _ _).mp (sub e.1)
    rw [hx] at step
    rcases step with eq | eq | eq | eq
    · exact (e.2.2.1.2 (g.inj (eq.trans g.center.symm))).elim
    · exact Or.inl (read 4 _ _ e (by rw [hx,eq]; rfl))
    · exact Or.inr (Or.inr ⟨read 3 _ _ e (by rw [hx,eq]; rfl),g.inj (eq.trans hj.symm)⟩)
    · exact Or.inr (Or.inl ⟨read 2 _ _ e (by rw [hx,eq]; rfl),g.inj (eq.trans hh.symm)⟩)
  · intro y e
    have step := (g.step _ _).mp (sub e.1)
    rw [hj] at step
    rcases step with eq | eq | eq | eq
    · have ya := g.inj (eq.trans g.top.symm)
      exact (e.2.2.2 (ya.symm ▸ start)).elim
    · exact Or.inl (Or.inl (read 7 _ _ e (by rw [hj,eq]; rfl)))
    · exact Or.inl (Or.inr (read 8 _ _ e (by rw [hj,eq]; rfl)))
    · exact Or.inr ⟨read 3 _ _ e (by rw [hj,eq]; exact Sym2.eq_swap),g.inj (eq.trans hx.symm)⟩


private lemma Chart.test (g : Chart f P u v a c d) (sub : G ≤ grid w h)
    (start : cluster G P T u a) (free : ¬ cluster G P T u c)
    (arm : ∀ i y z, Step (f y) (f z) → s(f y,f z) = four i → (G.Adj y z ↔ m i = true))
    (read : ∀ i y z, (residual G P T u).Adj y z → s(f y,f z) = nine i → t i = true) :
    HalfTest G P T u v a c d t m := by
  obtain ⟨x,H,J,hx,hh,hj⟩ := g.inner
  refine ⟨(g.half a).mpr (by rw [g.top]),
    (g.half c).mpr (by rw [g.bot]),
    fun hv => (by rw [g.half,g.other] at hv; exact (by decide : ¬ (1:ℤ) ≤ 0) hv),
    fun eq => ?_, start, free,
    arm 0 a u (by rw [g.top,g.center]; unfold Step; decide) (by rw [g.top,g.center]; rfl),
    arm 1 u c (by rw [g.center,g.bot]; unfold Step; decide) (by rw [g.center,g.bot]; rfl),
    arm 3 c d (by rw [g.bot,g.across]; unfold Step; decide) (by rw [g.bot,g.across]; rfl),
    ?_,⟨x,H,J,(g.half x).mpr (by rw [hx]; decide),?_,?_,?_,?_,?_,
      arm 2 u x (by rw [g.center,hx]; unfold Step; decide) (by rw [g.center,hx]; rfl),
      ?_,g.chain sub start hx hh hj read⟩⟩
  · have e := congrArg f eq; rw [g.bot,g.center] at e; contradiction
  · intro y e np
    have step := (g.step _ _).mp (sub e)
    rw [g.bot] at step
    rcases step with eq | eq | eq | eq
    · exact g.inj (eq.trans g.across.symm)
    all_goals exact (np ((g.half y).mpr (by rw [eq] <;> decide))).elim
  · intro eq; have e := congrArg f eq; rw [hx,g.bot] at e; contradiction
  · intro eq; have e := congrArg f eq; rw [hx,hh] at e; contradiction
  · intro eq; have e := congrArg f eq; rw [g.bot,hh] at e; contradiction
  · intro eq; have e := congrArg f eq; rw [g.bot,hj] at e; contradiction
  · intro y e ne
    have step := (g.step _ _).mp (sub e)
    rw [g.center] at step
    rcases step with eq | eq | eq | eq
    · exact (ne (g.inj (eq.trans g.other.symm))).elim
    · exact Or.inr (Or.inr (g.inj (eq.trans hx.symm)))
    · exact Or.inl (g.inj (eq.trans g.top.symm))
    · exact Or.inr (Or.inl (g.inj (eq.trans g.bot.symm)))
  · intro y hy z e
    have step := (g.step _ _).mp (sub e)
    have yx : (f y).1 = -1 := by
      rcases hy with rfl | rfl | rfl
      · rw [hx]
      · rw [hh]
      · rw [hj]
    apply (g.half _).mpr
    rcases step with eq | eq | eq | eq <;> rw [eq] <;> dsimp <;> omega


private lemma Chart.hide {e : Sym2 (Vertex w h)} (g : Chart f P u v a c d)
    {i : Fin 4} (h : Sym2.map f e = four i) : u ∈ e ∨ e = s(c,d) := by
  obtain ⟨x,H,J,hx,_,_⟩ := g.inner
  have inj := lift_inj g.inj
  have cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases i with rfl | rfl | rfl | rfl
  · have eq : e = s(a,u) := inj (by rw [h,Sym2.map_mk,g.top,g.center]; rfl)
    rw [eq]; exact Or.inl (Sym2.mem_mk_right _ _)
  · have eq : e = s(u,c) := inj (by rw [h,Sym2.map_mk,g.center,g.bot]; rfl)
    rw [eq]; exact Or.inl (Sym2.mem_mk_left _ _)
  · have eq : e = s(u,x) := inj (by rw [h,Sym2.map_mk,g.center,hx]; rfl)
    rw [eq]; exact Or.inl (Sym2.mem_mk_left _ _)
  · exact Or.inr (inj (by rw [h,Sym2.map_mk,g.bot,g.across]; rfl))

private lemma rev_pos {e : Sym2 (Vertex w h)} {q : Sym2 Point} :
    Sym2.map f e = Sym2.map flipPt q ↔ Sym2.map (flipPt ∘ f) e = q := by
  have inv : Function.Involutive flipPt := by
    intro x
    simp [flipPt]
  rw [← (lift_inj flip_inj).eq_iff (a := Sym2.map f e), Sym2.map_map,Sym2.map_map,
    inv.comp_self,Sym2.map_id,id_eq]
end Charts

variable {p : Layout w h}

/-- Never swap a residual bit at an exposed vertex. Both endpoints
are checked, so this also freezes closed bonds leaving a cluster.
The four arm positions per side are absent from the punctured halves. -/
private def matchGrid (u : Vertex w h) (p : Layout w h) (A B : Vertex w h → Prop) :
    Slots w h := fun e j =>
  e ∈ (grid w h).edgeFinset ∧ Sym2.map (coords u p.1.1) e = pos j ∧
    ∀ i, j = .inl i → ∀ x ∈ e, (LeftOf u.1.val x → ¬ A x) ∧ (RightOf u.1.val x → ¬ B x)

private def assign (u v : Vertex w h) (p : Layout w h) (ω : Configuration w h) :=
  matchGrid u p (cluster (openGraph ω) (LeftOf u.1.val) L u)
    (cluster (openGraph ω) (RightOf u.1.val) R v)

private lemma assigned (u v : Vertex w h) (p : Layout w h) (ω : Configuration w h) :
    Matching (grid w h).edgeFinset (assign u v p ω) where
  valid h := h.1
  uniquePos h g := pos_inj _ _ (h.2.1.symm.trans g.2.1)
  uniqueEdge h g := lift_inj (coords_inj _ _) (h.2.1.trans g.2.1.symm)

private lemma arms_hidden (ex : Exposed ω u v p) : Hidden (assign u v p ω) u v p := by
  obtain ⟨gl,gr⟩ := charts ex
  rintro e (i|i) he
  · exact (gl.hide (i := i) he.2.1).imp_right (fun eq => Or.inr (Or.inr eq))
  · rcases gr.hide (i := i) (rev_pos.mp he.2.1) with hv | eq
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl (eq.trans Sym2.eq_swap)))

omit [Fintype (grid w h).edgeSet] in
private lemma no_lane (px : P x) (py : P y)
    (sep : ¬ (P a ∧ P b)) : s(x,y) ≠ s(a,b) := by
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact sep ⟨px,py⟩
  · exact sep ⟨py,px⟩

private lemma preserve (ex : Exposed ω u v p) (sub : ω ⊆ (grid w h).edgeFinset)
    (z : Choices) {q : Vertex w h}
    (remove : ∀ x, P x → x ≠ q → x ≠ u ∧ x ≠ v)
    (sep : ∀ a b, Lane (grid w h) u.1.val a b → ¬ (P a ∧ P b))
    (frozen : ∀ x, P x → cluster (openGraph ω) P T q x →
      ∀ e i, x ∈ e → ¬ assign u v p ω e (.inl i)) :
    cluster (openGraph ω) P T q =
      cluster (openGraph (written (assign u v p ω) ω z)) P T q := by
  apply cluster_stable
  intro x y px hx py hy cx
  have none : ¬ ∃ j, assign u v p ω s(x,y) j := by
    rintro ⟨i|i,hi⟩
    · exact frozen x px cx _ i (Sym2.mem_mk_left _ _) hi
    obtain ⟨xu,xv⟩ := remove x px hx
    obtain ⟨yu,yv⟩ := remove y py hy
    rcases arms_hidden ex _ i hi with h | h | h | h
    · exact (Sym2.mem_iff.mp h).elim (Ne.symm xu) (Ne.symm yu)
    · exact (Sym2.mem_iff.mp h).elim (Ne.symm xv) (Ne.symm yv)
    · exact no_lane px py (sep _ _ ex.first) h
    · exact no_lane px py (sep _ _ ex.last) h
  simp only [openGraph,fromEdgeSet_adj,mem_coe,written,unchanged sub z none]

private lemma stable_grid (ex : Exposed ω u v p) (sub : ω ⊆ (grid w h).edgeFinset)
    (z : Choices) :
    let η := written (assign u v p ω) ω z
    Exposed η u v p ∧ assign u v p η = assign u v p ω := by
  have vr := ex.mark.right
  have l := preserve (P := LeftOf u.1.val) (T := L) (q := u) ex sub z
    (fun x px hx => ⟨hx,by intro eq; subst x; unfold LeftOf at px; omega⟩)
    (fun a b lane h => by
      have r := lane.right
      unfold LeftOf at h
      omega)
    (fun x px cx e i mem m => (m.2.2 i rfl x mem).1 px cx)
  have r := preserve (P := RightOf u.1.val) (T := R) (q := v) ex sub z
    (fun x px hx => ⟨by intro eq; subst x; unfold RightOf at px; omega,hx⟩)
    (fun a b lane h => by
      have left := lane.left
      unfold RightOf at h
      omega)
    (fun x px cx e i mem m => (m.2.2 i rfl x mem).2 px cx)
  have none : ¬ ∃ j, assign u v p ω s(u,v) j := by
    rintro ⟨j,h⟩
    have g := (charts ex).1
    apply pos_miss j
    rw [← h.2.1, Sym2.map_mk, g.center, g.other]
  refine ⟨⟨⟨?_,rfl,vr,ex.mark.row⟩,ex.left,ex.right,ex.first,ex.last,ex.rows,
    ?_,?_,?_,?_⟩,?_⟩
  · have e := ex.mark.edge
    simpa only [openGraph,fromEdgeSet_adj,mem_coe,written,unchanged sub z none] using e
  · rw [← l]; exact ex.start
  · rw [← l]; exact ex.leftFree
  · rw [← r]; exact ex.finish
  · rw [← r]; exact ex.rightFree
  · unfold assign at l r ⊢
    rw [← l,← r]

/-- The new board identifies the same edges as the old one. This lets
the residual graph in the chain test refer only to the new board. -/
private lemma read_grid {z : Choices} {j : Slot}
    (sub : ω ⊆ (grid w h).edgeFinset) (ex : Exposed ω u v p)
    (adj : (grid w h).Adj x y)
    (he : assign u v p (written (assign u v p ω) ω z) s(x,y) j) :
    (openGraph (written (assign u v p ω) ω z)).Adj x y ↔ unpack.symm z j = true := by
  rw [(stable_grid ex sub z).2] at he
  rw [openGraph,fromEdgeSet_adj, and_iff_left adj.ne,mem_coe]
  exact (assigned u v p ω).write ω z he

private lemma matching_real (sub : ω ⊆ (grid w h).edgeFinset) (ex : Exposed ω u v p) :
    Realizes u v p (assign u v p) ω := by
  obtain ⟨gl,gr⟩ := charts ex
  refine ⟨assigned _ _ _ _, arms_hidden ex, stable_grid ex sub, ?_, ?_⟩
  · intro t m
    have fresh := (stable_grid ex sub (t,m)).1
    have le := grid_sub (ω := written (assign u v p ω) ω (t,m)) (filter_subset _ _)
    apply gl.test le fresh.start fresh.leftFree
    · intro i y z step eq
      have adj := (gl.step _ _).mpr step
      exact read_grid (z := (t,m)) (j := .inr (.inl i)) sub ex adj
        ⟨by rw [mem_edgeFinset,mem_edgeSet]; exact adj,eq,by simp⟩
    · intro i y z e eq
      have adj := le e.1
      refine (read_grid (z := (t,m)) (j := .inl (.inl i)) sub ex adj
        ⟨by rw [mem_edgeFinset,mem_edgeSet]; exact adj,eq,?_⟩).mp e.1
      intro _ _ x mem
      rcases Sym2.mem_iff.mp mem with rfl | rfl
      · exact ⟨fun _ => e.2.1.2,fun r => (not_lt_of_ge e.2.1.1.1 r).elim⟩
      · exact ⟨fun _ => e.2.2.2,fun r => (not_lt_of_ge e.2.2.1.1 r).elim⟩
  · intro t m
    have fresh := (stable_grid ex sub (t,m)).1
    have le := grid_sub (ω := written (assign u v p ω) ω (t,m)) (filter_subset _ _)
    apply gr.test le fresh.finish fresh.rightFree
    · intro i y z step eq
      have adj := (gr.step _ _).mpr step
      exact read_grid (z := (t,m)) (j := .inr (.inr i)) sub ex adj
        ⟨by rw [mem_edgeFinset,mem_edgeSet]; exact adj,rev_pos.mpr eq,by simp⟩
    · intro i y z e eq
      have adj := le e.1
      refine (read_grid (z := (t,m)) (j := .inl (.inr i)) sub ex adj
        ⟨by rw [mem_edgeFinset,mem_edgeSet]; exact adj,rev_pos.mpr eq,?_⟩).mp e.1
      intro _ _ x mem
      rcases Sym2.mem_iff.mp mem with rfl | rfl
      · exact ⟨fun l => (not_lt_of_ge l e.2.1.1.1).elim,fun _ => e.2.1.2⟩
      · exact ⟨fun l => (not_lt_of_ge l e.2.2.1.1).elim,fun _ => e.2.2.2⟩

private theorem comparison : OMA.R_mo_109537_R1_H1_R1.H2 := by
  apply from_layouts
  intro n u v p
  exact layout_of_matching (assign u v p) (fun _ sub ex => matching_real sub ex)

end Totals
end ShortCrossing

theorem OMA.solution : OMA.R_mo_109537_R1_H1_R1.H2 := by
  exact ShortCrossing.comparison
