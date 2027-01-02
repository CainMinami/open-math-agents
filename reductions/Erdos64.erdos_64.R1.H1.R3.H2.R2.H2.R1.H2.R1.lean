import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1

-- Credit: @Qwert-ly

/-!
In the absence of octagons, the five external neighbours of a pentagon
span at most one edge. Consecutive external neighbours cannot have a
common neighbour either. After rotating the pentagon we find a vertex
whose six second neighbours span at most one edge.

Adding the centre gives seven vertices spanning at most one edge. Thus
every nonempty closed block contains six independent vertices. If any
vertex misses all pentagons we get seven independent vertices instead.
The independence deficit gives respective order bounds of 16 and 18.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1_H2_R1

/-- Girth at least six. Every vertex has independent second neighbourhood. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    let G := K.Adj
    let C : Prop := ∀ a c b d, a≠c → G a b → G c b → G a d → G c d → b=d
    let N : Prop := ∀ a b c, G a b → G b c → ¬G c a
    let H : Prop := ∀ a b c d e f g h, [a,b,c,d,e,f,g,h].Nodup →
      G a b → G b c → G c d → G d e → G e f → G f g → G g h → ¬G h a
    let F := fun (a b c d e : Fin n) => [a,b,c,d,e].Nodup ∧
      G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e a
    let J := fun (a b c d e p q r s t : Fin n) => [a,b,c,d,e,p,q,r,s,t].Nodup ∧
      G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e a ∧
      G a p ∧ G b q ∧ G c r ∧ G d s ∧ G e t
    let Q := fun (a : Fin n) => ∃ b e p c d : Fin n, b≠e ∧ b≠p ∧ e≠p ∧
      G a b ∧ G a e ∧ G a p ∧
      (∀ x y, x≠a → G b x → y≠a → G e y → G x y → x=c ∧ y=d) ∧
      (∀ x y, x≠a → G b x → y≠a → G p y → ¬G x y) ∧
      (∀ x y, x≠a → G e x → y≠a → G p y → ¬G x y)
    let P : Prop := ∀ a b c d e p q r s t, J a b c d e p q r s t →
      ¬G p q ∧ (∀ x, G p x → ¬G q x) ∧
      (G q s → ¬G p r ∧ ¬G p s ∧ ¬G q t ∧ ¬G r t)
    let R : Prop := 16≤n ∧ Even n ∧ (∀ v, K.degree v=3) ∧
      (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
        3≤A.card + B.card →
        (∀ u∈A, ∀ v∈A, ¬G u v) → (∀ u∈B, ∀ v∈B, ¬G u v) →
        (∀ u∈A, ∀ v, G u v → v∈B∪D) →
        (∀ u∈B, ∀ v, G u v → v∈A∪D) →
        3≤D.card ∧ (D.card=3 → Even (A.card + B.card))) ∧
      (∀ S : Finset (Fin n), (∀ u∈S, ∀ v, G u v → v∈S) →
        Even S.card ∧ (6≤S.card → ∀ I ⊆ S,
          (∀ u∈I, ∀ v∈I, ¬G u v) → 2 * I.card + 4≤S.card)) ∧
      C ∧ N ∧ H ∧
      (∀ S : Finset (Fin n), (∀ u∈S, ∀ v, G u v → v∈S) →
        S.Nonempty → 16≤S.card ∧ (∃ a∈S, Q a) ∧
          (S.card=16 → ∀ a∈S, ∃ b c d e, F a b c d e))
    R → 18 ≤ n → (∀ a b c d e, ¬F a b c d e) → ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- Girth five. Each pentagon contains a centre with a sparse second neighbourhood. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    let G := K.Adj
    let C : Prop := ∀ a c b d, a≠c → G a b → G c b → G a d → G c d → b=d
    let N : Prop := ∀ a b c, G a b → G b c → ¬G c a
    let H : Prop := ∀ a b c d e f g h, [a,b,c,d,e,f,g,h].Nodup →
      G a b → G b c → G c d → G d e → G e f → G f g → G g h → ¬G h a
    let F := fun (a b c d e : Fin n) => [a,b,c,d,e].Nodup ∧
      G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e a
    let J := fun (a b c d e p q r s t : Fin n) => [a,b,c,d,e,p,q,r,s,t].Nodup ∧
      G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e a ∧
      G a p ∧ G b q ∧ G c r ∧ G d s ∧ G e t
    let Q := fun (a : Fin n) => ∃ b e p c d : Fin n, b≠e ∧ b≠p ∧ e≠p ∧
      G a b ∧ G a e ∧ G a p ∧
      (∀ x y, x≠a → G b x → y≠a → G e y → G x y → x=c ∧ y=d) ∧
      (∀ x y, x≠a → G b x → y≠a → G p y → ¬G x y) ∧
      (∀ x y, x≠a → G e x → y≠a → G p y → ¬G x y)
    let P : Prop := ∀ a b c d e p q r s t, J a b c d e p q r s t →
      ¬G p q ∧ (∀ x, G p x → ¬G q x) ∧
      (G q s → ¬G p r ∧ ¬G p s ∧ ¬G q t ∧ ¬G r t)
    let R : Prop := 16≤n ∧ Even n ∧ (∀ v, K.degree v=3) ∧
      (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
        3≤A.card + B.card →
        (∀ u∈A, ∀ v∈A, ¬G u v) → (∀ u∈B, ∀ v∈B, ¬G u v) →
        (∀ u∈A, ∀ v, G u v → v∈B∪D) →
        (∀ u∈B, ∀ v, G u v → v∈A∪D) →
        3≤D.card ∧ (D.card=3 → Even (A.card + B.card))) ∧
      (∀ S : Finset (Fin n), (∀ u∈S, ∀ v, G u v → v∈S) →
        Even S.card ∧ (6≤S.card → ∀ I ⊆ S,
          (∀ u∈I, ∀ v∈I, ¬G u v) → 2 * I.card + 4≤S.card)) ∧
      C ∧ N ∧ H ∧
      (∀ S : Finset (Fin n), (∀ u∈S, ∀ v, G u v → v∈S) →
        S.Nonempty → 16≤S.card ∧ (∃ a∈S, Q a) ∧
          (S.card=16 → ∀ a∈S, ∃ b c d e, F a b c d e))
    R → (∃ a b c d e, F a b c d e) → P →
    (∀ a b c d e, F a b c d e →
      ∃ p q r s t, J a b c d e p q r s t ∧
        (Q a ∨ Q b ∨ Q c ∨ Q d ∨ Q e)) → ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

section Helpers

section Local

variable {n : ℕ}

/-- The common-neighbour restriction excluding squares. -/
private def UniqueCommon (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a c b d, a ≠ c → K.Adj a b → K.Adj c b → K.Adj a d → K.Adj c d → b = d

/-- Triangle exclusion. -/
private def NoTriangle (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a

/-- Exclude all octagons, including those with chords. -/
private def NoEight (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d e f g h, [a, b, c, d, e, f, g, h].Nodup →
    K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d e →
    K.Adj e f → K.Adj f g → K.Adj g h → ¬ K.Adj h a

/-- A pentagon in cyclic order. -/
private def Five (K : SimpleGraph (Fin n)) (a b c d e : Fin n) : Prop :=
  [a, b, c, d, e].Nodup ∧ K.Adj a b ∧ K.Adj b c ∧ K.Adj c d ∧ K.Adj d e ∧ K.Adj e a

/-- The pentagon together with its five spokes, in corresponding order. -/
private def Frame (K : SimpleGraph (Fin n)) (a b c d e p q r s t : Fin n) : Prop :=
  [a, b, c, d, e, p, q, r, s, t].Nodup ∧
  K.Adj a b ∧ K.Adj b c ∧ K.Adj c d ∧ K.Adj d e ∧ K.Adj e a ∧
  K.Adj a p ∧ K.Adj b q ∧ K.Adj c r ∧ K.Adj d s ∧ K.Adj e t

/-- At most one edge crosses the three branches at distance two. -/
private def Thin (K : SimpleGraph (Fin n)) (a : Fin n) : Prop :=
  ∃ b e p c d : Fin n, b ≠ e ∧ b ≠ p ∧ e ≠ p ∧ K.Adj a b ∧ K.Adj a e ∧ K.Adj a p ∧
    (∀ x y, x ≠ a → K.Adj b x → y ≠ a → K.Adj e y → K.Adj x y → x = c ∧ y = d) ∧
    (∀ x y, x ≠ a → K.Adj b x → y ≠ a → K.Adj p y → ¬ K.Adj x y) ∧
    (∀ x y, x ≠ a → K.Adj e x → y ≠ a → K.Adj p y → ¬ K.Adj x y)

/-- Local restrictions on every choice of pentagon and spokes. -/
private def Spokes (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d e p q r s t, Frame K a b c d e p q r s t →
    ¬ K.Adj p q ∧ (∀ x, K.Adj p x → ¬ K.Adj q x) ∧
    (K.Adj q s → ¬ K.Adj p r ∧ ¬ K.Adj p s ∧ ¬ K.Adj q t ∧ ¬ K.Adj r t)

/-- Remaining common conditions, including the strengthened block bound. -/
private def Reduced (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] : Prop :=
  16 ≤ n ∧ Even n ∧ (∀ v, K.degree v = 3) ∧
    (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
      3 ≤ A.card + B.card →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
      (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) →
      3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))) ∧
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
      Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S,
        (∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) → 2 * I.card + 4 ≤ S.card)) ∧
    UniqueCommon K ∧
    NoTriangle K ∧ NoEight K ∧
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
      S.Nonempty → 16 ≤ S.card ∧ (∃ a ∈ S, Thin K a) ∧
        (S.card = 16 → ∀ a ∈ S, ∃ b c d e, Five K a b c d e))

end Local

variable {n : ℕ} {K : SimpleGraph (Fin n)}

private theorem octagon (h : ¬ NoEight K) :
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  unfold NoEight at h
  push Not at h
  obtain ⟨a, b, c, d, e, f, g, i, nd, ab, bc, cd, de, ef, fg, gi, ia⟩ := h
  refine ⟨3, a, .cons ab (.cons bc (.cons cd (.cons de (.cons ef (.cons fg
    (.cons gi (.cons ia .nil))))))), by decide, ⟨⟨⟨?_⟩, ?_⟩, ?_⟩, rfl⟩
  · simp at nd
    simp
    grind
  · intro he
    cases he
  · change [b, c, d, e, f, g, i, a].Nodup
    simp at nd ⊢
    grind

variable {a b c d e p q r s t : Fin n}

private theorem rotateFrame (h : Frame K a b c d e p q r s t) :
    Frame K b c d e a q r s t p := by
  obtain ⟨nd, ab, bc, cd, de, ea, ap, bq, cr, ds, et⟩ := h
  refine ⟨?_, bc, cd, de, ea, ab, bq, cr, ds, et, ap⟩
  simp at nd ⊢
  grind

private theorem mirrorFrame (h : Frame K a b c d e p q r s t) :
    Frame K a e d c b p t s r q := by
  obtain ⟨nd, ab, bc, cd, de, ea, ap, bq, cr, ds, et⟩ := h
  refine ⟨?_, ea.symm, de.symm, cd.symm, bc.symm, ab.symm, ap, et, ds, cr, bq⟩
  simp at nd ⊢
  grind

-- A two-edge path between consecutive tips closes an octagon along the long arc.
private theorem spokes (sq : UniqueCommon K) (nt : NoTriangle K) (no : NoEight K) :
    Spokes K := by
  intro a b c d e p q r s t h
  obtain ⟨nd, ab, bc, cd, de, ea, ap, bq, cr, ds, et⟩ := h
  simp at nd
  have pb : ¬ K.Adj p b := fun h => nt a p b ap h ab.symm
  have pe : ¬ K.Adj p e := fun h => nt a p e ap h ea
  have pc : ¬ K.Adj p c := fun h =>
    (show p ≠ b by grind) (sq a c p b (by grind) ap h.symm ab bc.symm)
  have pd : ¬ K.Adj p d := fun h =>
    (show p ≠ e by grind) (sq a d p e (by grind) ap h.symm ea.symm de)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (show p ≠ b by grind) (sq a q p b (by grind) ap h.symm ab bq.symm)
  · intro x px qx
    have xa : x ≠ a := fun hx => nt a b q ab bq (hx ▸ qx)
    have xp := px.ne
    have xq := qx.ne
    exact no a p x q b c d e (by simp; grind) ap px qx.symm bq.symm bc cd de ea
  · intro qs
    exact ⟨fun pr => no p r c d s q b a (by simp; grind)
        pr cr.symm cd ds qs.symm bq.symm ab.symm ap,
      fun ps => no s p a e d c b q (by simp; grind)
        ps.symm ap.symm ea.symm de.symm cd.symm bc.symm bq qs,
      fun qt => no q t e a b c d s (by simp; grind)
        qt et.symm ea ab bc cd ds qs.symm,
      fun rt => no q s d e t r c b (by simp; grind)
        qs ds.symm de et rt.symm cr.symm bc.symm bq⟩

private theorem skipTip (sq : UniqueCommon K) {u v w z : Fin n}
    (uv : K.Adj u v) (vw : K.Adj v w) (uz : K.Adj u z)
    (uw : u ≠ w) (zv : z ≠ v) : ¬ K.Adj z w :=
  fun zw => zv (sq u w z v uw uz zw.symm uv vw.symm)

private theorem crossFive (nt : NoTriangle K)
    {x y : Fin n} (be : b ≠ e) (ab : K.Adj a b) (ae : K.Adj a e)
    (xa : x ≠ a) (bx : K.Adj b x) (ya : y ≠ a) (ey : K.Adj e y) (xy : K.Adj x y) :
    Five K a b x y e := by
  have ba := ab.ne
  have ea := ae.ne
  have xb := bx.ne
  have ye := ey.ne
  have yx := xy.ne
  have xe : x ≠ e := fun h => nt a b e ab (h ▸ bx) ae.symm
  have yb : y ≠ b := fun h => nt a e b ae (h ▸ ey) ab.symm
  refine ⟨?_, ab, bx, xy, ey.symm, ae.symm⟩
  simp
  grind

private def Indep (K : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v

private theorem joinIndep {A B : Finset (Fin n)} (ha : Indep K A) (hb : Indep K B)
    (cross : ∀ u ∈ A, ∀ v ∈ B, ¬ K.Adj u v) : Indep K (A ∪ B) := by
  intro u hu v hv e
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact ha u hu v hv e
  · exact cross u hu v hv e
  · exact cross v hv u hu e.symm
  · exact hb u hu v hv e

variable [DecidableRel K.Adj]

private theorem neighbor {u v : Fin n} : v ∈ K.neighborFinset u ↔ K.Adj u v := by
  rw [SimpleGraph.mem_neighborFinset]

private theorem three (deg : ∀ v, K.degree v = 3) (a : Fin n) :
    (K.neighborFinset a).card = 3 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, deg]

private theorem outsidePair (deg : ∀ v, K.degree v = 3) (a b c : Fin n) :
    ∃ x, K.Adj a x ∧ x ≠ b ∧ x ≠ c := by
  have h : ¬ K.neighborFinset a ⊆ {b, c} := by
    intro sub
    have hle := Finset.card_le_card sub
    have htwo := Finset.card_insert_le b ({c} : Finset (Fin n))
    rw [three deg] at hle
    rw [Finset.card_singleton] at htwo
    omega
  obtain ⟨x, hx, hbc⟩ := Finset.not_subset.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbc
  exact ⟨x, neighbor.mp hx, hbc⟩

private theorem makeFrame (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (h : Five K a b c d e) :
    ∃ p q r s t, Frame K a b c d e p q r s t := by
  obtain ⟨nd, ab, bc, cd, de, ea⟩ := h
  simp at nd
  obtain ⟨p, ap, pb, pe⟩ := outsidePair deg a b e
  have pa := ap.ne
  have pc : p ≠ c := fun h => nt a b c ab bc (h ▸ ap.symm)
  have pd : p ≠ d := fun h => nt d e a de ea (h ▸ ap)
  obtain ⟨q, bq, qc, qa⟩ := outsidePair deg b c a
  have qb := bq.ne
  have qd : q ≠ d := fun h => nt b c d bc cd (h ▸ bq.symm)
  have qe : q ≠ e := fun h => nt e a b ea ab (h ▸ bq)
  obtain ⟨r, cr, rd, rb⟩ := outsidePair deg c d b
  have rc := cr.ne
  have re : r ≠ e := fun h => nt c d e cd de (h ▸ cr.symm)
  have ra : r ≠ a := fun h => nt a b c ab bc (h ▸ cr)
  obtain ⟨s, ds, se, sc⟩ := outsidePair deg d e c
  have sd := ds.ne
  have sa : s ≠ a := fun h => nt d e a de ea (h ▸ ds.symm)
  have sb : s ≠ b := fun h => nt b c d bc cd (h ▸ ds)
  obtain ⟨t, et, ta, td⟩ := outsidePair deg e a d
  have te := et.ne
  have tb : t ≠ b := fun h => nt e a b ea ab (h ▸ et.symm)
  have tc : t ≠ c := fun h => nt c d e cd de (h ▸ et)
  have pq : p ≠ q := fun h => nt a b q ab bq (h ▸ ap.symm)
  have pr : p ≠ r := fun h => pb
    (sq a c p b (by grind) ap (h.symm ▸ cr) ab bc.symm)
  have qr : q ≠ r := fun h => nt b c r bc cr (h ▸ bq.symm)
  have qs : q ≠ s := fun h => qc
    (sq b d q c (by grind) bq (h.symm ▸ ds) bc cd.symm)
  have rs : r ≠ s := fun h => nt c d s cd ds (h ▸ cr.symm)
  have rt : r ≠ t := fun h => rd
    (sq c e r d (by grind) cr (h.symm ▸ et) cd de.symm)
  have st : s ≠ t := fun h => nt d e t de et (h ▸ ds.symm)
  have sp : s ≠ p := fun h => se
    (sq d a s e (by grind) ds (h.symm ▸ ap) de ea.symm)
  have tp : t ≠ p := fun h => nt e a p ea ap (h ▸ et.symm)
  have tq : t ≠ q := fun h => ta
    (sq e b t a (by grind) et (h.symm ▸ bq) ea ab.symm)
  refine ⟨p, q, r, s, t, ?_, ab, bc, cd, de, ea, ap, bq, cr, ds, et⟩
  simp
  grind

private def branch (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (v a : Fin n) :=
  (K.neighborFinset a).erase v

private theorem memBranch {v a x : Fin n} :
    x ∈ branch K v a ↔ x ≠ v ∧ K.Adj a x := by
  rw [branch, Finset.mem_erase, SimpleGraph.mem_neighborFinset]

private theorem branchSize (deg : ∀ v, K.degree v = 3) {v a : Fin n} (e : K.Adj v a) :
    (branch K v a).card = 2 := by
  rw [branch, Finset.card_erase_of_mem (neighbor.mpr e.symm), three deg]

private theorem slots (deg : ∀ v, K.degree v = 3) {u v x y z : Fin n}
    (uv : K.Adj u v) (ux : K.Adj u x) (uy : K.Adj u y)
    (xv : x ≠ v) (yv : y ≠ v) (xy : x ≠ y)
    (zu : K.Adj u z) (zv : z ≠ v) : z = x ∨ z = y := by
  obtain ⟨i, j, _, eq⟩ := Finset.card_eq_two.mp (branchSize deg uv.symm)
  have two (w) (uw : K.Adj u w) (wv : w ≠ v) : w = i ∨ w = j := by
    have hw : w ∈ branch K v u := memBranch.mpr ⟨wv, uw⟩
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw
  have hx := two x ux xv
  have hy := two y uy yv
  have hz := two z zu zv
  grind

-- If the first and third tips miss each other, the first two branches
-- at a leading through b and p have no edge between them.
private theorem missBranch (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (sp : Spokes K) (h : Frame K a b c d e p q r s t)
    (pr : ¬ K.Adj p r) :
    ∀ x y, x ≠ a → K.Adj b x → y ≠ a → K.Adj p y → ¬ K.Adj x y := by
  have path := (sp _ _ _ _ _ _ _ _ _ _ h).2.1
  obtain ⟨nd, ab, bc, cd, de, ea, ap, bq, cr, _, _⟩ := h
  simp at nd
  intro x y xa bx _ py xy
  rcases slots deg ab.symm bc bq (by grind) (by grind) (by grind) bx xa with rfl | rfl
  · have yb : y ≠ b := fun hy => nt a p b ap (hy ▸ py) ab.symm
    rcases slots deg bc.symm cd cr (by grind) (by grind) (by grind) xy yb with rfl | rfl
    · exact skipTip sq ea.symm de.symm ap (by grind) (by grind) py
    · exact pr py
  · exact path y py xy

private theorem cleanCentre (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (sp : Spokes K) (h : Frame K a b c d e p q r s t)
    (pr : ¬ K.Adj p r) (ps : ¬ K.Adj p s) (qt : ¬ K.Adj q t) :
    Thin K a := by
  have left := missBranch deg sq nt sp h pr
  have right := missBranch deg sq nt sp (mirrorFrame h) ps
  obtain ⟨nd, ab, bc, cd, de, ea, ap, bq, _, _, et⟩ := h
  simp at nd
  refine ⟨b, e, p, c, d, by grind, by grind, by grind, ab, ea.symm, ap, ?_, left, right⟩
  intro x y xa bx ya ey xy
  have hx := slots deg ab.symm bc bq (by grind) (by grind) (by grind) bx xa
  have hy := slots deg ea de.symm et (by grind) (by grind) (by grind) ey ya
  have qd := skipTip sq bc cd bq (by grind) (by grind)
  have tc := skipTip sq de.symm cd.symm et (by grind) (by grind)
  have yx := xy.symm
  grind

private theorem chosenCentre (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (sp : Spokes K) (h : Frame K a b c d e p q r s t)
    (qs : K.Adj q s) : Thin K a := by
  obtain ⟨pr, ps, qt, _⟩ := (sp _ _ _ _ _ _ _ _ _ _ h).2.2 qs
  exact cleanCentre deg sq nt sp h pr ps qt

private theorem onFive (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (sp : Spokes K) (h : Five K a b c d e) :
    ∃ p q r s t, Frame K a b c d e p q r s t ∧
      (Thin K a ∨ Thin K b ∨ Thin K c ∨ Thin K d ∨ Thin K e) := by
  obtain ⟨p, q, r, s, t, f⟩ := makeFrame deg sq nt h
  refine ⟨p, q, r, s, t, f, ?_⟩
  have fc := rotateFrame (rotateFrame f)
  have fd := rotateFrame fc
  have fe := rotateFrame fd
  by_cases pr : K.Adj p r
  · exact .inr (.inr (.inr (.inr (chosenCentre deg sq nt sp fe pr))))
  by_cases ps : K.Adj p s
  · exact .inr (.inr (.inl (chosenCentre deg sq nt sp fc ps.symm)))
  by_cases qt : K.Adj q t
  · exact .inr (.inr (.inr (.inl (chosenCentre deg sq nt sp fd qt.symm))))
  exact .inl (cleanCentre deg sq nt sp f pr ps qt)

private theorem offFive (deg : ∀ v, K.degree v = 3) (nt : NoTriangle K)
    (free : ∀ b c d e, ¬ Five K a b c d e) : Thin K a := by
  obtain ⟨b, hb⟩ := Finset.card_pos.mp
    (show 0 < (K.neighborFinset a).card by rw [three deg]; omega)
  have ab : K.Adj a b := neighbor.mp hb
  obtain ⟨e, p, ep, eq⟩ := Finset.card_eq_two.mp (branchSize deg ab.symm)
  have he : e ≠ b ∧ K.Adj a e := memBranch.mp (show e ∈ branch K b a by rw [eq]; simp)
  have hp : p ≠ b ∧ K.Adj a p := memBranch.mp (show p ∈ branch K b a by rw [eq]; simp)
  refine ⟨b, e, p, a, a, he.1.symm, hp.1.symm, ep, ab, he.2, hp.2, ?_, ?_, ?_⟩
  · intro x y xa bx ya ey xy
    exact False.elim (free b x y e (crossFive nt he.1.symm ab he.2 xa bx ya ey xy))
  · intro x y xa bx ya py xy
    exact free b x y p (crossFive nt hp.1.symm ab hp.2 xa bx ya py xy)
  · intro x y xa ex ya py xy
    exact free e x y p (crossFive nt ep he.2 hp.2 xa ex ya py xy)

private theorem branchDisjoint (sq : UniqueCommon K) (ab : K.Adj a b) (ae : K.Adj a e)
    (be : b ≠ e) : Disjoint (branch K a b) (branch K a e) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨xa, bx⟩ := memBranch.mp hx
  exact xa (sq b e x a be bx (memBranch.mp hy).2 ab.symm ae.symm)

private theorem side (sq : UniqueCommon K) (nt : NoTriangle K)
    (ab : K.Adj a b) (ap : K.Adj a p) (bp : b ≠ p)
    (miss : ∀ x y, x ≠ a → K.Adj b x → y ≠ a → K.Adj p y → ¬ K.Adj x y) :
    Disjoint (branch K a b) (insert a (branch K a p)) ∧
      (∀ x ∈ branch K a b, ∀ y ∈ insert a (branch K a p), ¬ K.Adj x y) := by
  constructor
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_insert.mp hy with h | h
    · exact (memBranch.mp hx).1 h
    · exact Finset.disjoint_left.mp (branchDisjoint sq ab ap bp) hx h
  · intro x hx y hy
    obtain ⟨xa, bx⟩ := memBranch.mp hx
    rcases Finset.mem_insert.mp hy with hy' | h
    · rw [hy']
      exact nt a b x ab bx
    · exact miss x y xa bx (memBranch.mp h).1 (memBranch.mp h).2

-- The centre is grouped with the third branch, all neighbours of p.
private theorem seven (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K) (nt : NoTriangle K)
    {a : Fin n} {S : Finset (Fin n)} (closed : ∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S)
    (ha : a ∈ S) (thin : Thin K a) :
    (∃ I ⊆ S, 6 ≤ I.card ∧ Indep K I) ∧
      ((∀ b c d e, ¬ Five K a b c d e) → ∃ I ⊆ S, I.card = 7 ∧ Indep K I) := by
  obtain ⟨b, e, p, c, d, be, bp, ep, ab, ae, ap, unique, left, right⟩ := thin
  let U := branch K a b
  let V := branch K a e
  let W := insert a (branch K a p)
  have uv : Disjoint U V := branchDisjoint sq ab ae be
  obtain ⟨uw, lu⟩ := side sq nt ab ap bp left
  obtain ⟨vw, lv⟩ := side sq nt ae ap ep right
  have dis : Disjoint (U ∪ V) W := by
    refine Finset.disjoint_left.mpr fun x hx hw => ?_
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.disjoint_left.mp uw h hw
    · exact Finset.disjoint_left.mp vw h hw
  have sub (u) (au : K.Adj a u) : branch K a u ⊆ S := by
    intro x hx
    exact closed u (closed a ha u au) x (memBranch.mp hx).2
  have ind (u) : Indep K (branch K a u) := fun x hx y hy xy =>
    nt u x y (memBranch.mp hx).2 xy (memBranch.mp hy).2.symm
  have meet (x) (hx : x ∈ W) : K.Adj p x := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ap.symm
    · exact (memBranch.mp h).2
  have iw : Indep K W := fun x hx y hy xy => nt p x y (meet x hx) xy (meet y hy).symm
  have hw : W.card = 3 := by
    have out : a ∉ branch K a p := by simp [branch]
    unfold W
    rw [Finset.card_insert_of_notMem out, branchSize deg ap]
  have wc : W ⊆ S := Finset.insert_subset_iff.mpr ⟨ha, sub p ap⟩
  have assemble (T : Finset (Fin n)) (tu : T ⊆ U)
      (cross : ∀ x ∈ T, ∀ y ∈ V, ¬ K.Adj x y) :
      ∃ I ⊆ S, I.card = T.card + 2 + 3 ∧ Indep K I := by
    have tv := uv.mono_left tu
    have tw : Disjoint (T ∪ V) W :=
      dis.mono_left (Finset.union_subset_union tu (Finset.Subset.refl V))
    have it : Indep K T := fun x hx y hy => ind b x (tu hx) y (tu hy)
    refine ⟨(T ∪ V) ∪ W,
      Finset.union_subset (Finset.union_subset (tu.trans (sub b ab)) (sub e ae)) wc, ?_,
      joinIndep (joinIndep it (ind e) cross) iw ?_⟩
    · rw [Finset.card_union_of_disjoint tw, Finset.card_union_of_disjoint tv,
        show V.card = 2 from branchSize deg ae, hw]
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with h | h
      · exact lu x (tu h) y hy
      · exact lv x h y hy
  constructor
  · have cross : ∀ x ∈ U.erase c, ∀ y ∈ V, ¬ K.Adj x y := by
      intro x hx y hy xy
      obtain ⟨ne, h⟩ := Finset.mem_erase.mp hx
      exact ne (unique x y (memBranch.mp h).1 (memBranch.mp h).2
        (memBranch.mp hy).1 (memBranch.mp hy).2 xy).1
    obtain ⟨I, hi, size, ii⟩ := assemble (U.erase c) (Finset.erase_subset _ _) cross
    refine ⟨I, hi, ?_, ii⟩
    have hu : U.card = 2 := branchSize deg ab
    by_cases hc : c ∈ U
    · rw [Finset.card_erase_of_mem hc, hu] at size
      omega
    · rw [Finset.erase_eq_of_notMem hc, hu] at size
      omega
  · intro free
    have cross : ∀ x ∈ U, ∀ y ∈ V, ¬ K.Adj x y := by
      intro x hx y hy xy
      exact free b x y e (crossFive nt be ab ae (memBranch.mp hx).1 (memBranch.mp hx).2
        (memBranch.mp hy).1 (memBranch.mp hy).2 xy)
    obtain ⟨I, hi, size, ii⟩ := assemble U (Finset.Subset.refl _) cross
    rw [show U.card = 2 from branchSize deg ab] at size
    exact ⟨I, hi, size, ii⟩

private theorem centreIn (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (sp : Spokes K) {S : Finset (Fin n)}
    (closed : ∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) (hne : S.Nonempty) :
    ∃ a ∈ S, Thin K a := by
  obtain ⟨a, ha⟩ := hne
  by_cases pent : ∃ b c d e, Five K a b c d e
  · obtain ⟨b, c, d, e, h⟩ := pent
    obtain ⟨_, _, _, _, _, _, choice⟩ := onFive deg sq nt sp h
    obtain ⟨_, ab, bc, cd, _, ea⟩ := h
    have hb := closed a ha b ab
    have hc := closed b hb c bc
    have hd := closed c hc d cd
    have he := closed a ha e ea.symm
    rcases choice with h | h | h | h | h
    · exact ⟨a, ha, h⟩
    · exact ⟨b, hb, h⟩
    · exact ⟨c, hc, h⟩
    · exact ⟨d, hd, h⟩
    · exact ⟨e, he, h⟩
  · exact ⟨a, ha, offFive deg nt (fun b c d e h => pent ⟨b, c, d, e, h⟩)⟩

private theorem blockBound (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (sp : Spokes K)
    (cap : ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
      Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S, Indep K I → 2 * I.card + 4 ≤ S.card))
    (S : Finset (Fin n)) (closed : ∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) (hne : S.Nonempty) :
    16 ≤ S.card ∧ (∃ a ∈ S, Thin K a) ∧
      (S.card = 16 → ∀ a ∈ S, ∃ b c d e, Five K a b c d e) := by
  obtain ⟨a, ha, thin⟩ := centreIn deg sq nt sp closed hne
  obtain ⟨I, hi, size, ii⟩ := (seven deg sq nt closed ha thin).1
  have bound := (cap S closed).2 (size.trans (Finset.card_le_card hi))
  refine ⟨?_, ⟨a, ha, thin⟩, ?_⟩
  · have h := bound I hi ii
    omega
  · intro order v hv
    by_contra miss
    have free : ∀ b c d e, ¬ Five K v b c d e :=
      fun b c d e h => miss ⟨b, c, d, e, h⟩
    obtain ⟨J, hj, sz, ij⟩ := (seven deg sq nt closed hv (offFive deg nt free)).2 free
    have h := bound J hj ij
    omega


end Helpers

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 n K dec hn ev deg sep cap sq nt
  by_cases no : NoEight K
  · have sp := spokes sq nt no
    have blocks := blockBound deg sq nt sp cap
    let v : Fin n := ⟨0, by omega⟩
    have whole := blocks Finset.univ (fun _ _ u _ => Finset.mem_univ u)
      ⟨v, Finset.mem_univ v⟩
    rw [Finset.card_univ, Fintype.card_fin] at whole
    have red : Reduced K := ⟨whole.1, ev, deg, sep, cap, sq, nt, no, blocks⟩
    have tail : ∃ (k : ℕ) (u : Fin n) (w : K.Walk u u),
        4 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
      by_cases pent : ∃ a b c d e, Five K a b c d e
      · exact h2 n K red pent sp (fun _ _ _ _ _ h => onFive deg sq nt sp h)
      · have ne : n ≠ 16 := fun h => pent ⟨v, whole.2.2 h v (Finset.mem_univ v)⟩
        have parity := Nat.even_iff.mp ev
        have lower := whole.1
        exact h1 n K red (by omega) (fun a b c d e h => pent ⟨a, b, c, d, e, h⟩)
    obtain ⟨k, u, w, hk, cycle, len⟩ := tail
    exact ⟨k, u, w, le_trans (by decide : 2 ≤ 4) hk, cycle, len⟩
  · exact octagon no

end OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1_H2_R1
