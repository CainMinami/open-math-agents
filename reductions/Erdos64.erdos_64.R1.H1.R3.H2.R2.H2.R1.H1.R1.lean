import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1

-- Credit: @Qwert-ly

/-!
Around a triangle, remove its vertices and its three external neighbours.
Call the vertices in the remainder seeing an external neighbour near, and
the others far. Two near vertices with a common neighbour in the remainder
give a square or an octagon. A three-edge path between near vertices also
gives an octagon unless their attachments agree.

These restrictions force two nonadjacent far vertices. Together with the
external neighbours they rule out order twelve. If the six second neighbours
are distinct, each needs a different far neighbour, giving order at least
eighteen. Otherwise every triangle in the remaining case meets a pentagon.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1_H1_R1

/-- Some triangle has six distinct second neighbours. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    let Ad := K.Adj
    let Md := fun (A : Finset (Fin n)) => ∀ u∈A, ∀ v∈A, ¬Ad u v
    let Ti := fun (T : Finset (Fin n)) => T.card = 3 ∧ ∀ a∈T, ∀ b∈T, a ≠ b → Ad a b
    let Rs := fun (T X : Finset (Fin n)) => Finset.univ \ (T ∪ X)
    let Nr := fun (X : Finset (Fin n)) (u : Fin n) => ∃ x∈X, Ad u x
    let Fr := fun (T X : Finset (Fin n)) (u : Fin n) => u∈Rs T X ∧ ¬Nr X u
    let Ov := fun (T X : Finset (Fin n)) => ∃ u∈Rs T X, ∃ x∈X, ∃ y∈X, x ≠ y ∧ Ad u x ∧ Ad u y
    let Th := fun (T X : Finset (Fin n)) => ∀ p∈Rs T X, ∀ u∈Rs T X, ∀ v∈Rs T X,
      Ad p u → Ad p v → Nr X u → Nr X v → u = v
    let Al := fun (T X : Finset (Fin n)) => ∀ u∈Rs T X, ∀ p∈Rs T X, ∀ q∈Rs T X, ∀ v∈Rs T X,
      [u, p, q, v].Nodup → Ad u p → Ad p q → Ad q v → ∀ x∈X, ∀ y∈X, Ad u x → Ad v y → x = y
    let Bl := fun (T X : Finset (Fin n)) => Ti T ∧ X.card = 3 ∧ Disjoint T X ∧ Md X ∧
      (∀ x∈X, ∃ a∈T, Ad x a) ∧ (∀ a∈T, ∀ v, Ad a v → v∈T ∪ X)
    let Cd := Even n ∧ (∀ v, K.degree v = 3) ∧
      (∀ A B D, Disjoint A B → Disjoint A D → Disjoint B D → 3 ≤ A.card + B.card →
        Md A → Md B → (∀ u∈A, ∀ v, Ad u v → v∈B ∪ D) →
        (∀ u∈B, ∀ v, Ad u v → v∈A ∪ D) →
        3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))) ∧
      (∀ S, (∀ u∈S, ∀ v, Ad u v → v∈S) →
        Even S.card ∧ (6 ≤ S.card → ∀ I⊆S, Md I → 2 * I.card + 4 ≤ S.card)) ∧
      (∀ a c b d, a ≠ c → Ad a b → Ad c b → Ad a d → Ad c d → b = d) ∧
      (∀ a b c, Ad a b → Ad b c → Ad c a →
        ∃ x y z, [a, b, c, x, y, z].Nodup ∧ Ad a x ∧ Ad b y ∧ Ad c z ∧
          ¬Ad x y ∧ ¬Ad y z ∧ ¬Ad z x) ∧
      (∀ a b c, Ad a b → Ad b c → Ad c a → ∃ X, Bl {a, b, c} X) ∧
      (∀ T U, Ti T → Ti U → T = U ∨ Disjoint T U) ∧
      (∀ T X, Bl T X → Th T X ∧ Al T X ∧ ∃ p q, Fr T X p ∧ Fr T X q ∧ p ≠ q ∧ ¬Ad p q)
    18 ≤ n → Cd → (∃ T X, Bl T X ∧ ¬Ov T X) → ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- Every triangle has two external neighbours with a common second neighbour. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    let Ad := K.Adj
    let Md := fun (A : Finset (Fin n)) => ∀ u∈A, ∀ v∈A, ¬Ad u v
    let Ti := fun (T : Finset (Fin n)) => T.card = 3 ∧ ∀ a∈T, ∀ b∈T, a ≠ b → Ad a b
    let Rs := fun (T X : Finset (Fin n)) => Finset.univ \ (T ∪ X)
    let Nr := fun (X : Finset (Fin n)) (u : Fin n) => ∃ x∈X, Ad u x
    let Fr := fun (T X : Finset (Fin n)) (u : Fin n) => u∈Rs T X ∧ ¬Nr X u
    let Ov := fun (T X : Finset (Fin n)) => ∃ u∈Rs T X, ∃ x∈X, ∃ y∈X, x ≠ y ∧ Ad u x ∧ Ad u y
    let Th := fun (T X : Finset (Fin n)) => ∀ p∈Rs T X, ∀ u∈Rs T X, ∀ v∈Rs T X,
      Ad p u → Ad p v → Nr X u → Nr X v → u = v
    let Al := fun (T X : Finset (Fin n)) => ∀ u∈Rs T X, ∀ p∈Rs T X, ∀ q∈Rs T X, ∀ v∈Rs T X,
      [u, p, q, v].Nodup → Ad u p → Ad p q → Ad q v → ∀ x∈X, ∀ y∈X, Ad u x → Ad v y → x = y
    let Bl := fun (T X : Finset (Fin n)) => Ti T ∧ X.card = 3 ∧ Disjoint T X ∧ Md X ∧
      (∀ x∈X, ∃ a∈T, Ad x a) ∧ (∀ a∈T, ∀ v, Ad a v → v∈T ∪ X)
    let Cd := Even n ∧ (∀ v, K.degree v = 3) ∧
      (∀ A B D, Disjoint A B → Disjoint A D → Disjoint B D → 3 ≤ A.card + B.card →
        Md A → Md B → (∀ u∈A, ∀ v, Ad u v → v∈B ∪ D) →
        (∀ u∈B, ∀ v, Ad u v → v∈A ∪ D) →
        3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))) ∧
      (∀ S, (∀ u∈S, ∀ v, Ad u v → v∈S) →
        Even S.card ∧ (6 ≤ S.card → ∀ I⊆S, Md I → 2 * I.card + 4 ≤ S.card)) ∧
      (∀ a c b d, a ≠ c → Ad a b → Ad c b → Ad a d → Ad c d → b = d) ∧
      (∀ a b c, Ad a b → Ad b c → Ad c a →
        ∃ x y z, [a, b, c, x, y, z].Nodup ∧ Ad a x ∧ Ad b y ∧ Ad c z ∧
          ¬Ad x y ∧ ¬Ad y z ∧ ¬Ad z x) ∧
      (∀ a b c, Ad a b → Ad b c → Ad c a → ∃ X, Bl {a, b, c} X) ∧
      (∀ T U, Ti T → Ti U → T = U ∨ Disjoint T U) ∧
      (∀ T X, Bl T X → Th T X ∧ Al T X ∧ ∃ p q, Fr T X p ∧ Fr T X q ∧ p ≠ q ∧ ¬Ad p q)
    14 ≤ n → Cd → (∃ T X, Bl T X) → (∀ T X, Bl T X → Ov T X) → ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

section Helpers

variable {n : ℕ} {K : SimpleGraph (Fin n)}

private def Goal (K : SimpleGraph (Fin n)) : Prop :=
  ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

private def Indep (K : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v

private def SquareFree (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a c b d, a ≠ c → K.Adj a b → K.Adj c b → K.Adj a d → K.Adj c d → b = d

private def Triangle (K : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → K.Adj a b

private structure Block (K : SimpleGraph (Fin n)) (T X : Finset (Fin n)) : Prop where
  tri : Triangle K T
  size : X.card = 3
  dis : Disjoint T X
  ind : Indep K X
  attach : ∀ x ∈ X, ∃ a ∈ T, K.Adj x a
  closed : ∀ a ∈ T, ∀ v, K.Adj a v → v ∈ T ∪ X

private def rest (T X : Finset (Fin n)) := Finset.univ \ (T ∪ X)

private def Near (K : SimpleGraph (Fin n)) (X : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ x ∈ X, K.Adj u x

private def Far (K : SimpleGraph (Fin n)) (T X : Finset (Fin n)) (u : Fin n) : Prop :=
  u ∈ rest T X ∧ ¬ Near K X u

private def Overlap (K : SimpleGraph (Fin n)) (T X : Finset (Fin n)) : Prop :=
  ∃ u ∈ rest T X, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ K.Adj u x ∧ K.Adj u y

private def Thin (K : SimpleGraph (Fin n)) (T X : Finset (Fin n)) : Prop :=
  ∀ p ∈ rest T X, ∀ u ∈ rest T X, ∀ v ∈ rest T X,
    K.Adj p u → K.Adj p v → Near K X u → Near K X v → u = v

private def Aligned (K : SimpleGraph (Fin n)) (T X : Finset (Fin n)) : Prop :=
  ∀ u ∈ rest T X, ∀ p ∈ rest T X, ∀ q ∈ rest T X, ∀ v ∈ rest T X,
    [u, p, q, v].Nodup → K.Adj u p → K.Adj p q → K.Adj q v →
    ∀ x ∈ X, ∀ y ∈ X, K.Adj u x → K.Adj v y → x = y

private structure Conditions (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] : Prop where
  even : Even n
  cubic : ∀ v, K.degree v = 3
  separator : ∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
    3 ≤ A.card + B.card → Indep K A → Indep K B →
    (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
    (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) →
    3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))
  deficit : ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
    Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S, Indep K I → 2 * I.card + 4 ≤ S.card)
  square : SquareFree K
  legs : ∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a →
    ∃ x y z, [a, b, c, x, y, z].Nodup ∧ K.Adj a x ∧ K.Adj b y ∧ K.Adj c z ∧
      ¬ K.Adj x y ∧ ¬ K.Adj y z ∧ ¬ K.Adj z x
  blocks : ∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a →
    ∃ X, Block K {a, b, c} X
  separate : ∀ T U, Triangle K T → Triangle K U → T = U ∨ Disjoint T U
  layers : ∀ T X, Block K T X → Thin K T X ∧ Aligned K T X ∧
    ∃ p q, Far K T X p ∧ Far K T X q ∧ p ≠ q ∧ ¬ K.Adj p q

section Local

variable {T U X : Finset (Fin n)} {a b c x y z u v p q : Fin n}

private theorem away (hu : u ∈ rest T X) : u ∉ T ∧ u ∉ X := by
  exact not_or.mp (fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union.mpr h))

private theorem third {A : Finset (Fin n)} (size : A.card = 3) (a b : Fin n) :
    ∃ c ∈ A, c ≠ a ∧ c ≠ b := by
  have h : ¬ A ⊆ {a, b} := by
    intro sub
    have bound := Finset.card_le_card sub
    have two := Finset.card_insert_le a ({b} : Finset (Fin n))
    rw [Finset.card_singleton] at two
    omega
  obtain ⟨c, hc, out⟩ := Finset.not_subset.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
  exact ⟨c, hc, out⟩

private theorem tripleCard (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ({a, b, c} : Finset (Fin n)).card = 3 := by
  have first : a ∉ ({b, c} : Finset (Fin n)) := by simp [ab, ac]
  have second : b ∉ ({c} : Finset (Fin n)) := by simpa using bc
  rw [Finset.card_insert_of_notMem first, Finset.card_insert_of_notMem second,
    Finset.card_singleton]

private theorem exhaust {A : Finset (Fin n)} (size : A.card = 3)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hu : u ∈ A) : u = a ∨ u = b ∨ u = c := by
  have sub : ({a, b, c} : Finset (Fin n)) ⊆ A := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [size, tripleCard ab ac bc])
  rw [← eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
  exact hu

variable [DecidableRel K.Adj]

private theorem neighbor {i j : Fin n} : j ∈ K.neighborFinset i ↔ K.Adj i j := by
  rw [SimpleGraph.mem_neighborFinset]

private theorem sizeN (deg : ∀ v, K.degree v = 3) (a : Fin n) :
    (K.neighborFinset a).card = 3 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, deg]

private theorem slots (deg : ∀ v, K.degree v = 3)
    (ab : K.Adj a b) (ac : K.Adj a c) (ax : K.Adj a x)
    (bc : b ≠ c) (bx : b ≠ x) (cx : c ≠ x) (au : K.Adj a u) :
    u = b ∨ u = c ∨ u = x :=
  exhaust (sizeN deg a) (neighbor.mpr ab)
    (neighbor.mpr ac) (neighbor.mpr ax)
    bc bx cx (neighbor.mpr au)

private theorem spare (deg : ∀ v, K.degree v = 3) (a b c : Fin n) :
    ∃ u, K.Adj a u ∧ u ≠ b ∧ u ≠ c := by
  obtain ⟨u, hu, h⟩ := third (sizeN deg a) b c
  exact ⟨u, neighbor.mp hu, h⟩

private theorem separateTriangles (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (ht : Triangle K T) (hu : Triangle K U) : T = U ∨ Disjoint T U := by
  by_cases dis : Disjoint T U
  · exact .inr dis
  left
  obtain ⟨a, ha, ha'⟩ := Finset.not_disjoint_iff.mp dis
  obtain ⟨b, hb, ba, _⟩ := third ht.1 a a
  obtain ⟨c, hc, ca, cb⟩ := third ht.1 a b
  have ab := ht.2 a ha b hb ba.symm
  have ac := ht.2 a ha c hc ca.symm
  have shared : ∃ d ∈ T, d ∈ U ∧ d ≠ a := by
    obtain ⟨d, hd, da, _⟩ := third hu.1 a a
    obtain ⟨e, he, ea, ed⟩ := third hu.1 a d
    have ad := hu.2 a ha' d hd da.symm
    have ae := hu.2 a ha' e he ea.symm
    by_cases h : d ∈ T
    · exact ⟨d, h, hd, da⟩
    have db : b ≠ d := fun eq => h (eq ▸ hb)
    have dc : c ≠ d := fun eq => h (eq ▸ hc)
    refine ⟨e, ?_, he, ea⟩
    rcases slots deg ab ac ad cb.symm db dc ae with rfl | rfl | h'
    · exact hb
    · exact hc
    · exact (ed h').elim
  obtain ⟨d, hd, hd', da⟩ := shared
  obtain ⟨e, he, ea, ed⟩ := third hu.1 a d
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [ht.1, hu.1])
  intro f hf
  by_cases fa : f = a
  · exact fa.symm ▸ ha'
  by_cases fd : f = d
  · exact fd.symm ▸ hd'
  have fe := sq a d f e da.symm (ht.2 a ha f hf (Ne.symm fa)) (ht.2 d hd f hf (Ne.symm fd))
    (hu.2 a ha' e he ea.symm) (hu.2 d hd' e he ed.symm)
  exact fe.symm ▸ he

private theorem makeBlock (deg : ∀ v, K.degree v = 3)
    (ab : K.Adj a b) (bc : K.Adj b c) (ca : K.Adj c a)
    (nd : [a, b, c, x, y, z].Nodup) (ax : K.Adj a x) (by' : K.Adj b y)
    (cz : K.Adj c z) (xy : ¬ K.Adj x y) (yz : ¬ K.Adj y z) (zx : ¬ K.Adj z x) :
    Block K {a, b, c} {x, y, z} := by
  simp at nd
  have hn : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by grind
  obtain ⟨nab, nac, nbc, nxy, nxz, nyz⟩ := hn
  refine ⟨⟨tripleCard nab nac nbc, ?_⟩, tripleCard nxy nxz nyz, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have ba := ab.symm
    have cb := bc.symm
    have ac := ca.symm
    grind
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    grind
  · intro u hu v hv e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have rev := e.symm
    have ne := e.ne
    grind
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨a, by simp, ax.symm⟩
    · exact ⟨b, by simp, by'.symm⟩
    · exact ⟨c, by simp, cz.symm⟩
  · intro u hu v e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hu with rfl | rfl | rfl
    · have h := slots deg ab ca.symm ax nbc (by grind) (by grind) e
      tauto
    · have h := slots deg ab.symm bc by' nac (by grind) (by grind) e
      tauto
    · have h := slots deg ca bc.symm cz nab (by grind) (by grind) e
      tauto

private theorem uniqueOutside (deg : ∀ v, K.degree v = 3) (ht : Triangle K T)
    (ha : a ∈ T) (hx : x ∉ T) (hy : y ∉ T) (ax : K.Adj a x) (ay : K.Adj a y) :
    y = x := by
  obtain ⟨b, hb, ba, _⟩ := third ht.1 a a
  obtain ⟨c, hc, ca, cb⟩ := third ht.1 a b
  have ab := ht.2 a ha b hb ba.symm
  have ac := ht.2 a ha c hc ca.symm
  exact ((slots deg ab ac ax cb.symm (by grind) (by grind) ay).resolve_left
    (by grind)).resolve_left (by grind)

private theorem anchors (deg : ∀ v, K.degree v = 3) (h : Block K T X)
    (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, K.Adj x a ∧ K.Adj a b ∧ K.Adj a c ∧
      K.Adj c b ∧ K.Adj b y := by
  obtain ⟨a, ha, xa⟩ := h.attach x hx
  obtain ⟨b, hb, yb⟩ := h.attach y hy
  have ab : a ≠ b := by
    intro eq
    subst b
    exact xy (uniqueOutside deg h.tri ha (fun e => Finset.disjoint_left.mp h.dis e hy)
      (fun e => Finset.disjoint_left.mp h.dis e hx) yb.symm xa.symm)
  obtain ⟨c, hc, ca, cb⟩ := third h.tri.1 a b
  exact ⟨a, ha, b, hb, c, hc, xa, h.tri.2 a ha b hb ab, h.tri.2 a ha c hc ca.symm,
    h.tri.2 c hc b hb cb, yb.symm⟩

end Local

section Paths

variable {T X : Finset (Fin n)} {a b c d e f g h : Fin n}

private theorem octagon (ab : K.Adj a b) (bc : K.Adj b c) (cd : K.Adj c d)
    (de : K.Adj d e) (ef : K.Adj e f) (fg : K.Adj f g) (gh : K.Adj g h)
    (ha : K.Adj h a) (nd : [b, c, d, e, f, g, h, a].Nodup) : Goal K := by
  refine ⟨3, a, .cons ab (.cons bc (.cons cd (.cons de (.cons ef (.cons fg
    (.cons gh (.cons ha .nil))))))), by decide, ⟨⟨⟨?_⟩, ?_⟩, nd⟩, rfl⟩
  · simp at nd
    simp
    grind
  · intro eq
    cases eq

variable [DecidableRel K.Adj]

private theorem thinOfNoCycle (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (no : ¬ Goal K) (frame : Block K T X) : Thin K T X := by
  rintro p hp u hu v hv pu pv ⟨x, hx, ux⟩ ⟨y, hy, vy⟩
  by_contra uv
  have xy : x ≠ y := by
    intro eq
    subst y
    exact (away hp).2 ((sq u v p x uv pu.symm pv.symm ux vy).symm ▸ hx)
  obtain ⟨a, ha, b, hb, c, hc, xa, ab, ac, cb, by'⟩ := anchors deg frame hx hy xy
  apply no
  refine octagon xa ac cb by' vy.symm pv.symm pu ux ?_
  have dp := away hp
  have du := away hu
  have dv := away hv
  have xt : x ∉ T := fun h => Finset.disjoint_left.mp frame.dis h hx
  have yt : y ∉ T := fun h => Finset.disjoint_left.mp frame.dis h hy
  have nab := ab.ne
  have nac := ac.ne
  have ncb := cb.ne
  have npu := pu.ne
  have npv := pv.ne
  have ne_T {i j : Fin n} (hi : i ∈ T) (hj : j ∉ T) : i ≠ j := fun e => hj (e ▸ hi)
  have ne_X {i j : Fin n} (hi : i ∈ X) (hj : j ∉ X) : i ≠ j := fun e => hj (e ▸ hi)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨nac, nab, ne_T ha yt, ne_T ha dv.1, ne_T ha dp.1, ne_T ha du.1, ne_T ha xt⟩,
    ⟨ncb, ne_T hc yt, ne_T hc dv.1, ne_T hc dp.1, ne_T hc du.1, ne_T hc xt⟩,
    ⟨ne_T hb yt, ne_T hb dv.1, ne_T hb dp.1, ne_T hb du.1, ne_T hb xt⟩,
    ⟨ne_X hy dv.2, ne_X hy dp.2, ne_X hy du.2, Ne.symm xy⟩,
    ⟨Ne.symm npv, Ne.symm uv, (ne_X hx dv.2).symm⟩,
    ⟨npu, (ne_X hx dp.2).symm⟩,
    (ne_X hx du.2).symm⟩

private theorem alignedOfNoCycle (deg : ∀ v, K.degree v = 3)
    (no : ¬ Goal K) (frame : Block K T X) : Aligned K T X := by
  intro u hu p hp q hq v hv nd up pq qv x hx y hy ux vy
  by_contra xy
  obtain ⟨a, ha, b, hb, _, _, xa, ab, _, _, by'⟩ := anchors deg frame hx hy xy
  apply no
  refine octagon xa ab by' vy.symm qv.symm pq.symm up.symm ux ?_
  have dp := away hp
  have dq := away hq
  have du := away hu
  have dv := away hv
  have xt : x ∉ T := fun h => Finset.disjoint_left.mp frame.dis h hx
  have yt : y ∉ T := fun h => Finset.disjoint_left.mp frame.dis h hy
  have nab := ab.ne
  have ne_T {i j : Fin n} (hi : i ∈ T) (hj : j ∉ T) : i ≠ j := fun e => hj (e ▸ hi)
  have ne_X {i j : Fin n} (hi : i ∈ X) (hj : j ∉ X) : i ≠ j := fun e => hj (e ▸ hi)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at nd ⊢
  obtain ⟨⟨hup, huq, huv⟩, ⟨hpq, hpv⟩, hqv⟩ := nd
  refine ⟨⟨nab, ne_T ha yt, ne_T ha dv.1, ne_T ha dq.1, ne_T ha dp.1, ne_T ha du.1, ne_T ha xt⟩,
    ⟨ne_T hb yt, ne_T hb dv.1, ne_T hb dq.1, ne_T hb dp.1, ne_T hb du.1, ne_T hb xt⟩,
    ⟨ne_X hy dv.2, ne_X hy dq.2, ne_X hy dp.2, ne_X hy du.2, Ne.symm xy⟩,
    ⟨Ne.symm hqv, Ne.symm hpv, Ne.symm huv, (ne_X hx dv.2).symm⟩,
    ⟨Ne.symm hpq, Ne.symm huq, (ne_X hx dq.2).symm⟩,
    ⟨Ne.symm hup, (ne_X hx dp.2).symm⟩,
    (ne_X hx du.2).symm⟩

end Paths

section Counting

variable {T X : Finset (Fin n)} {p q u v x y : Fin n}

private theorem restSize (h : Block K T X) : (rest T X).card = n - 6 := by
  rw [rest, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_union_of_disjoint h.dis, h.tri.1, h.size]

private theorem stays (h : Block K T X) (hp : p ∈ rest T X) (pu : K.Adj p u)
    (out : u ∉ X) : u ∈ rest T X := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro mem
  rcases Finset.mem_union.mp mem with ht | hx
  · exact (Finset.mem_sdiff.mp hp).2 (h.closed u ht p pu.symm)
  · exact out hx

variable [DecidableRel K.Adj]

private def branch (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (T X : Finset (Fin n)) (x : Fin n) :=
  K.neighborFinset x ∩ rest T X

private theorem inBranch : u ∈ branch K T X x ↔ K.Adj x u ∧ u ∈ rest T X := by
  rw [branch, Finset.mem_inter, SimpleGraph.mem_neighborFinset]

private theorem pairSize (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (h : Block K T X) (hx : x ∈ X) : (branch K T X x).card = 2 := by
  obtain ⟨a, ha, xa⟩ := h.attach x hx
  have eq : branch K T X x = (K.neighborFinset x).erase a := by
    ext u
    rw [inBranch, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun ⟨xu, hu⟩ => ⟨fun e => (away hu).1 (e.symm ▸ ha), xu⟩
    rintro ⟨ua, xu⟩
    refine ⟨xu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro mem
    rcases Finset.mem_union.mp mem with ht | he
    · obtain ⟨b, hb, ba, bu⟩ := third h.tri.1 a u
      have xb := sq a u x b ua.symm xa.symm xu.symm (h.tri.2 a ha b hb ba.symm)
        (h.tri.2 u ht b hb bu.symm)
      exact Finset.disjoint_left.mp h.dis hb (xb ▸ hx)
    · exact h.ind x hx u he xu
  rw [eq, Finset.card_erase_of_mem (neighbor.mpr xa), sizeN deg]

-- If at most one edge goes back to X, two edges stay in the remainder.
-- Thinness forces at least one of these two to go to a far vertex.
private theorem farStep (deg : ∀ v, K.degree v = 3) (h : Block K T X)
    (thin : Thin K T X) (hp : p ∈ rest T X) (x : Fin n)
    (unique : ∀ y ∈ X, K.Adj p y → y = x) :
    ∃ u, Far K T X u ∧ K.Adj p u ∧ u ≠ x := by
  obtain ⟨u, pu, ux, _⟩ := spare deg p x x
  obtain ⟨v, pv, vx, vu⟩ := spare deg p x u
  have hu := stays h hp pu (fun he => ux (unique u he pu))
  have hv := stays h hp pv (fun he => vx (unique v he pv))
  by_cases near : Near K X u
  · exact ⟨v, ⟨hv, fun nv => vu (thin p hp v hv u hu pv pu nv near)⟩, pv, vx⟩
  · exact ⟨u, ⟨hu, near⟩, pu, ux⟩

private theorem hasFar (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (large : 12 ≤ n) (h : Block K T X) (thin : Thin K T X) : ∃ u, Far K T X u := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by rw [h.size]; decide)
  obtain ⟨y, hy, yx, _⟩ := third h.size x x
  obtain ⟨z, hz, zx, zy⟩ := third h.size x y
  have miss : ¬ rest T X ⊆ branch K T X y ∪ branch K T X z := by
    intro sub
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [restSize h, pairSize deg sq h hy, pairSize deg sq h hz] at bound
    omega
  obtain ⟨p, hp, out⟩ := Finset.not_subset.mp miss
  have single (w) (hw : w ∈ X) (pw : K.Adj p w) : w = x := by
    rcases exhaust h.size hx hy hz yx.symm zx.symm zy.symm hw with e | e | e
    · exact e
    · subst w
      exact (out (Finset.mem_union_left _ (inBranch.mpr ⟨pw.symm, hp⟩))).elim
    · subst w
      exact (out (Finset.mem_union_right _ (inBranch.mpr ⟨pw.symm, hp⟩))).elim
  obtain ⟨u, hu, _⟩ := farStep deg h thin hp x single
  exact ⟨u, hu⟩

private theorem farPairAt (deg : ∀ v, K.degree v = 3) (h : Block K T X)
    (thin : Thin K T X) (hp : Far K T X p) :
    ∃ q r, Far K T X q ∧ Far K T X r ∧ K.Adj p q ∧ K.Adj p r ∧ q ≠ r := by
  obtain ⟨q, hq, pq, _⟩ := farStep deg h thin hp.1 p
    (fun x hx px => (hp.2 ⟨x, hx, px⟩).elim)
  obtain ⟨r, hr, pr, rq⟩ := farStep deg h thin hp.1 q
    (fun x hx px => (hp.2 ⟨x, hx, px⟩).elim)
  exact ⟨q, r, hq, hr, pq, pr, rq.symm⟩

private theorem exitFar (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (h : Block K T X) (cl : ∀ p q, Far K T X p → Far K T X q → p ≠ q → K.Adj p q)
    {r : Fin n} (hp : Far K T X p) (hq : Far K T X q)
    (pq : K.Adj p q) (pr : K.Adj p r) (qr : K.Adj q r) :
    ∃ u ∈ rest T X, K.Adj p u ∧ Near K X u := by
  obtain ⟨u, pu, uq, ur⟩ := spare deg p q r
  have hu := stays h hp.1 pu (fun hx => hp.2 ⟨u, hx, pu⟩)
  refine ⟨u, hu, pu, ?_⟩
  by_contra miss
  have qu := cl q u hq ⟨hu, miss⟩ uq.symm
  exact ur (sq p q u r pq.ne pu qu pr qr)

omit [DecidableRel K.Adj] in
private theorem along (align : Aligned K T X)
    (hp : Far K T X p) (hq : Far K T X q) (pq : K.Adj p q)
    (hu : u ∈ rest T X) (hv : v ∈ rest T X) (pu : K.Adj p u) (qv : K.Adj q v)
    (hx : x ∈ X) (hy : y ∈ X) (ux : K.Adj u x) (vy : K.Adj v y) (uv : u ≠ v) :
    x = y := by
  refine align u hu p hp.1 q hq.1 v hv ?_ pu.symm pq qv x hx y hy ux vy
  have uq : u ≠ q := fun e => hq.2 ⟨x, hx, e ▸ ux⟩
  have pv : p ≠ v := fun e => hp.2 ⟨y, hy, e.symm ▸ vy⟩
  simp [pu.ne.symm, uq, uv, pq.ne, pv, qv.ne]

private theorem farIndependent (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (large : 12 ≤ n) (h : Block K T X) (thin : Thin K T X) (align : Aligned K T X) :
    ∃ p q, Far K T X p ∧ Far K T X q ∧ p ≠ q ∧ ¬ K.Adj p q := by
  by_contra bad
  have cl (p q) (hp : Far K T X p) (hq : Far K T X q) (ne : p ≠ q) : K.Adj p q :=
    Classical.byContradiction fun no => bad ⟨p, q, hp, hq, ne, no⟩
  obtain ⟨p, hp⟩ := hasFar deg sq large h thin
  obtain ⟨q, r, hq, hr, pq, pr, ne⟩ := farPairAt deg h thin hp
  have qr := cl q r hq hr ne
  obtain ⟨u, hu, pu, x, hx, ux⟩ := exitFar deg sq h cl hp hq pq pr qr
  obtain ⟨v, hv, qv, y, hy, vy⟩ := exitFar deg sq h cl hq hr qr pq.symm pr.symm
  obtain ⟨w, hw, rw', z, hz, wz⟩ := exitFar deg sq h cl hr hp pr.symm qr.symm pq
  have uv : u ≠ v := by
    intro e
    have ur := sq p q u r pq.ne pu (e.symm ▸ qv) pr qr
    exact hr.2 ⟨x, hx, ur ▸ ux⟩
  have uw : u ≠ w := by
    intro e
    have uq := sq p r u q pr.ne pu (e.symm ▸ rw') pq qr.symm
    exact hq.2 ⟨x, hx, uq ▸ ux⟩
  have vw : v ≠ w := by
    intro e
    have vp := sq q r v p qr.ne qv (e.symm ▸ rw') pq.symm pr.symm
    exact hp.2 ⟨y, hy, vp ▸ vy⟩
  have xy := along align hp hq pq hu hv pu qv hx hy ux vy uv
  have xz := along align hp hr pr hu hw pu rw' hx hz ux wz uw
  subst y
  subst z
  obtain ⟨a, ha, xa⟩ := h.attach x hx
  rcases slots deg ux.symm vy.symm wz.symm uv uw vw xa with e | e | e
  · exact (away hu).1 (e ▸ ha)
  · exact (away hv).1 (e ▸ ha)
  · exact (away hw).1 (e ▸ ha)

omit [DecidableRel K.Adj] in
private theorem five (h : Block K T X) (hp : Far K T X p) (hq : Far K T X q)
    (pq : p ≠ q) (miss : ¬ K.Adj p q) :
    ∃ I : Finset (Fin n), Indep K I ∧ I.card = 5 := by
  have px := (away hp.1).2
  have qx := (away hq.1).2
  refine ⟨insert p (insert q X), ?_, ?_⟩
  · intro u hu v hv e
    simp only [Finset.mem_insert] at hu hv
    have ex (w) (hw : w ∈ X) : ¬ K.Adj p w := fun pw => hp.2 ⟨w, hw, pw⟩
    have ey (w) (hw : w ∈ X) : ¬ K.Adj q w := fun qw => hq.2 ⟨w, hw, qw⟩
    rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
    · exact e.ne rfl
    · exact miss e
    · exact ex _ hv e
    · exact miss e.symm
    · exact e.ne rfl
    · exact ey _ hv e
    · exact ex _ hu e.symm
    · exact ey _ hu e.symm
    · exact h.ind _ hu _ hv e
  · have out : p ∉ insert q X := by simp [pq, px]
    rw [Finset.card_insert_of_notMem out, Finset.card_insert_of_notMem qx, h.size]

-- In the absence of overlap, the three branches form a six-element set.
private theorem six (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (h : Block K T X) (clean : ¬ Overlap K T X) :
    ∃ B : Finset (Fin n), B.card = 6 ∧ ∀ u ∈ B, u ∈ rest T X ∧ Near K X u := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by rw [h.size]; decide)
  obtain ⟨y, hy, yx, _⟩ := third h.size x x
  obtain ⟨z, hz, zx, zy⟩ := third h.size x y
  let L := branch K T X
  have dis (a b) (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) : Disjoint (L a) (L b) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨au, hr⟩ := inBranch.mp hu
    exact clean ⟨u, hr, a, ha, b, hb, ne, au.symm, (inBranch.mp hv).1.symm⟩
  have mem (a) (ha : a ∈ X) (u) (hu : u ∈ L a) : u ∈ rest T X ∧ Near K X u :=
    ⟨(inBranch.mp hu).2, a, ha, (inBranch.mp hu).1.symm⟩
  refine ⟨L x ∪ (L y ∪ L z), ?_, ?_⟩
  · have d : Disjoint (L x) (L y ∪ L z) :=
      Finset.disjoint_union_right.mpr ⟨dis x y hx hy yx.symm, dis x z hx hz zx.symm⟩
    rw [Finset.card_union_of_disjoint d, Finset.card_union_of_disjoint (dis y z hy hz zy.symm),
      show (L x).card = 2 from pairSize deg sq h hx,
      show (L y).card = 2 from pairSize deg sq h hy,
      show (L z).card = 2 from pairSize deg sq h hz]
  · intro u hu
    simp only [Finset.mem_union] at hu
    exact hu.elim (mem x hx u) (fun hv => hv.elim (mem y hy u) (mem z hz u))

private theorem eighteen (deg : ∀ v, K.degree v = 3) (sq : SquareFree K)
    (h : Block K T X) (thin : Thin K T X) (clean : ¬ Overlap K T X) : 18 ≤ n := by
  obtain ⟨B, size, mem⟩ := six deg sq h clean
  have step (u) (hu : u ∈ B) : ∃ p, Far K T X p ∧ K.Adj u p := by
    obtain ⟨hr, x, hx, ux⟩ := mem u hu
    have unique (y) (hy : y ∈ X) (uy : K.Adj u y) : y = x := by
      by_contra ne
      exact clean ⟨u, hr, y, hy, x, hx, ne, uy, ux⟩
    obtain ⟨p, hp, up, _⟩ := farStep deg h thin hr x unique
    exact ⟨p, hp, up⟩
  let f (u : Fin n) := if hu : u ∈ B then Classical.choose (step u hu) else u
  have hf (u) (hu : u ∈ B) : Far K T X (f u) ∧ K.Adj u (f u) := by
    unfold f
    rw [dif_pos hu]
    exact Classical.choose_spec (step u hu)
  have inj : Set.InjOn f ↑B := by
    intro u hu v hv eq
    exact thin (f u) (hf u hu).1.1 u (mem u hu).1 v (mem v hv).1
      (hf u hu).2.symm (eq.symm ▸ (hf v hv).2.symm) (mem u hu).2 (mem v hv).2
  have dis : Disjoint B (B.image f) := by
    refine Finset.disjoint_left.mpr fun p hp he => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact (hf u hu).1.2 (mem _ hp).2
  have sub : B ∪ B.image f ⊆ rest T X := by
    intro p hp
    rcases Finset.mem_union.mp hp with hb | he
    · exact (mem p hb).1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact (hf u hu).1.1
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj, size, restSize h] at bound
  omega

end Counting

variable [DecidableRel K.Adj]

omit [DecidableRel K.Adj] in
private theorem blkTo {T X : Finset (Fin n)} (h : Block K T X) :
    Triangle K T ∧ X.card = 3 ∧ Disjoint T X ∧ Indep K X ∧
      (∀ x ∈ X, ∃ a ∈ T, K.Adj x a) ∧ (∀ a ∈ T, ∀ v, K.Adj a v → v ∈ T ∪ X) :=
  ⟨h.tri, h.size, h.dis, h.ind, h.attach, h.closed⟩

omit [DecidableRel K.Adj] in
private theorem blkOf {T X : Finset (Fin n)}
    (h : Triangle K T ∧ X.card = 3 ∧ Disjoint T X ∧ Indep K X ∧
      (∀ x ∈ X, ∃ a ∈ T, K.Adj x a) ∧ (∀ a ∈ T, ∀ v, K.Adj a v → v ∈ T ∪ X)) :
    Block K T X :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private def CExp (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] : Prop :=
  Even n ∧ (∀ v, K.degree v = 3) ∧
  (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
    3 ≤ A.card + B.card → Indep K A → Indep K B →
    (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
    (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) →
    3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))) ∧
  (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
    Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S, Indep K I → 2 * I.card + 4 ≤ S.card)) ∧
  SquareFree K ∧
  (∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a →
    ∃ x y z, [a, b, c, x, y, z].Nodup ∧ K.Adj a x ∧ K.Adj b y ∧ K.Adj c z ∧
      ¬ K.Adj x y ∧ ¬ K.Adj y z ∧ ¬ K.Adj z x) ∧
  (∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a →
    ∃ X, Triangle K ({a, b, c} : Finset (Fin n)) ∧ X.card = 3 ∧
      Disjoint ({a, b, c} : Finset (Fin n)) X ∧ Indep K X ∧
      (∀ x ∈ X, ∃ u ∈ ({a, b, c} : Finset (Fin n)), K.Adj x u) ∧
      (∀ u ∈ ({a, b, c} : Finset (Fin n)), ∀ v, K.Adj u v → v ∈ ({a, b, c} : Finset (Fin n)) ∪ X)) ∧
  (∀ T U, Triangle K T → Triangle K U → T = U ∨ Disjoint T U) ∧
  (∀ T X, Triangle K T ∧ X.card = 3 ∧ Disjoint T X ∧ Indep K X ∧
      (∀ x ∈ X, ∃ a ∈ T, K.Adj x a) ∧ (∀ a ∈ T, ∀ v, K.Adj a v → v ∈ T ∪ X) →
    Thin K T X ∧ Aligned K T X ∧ ∃ p q, Far K T X p ∧ Far K T X q ∧ p ≠ q ∧ ¬ K.Adj p q)

private theorem condsTo (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hc : Conditions K) : CExp n K := by
  refine ⟨hc.even, hc.cubic, hc.separator, hc.deficit, hc.square, hc.legs, ?_, hc.separate, ?_⟩
  · intro a b c hab hbc hca
    obtain ⟨X, hX⟩ := hc.blocks a b c hab hbc hca
    exact ⟨X, blkTo hX⟩
  · intro T X h
    obtain ⟨thin, align, l⟩ := hc.layers T X (blkOf h)
    exact ⟨thin, align, l⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 n K dec large ev deg sep deficit sq tri legs
  change Goal K
  by_cases solved : Goal K
  · exact solved
  have layers (T X) (h : Block K T X) : Thin K T X ∧ Aligned K T X ∧
      ∃ p q, Far K T X p ∧ Far K T X q ∧ p ≠ q ∧ ¬ K.Adj p q := by
    have thin := thinOfNoCycle deg sq solved h
    have align := alignedOfNoCycle deg solved h
    exact ⟨thin, align, farIndependent deg sq large h thin align⟩
  have blocks (a b c) (ab : K.Adj a b) (bc : K.Adj b c) (ca : K.Adj c a) :
      ∃ X, Block K {a, b, c} X := by
    obtain ⟨x, y, z, nd, ax, by', cz, xy, yz, zx⟩ := legs a b c ab bc ca
    exact ⟨{x, y, z}, makeBlock deg ab bc ca nd ax by' cz xy yz zx⟩
  have conds : Conditions K :=
    ⟨ev, deg, sep, deficit, sq, legs, blocks, fun _ _ => separateTriangles deg sq, layers⟩
  by_cases clean : ∃ T X, Block K T X ∧ ¬ Overlap K T X
  · obtain ⟨T, X, h, out⟩ := clean
    exact h1 n K (eighteen deg sq h (layers T X h).1 out) (condsTo n K conds) ⟨T, X, blkTo h, out⟩
  obtain ⟨a, b, c, ab, bc, ca⟩ := tri
  obtain ⟨X, h⟩ := blocks a b c ab bc ca
  obtain ⟨p, q, hp, hq, pq, miss⟩ := (layers _ _ h).2.2
  obtain ⟨I, ind, size⟩ := five h hp hq pq miss
  have bound := deficit Finset.univ (fun _ _ v _ => Finset.mem_univ v)
  rw [Finset.card_univ, Fintype.card_fin] at bound
  have order := bound.2 (by omega) I (Finset.subset_univ _) ind
  rw [size] at order
  refine h2 n K order (condsTo n K conds) ⟨_, _, blkTo h⟩ ?_
  intro T X block
  by_contra out
  exact clean ⟨T, X, blkOf block, out⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1_H1_R1
