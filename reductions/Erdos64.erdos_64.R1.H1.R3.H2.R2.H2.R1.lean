import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3_H2_R2

-- Credit: @Qwert-ly

/-!
A square gives the required walk directly. In the remaining cubic graphs
every triangle has three distinct, mutually nonadjacent external neighbours.

Padding the omitted set gives a boundary bound for bipartite blocks of either
parity. On every closed set of order at least six, the complement of an
independent set needs at least four edges to obstruct a bipartition. Counting
incidences gives an independence deficit of two from half the order.

At order twelve this rules out the triangle-free case. Two vertices outside
a ball of radius two would have to be adjacent, yet each would also have to
meet all three branches of the ball.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1

/-- The case with a triangle and the induced configuration around each triangle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    12 ≤ n → Even n → (∀ v, K.degree v = 3) →
    (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
      3 ≤ A.card + B.card →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
      (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) →
      3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))) →
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
      Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S,
        (∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) → 2 * I.card + 4 ≤ S.card)) →
    (∀ a c b d, a ≠ c → K.Adj a b → K.Adj c b → K.Adj a d → K.Adj c d → b = d) →
    (∃ a b c, K.Adj a b ∧ K.Adj b c ∧ K.Adj c a) →
    (∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a →
      ∃ x y z, [a, b, c, x, y, z].Nodup ∧ K.Adj a x ∧ K.Adj b y ∧ K.Adj c z ∧
        ¬ K.Adj x y ∧ ¬ K.Adj y z ∧ ¬ K.Adj z x) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- The case of girth at least five, with the order-twelve obstruction removed. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    14 ≤ n → Even n → (∀ v, K.degree v = 3) →
    (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
      3 ≤ A.card + B.card →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
      (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) →
      3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card))) →
    (∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) →
      Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S,
        (∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) → 2 * I.card + 4 ≤ S.card)) →
    (∀ a c b d, a ≠ c → K.Adj a b → K.Adj c b → K.Adj a d → K.Adj c d → b = d) →
    (∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

section Helpers

variable {n : ℕ} {K : SimpleGraph (Fin n)}

private def Indep (K : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v

private def Separator (K : SimpleGraph (Fin n)) : Prop :=
  ∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
    6 ≤ A.card + B.card + D.card → Even (A.card + B.card + D.card) →
    Indep K A → Indep K B →
    (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
    (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) → 4 ≤ D.card

private def UniqueCommon (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a c b d, a ≠ c → K.Adj a b → K.Adj c b → K.Adj a d → K.Adj c d → b = d

private def NoTriangle (K : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a

private theorem square {a b c d : Fin n} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : K.Adj a b) (hcb : K.Adj c b) (had : K.Adj a d) (hcd : K.Adj c d) :
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  have ab := hab.ne
  have cb := hcb.ne
  have ad := had.ne
  have cd := hcd.ne
  refine ⟨2, a, .cons hab (.cons hcb.symm (.cons hcd (.cons had.symm .nil))),
    le_rfl, ⟨⟨⟨?_⟩, ?_⟩, ?_⟩, rfl⟩
  · simp [Sym2.eq_iff]
    grind
  · intro h
    cases h
  · change [b, c, d, a].Nodup
    simp
    grind

-- For an odd interior pad to three omissions, for an even one pad to two.
private theorem boundary (hs : Separator K) (hn : Even n) (large : 12 ≤ n)
    (A B D : Finset (Fin n)) (hab : Disjoint A B) (had : Disjoint A D)
    (hbd : Disjoint B D) (hm : 3 ≤ A.card + B.card)
    (ha : Indep K A) (hb : Indep K B)
    (ea : ∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D)
    (eb : ∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) :
    3 ≤ D.card ∧ (D.card = 3 → Even (A.card + B.card)) := by
  let U := Finset.univ \ (A ∪ B)
  have sub : D ⊆ U := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_union.mp h).elim (fun h' => Finset.disjoint_left.mp had h' hu)
        (fun h' => Finset.disjoint_left.mp hbd h' hu)⟩
  have size : U.card = n - (A.card + B.card) := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hab,
      Finset.card_univ, Fintype.card_fin]
  have pad (r : ℕ) (lo : D.card ≤ r) (hi : r ≤ U.card)
      (big : 6 ≤ A.card + B.card + r) (ev : Even (A.card + B.card + r)) : 4 ≤ r := by
    obtain ⟨E, hde, heu, he⟩ := Finset.exists_subsuperset_card_eq sub lo hi
    rw [← he] at big ev ⊢
    have avoid (u) (hu : u ∈ E) := (Finset.mem_sdiff.mp (heu hu)).2
    exact hs A B E hab
      (Finset.disjoint_left.mpr fun u h hu => avoid u hu (Finset.mem_union_left _ h))
      (Finset.disjoint_left.mpr fun u h hu => avoid u hu (Finset.mem_union_right _ h))
      big ev ha hb
      (fun u h v e => Finset.union_subset_union (Finset.Subset.refl _) hde (ea u h v e))
      (fun u h v e => Finset.union_subset_union (Finset.Subset.refl _) hde (eb u h v e))
  have total := Finset.card_le_card (Finset.subset_univ (A ∪ B))
  rw [Finset.card_union_of_disjoint hab, Finset.card_univ, Fintype.card_fin] at total
  have fit := Finset.card_le_card sub
  rw [Nat.even_iff] at hn
  simp only [Nat.even_iff]
  by_cases small : U.card ≤ 3
  · have bad := pad U.card fit le_rfl (by omega) (by rw [Nat.even_iff]; omega)
    omega
  by_cases hp : (A.card + B.card) % 2 = 0
  · by_cases h : D.card ≤ 2
    · have bad := pad 2 h (by omega) (by omega) (by rw [Nat.even_iff]; omega)
      omega
    · omega
  · by_cases h : D.card ≤ 3
    · have bad := pad 3 h (by omega) (by omega) (by rw [Nat.even_iff]; omega)
      omega
    · omega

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

-- Count ordered incidences, so the diagonal count is twice the number of edges.
private def inc (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (A B : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, if K.Adj u v then 1 else 0

private theorem swapInc (A B : Finset (Fin n)) : inc K A B = inc K B A := by
  unfold inc
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
    by_cases e : K.Adj u v
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (show ¬ K.Adj v u from fun h => e h.symm)]

private theorem splitInc {A B : Finset (Fin n)} (h : Disjoint A B)
    (C : Finset (Fin n)) : inc K (A ∪ B) C = inc K A C + inc K B C := by
  unfold inc
  exact Finset.sum_union h

private theorem splitRight {A B : Finset (Fin n)} (h : Disjoint A B)
    (C : Finset (Fin n)) : inc K C (A ∪ B) = inc K C A + inc K C B := by
  rw [swapInc, splitInc h, swapInc A C, swapInc B C]

private theorem zeroInc {I : Finset (Fin n)} (hi : Indep K I) : inc K I I = 0 := by
  unfold inc
  exact Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hi u hu v hv)

-- Deleting one endpoint of an edge costs one vertex and removes at least one edge.
private theorem cover (S : Finset (Fin n)) :
    ∃ (m : ℕ) (D : Finset (Fin n)), inc K S S = 2 * m ∧ D ⊆ S ∧
      D.card ≤ m ∧ Indep K (S \ D) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hi : Indep K S
    · exact ⟨0, ∅, zeroInc hi, Finset.empty_subset _, le_rfl, by simpa using hi⟩
    unfold Indep at hi
    push Not at hi
    obtain ⟨u, hu, v, hv, e⟩ := hi
    let T := S.erase u
    obtain ⟨m, D, hcount, hsub, hcard, hind⟩ := ih T (Finset.erase_ssubset hu)
    have ht : Disjoint {u} T := by simp [T]
    have heq : {u} ∪ T = S := by
      rw [Finset.singleton_union, Finset.insert_erase hu]
    have pos : 1 ≤ inc K {u} T := by
      unfold inc
      rw [Finset.sum_singleton]
      have hvt : v ∈ T := Finset.mem_erase.mpr ⟨e.ne.symm, hv⟩
      have h := Finset.single_le_sum (f := fun w => if K.Adj u w then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hvt
      rw [if_pos e] at h
      exact h
    have count : inc K S S = 2 * (m + inc K {u} T) := by
      calc
        inc K S S = inc K ({u} ∪ T) ({u} ∪ T) := by rw [heq]
        _ = _ := by
          rw [splitInc ht, splitRight ht, splitRight ht, swapInc T {u}, hcount]
          have hz : inc K {u} {u} = 0 := by simp [inc]
          omega
    refine ⟨m + inc K {u} T, insert u D, count,
      Finset.insert_subset_iff.mpr ⟨hu, hsub.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
    · have hle := Finset.card_insert_le u D
      omega
    · have eq : S \ insert u D = T \ D := by
        ext w
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [eq]
      exact hind

private theorem rowCount (deg : ∀ v, K.degree v = 3) {S : Finset (Fin n)}
    (closed : ∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) {A : Finset (Fin n)} (sub : A ⊆ S) :
    inc K A S = A.card * 3 := by
  unfold inc
  calc
    _ = ∑ _u ∈ A, (3 : ℕ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have eq : S.filter (K.Adj u) = K.neighborFinset u := by
        ext v
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨And.right, fun e => ⟨closed u (sub hu) v e, e⟩⟩
      rw [← Finset.sum_filter, eq, Finset.sum_const, smul_eq_mul, mul_one,
        SimpleGraph.card_neighborFinset_eq_degree, deg]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

private theorem closedBound (hs : Separator K) (deg : ∀ v, K.degree v = 3)
    (S : Finset (Fin n)) (closed : ∀ u ∈ S, ∀ v, K.Adj u v → v ∈ S) :
    Even S.card ∧ (6 ≤ S.card → ∀ I ⊆ S, Indep K I → 2 * I.card + 4 ≤ S.card) := by
  have ev : Even S.card := by
    obtain ⟨m, _, h, _⟩ := cover (K := K) S
    rw [rowCount deg closed (Finset.Subset.refl _)] at h
    rw [Nat.even_iff]
    omega
  refine ⟨ev, ?_⟩
  intro big I hi ind
  let J := S \ I
  obtain ⟨m, D, hm, hd, hdm, hind⟩ := cover (K := K) J
  have hij : Disjoint I J := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
  have part : I ∪ J = S := Finset.union_sdiff_of_subset hi
  have rest : (J \ D) ∪ D = J := by rw [Finset.union_comm, Finset.union_sdiff_of_subset hd]
  have dis : Disjoint (J \ D) D :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 h'
  have sizes : I.card + J.card = S.card := by rw [← Finset.card_union_of_disjoint hij, part]
  have sizes' : I.card + (J \ D).card + D.card = S.card := by
    rw [add_assoc, ← Finset.card_union_of_disjoint dis, rest, sizes]
  have four : 4 ≤ D.card := by
    refine hs I (J \ D) D (hij.mono_right Finset.sdiff_subset) (hij.mono_right hd) dis
      (sizes'.symm ▸ big) (sizes'.symm ▸ ev) ind hind ?_ ?_
    · intro u hu v e
      rw [rest]
      exact Finset.mem_sdiff.mpr ⟨closed u (hi hu) v e, fun hv => ind u hu v hv e⟩
    · intro u hu v e
      have hv : v ∈ S := closed u (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1 v e
      by_cases h : v ∈ I ∪ D
      · exact h
      · rw [Finset.mem_union, not_or] at h
        exact False.elim (hind u hu v
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, h.1⟩, h.2⟩) e)
  have left := rowCount deg closed hi
  have right := rowCount deg closed (show J ⊆ S from Finset.sdiff_subset)
  rw [← part, splitRight hij, zeroInc ind] at left
  rw [← part, splitRight hij, swapInc J I, hm] at right
  rw [Nat.even_iff] at ev
  omega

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

private theorem triangleLegs (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (a b c : Fin n) (ab : K.Adj a b) (bc : K.Adj b c) (ca : K.Adj c a) :
    ∃ x y z, [a, b, c, x, y, z].Nodup ∧ K.Adj a x ∧ K.Adj b y ∧ K.Adj c z ∧
      ¬ K.Adj x y ∧ ¬ K.Adj y z ∧ ¬ K.Adj z x := by
  obtain ⟨x, ax, xb, xc⟩ := outsidePair deg a b c
  obtain ⟨y, by', yc, ya⟩ := outsidePair deg b c a
  obtain ⟨z, cz, za, zb⟩ := outsidePair deg c a b
  have xy : x ≠ y := fun e => xc (sq a b x c ab.ne ax (e.symm ▸ by') ca.symm bc)
  have yz : y ≠ z := fun e => ya (sq b c y a bc.ne by' (e.symm ▸ cz) ab.symm ca)
  have zx : z ≠ x := fun e => zb (sq c a z b ca.ne cz (e.symm ▸ ax) bc.symm ab)
  refine ⟨x, y, z, ?_, ax, by', cz, ?_, ?_, ?_⟩
  · have hab := ab.ne
    have hbc := bc.ne
    have hca := ca.ne
    have hax := ax.ne
    have hby := by'.ne
    have hcz := cz.ne
    simp
    grind
  · exact fun h => xb (sq a y x b ya.symm ax h.symm ab by'.symm)
  · exact fun h => yc (sq b z y c zb.symm by' h.symm bc cz.symm)
  · exact fun h => za (sq c x z a xc.symm cz h.symm ca ax.symm)

private theorem independentNeighbors (nt : NoTriangle K) (v : Fin n) :
    Indep K (K.neighborFinset v) := by
  intro a ha b hb e
  exact nt v a b (neighbor.mp ha) e
    (neighbor.mp hb).symm

private def branch (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (v a : Fin n) :=
  (K.neighborFinset a).erase v

private theorem memBranch {v a x : Fin n} :
    x ∈ branch K v a ↔ x ≠ v ∧ K.Adj a x := by
  rw [branch, Finset.mem_erase, SimpleGraph.mem_neighborFinset]

private theorem branchSize (deg : ∀ v, K.degree v = 3) {v a : Fin n} (e : K.Adj v a) :
    (branch K v a).card = 2 := by
  rw [branch, Finset.card_erase_of_mem (neighbor.mpr e.symm), three deg]

-- The four neighbours off an edge form an independent set. A distant
-- vertex must see the far pair, since otherwise it extends this set.
private theorem hitBranch (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (cap : ∀ I, Indep K I → I.card ≤ 4)
    {p v a : Fin n} (far : ¬ K.Adj v p) (remote : ∀ u, K.Adj v u → ¬ K.Adj u p)
    (va : K.Adj v a) : ∃ x, x ∈ branch K v a ∧ K.Adj p x := by
  let U := branch K a v
  let W := branch K v a
  have dis : Disjoint U W := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact nt v a x va (memBranch.mp hy).2 (memBranch.mp hx).2.symm
  have hi : Indep K (U ∪ W) := by
    refine joinIndep ?_ ?_ ?_
    · exact fun x hx y hy => independentNeighbors nt v x (Finset.mem_erase.mp hx).2
        y (Finset.mem_erase.mp hy).2
    · exact fun x hx y hy => independentNeighbors nt a x (Finset.mem_erase.mp hx).2
        y (Finset.mem_erase.mp hy).2
    · intro x hx y hy e
      obtain ⟨xa, vx⟩ := memBranch.mp hx
      obtain ⟨yv, ay⟩ := memBranch.mp hy
      exact xa (sq v y x a yv.symm vx e.symm va ay.symm)
  have hp : p ∉ U ∪ W := by
    intro h
    exact (Finset.mem_union.mp h).elim (fun h' => far (memBranch.mp h').2)
      (fun h' => remote a va (memBranch.mp h').2)
  by_contra miss
  have bigger : Indep K ({p} ∪ (U ∪ W)) := by
    refine joinIndep (by simp [Indep]) hi ?_
    intro x hx y hy e
    obtain rfl := Finset.mem_singleton.mp hx
    rcases Finset.mem_union.mp hy with h | h
    · exact remote y (memBranch.mp h).2 e.symm
    · exact miss ⟨y, h, e⟩
  have bad := cap _ bigger
  rw [Finset.singleton_union, Finset.card_insert_of_notMem hp,
    Finset.card_union_of_disjoint dis, show U.card = 2 from branchSize deg va.symm,
    show W.card = 2 from branchSize deg va] at bad
  omega

private theorem distantPair (deg : ∀ v, K.degree v = 3) (order : 12 ≤ n)
    {v a b c : Fin n} (va : K.Adj v a) (vb : K.Adj v b) (vc : K.Adj v c)
    (allN : ∀ u, K.Adj v u → u = a ∨ u = b ∨ u = c) :
    ∃ p q, p ≠ q ∧ ¬ K.Adj v p ∧ ¬ K.Adj v q ∧
      (∀ u, K.Adj v u → ¬ K.Adj u p) ∧ (∀ u, K.Adj v u → ¬ K.Adj u q) := by
  let L := branch K v b ∪ branch K v c
  let M := branch K v a ∪ L
  let B := insert v (K.neighborFinset v ∪ M)
  have bound : B.card ≤ 10 := by
    have hl : L.card ≤ 2 + 2 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (branchSize deg vb).le (branchSize deg vc).le)
    have hm : M.card ≤ 2 + (2 + 2) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (branchSize deg va).le hl)
    have hu := Finset.card_union_le (K.neighborFinset v) M
    exact (Finset.card_insert_le v _).trans
      (Nat.add_le_add (hu.trans (Nat.add_le_add (three deg v).le hm)) (le_refl 1))
  have far (x : Fin n) (hx : x ∉ B) :
      ¬ K.Adj v x ∧ (∀ u, K.Adj v u → ¬ K.Adj u x) := by
    simp only [B, M, L, Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      memBranch] at hx
    refine ⟨fun e => hx (.inr (.inl e)), ?_⟩
    have ne : x ≠ v := fun h => hx (.inl h)
    intro u hu e
    rcases allN u hu with rfl | rfl | rfl
    · exact hx (.inr (.inr (.inl ⟨ne, e⟩)))
    · exact hx (.inr (.inr (.inr (.inl ⟨ne, e⟩))))
    · exact hx (.inr (.inr (.inr (.inr ⟨ne, e⟩))))
  have two : 1 < (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.mp two
  obtain ⟨fp, rp⟩ := far p (Finset.mem_sdiff.mp hp).2
  obtain ⟨fq, rq⟩ := far q (Finset.mem_sdiff.mp hq).2
  exact ⟨p, q, pq, fp, fq, rp, rq⟩

private theorem excludeTwelve (deg : ∀ v, K.degree v = 3) (sq : UniqueCommon K)
    (nt : NoTriangle K) (order : 12 ≤ n) (cap : ∀ I, Indep K I → I.card ≤ 4) :
    False := by
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (K.neighborFinset v).card by rw [three deg]; omega)
  have va : K.Adj v a := neighbor.mp ha
  obtain ⟨b, c, bc, eq⟩ := Finset.card_eq_two.mp (branchSize deg va.symm)
  have hb : b ≠ a ∧ K.Adj v b := memBranch.mp (show b ∈ branch K a v by rw [eq]; simp)
  have hc : c ≠ a ∧ K.Adj v c := memBranch.mp (show c ∈ branch K a v by rw [eq]; simp)
  have allN (u) (hu : K.Adj v u) : u = a ∨ u = b ∨ u = c := by
    by_cases h : u = a
    · exact .inl h
    have mem : u ∈ branch K a v := memBranch.mpr ⟨h, hu⟩
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at mem
    exact .inr mem
  obtain ⟨p, q, pq, fp, fq, rp, rq⟩ := distantPair deg order va hb.2 hc.2 allN
  have edge : K.Adj p q := by
    by_contra no
    have hi : Indep K ({p, q} ∪ K.neighborFinset v) := by
      refine joinIndep ?_ (independentNeighbors nt v) ?_
      · intro x hx y hy e
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have rev : ¬ K.Adj q p := fun h => no h.symm
        have ne := e.ne
        grind
      · intro x hx u hu e
        have vu : K.Adj v u := neighbor.mp hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact rp u vu e.symm
        · exact rq u vu e.symm
    have dis : Disjoint {p, q} (K.neighborFinset v) := by
      refine Finset.disjoint_left.mpr fun u hu h => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact fp (neighbor.mp h)
      · exact fq (neighbor.mp h)
    have bad := cap _ hi
    have hpq : p ∉ ({q} : Finset (Fin n)) := by simpa using pq
    rw [Finset.card_union_of_disjoint dis, three deg, Finset.card_insert_of_notMem hpq,
      Finset.card_singleton] at bad
    omega
  obtain ⟨x, hx, px⟩ := hitBranch deg sq nt cap fp rp va
  obtain ⟨y, hy, py⟩ := hitBranch deg sq nt cap fp rp hb.2
  obtain ⟨z, hz, pz⟩ := hitBranch deg sq nt cap fp rp hc.2
  obtain ⟨xv, ax⟩ := memBranch.mp hx
  obtain ⟨yv, by'⟩ := memBranch.mp hy
  obtain ⟨_, cz⟩ := memBranch.mp hz
  have xy : x ≠ y := fun h => xv (sq a b x v hb.1.symm ax (h.symm ▸ by') va.symm hb.2.symm)
  have xz : x ≠ z := fun h => xv (sq a c x v hc.1.symm ax (h.symm ▸ cz) va.symm hc.2.symm)
  have yz : y ≠ z := fun h => yv (sq b c y v bc by' (h.symm ▸ cz) hb.2.symm hc.2.symm)
  obtain ⟨i, j, _, pair⟩ := Finset.card_eq_two.mp (branchSize deg edge.symm)
  have slots (u w) (vu : K.Adj v u) (uw : K.Adj u w) (pw : K.Adj p w) : w = i ∨ w = j := by
    have hw : w ∈ branch K q p := memBranch.mpr ⟨fun h => rq u vu (h ▸ uw), pw⟩
    rw [pair, Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw
  have sx := slots a x va ax px
  have sy := slots b y hb.2 by' py
  have sz := slots c z hc.2 cz pz
  grind

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 n K dec hn _ deg sep
  have hs : Separator K := sep
  have localBound := closedBound hs deg
  have whole := localBound Finset.univ (fun _ _ v _ => Finset.mem_univ v)
  rw [Finset.card_univ, Fintype.card_fin] at whole
  have ev := whole.1
  have parity := Nat.even_iff.mp ev
  have order : 12 ≤ n := by omega
  have wide := boundary hs ev order
  by_cases sq : UniqueCommon K
  · by_cases tri : ∃ a b c, K.Adj a b ∧ K.Adj b c ∧ K.Adj c a
    · exact h1 n K order ev deg wide localBound sq tri (triangleLegs deg sq)
    · have nt : NoTriangle K := fun a b c ab bc ca => tri ⟨a, b, c, ab, bc, ca⟩
      have large : 14 ≤ n := by
        by_contra small
        apply excludeTwelve deg sq nt order
        intro I hi
        have h := whole.2 (by omega) I (Finset.subset_univ _) hi
        omega
      exact h2 n K large ev deg wide localBound sq nt
  · unfold UniqueCommon at sq
    push Not at sq
    obtain ⟨a, c, b, d, hac, ab, cb, ad, cd, hbd⟩ := sq
    exact square hac hbd ab cb ad cd

end OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2_H2_R1
