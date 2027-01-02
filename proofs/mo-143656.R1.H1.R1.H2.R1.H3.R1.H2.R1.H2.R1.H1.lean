import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

open Finset
open scoped BigOperators

namespace RowProof

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
  {A B T : Finset V} {x y : V}

def SymmEdge (E : V → V → Prop) := ∀ ⦃x y⦄, E x y → E y x

def Good {α : Type} (E : V → V → Prop) (A : Finset V) (c : V → α) :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → E x y → c x ≠ c y

def nb (E : V → V → Prop) [DecidableRel E] (A : Finset V) (x : V) :=
  A.filter fun y => y ≠ x ∧ E x y

lemma mn : y ∈ nb E A x ↔ y ∈ A ∧ y ≠ x ∧ E x y := mem_filter

lemma monoN (h : A ⊆ B) (x : V) : nb E A x ⊆ nb E B x := by
  intro y hy
  exact mn.mpr ⟨h (mn.mp hy).1, (mn.mp hy).2⟩

omit [DecidableEq V] in
lemma minimal (P : Finset V → Prop) (h : P A) :
    ∃ B ⊆ A, P B ∧ ∀ C : Finset V, C ⊂ B → ¬ P C := by
  classical
  obtain ⟨B, hb, hm⟩ := exists_min_image (A.powerset.filter P) card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨hs, hp⟩ := mem_filter.mp hb
  have sub := mem_powerset.mp hs
  exact ⟨B, sub, hp, fun C hc p => (card_lt_card hc).not_ge
    (hm C (mem_filter.mpr ⟨mem_powerset.mpr (hc.1.trans sub), p⟩))⟩

lemma extendColor {α : Type} (s : SymmEdge E) {c : V → α}
    (h : Good E (A.erase x) c) (a : α) (ha : ∀ y ∈ nb E A x, a ≠ c y) :
    Good E A (fun z => if z = x then a else c z) := by
  intro u hu v hv uv e
  change (if u = x then a else c u) ≠ (if v = x then a else c v)
  by_cases ux : u = x
  · subst u
    rw [if_pos (rfl : x = x), if_neg uv.symm]
    exact ha v (mn.mpr ⟨hv, uv.symm, e⟩)
  by_cases vx : v = x
  · subst v
    rw [if_neg ux, if_pos (rfl : x = x)]
    exact (ha u (mn.mpr ⟨hu, ux, s e⟩)).symm
  rw [if_neg ux, if_neg vx]
  exact h (mem_erase.mpr ⟨ux, hu⟩) (mem_erase.mpr ⟨vx, hv⟩) uv e

def Paint (E : V → V → Prop) (n : ℕ) (A : Finset V) :=
  ∃ c : V → Fin n, Good E A c

omit [DecidableEq V] in
lemma paintEmpty (E : V → V → Prop) (n : ℕ) [NeZero n] : Paint E n ∅ :=
  ⟨fun _ => 0, by intro x h; exact (notMem_empty x h).elim⟩

omit [DecidableEq V] in
lemma freeColor {n : ℕ} {c : V → Fin n} (h : (A.image c).card < n) :
    ∃ a : Fin n, ∀ y ∈ A, a ≠ c y := by
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image c).card < (univ : Finset (Fin n)).card by simpa using h)
  exact ⟨a, fun y hy eq => ha (eq.symm ▸ mem_image_of_mem c hy)⟩

lemma minDegree {n : ℕ} (s : SymmEdge E) (bad : ¬ Paint E n A)
    (sm : ∀ B : Finset V, B ⊂ A → Paint E n B) (hx : x ∈ A) :
    n ≤ (nb E A x).card := by
  by_contra! lt
  obtain ⟨c, hc⟩ := sm _ (erase_ssubset hx)
  obtain ⟨a, ha⟩ := freeColor (c := c) (lt_of_le_of_lt card_image_le lt)
  exact bad ⟨_, extendColor s hc a ha⟩

-- In a critical graph a cut cannot be covered by two individual edges.
def cross (E : V → V → Prop) [DecidableRel E] (A B : Finset V) (x : V) :=
  (nb E A x).filter fun y => ¬ (x ∈ B ↔ y ∈ B)

lemma shiftGlue (s : SymmEdge E) (B : Finset V) (a b : V)
    (ha : (cross E A B a).card ≤ 1) (hb : (cross E A B b).card ≤ 1)
    (cover : ∀ x ∈ A, ∀ y ∈ A, x ∈ B → y ∉ B → E x y →
      x = a ∨ x = b ∨ y = a ∨ y = b)
    (left : Paint E 3 (A ∩ B)) (right : Paint E 3 (A \ B)) : Paint E 3 A := by
  obtain ⟨c, hc⟩ := left
  obtain ⟨d, hd⟩ := right
  let f (x y : V) := if x ∈ B then d y - c x else d x - c y
  let D (x : V) := (cross E A B x).image (f x)
  have lim : (D a ∪ D b).card < (univ : Finset (Fin 3)).card := by
    have h₁ : (D a).card ≤ 1 := card_image_le.trans ha
    have h₂ : (D b).card ≤ 1 := card_image_le.trans hb
    have h₃ := card_union_le (D a) (D b)
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card lim
  have diff (x) (hx : x ∈ A) (y) (hy : y ∈ A) (u : x ∈ B) (v : y ∉ B)
      (e : E x y) : r + c x ≠ d y := by
    intro eq
    apply hr
    have xy : x ≠ y := fun h => v (h ▸ u)
    have l : r ∈ D x := mem_image.mpr ⟨y, mem_filter.mpr
      ⟨mn.mpr ⟨hy, xy.symm, e⟩, fun h => v (h.mp u)⟩,
      by simp only [f, if_pos u, ← eq, add_sub_cancel_right]⟩
    have t : r ∈ D y := mem_image.mpr ⟨x, mem_filter.mpr
      ⟨mn.mpr ⟨hx, xy, s e⟩, fun h => v (h.mpr u)⟩,
      by simp only [f, if_neg v, ← eq, add_sub_cancel_right]⟩
    rcases cover x hx y hy u v e with h | h | h | h
    · exact mem_union_left _ (h ▸ l)
    · exact mem_union_right _ (h ▸ l)
    · exact mem_union_left _ (h ▸ t)
    · exact mem_union_right _ (h ▸ t)
  refine ⟨fun x => if x ∈ B then r + c x else d x, ?_⟩
  intro x hx y hy xy e
  change (if x ∈ B then r + c x else d x) ≠ (if y ∈ B then r + c y else d y)
  split <;> rename_i u <;> split <;> rename_i v
  · exact fun h => hc (mem_inter.mpr ⟨hx, u⟩) (mem_inter.mpr ⟨hy, v⟩) xy e (add_left_cancel h)
  · exact diff x hx y hy u v e
  · exact (diff y hy x hx v u (s e)).symm
  · exact hd (mem_sdiff.mpr ⟨hx, u⟩) (mem_sdiff.mpr ⟨hy, v⟩) xy e

def majority (E : V → V → Prop) [DecidableRel E] (A W : Finset V) (x : V) :=
  2 ≤ ((nb E A x).filter fun y => y ∈ W).card

lemma majorityBound {W B : Finset V} (deg : (nb E A x).card ≤ 3)
    (h : x ∈ B ↔ majority E A W x)
    (same : ∀ y ∈ nb E A x, y ∈ B ↔ y ∈ W) : (cross E A B x).card ≤ 1 := by
  unfold majority at h
  have total := (nb E A x).card_filter_add_card_filter_not (fun y => y ∈ W)
  by_cases u : x ∈ B
  · have sub : cross E A B x ⊆ (nb E A x).filter (fun y => y ∉ W) := by
      intro y hy
      obtain ⟨m, n⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨m, fun yw => n (iff_of_true u ((same y m).mpr yw))⟩
    have ge := h.mp u
    exact (card_le_card sub).trans (by omega)
  · have sub : cross E A B x ⊆ (nb E A x).filter (fun y => y ∈ W) := by
      intro y hy
      obtain ⟨m, n⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨m, (same y m).mp (by
        by_contra yb
        exact n (iff_of_false u yb))⟩
    have lt := mt h.mpr u
    exact (card_le_card sub).trans (by omega)

lemma forcedCut (s : SymmEdge E) (deg : ∀ x ∈ A, (nb E A x).card ≤ 3)
    (bad : ¬ Paint E 3 A) (sm : ∀ B : Finset V, B ⊂ A → Paint E 3 B)
    {a b w : V} (ha : a ∈ nb E A w) (hb : b ∈ nb E A w)
    (hw : w ∈ A) (ab : a ≠ b) (na : ¬ E a b) : False := by
  classical
  let P (W : Finset V) := ∃ c : V → Fin 3, Good E W c ∧ c a = c b
  obtain ⟨W, sub, fail, mi⟩ := minimal (fun W => ¬ P W)
    (A := A) (fun ⟨c, hc, _⟩ => bad ⟨c, hc⟩)
  have full (x) (hx : x ∈ W) (xa : x ≠ a) (xb : x ≠ b) :
      nb E A x ⊆ W ∧ x ≠ w := by
    obtain ⟨c, hc, eq⟩ := not_not.mp (mi _ (erase_ssubset hx))
    have big : 3 ≤ ((nb E W x).image c).card := by
      by_contra! lt
      obtain ⟨r, hr⟩ := freeColor lt
      exact fail ⟨_, extendColor s hc r hr, by rw [if_neg xa.symm, if_neg xb.symm, eq]⟩
    have le := deg x (sub hx)
    have eqn := eq_of_subset_of_card_le (monoN (E := E) sub x)
      (le.trans (big.trans card_image_le))
    refine ⟨fun y hy => (mn.mp (eqn.symm ▸ hy : y ∈ nb E W x)).1, ?_⟩
    intro xw
    subst x
    rw [eqn] at big
    have inj := card_image_iff.mp (le_antisymm card_image_le (le.trans big))
    exact ab (inj ha hb eq)
  have out : w ∉ W := fun h => (full w h (mn.mp ha).2.1.symm (mn.mp hb).2.1.symm).2 rfl
  have inside : ∃ z ∈ W, z ≠ a ∧ z ≠ b := by
    by_contra! h
    apply fail
    refine ⟨fun _ => 0, ?_, rfl⟩
    intro u hu v hv uv e
    have cases' (i) (hi : i ∈ W) : i = a ∨ i = b := or_iff_not_imp_left.mpr (h i hi)
    rcases cases' u hu with rfl | rfl <;> rcases cases' v hv with rfl | rfl
    · exact (uv rfl).elim
    · exact (na e).elim
    · exact (na (s e)).elim
    · exact (uv rfl).elim
  obtain ⟨z, hz, za, zb⟩ := inside
  let B := A.filter fun x => if x = a ∨ x = b then majority E A W x else x ∈ W
  have same (x) (hx : x ∈ A) (xa : x ≠ a) (xb : x ≠ b) : x ∈ B ↔ x ∈ W := by
    simp [B, hx, xa, xb]
  have maj (x) (hx : x ∈ A) (d : x = a ∨ x = b) : (cross E A B x).card ≤ 1 := by
    refine majorityBound (B := B) (W := W) (deg x hx) ?_ ?_
    · unfold B
      rw [mem_filter, if_pos d]
      exact and_iff_right hx
    intro y hy
    obtain ⟨m, n, e⟩ := mn.mp hy
    apply same y m
    · rintro rfl
      rcases d with rfl | rfl
      · exact n rfl
      · exact na (s e)
    · rintro rfl
      rcases d with rfl | rfl
      · exact na e
      · exact n rfl
  have wo : w ∉ B := fun h =>
    out ((same w hw (mn.mp ha).2.1.symm (mn.mp hb).2.1.symm).mp h)
  have zi := (same z (sub hz) za zb).mpr hz
  apply bad
  apply shiftGlue s B a b (maj a (mn.mp ha).1 (.inl rfl)) (maj b (mn.mp hb).1 (.inr rfl))
  · intro x hx y hy u v e
    by_contra! h
    obtain ⟨xa, xb, ya, yb⟩ := h
    have n : y ≠ x := fun eq => v (eq.symm ▸ u)
    exact v ((same y hy ya yb).mpr ((full x ((same x hx xa xb).mp u) xa xb).1
      (mn.mpr ⟨hy, n, e⟩)))
  · exact sm _ ⟨inter_subset_left, fun h => wo (mem_inter.mp (h hw)).2⟩
  · exact sm _ ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (sub hz))).2 zi⟩

def Clique (E : V → V → Prop) (C : Finset V) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → E x y

lemma brooks (s : SymmEdge E) (deg : ∀ x ∈ T, (nb E T x).card ≤ 3)
    (free : ∀ C ⊆ T, C.card = 4 → Clique E C → False) : Paint E 3 T := by
  by_contra bad
  obtain ⟨A, sub, fail, mi⟩ := minimal (fun A => ¬ Paint E 3 A) bad
  have sm : ∀ B : Finset V, B ⊂ A → Paint E 3 B := fun B h => not_not.mp (mi B h)
  have bound (x) (hx : x ∈ A) : (nb E A x).card ≤ 3 :=
    (card_le_card (monoN (E := E) sub x)).trans (deg x (sub hx))
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (show A ≠ ∅ from
    fun h => fail (h.symm ▸ paintEmpty E 3))
  have eq := le_antisymm (bound w hw) (minDegree s fail sm hw)
  apply free (insert w (nb E A w))
  · intro x hx
    rcases mem_insert.mp hx with rfl | m
    · exact sub hw
    · exact sub (mn.mp m).1
  · have nw : w ∉ nb E A w := fun h => (mn.mp h).2.1 rfl
    rw [card_insert_of_notMem nw, eq]
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl | u <;> rcases mem_insert.mp hb with rfl | v
  · exact (ab rfl).elim
  · exact (mn.mp v).2.2
  · exact s (mn.mp u).2.2
  · by_contra n
    exact forcedCut s bound fail sm u v hw ab n

-- A minimally non-bipartite subset of a graph of maximum degree two
-- is closed under all edges of the graph.
def Core (E : V → V → Prop) (A : Finset V) :=
  ¬ Paint E 2 A ∧ ∀ B : Finset V, B ⊂ A → Paint E 2 B

lemma coreFull (s : SymmEdge E) (low : ∀ x ∈ T, (nb E T x).card ≤ 2)
    (h : Core E A) (sub : A ⊆ T) (hx : x ∈ A) :
    nb E T x ⊆ A ∧ 3 ≤ A.card := by
  have d := minDegree s h.1 h.2 hx
  have eq := eq_of_subset_of_card_le (monoN (E := E) sub x) ((low x (sub hx)).trans d)
  have le := card_le_card (show nb E A x ⊆ A.erase x from
    fun _ m => mem_erase.mpr ⟨(mn.mp m).2.1, (mn.mp m).1⟩)
  rw [card_erase_of_mem hx] at le
  exact ⟨by rw [← eq]; exact filter_subset _ _, by omega⟩

lemma coresEqual (s : SymmEdge E) (low : ∀ x ∈ T, (nb E T x).card ≤ 2)
    (h : Core E A) (g : Core E B) (u : A ⊆ T) (v : B ⊆ T)
    (ax : x ∈ A) (bx : x ∈ B) : A = B := by
  have sub : A ⊆ B := by
    by_contra n
    obtain ⟨c, hc⟩ := h.2 (A ∩ B) ⟨inter_subset_left, fun l =>
      n (fun _ m => (mem_inter.mp (l m)).2)⟩
    obtain ⟨d, hd⟩ := h.2 (A \ B) ⟨sdiff_subset, fun l => (mem_sdiff.mp (l ax)).2 bx⟩
    apply h.1
    refine ⟨fun z => if z ∈ B then c z else d z, ?_⟩
    intro i hi j hj ij e
    by_cases l : i ∈ B
    · have r := (coreFull s low g v l).1 (mn.mpr ⟨u hj, ij.symm, e⟩)
      simpa only [if_pos l, if_pos r] using
        hc (mem_inter.mpr ⟨hi, l⟩) (mem_inter.mpr ⟨hj, r⟩) ij e
    · have r : j ∉ B := fun m => l ((coreFull s low g v m).1 (mn.mpr ⟨u hi, ij, s e⟩))
      simpa only [if_neg l, if_neg r] using
        hd (mem_sdiff.mpr ⟨hi, l⟩) (mem_sdiff.mpr ⟨hj, r⟩) ij e
  exact Subset.antisymm sub (by by_contra n; exact h.1 (g.2 A ⟨sub, n⟩))

end RowProof

namespace RowProof

abbrev Pt (k : ℕ) := Fin (4 * k)
abbrev Lab (k : ℕ) := Fin 3 → Pt k → Fin k
variable {k : ℕ} {L : Lab k} {T A B C Q : Finset (Pt k)} {x y : Pt k} {i : Fin 3}

abbrev edge (L : Lab k) (x y : Pt k) := ∃ i, L i x = L i y

lemma rev (L : Lab k) : SymmEdge (edge L) := by
  rintro x y ⟨i, h⟩
  exact ⟨i, h.symm⟩

def Four (L : Lab k) (T C : Finset (Pt k)) :=
  C ⊆ T ∧ C.card = 4 ∧ Clique (edge L) C

def Row (L : Lab k) (C : Finset (Pt k)) := ∃ i a, ∀ x ∈ C, L i x = a

def line (L : Lab k) (i : Fin 3) (a : Fin k) := univ.filter fun x => L i x = a

lemma ml {a : Fin k} : x ∈ line L i a ↔ L i x = a := by simp [line]

structure Grid (L : Lab k) (T : Finset (Pt k)) : Prop where
  size : ∀ i a, (line L i a).card = 4
  degree : ∀ x ∈ T, (nb (edge L) T x).card = 9
  unique : ∀ x ∈ T, ∀ y : Pt k, x ≠ y → ∀ i j, L i x = L i y → L j x = L j y → i = j

lemma gridOf (sz : ∀ i a, Nat.card {v // L i v = a} = 4)
    (deg : ∀ x ∈ T, (nb (edge L) T x).card = 9) : Grid L T := by
  have size (i a) : (line L i a).card = 4 := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, line] using sz i a
  refine ⟨size, deg, ?_⟩
  intro x hx y xy i j ei ej
  let F (r : Fin 3) := (line L r (L r x)).erase x
  let D : Finset (Σ _ : Fin 3, Pt k) := univ.sigma F
  let f : (Σ _ : Fin 3, Pt k) → Pt k := fun p => p.2
  have m (z : Pt k) (n : z ≠ x) (r) (e : L r x = L r z) :
      (⟨r, z⟩ : Σ _ : Fin 3, Pt k) ∈ D :=
    mem_sigma.mpr ⟨mem_univ _, mem_erase.mpr ⟨n, ml.mpr e.symm⟩⟩
  have cnt (r) : (F r).card = 3 := by
    unfold F
    rw [card_erase_of_mem (ml.mpr rfl), size]
  have d : D.card = 9 := by
    unfold D
    rw [card_sigma]
    simp [cnt]
  have sub : nb (edge L) T x ⊆ D.image f := by
    intro z hz
    obtain ⟨-, n, r, e⟩ := mn.mp hz
    exact mem_image.mpr ⟨⟨r, z⟩, m z n r e, rfl⟩
  have ge := card_le_card sub
  rw [deg x hx, ← d] at ge
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := D) (f := f)) ge)
  exact congrArg Sigma.fst (inj (m y xy.symm i ei) (m y xy.symm j ej) rfl)

lemma third (i j a b : Fin 3) (ij : i ≠ j) (ai : a ≠ i) (aj : a ≠ j)
    (bi : b ≠ i) (bj : b ≠ j) : a = b := by
  omega

lemma atMostTwo {A : Finset (Pt k)} (i : Fin 3)
    (meet : ∀ z ∈ A, edge L x z) (off : ∀ z ∈ A, L i x ≠ L i z)
    (one : ∀ j, j ≠ i → ∀ z ∈ A, ∀ w ∈ A, L j x = L j z → L j x = L j w → z = w) :
    A.card ≤ 2 := by
  let F (j : Fin 3) := A.filter fun z => L j x = L j z
  have sub : A ⊆ (univ.erase i).biUnion F := by
    intro z hz
    obtain ⟨j, e⟩ := meet z hz
    have n : j ≠ i := by rintro rfl; exact off z hz e
    exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨n, mem_univ _⟩, mem_filter.mpr ⟨hz, e⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ j ∈ univ.erase i, (F j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
      refine sum_le_sum fun j hj => card_le_one.mpr ?_
      intro z hz w hw
      exact one j (mem_erase.mp hj).1 z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
        (mem_filter.mp hz).2 (mem_filter.mp hw).2
    _ = 2 := by
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i),
        card_univ, Fintype.card_fin]

lemma thin (g : Grid L T) (h : Four L T C) (n : ¬ Row L C) (i : Fin 3) (a : Fin k) :
    (C.filter fun z => L i z = a).card ≤ 2 := by
  obtain ⟨x, hx, ne⟩ : ∃ x ∈ C, L i x ≠ a := by
    by_contra! all
    exact n ⟨i, a, all⟩
  have off (z) (hz : z ∈ C.filter fun z => L i z = a) : L i x ≠ L i z :=
    fun e => ne (e.trans (mem_filter.mp hz).2)
  apply atMostTwo (A := C.filter fun z => L i z = a) (L := L) (x := x) i
    (fun z hz => h.2.2 x hx z (mem_filter.mp hz).1
      (fun eq => off z hz (congrArg (L i) eq))) off
  intro j ji z hz w hw ez ew
  by_contra zw
  exact ji (g.unique z (h.1 (mem_filter.mp hz).1) w zw j i (ez.symm.trans ew)
    ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm))

lemma offBound (g : Grid L T) (hx : x ∈ T) (xy : x ≠ y) (e : L i x = L i y)
    (sub : A ⊆ T) (l : ∀ z ∈ A, edge L x z) (r : ∀ z ∈ A, edge L y z)
    (off : ∀ z ∈ A, L i x ≠ L i z) : A.card ≤ 2 := by
  apply atMostTwo i l off
  intro j ji z hz w hw ez ew
  have other (u) (hu : u ∈ A) (eu : L j x = L j u) :
      ∃ b, b ≠ i ∧ b ≠ j ∧ L b y = L b u := by
    obtain ⟨b, eb⟩ := r u hu
    refine ⟨b, ?_, ?_, eb⟩
    · rintro rfl
      exact off u hu (e.trans eb)
    · intro eq
      subst b
      exact ji (g.unique x hx y xy j i (eu.trans eb.symm) e)
  obtain ⟨b, bi, bj, bz⟩ := other z hz ez
  obtain ⟨c, ci, cj, cw⟩ := other w hw ew
  have bc := third i j b c ji.symm bi bj ci cj
  subst c
  by_contra zw
  exact bj (g.unique z (sub hz) w zw b j (bz.symm.trans cw) (ez.symm.trans ew))

lemma commonBound (g : Grid L T) (hx : x ∈ T) (xy : x ≠ y) (e : edge L x y)
    (sub : A ⊆ T) (l : ∀ z ∈ A, edge L x z) (r : ∀ z ∈ A, edge L y z)
    (nx : x ∉ A) (ny : y ∉ A) : A.card ≤ 4 := by
  obtain ⟨i, ei⟩ := e
  let p := fun z => L i x = L i z
  have upper : (A.filter p).card ≤ 2 := by
    have incl : insert x (insert y (A.filter p)) ⊆ line L i (L i x) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | m
      · exact ml.mpr rfl
      rcases mem_insert.mp m with rfl | t
      · exact ml.mpr ei.symm
      · exact ml.mpr (Eq.symm (mem_filter.mp t).2)
    have le := card_le_card incl
    have xn : x ∉ insert y (A.filter p) := by simp [xy, nx]
    have yn : y ∉ A.filter p := by simp [ny]
    rw [g.size, card_insert_of_notMem xn, card_insert_of_notMem yn] at le
    omega
  have lower : (A.filter fun z => ¬ p z).card ≤ 2 :=
    offBound (A := A.filter fun z => ¬ p z) g hx xy ei ((filter_subset _ _).trans sub)
      (fun z hz => l z (mem_filter.mp hz).1) (fun z hz => r z (mem_filter.mp hz).1)
      (fun _ hz => (mem_filter.mp hz).2)
  have := A.card_filter_add_card_filter_not p
  omega

lemma fourEq (g : Grid L T) (h : Four L T C) (q : Four L T Q)
    (nc : ¬ Row L C) (nq : ¬ Row L Q) (xc : x ∈ C) (yc : y ∈ C)
    (xq : x ∈ Q) (yq : y ∈ Q) (xy : x ≠ y) : C = Q := by
  obtain ⟨i, e⟩ := h.2.2 x xc y yc xy
  let R := (C ∪ Q).filter fun z => L i x ≠ L i z
  have mt (z) (hz : z ∈ R) := mem_filter.mp hz
  have adj (z) (hz : z ∈ R) (u) (uc : u ∈ C) (uq : u ∈ Q) (eq : L i x = L i u) :
      edge L u z := by
    have uz : u ≠ z := fun t => (mt z hz).2 (eq.trans (congrArg (L i) t))
    exact (mem_union.mp (mt z hz).1).elim (fun m => h.2.2 u uc z m uz) (fun m => q.2.2 u uq z m uz)
  have bound : R.card ≤ 2 := offBound (A := R) g (h.1 xc) xy e
    ((filter_subset _ _).trans (union_subset h.1 q.1))
    (fun z hz => adj z hz x xc xq rfl) (fun z hz => adj z hz y yc yq e)
    (fun z hz => (mt z hz).2)
  have incl (B) (hb : Four L T B) (n : ¬ Row L B) (xb : x ∈ B) (yb : y ∈ B)
      (sub : B ⊆ C ∪ Q) : B = insert x (insert y R) := by
    have eq : ({x, y} : Finset _) = B.filter fun z => L i z = L i x := by
      apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨mem_filter.mpr ⟨xb, rfl⟩,
          singleton_subset_iff.mpr (mem_filter.mpr ⟨yb, e.symm⟩)⟩
      · rw [card_pair xy]
        exact thin g hb n i (L i x)
    apply eq_of_subset_of_card_le
    · intro z hz
      by_cases t : L i x = L i z
      · have m := (show z ∈ ({x, y} : Finset _) by rw [eq]; exact mem_filter.mpr ⟨hz, t.symm⟩)
        simp only [mem_insert, mem_singleton] at m
        exact m.elim (fun a => mem_insert.mpr (.inl a))
          (fun a => mem_insert.mpr (.inr (mem_insert.mpr (.inl a))))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨sub hz, t⟩))
    · have p := card_insert_le x (insert y R)
      have r := card_insert_le y R
      rw [hb.2.1]
      omega
  exact (incl C h nc xc yc subset_union_left).trans (incl Q q nq xq yq subset_union_right).symm

lemma triangleEq (g : Grid L T) (h : Four L T C) (q : Four L T Q)
    (ca : A.card = 3) (u : A ⊆ C) (v : A ⊆ Q) : C = Q := by
  by_cases row : Row L A
  · obtain ⟨i, a, all⟩ := row
    have whole (B) (b : Four L T B) (sub : A ⊆ B) : B = line L i a := by
      apply eq_of_subset_of_card_le
      · intro z hz
        apply ml.mpr
        by_contra ne
        have nr : ¬ Row L B := by
          rintro ⟨j, d, f⟩
          obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (show 1 < A.card by omega)
          have ij := g.unique x (b.1 (sub hx)) y xy i j ((all x hx).trans (all y hy).symm)
            ((f x (sub hx)).trans (f y (sub hy)).symm)
          subst j
          exact ne (((f z hz).trans (f x (sub hx)).symm).trans (all x hx))
        have le := (card_le_card (show A ⊆ B.filter fun w => L i w = a from
          fun w hw => mem_filter.mpr ⟨sub hw, all w hw⟩)).trans (thin g b nr i a)
        omega
      · exact le_of_eq ((g.size i a).trans b.2.1.symm)
    exact (whole C h u).trans (whole Q q v).symm
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have nr (B) (sub : A ⊆ B) : ¬ Row L B := by
    rintro ⟨i, a, f⟩
    exact row ⟨i, a, fun z hz => f z (sub hz)⟩
  exact fourEq g h q (nr C u) (nr Q v) (u hx) (u hy) (v hx) (v hy) xy

lemma addPoint (sub : A ⊆ T) (ca : A.card = 3) (cl : Clique (edge L) A)
    (hx : x ∈ T) (nx : x ∉ A) (e : ∀ z ∈ A, edge L x z) : Four L T (insert x A) := by
  refine ⟨insert_subset_iff.mpr ⟨hx, sub⟩, by rw [card_insert_of_notMem nx, ca], ?_⟩
  intro u hu v hv uv
  rcases mem_insert.mp hu with rfl | m <;> rcases mem_insert.mp hv with rfl | n
  · exact (uv rfl).elim
  · exact e _ n
  · exact rev L (e _ m)
  · exact cl _ m _ n uv

lemma tripleBad (ca : A.card = 3) (cl : Clique (edge L) A) : ¬ Paint (edge L) 2 A := by
  rintro ⟨c, hc⟩
  have inj : Set.InjOn c A := by
    intro u hu v hv eq
    by_contra uv
    exact hc hu hv uv (cl u hu v hv uv) eq
  have le := card_le_univ (A.image c)
  rw [card_image_of_injOn inj, ca, Fintype.card_fin] at le
  exact (by decide : ¬ 3 ≤ 2) le

lemma smallNeighborhood (M : Finset (Pt k)) (e : ∀ z ∈ M, edge L x z)
    (no : ∀ B ⊆ M, ¬ Paint (edge L) 2 B → 3 < B.card) : M.card ≤ 6 := by
  let F (i : Fin 3) := M.filter fun z => L i z = L i x
  have bound (i) : (F i).card ≤ 2 := by
    by_contra! lt
    obtain ⟨B, sub, ca⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ (F i).card from lt)
    have cl : Clique (edge L) B := fun _ hu _ hv _ => ⟨i,
      (mem_filter.mp (sub hu)).2.trans (mem_filter.mp (sub hv)).2.symm⟩
    exact (no B (sub.trans (filter_subset _ _)) (tripleBad ca cl)).ne ca.symm
  have sub : M ⊆ univ.biUnion F := by
    intro z hz
    obtain ⟨i, h⟩ := e z hz
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hz, h.symm⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i, (F i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 3, 2 := sum_le_sum fun i _ => bound i
    _ = 6 := by simp

def near (L : Lab k) (A : Finset (Pt k)) (x : Pt k) := A.filter (edge L x)

lemma charge (g : Grid L T) (u : A ⊆ T) (d : B ⊆ T) (dis : ∀ y ∈ B, y ∉ A)
    (low : ∀ x ∈ A, (nb (edge L) A x).card ≤ 2) (sub : C ⊆ A)
    (core : Core (edge L) C) (seen : ∀ y ∈ B, C ⊆ near L A y)
    (mi : ∀ y ∈ B, ∀ F ⊆ near L A y, ¬ Paint (edge L) 2 F → C.card ≤ F.card) :
    (∑ y ∈ B, (near L A y).card) ≤ 6 * C.card := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (show C ≠ ∅ from
    fun h => core.1 (h.symm ▸ paintEmpty _ 2))
  have ge := (coreFull (rev L) low core sub hx).2
  have ok (w) (hw : w ∈ C) (y) (hy : y ∈ B) := rev L (mem_filter.mp (seen y hy hw)).2
  have out (w) (hw : w ∈ C) : w ∉ B := fun m => dis w m (sub hw)
  by_cases eq : C.card = 3
  · have cl : Clique (edge L) C := by
      intro a ha b hb ab
      have l := minDegree (rev L) core.1 core.2 ha
      have p : nb (edge L) C a = C.erase a := eq_of_subset_of_card_le
        (fun _ m => mem_erase.mpr ⟨(mn.mp m).2.1, (mn.mp m).1⟩)
        (by rw [card_erase_of_mem ha, eq]; exact l)
      exact (mn.mp (p.symm ▸ mem_erase.mpr ⟨ab.symm, hb⟩ : b ∈ nb (edge L) C a)).2.2
    have four (y) (hy : y ∈ B) := addPoint (sub.trans u) eq cl (d hy)
      (fun m => dis y hy (sub m)) (fun _ m => (mem_filter.mp (seen y hy m)).2)
    have one : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have e := triangleEq g (four y hy) (four z hz) eq (subset_insert _ _) (subset_insert _ _)
      have m : y ∈ insert z C := e ▸ mem_insert_self y C
      exact (mem_insert.mp m).resolve_right (fun yc => dis y hy (sub yc))
    calc
      _ ≤ ∑ _y ∈ B, 9 := by
        apply sum_le_sum
        intro y hy
        rw [← g.degree y (d hy)]
        apply card_le_card
        intro z hz
        obtain ⟨m, r⟩ := mem_filter.mp hz
        exact mn.mpr ⟨u m, fun zy => dis y hy (zy ▸ m), r⟩
      _ ≤ _ := by simp only [sum_const, smul_eq_mul]; omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (nb (edge L) C x).card from
    lt_of_lt_of_le (by decide : 0 < 2) (minDegree (rev L) core.1 core.2 hx))
  obtain ⟨zc, zx, xz⟩ := mn.mp hz
  have four := commonBound g (u (sub hx)) zx.symm xz d (ok x hx) (ok z zc) (out x hx) (out z zc)
  calc
    _ ≤ ∑ _y ∈ B, 6 := by
      apply sum_le_sum
      intro y hy
      exact smallNeighborhood (L := L) (x := y) (near L A y) (fun _ m => (mem_filter.mp m).2)
        (fun F fs fb => lt_of_lt_of_le (by omega : 3 < C.card) (mi y hy F fs fb))
    _ ≤ _ := by simp only [sum_const, smul_eq_mul]; omega

lemma countUpper (g : Grid L T) (u : A ⊆ T) (d : B ⊆ T) (dis : ∀ y ∈ B, y ∉ A)
    (low : ∀ x ∈ A, (nb (edge L) A x).card ≤ 2)
    (bad : ∀ y ∈ B, ¬ Paint (edge L) 2 (near L A y)) :
    (∑ y ∈ B, (near L A y).card) ≤ 6 * A.card := by
  classical
  have pick (y) (hy : y ∈ B) : ∃ C ⊆ near L A y, Core (edge L) C ∧
      ∀ F ⊆ near L A y, ¬ Paint (edge L) 2 F → C.card ≤ F.card := by
    let M := near L A y
    obtain ⟨C, hc, mi⟩ := exists_min_image (M.powerset.filter (fun F => ¬ Paint (edge L) 2 F))
      card ⟨M, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, bad y hy⟩⟩
    obtain ⟨p, n⟩ := mem_filter.mp hc
    have sub := mem_powerset.mp p
    have le (F) (fs : F ⊆ M) (fb : ¬ Paint (edge L) 2 F) :=
      mi F (mem_filter.mpr ⟨mem_powerset.mpr fs, fb⟩)
    refine ⟨C, sub, ⟨n, ?_⟩, le⟩
    intro F h
    by_contra nf
    exact (card_lt_card h).not_ge (le F (h.1.trans sub) nf)
  choose! f sub core mi using pick
  let S := B.image f
  have info (C) (hc : C ∈ S) : C ⊆ A ∧ Core (edge L) C := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    exact ⟨(sub y hy).trans (filter_subset _ _), core y hy⟩
  have total : (∑ C ∈ S, C.card) ≤ A.card := by
    have dj : (S : Set (Finset (Pt k))).PairwiseDisjoint id := by
      intro C hc Q hq n
      apply disjoint_left.mpr
      intro x xc xq
      exact n (coresEqual (rev L) low (info C hc).2 (info Q hq).2 (info C hc).1
        (info Q hq).1 xc xq)
    have eq : (S.biUnion id).card = ∑ C ∈ S, C.card := card_biUnion dj
    rw [← eq]
    apply card_le_card
    intro x hx
    obtain ⟨C, hc, m⟩ := mem_biUnion.mp hx
    exact (info C hc).1 m
  calc
    _ = ∑ C ∈ S, ∑ y ∈ B with f y = C, (near L A y).card :=
      (sum_fiberwise_of_maps_to (s := B) (t := S) (g := f)
        (fun _ h => mem_image_of_mem f h) (fun y => (near L A y).card)).symm
    _ ≤ ∑ C ∈ S, 6 * C.card := by
      refine sum_le_sum fun C hc => charge (B := B.filter fun y => f y = C) g u
        ((filter_subset _ _).trans d)
        (fun y h => dis y (mem_filter.mp h).1) low (info C hc).1 (info C hc).2 ?_ ?_
      · intro y hy
        obtain ⟨m, rfl⟩ := mem_filter.mp hy
        exact sub y m
      · intro y hy
        obtain ⟨m, rfl⟩ := mem_filter.mp hy
        exact mi y m
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ total

lemma counting (g : Grid L T) (u : A ⊆ T) (d : B ⊆ T) (dis : ∀ y ∈ B, y ∉ A)
    (ne : B.Nonempty) (cover : ∀ x ∈ A, nb (edge L) T x ⊆ nb (edge L) A x ∪ near L B x)
    (low : ∀ x ∈ A, (nb (edge L) A x).card ≤ 2)
    (bad : ∀ y ∈ B, ¬ Paint (edge L) 2 (near L A y)) : False := by
  have up := countUpper g u d dis low bad
  have lower : A.card * 7 ≤ ∑ y ∈ B, (near L A y).card := by
    calc
      _ = ∑ _x ∈ A, 7 := by simp
      _ ≤ ∑ x ∈ A, (near L B x).card := by
        apply sum_le_sum
        intro x hx
        have l := (card_le_card (cover x hx)).trans (card_union_le _ _)
        rw [g.degree x (u hx)] at l
        have := low x hx
        omega
      _ = ∑ y ∈ B, (A.filter fun x => edge L x y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) (edge L)
      _ = _ := by
        apply sum_congr rfl
        intro y _
        unfold near
        exact congrArg card (filter_congr fun _ _ => ⟨fun h => rev L h, fun h => rev L h⟩)
  have zero : A = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨y, hy⟩ := ne
  apply bad y hy
  rw [zero, near, filter_empty]
  exact paintEmpty _ 2

abbrev Color (k : ℕ) := Pt k → Fin 6

def pal (L : Lab k) (T : Finset (Pt k)) (v : Pt k) (c : Color k) :=
  univ.filter fun a => ((nb (edge L) T v).filter fun w => c w = a).card = 1

def Exposed (L : Lab k) (T : Finset (Pt k)) (v : Pt k) (c : Color k) (C : Finset (Pt k)) :=
  v ∈ C ∧ Four L T C ∧
    (∀ x ∈ C, ∀ y ∈ T, y ∉ C → edge L x y → c y ∉ pal L T v c) ∧
    (∀ x ∈ C, x = v ∨ c x ∈ pal L T v c) ∧
    (∀ x ∈ C, ∀ a ∉ pal L T v c,
      ((nb (edge L) T x).filter fun z => z ∉ C ∧ c z = a).card = 2)

def Exposure (L : Lab k) (T : Finset (Pt k)) :=
  ∀ v ∈ T, ∀ c : Color k, Good (edge L) (T.erase v) c → ∃ C, Exposed L T v c C

def pool (T : Finset (Pt k)) (v : Pt k) (c : Color k) (S : Finset (Fin 6)) :=
  (T.erase v).filter fun z => c z ∈ S

def outside (T C : Finset (Pt k)) (c : Color k) (S : Finset (Fin 6)) :=
  T.filter fun z => z ∉ C ∧ c z ∈ S

variable {v z : Pt k} {c : Color k} {S : Finset (Fin 6)}

lemma fillSmall (low : ∀ x ∈ A, (nb (edge L) A x).card ≤ 2) (h : B ⊆ A)
    (p : Color k) (hp : Good (edge L) B p) (ps : ∀ x ∈ B, p x ∈ S) (big : 3 ≤ S.card) :
    ∃ f : Color k, Good (edge L) A f ∧ (∀ x ∈ A, f x ∈ S) ∧ ∀ x ∈ B, f x = p x := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases eq : A ⊆ B
    · have ae := Subset.antisymm eq h
      subst A
      exact ⟨p, hp, ps, fun _ _ => rfl⟩
    obtain ⟨x, hx, nx⟩ := (ssubset_iff_of_subset h).mp ⟨h, eq⟩
    have sub : B ⊆ A.erase x := fun u hu =>
      mem_erase.mpr ⟨fun ux => nx (ux ▸ hu), h hu⟩
    obtain ⟨f, hf, fs, fix⟩ := ih _ (erase_ssubset hx)
      (fun u hu => (card_le_card (monoN (E := edge L) (erase_subset x A) u)).trans
        (low u (mem_erase.mp hu).2)) sub
    have lt : ((nb (edge L) A x).image f).card < S.card :=
      lt_of_le_of_lt (card_image_le.trans (low x hx)) (by omega)
    obtain ⟨a, ha, na⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨_, extendColor (rev L) hf a (fun u hu e =>
      na (e.symm ▸ mem_image_of_mem f hu)), ?_, ?_⟩
    · intro u hu
      by_cases ux : u = x
      · rw [if_pos ux]; exact ha
      · rw [if_neg ux]; exact fs u (mem_erase.mpr ⟨ux, hu⟩)
    · intro u hu
      rw [if_neg (mem_erase.mp (sub hu)).1, fix u hu]

lemma recolorOutside (vc : v ∈ C) (hc : Good (edge L) (T.erase v) c)
    (low : ∀ u ∈ outside T C c S, (nb (edge L) (outside T C c S) u).card ≤ 2)
    (ys : c y ∉ S)
    (bip : Paint (edge L) 2 (near L (outside T C c S) y))
    (big : 3 ≤ S.card) (a : Fin 6) (ha : a ∈ S) :
    ∃ f : Color k, Good (edge L) (T \ C) f ∧ f y = a ∧
      ∀ u ∈ T, u ∉ C → (f u ∈ S ↔ c u ∈ S ∨ u = y) ∧ (f u ∉ S → f u = c u) := by
  let U := outside T C c S
  let M := near L U y
  obtain ⟨b, hb, d, hd, bd⟩ := one_lt_card.mp (show 1 < (S.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨p, hp⟩ := bip
  let q (u) := if p u = 0 then b else d
  have hq : Good (edge L) M q := by
    intro u hu w hw uw e
    have n := hp hu hw uw e
    unfold q
    split_ifs with t r
    · exact (n (t.trans r.symm)).elim
    · exact bd
    · exact bd.symm
    · omega
  have qs (u) : q u ∈ S.erase a := by unfold q; split <;> assumption
  obtain ⟨r, hr, rs, rq⟩ := fillSmall (B := M) low (filter_subset _ _) q hq
    (fun u _ => (mem_erase.mp (qs u)).2) big
  have ny : y ∉ U := fun m => ys (mem_filter.mp m).2.2
  let W := insert y U
  let t (u) := if u = y then a else r u
  have ht : Good (edge L) W t := by
    refine extendColor (rev L) (A := W) (x := y) (c := r) ?_ a ?_
    · unfold W
      rw [erase_insert ny]
      exact hr
    · intro u hu
      obtain ⟨m, n, e⟩ := mn.mp hu
      have um : u ∈ M := mem_filter.mpr ⟨(mem_insert.mp m).resolve_left n, e⟩
      rw [rq u um]
      exact (mem_erase.mp (qs u)).1.symm
  have ts (u) (hu : u ∈ W) : t u ∈ S := by
    unfold t
    split
    · exact ha
    · exact rs u ((mem_insert.mp hu).resolve_left (by assumption))
  have old (u) (hu : u ∈ T \ C) (n : u ∉ W) : c u ∉ S := fun m =>
    n (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2, m⟩))
  have er (u) (hu : u ∈ T \ C) : u ∈ T.erase v :=
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu).2 (e.symm ▸ vc), (mem_sdiff.mp hu).1⟩
  refine ⟨fun u => if u ∈ W then t u else c u, ?_, ?_, ?_⟩
  · intro u hu w hw uw e
    change (if u ∈ W then t u else c u) ≠ (if w ∈ W then t w else c w)
    split <;> rename_i l <;> split <;> rename_i m
    · exact ht l m uw e
    · exact fun eq => old w hw m (eq ▸ ts u l)
    · exact fun eq => old u hu l (eq.symm ▸ ts w m)
    · exact hc (er u hu) (er w hw) uw e
  · simp [W, t]
  · intro u hu uc
    have membership : u ∈ W ↔ c u ∈ S ∨ u = y := by simp [W, U, outside, hu, uc, or_comm]
    dsimp only
    by_cases m : u ∈ W
    · rw [if_pos m]
      exact ⟨iff_of_true (ts u m) (membership.mp m), fun n => (n (ts u m)).elim⟩
    · rw [if_neg m]
      exact ⟨iff_of_false (old u (mem_sdiff.mpr ⟨hu, uc⟩) m) (mt membership.mpr m), fun _ => rfl⟩

lemma moveColors (h : Exposed L T v c C) (hc : Good (edge L) (T.erase v) c)
    (xc : x ∈ C) : ∃ b : Color k, Set.InjOn b (C.erase x) ∧
      (∀ u ∈ C.erase x, b u ∈ pal L T v c) ∧ (x = v → b = c) := by
  let f (u : Pt k) := if u = v then x else u
  have m (u) (hu : u ∈ C.erase x) : f u ∈ C.erase v := by
    obtain ⟨n, t⟩ := mem_erase.mp hu
    unfold f
    split
    · subst u; exact mem_erase.mpr ⟨n.symm, xc⟩
    · exact mem_erase.mpr ⟨by assumption, t⟩
  have inj : Set.InjOn c (C.erase v) := by
    intro a ha b hb eq
    obtain ⟨av, ac⟩ := mem_erase.mp ha
    obtain ⟨bv, bc⟩ := mem_erase.mp hb
    by_contra ab
    exact hc (mem_erase.mpr ⟨av, h.2.1.1 ac⟩) (mem_erase.mpr ⟨bv, h.2.1.1 bc⟩) ab
      (h.2.1.2.2 a ac b bc ab) eq
  refine ⟨fun u => c (f u), ?_, ?_, ?_⟩
  · intro u hu w hw eq
    have e := inj (m u hu) (m w hw) eq
    have a := (mem_erase.mp hu).1
    have b := (mem_erase.mp hw).1
    unfold f at e
    split_ifs at e <;> grind
  · intro u hu
    obtain ⟨n, t⟩ := mem_erase.mp (m u hu)
    exact (h.2.2.2.1 _ t).resolve_left n
  · intro eq
    funext u
    unfold f
    split <;> grind

lemma repair (h : Exposed L T v c C) (hc : Good (edge L) (T.erase v) c)
    (low : ∀ u ∈ outside T C c (pal L T v c),
      (nb (edge L) (outside T C c (pal L T v c)) u).card ≤ 2)
    (yc : y ∉ C) (ys : c y ∉ pal L T v c)
    (bip : Paint (edge L) 2 (near L (outside T C c (pal L T v c)) y))
    (xc : x ∈ C) (zc : z ∈ C.erase x) (zy : ¬ edge L z y) :
    ∃ f : Color k, Good (edge L) (T.erase x) f ∧ f y = f z ∧
      Set.InjOn f (C.erase x) ∧ (∀ u ∈ C.erase x, f u ∈ pal L T v c) ∧
      (x = v → ∀ u ∈ C.erase x, f u = c u) ∧
      ∀ u ∈ T, u ∉ C → (f u ∈ pal L T v c ↔ c u ∈ pal L T v c ∨ u = y) ∧
        (f u ∉ pal L T v c → f u = c u) := by
  obtain ⟨b, bi, bs, same⟩ := moveColors h hc xc
  have big : 3 ≤ (pal L T v c).card := by
    have sub : (C.erase x).image b ⊆ pal L T v c := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
      exact bs w hw
    have le := card_le_card sub
    rw [card_image_of_injOn bi, card_erase_of_mem xc, h.2.1.2.1] at le
    exact le
  obtain ⟨d, hd, dy, ds⟩ := recolorOutside h.1 hc low ys bip big (b z) (bs z zc)
  have crossNe (u) (hu : u ∈ C.erase x) (w) (hw : w ∈ T) (wc : w ∉ C)
      (e : edge L u w) : b u ≠ d w := by
    intro eq
    have ws : d w ∈ pal L T v c := eq ▸ bs u hu
    have wy := ((ds w hw wc).1.mp ws).resolve_left (h.2.2.1 u (mem_erase.mp hu).2 w hw wc e)
    subst w
    have uz := bi hu zc (eq.trans dy)
    exact zy (uz ▸ e)
  refine ⟨fun u => if u ∈ C then b u else d u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw uw e
    obtain ⟨ux, ut⟩ := mem_erase.mp hu
    obtain ⟨wx, wt⟩ := mem_erase.mp hw
    change (if u ∈ C then b u else d u) ≠ (if w ∈ C then b w else d w)
    split <;> rename_i l <;> split <;> rename_i r
    · exact fun eq => uw (bi (mem_erase.mpr ⟨ux, l⟩) (mem_erase.mpr ⟨wx, r⟩) eq)
    · exact crossNe u (mem_erase.mpr ⟨ux, l⟩) w wt r e
    · exact (crossNe w (mem_erase.mpr ⟨wx, r⟩) u ut l (rev L e)).symm
    · exact hd (mem_sdiff.mpr ⟨ut, l⟩) (mem_sdiff.mpr ⟨wt, r⟩) uw e
  · simpa only [if_neg yc, if_pos (mem_erase.mp zc).2] using dy
  · intro u hu w hw eq
    simp only [if_pos (mem_erase.mp hu).2, if_pos (mem_erase.mp hw).2] at eq
    exact bi hu hw eq
  · intro u hu
    simpa only [if_pos (mem_erase.mp hu).2] using bs u hu
  · intro xv u hu
    simp only [if_pos (mem_erase.mp hu).2, same xv]
  · intro u hu uc
    simpa only [if_neg uc] using ds u hu uc

lemma forcedTriangle (g : Grid L T) (ex : Exposure L T)
    (h : Exposed L T v c C) (xc : x ∈ C) (zc : z ∈ C.erase x)
    (yt : y ∈ T) (yc : y ∉ C) (xy : edge L x y)
    (f : Color k) (hf : Good (edge L) (T.erase x) f) (fy : f y = f z)
    (inj : Set.InjOn f (C.erase x)) (fs : ∀ u ∈ C.erase x, f u ∈ pal L T v c)
    (out : ∀ u ∈ T, u ∉ C → (f u ∈ pal L T v c ↔ c u ∈ pal L T v c ∨ u = y) ∧
      (f u ∉ pal L T v c → f u = c u)) : False := by
  obtain ⟨Q, q⟩ := ex x (h.2.1.1 xc) f hf
  have sub : C.erase z ⊆ Q := by
    intro u hu
    obtain ⟨uz, uc⟩ := mem_erase.mp hu
    by_cases ux : u = x
    · exact ux.symm ▸ q.1
    have m := mem_erase.mpr ⟨ux, uc⟩
    have e := h.2.1.2.2 x xc u uc (Ne.symm ux)
    have single : f u ∈ pal L T x f := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, card_eq_one.mpr ⟨u, ?_⟩⟩
      ext w
      rw [mem_singleton, mem_filter, mn]
      constructor
      · rintro ⟨⟨wt, wx, ew⟩, eq⟩
        by_cases wc : w ∈ C
        · exact inj (mem_erase.mpr ⟨wx, wc⟩) m eq
        have ws : f w ∈ pal L T v c := eq.symm ▸ fs u m
        have wy := ((out w wt wc).1.mp ws).resolve_left (h.2.2.1 x xc w wt wc ew)
        subst w
        exact (uz (inj m zc (eq.symm.trans fy))).elim
      · rintro rfl
        exact ⟨⟨h.2.1.1 uc, ux, e⟩, rfl⟩
    by_contra uq
    exact q.2.2.1 x q.1 u (h.2.1.1 uc) uq e single
  have ca : (C.erase z).card = 3 := by rw [card_erase_of_mem (mem_erase.mp zc).2, h.2.1.2.1]
  have eq := triangleEq g h.2.1 q.2.1 ca (erase_subset _ _) sub
  subst Q
  have zs := (q.2.2.2.1 z (mem_erase.mp zc).2).resolve_left (mem_erase.mp zc).1
  exact q.2.2.1 x xc y yt yc xy (fy.symm ▸ zs)

lemma missedPoint (g : Grid L T) (h : Four L T C) (xc : x ∈ C)
    (yt : y ∈ T) (yc : y ∉ C) : ∃ z ∈ C.erase x, ¬ edge L z y := by
  by_contra! all
  have ca : (C.erase x).card = 3 := by rw [card_erase_of_mem xc, h.2.1]
  have sub := erase_subset x C
  have q := addPoint (sub.trans h.1) ca (fun u hu w hw => h.2.2 u (sub hu) w (sub hw))
    yt (fun m => yc (sub m)) (fun z hz => rev L (all z hz))
  have eq := triangleEq g h q ca sub (subset_insert _ _)
  exact yc (eq.symm ▸ mem_insert_self y (C.erase x))

def Optimal (L : Lab k) (T : Finset (Pt k)) (v : Pt k) (c : Color k) :=
  ∀ f : Color k, Good (edge L) (T.erase v) f → pal L T v f = pal L T v c →
    (pool T v f (pal L T v c)).card ≤ (pool T v c (pal L T v c)).card

lemma obstruction (g : Grid L T) (ex : Exposure L T)
    (h : Exposed L T v c C) (hc : Good (edge L) (T.erase v) c) (opt : Optimal L T v c)
    (low : ∀ u ∈ outside T C c (pal L T v c),
      (nb (edge L) (outside T C c (pal L T v c)) u).card ≤ 2)
    (yt : y ∈ T) (yc : y ∉ C) (ys : c y ∉ pal L T v c) :
    ¬ Paint (edge L) 2 (near L (outside T C c (pal L T v c)) y) := by
  intro bip
  by_cases touch : ∃ x ∈ C, edge L x y
  · obtain ⟨x, xc, xy⟩ := touch
    obtain ⟨z, zc, zy⟩ := missedPoint g h.2.1 xc yt yc
    obtain ⟨f, hf, fy, inj, fs, -, out⟩ := repair h hc low yc ys bip xc zc zy
    exact forcedTriangle g ex h xc zc yt yc xy f hf fy inj fs out
  obtain ⟨z, zc, zy⟩ := missedPoint g h.2.1 h.1 yt yc
  obtain ⟨f, hf, -, -, -, fix, out⟩ := repair h hc low yc ys bip h.1 zc zy
  have same (u) (hu : u ∈ nb (edge L) T v) : f u = c u := by
    obtain ⟨ut, uv, e⟩ := mn.mp hu
    by_cases uc : u ∈ C
    · exact fix rfl u (mem_erase.mpr ⟨uv, uc⟩)
    apply (out u ut uc).2
    intro m
    have uy := ((out u ut uc).1.mp m).resolve_left (h.2.2.1 v h.1 u ut uc e)
    exact touch ⟨v, h.1, uy ▸ e⟩
  have pe : pal L T v f = pal L T v c := by
    unfold pal
    apply filter_congr
    intro a _
    have eq : ((nb (edge L) T v).filter fun u => f u = a) =
        (nb (edge L) T v).filter fun u => c u = a :=
      filter_congr (fun u hu => by rw [same u hu])
    rw [eq]
  apply (opt f hf pe).not_gt
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨m, p⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨m, ?_⟩
    by_cases uc : u ∈ C
    · rw [fix rfl u (mem_erase.mpr ⟨(mem_erase.mp m).1, uc⟩)]
      exact p
    exact (out u (mem_erase.mp m).2 uc).1.mpr (.inl p)
  · intro sub
    have m : y ∈ T.erase v := mem_erase.mpr ⟨fun e => yc (e.symm ▸ h.1), yt⟩
    exact ys (mem_filter.mp (sub (mem_filter.mpr ⟨m, (out y yt yc).1.mpr (.inr rfl)⟩))).2

lemma high (g : Grid L T) (ex : Exposure L T) (hv : v ∈ T)
    (hc : Good (edge L) (T.erase v) c) :
    ∃ f C, Good (edge L) (T.erase v) f ∧ Exposed L T v f C ∧ pal L T v f = pal L T v c ∧
      ∃ p ∈ T, p ∉ C ∧ f p ∈ pal L T v f ∧
        3 ≤ ((nb (edge L) T p).filter fun z => z ∉ C ∧ f z ∈ pal L T v f).card := by
  classical
  let S := pal L T v c
  let F := univ.filter fun f : Color k => Good (edge L) (T.erase v) f ∧ pal L T v f = S
  obtain ⟨f, hf, best⟩ := exists_max_image F (fun f => (pool T v f S).card)
    ⟨c, mem_filter.mpr ⟨mem_univ _, hc, rfl⟩⟩
  obtain ⟨-, good, eq⟩ := mem_filter.mp hf
  have opt : Optimal L T v f := by
    intro b hb be
    rw [eq]
    exact best b (mem_filter.mpr ⟨mem_univ _, hb, be.trans eq⟩)
  obtain ⟨C, h⟩ := ex v hv f good
  refine ⟨f, C, good, h, eq, ?_⟩
  let U := outside T C f (pal L T v f)
  let D := T.filter fun y => y ∉ C ∧ f y ∉ pal L T v f
  by_contra! no
  have low (p) (hp : p ∈ U) : (nb (edge L) U p).card ≤ 2 := by
    obtain ⟨pt, pc, ps⟩ := mem_filter.mp hp
    have lt := no p pt pc ps
    refine le_trans ?_ (Nat.le_of_lt_succ lt)
    apply card_le_card
    intro u hu
    obtain ⟨m, n, e⟩ := mn.mp hu
    exact mem_filter.mpr ⟨mn.mpr ⟨(mem_filter.mp m).1, n, e⟩, (mem_filter.mp m).2⟩
  have ne : D.Nonempty := by
    obtain ⟨y, hy, yc⟩ := exists_mem_notMem_of_card_lt_card
      (show C.card < (nb (edge L) T v).card by rw [h.2.1.2.1, g.degree v hv]; decide)
    obtain ⟨yt, -, e⟩ := mn.mp hy
    exact ⟨y, mem_filter.mpr ⟨yt, yc, h.2.2.1 v h.1 y yt yc e⟩⟩
  refine counting g (A := U) (B := D) (filter_subset _ _) (filter_subset _ _)
    (fun _ m n => (mem_filter.mp m).2.2 (mem_filter.mp n).2.2) ne ?_ low ?_
  · intro p hp y hy
    obtain ⟨pt, pc, ps⟩ := mem_filter.mp hp
    obtain ⟨yt, yp, e⟩ := mn.mp hy
    have yc : y ∉ C := fun m => h.2.2.1 y m p pt pc (rev L e) ps
    by_cases ys : f y ∈ pal L T v f
    · exact mem_union_left _ (mn.mpr ⟨mem_filter.mpr ⟨yt, yc, ys⟩, yp, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨yt, yc, ys⟩, e⟩)
  · intro y hy
    obtain ⟨yt, yc, ys⟩ := mem_filter.mp hy
    exact obstruction g ex h good opt low yt yc ys

-- Every used coordinate class is full. The following version only needs
-- the degree and the sizes of the ambient coordinate classes.
lemma fullLine (g : Grid L T) (hx : x ∈ T) (i : Fin 3) : line L i (L i x) ⊆ T := by
  let F (j : Fin 3) := (line L j (L j x)).erase x
  have sz (j) : (F j).card = 3 := by
    unfold F
    rw [card_erase_of_mem (ml.mpr rfl), g.size]
  have sub : nb (edge L) T x ⊆ univ.biUnion F := by
    intro z hz
    obtain ⟨-, zx, j, e⟩ := mn.mp hz
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_erase.mpr ⟨zx, ml.mpr e.symm⟩⟩
  have eq := eq_of_subset_of_card_le sub (card_biUnion_le.trans (by
    rw [g.degree x hx]
    simp [sz]))
  intro z hz
  by_cases zx : z = x
  · exact zx.symm ▸ hx
  have m : z ∈ univ.biUnion F :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr ⟨zx, hz⟩⟩
  rw [← eq] at m
  exact (mn.mp m).1

abbrev Blocks (L : Lab k) (T : Finset (Pt k)) := {C : Finset (Pt k) // Four L T C ∧ ¬ Row L C}

def Partition (L : Lab k) (T : Finset (Pt k)) :=
  (∀ x ∈ T, ∃ B : Blocks L T, x ∈ B.val) ∧
  ∀ (B D : Blocks L T) (x), x ∈ B.val → x ∈ D.val → B = D

def Separate (L : Lab k) (T : Finset (Pt k)) :=
  ∀ v ∈ T, ∀ c : Color k, Good (edge L) (T.erase v) c → ∀ C Q, Exposed L T v c C →
    Four L T Q → C ≠ Q →
      (Row L C → (C ∩ Q).card ≤ 1) ∧ (¬ Row L C → ¬ Row L Q → C ∩ Q ≠ {v})

lemma twoInBlock (g : Grid L T) (B : Blocks L T) (hx : x ∈ B.val) (i : Fin 3) :
    (B.val.filter fun z => L i z = L i x).card = 2 := by
  have bound := thin g B.property.1 B.property.2 i (L i x)
  have le : (B.val.filter fun z => ¬ L i z = L i x).card ≤ 2 := by
    apply atMostTwo (L := L) (x := x) i
    · intro z hz
      obtain ⟨m, n⟩ := mem_filter.mp hz
      exact B.property.1.2.2 x hx z m (fun e => n (congrArg (L i) e.symm))
    · exact fun _ hz eq => (mem_filter.mp hz).2 eq.symm
    · intro j _ z hz w hw ez ew
      let M := B.val.filter fun u => L j u = L j x
      have b : M.card ≤ 2 := thin g B.property.1 B.property.2 j _
      have one : (M.erase x).card ≤ 1 := by
        rw [card_erase_of_mem (show x ∈ M from mem_filter.mpr ⟨hx, rfl⟩)]
        omega
      have mem (u) (hu : u ∈ B.val.filter fun t => ¬ L i t = L i x) (e : L j x = L j u) :
          u ∈ M.erase x := mem_erase.mpr ⟨fun ux => (mem_filter.mp hu).2 (congrArg (L i) ux),
            mem_filter.mpr ⟨(mem_filter.mp hu).1, e.symm⟩⟩
      exact card_le_one.mp one z (mem z hz ez) w (mem w hw ew)
  have cnt := B.val.card_filter_add_card_filter_not (fun z => L i z = L i x)
  rw [B.property.1.2.1] at cnt
  omega

lemma partitionOf (g : Grid L T) (ex : Exposure L T)
    (hp : ∀ v ∈ T, ∃ c : Color k, Good (edge L) (T.erase v) c)
    (sep : Separate L T) (all : ∀ v ∈ T, ∃ Q, Four L T Q ∧ v ∈ Q ∧ ¬ Row L Q) :
    Partition L T := by
  have cover (v) (hv : v ∈ T) : ∃ B : Blocks L T, v ∈ B.val := by
    obtain ⟨Q, q, vq, n⟩ := all v hv
    exact ⟨⟨Q, q, n⟩, vq⟩
  refine ⟨cover, ?_⟩
  intro B D v vb vd
  have hv := B.property.1.1 vb
  obtain ⟨c, hc⟩ := hp v hv
  obtain ⟨C, h⟩ := ex v hv c hc
  have nc : ¬ Row L C := by
    rintro ⟨i, a, f⟩
    have eq : C = line L i a := eq_of_subset_of_card_le (fun z hz => ml.mpr (f z hz))
      (le_of_eq ((g.size i a).trans h.2.1.2.1.symm))
    have n : C ≠ B.val := fun e => B.property.2 (e ▸ (show Row L C from ⟨i, a, f⟩))
    have le := (sep v hv c hc C B.val h B.property.1 n).1 ⟨i, a, f⟩
    have m := twoInBlock g B vb i
    have sub : (B.val.filter fun z => L i z = L i v) ⊆ C ∩ B.val := by
      intro z hz
      obtain ⟨zb, e⟩ := mem_filter.mp hz
      rw [eq]
      exact mem_inter.mpr ⟨ml.mpr (e.trans (f v h.1)), zb⟩
    have l := (card_le_card sub).trans le
    omega
  have unique (Q : Blocks L T) (vq : v ∈ Q.val) : C = Q.val := by
    by_contra ne
    have no := (sep v hv c hc C Q.val h Q.property.1 ne).2 nc Q.property.2
    apply no
    ext u
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨uc, uq⟩
      by_contra uv
      exact ne (fourEq g h.2.1 Q.property.1 nc Q.property.2 uc h.1 uq vq uv)
    · rintro rfl
      exact ⟨h.1, vq⟩
  exact Subtype.ext ((unique B vb).symm.trans (unique D vd))

lemma matching (g : Grid L T) (p : Partition L T) :
    ∃ f : Blocks L T → Fin k, Function.Injective f ∧
      (∀ B, f B ∈ B.val.image (L 0)) ∧ ∀ x ∈ T, ∃ B, f B = L 0 x := by
  classical
  let t (B : Blocks L T) := B.val.image (L 0)
  let points (s : Finset (Blocks L T)) := s.biUnion (fun B => B.val)
  have cnt (s : Finset (Blocks L T)) : (points s).card = s.card * 4 := by
    have dj : (s : Set (Blocks L T)).PairwiseDisjoint (fun B => B.val) := by
      intro B _ D _ n
      exact disjoint_left.mpr fun x hx hy => n (p.2 B D x hx hy)
    rw [show (points s).card = ∑ B ∈ s, B.val.card from card_biUnion dj]
    calc
      _ = ∑ _B ∈ s, 4 := sum_congr rfl fun B _ => B.property.1.2.1
      _ = _ := by simp
  have hall (s : Finset (Blocks L T)) : s.card ≤ (s.biUnion t).card := by
    have sub : points s ⊆ (s.biUnion t).biUnion (line L 0) := by
      intro x hx
      obtain ⟨B, hb, xb⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨L 0 x, mem_biUnion.mpr ⟨B, hb, mem_image_of_mem _ xb⟩, ml.mpr rfl⟩
    have le := (card_le_card sub).trans card_biUnion_le
    rw [cnt] at le
    simp only [g.size, sum_const, smul_eq_mul] at le
    omega
  obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f, inj, good, ?_⟩
  have all : points univ = T := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, -, m⟩ := mem_biUnion.mp hx
      exact B.property.1.1 m
    · intro hx
      obtain ⟨B, m⟩ := p.1 x hx
      exact mem_biUnion.mpr ⟨B, mem_univ _, m⟩
  have size : T.card = (T.image (L 0)).card * 4 := by
    calc
      _ = ∑ a ∈ T.image (L 0), (T.filter fun z => L 0 z = a).card :=
        card_eq_sum_card_image _ _
      _ = ∑ _a ∈ T.image (L 0), 4 := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        have eq : (T.filter fun z => L 0 z = L 0 x) = line L 0 (L 0 x) := by
          ext z
          rw [mem_filter, ml]
          exact ⟨And.right, fun e => ⟨fullLine g hx 0 (ml.mpr e), e⟩⟩
        rw [eq, g.size]
      _ = _ := by simp
  have eq : univ.image f = T.image (L 0) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨B, -, rfl⟩ := mem_image.mp ha
      obtain ⟨x, hx, eq⟩ := mem_image.mp (good B)
      exact mem_image.mpr ⟨x, B.property.1.1 hx, eq⟩
    · rw [card_image_of_injective _ inj]
      have h := cnt univ
      rw [all, size] at h
      omega
  intro x hx
  have m : L 0 x ∈ univ.image f := by rw [eq]; exact mem_image_of_mem _ hx
  obtain ⟨B, -, e⟩ := mem_image.mp m
  exact ⟨B, e⟩

def Chosen (f : Blocks L T → Fin k) (x : Pt k) :=
  ∃ B : Blocks L T, x ∈ B.val ∧ L 0 x = f B

lemma chosenIff (p : Partition L T) (f : Blocks L T → Fin k)
    (B : Blocks L T) (xb : x ∈ B.val) : Chosen f x ↔ L 0 x = f B := by
  constructor
  · rintro ⟨D, xd, eq⟩
    rw [← p.2 D B x xd xb]
    exact eq
  exact fun h => ⟨B, xb, h⟩

lemma blockSplit (g : Grid L T) (p : Partition L T) (f : Blocks L T → Fin k)
    (good : ∀ B, f B ∈ B.val.image (L 0)) (B : Blocks L T) :
    ∃ M ⊆ B.val, M.card = 2 ∧ ∀ x ∈ B.val, (x ∈ M ↔ Chosen f x) := by
  obtain ⟨w, hw, ew⟩ := mem_image.mp (good B)
  refine ⟨B.val.filter fun u => L 0 u = L 0 w, filter_subset _ _, twoInBlock g B hw 0, ?_⟩
  intro x hx
  rw [mem_filter, ew, chosenIff p f B hx]
  exact and_iff_right hx

lemma rowSplit (g : Grid L T) (p : Partition L T) (f : Blocks L T → Fin k)
    (inj : Function.Injective f) (good : ∀ B, f B ∈ B.val.image (L 0))
    (onto : ∀ x ∈ T, ∃ B, f B = L 0 x) (hx : x ∈ T) (i : Fin 3) :
    ∃ M ⊆ line L i (L i x), M.card = 2 ∧
      ∀ u ∈ line L i (L i x), (u ∈ M ↔ Chosen f u) := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨B, eb⟩ := onto x hx
    obtain ⟨w, hw, ew⟩ := mem_image.mp (good B)
    have sz := twoInBlock g B hw 0
    rw [ew, eb] at sz
    refine ⟨B.val.filter fun z => L 0 z = L 0 x, fun _ m => ml.mpr (mem_filter.mp m).2, sz, ?_⟩
    intro u hu
    constructor
    · intro m
      exact ⟨B, (mem_filter.mp m).1, (ml.mp hu).trans eb.symm⟩
    · rintro ⟨D, ud, e⟩
      have eq : D = B := inj (e.symm.trans ((ml.mp hu).trans eb.symm))
      exact mem_filter.mpr ⟨eq ▸ ud, ml.mp hu⟩
  classical
  let R := line L i (L i x)
  let M := R.filter (Chosen f)
  have balance (u) (hu : u ∈ R) : ∃ w ∈ R, (∀ D : Blocks L T, w ∈ D.val → u ∈ D.val) ∧ (Chosen f w ↔ ¬ Chosen f u) := by
    obtain ⟨B, ub⟩ := p.1 u (fullLine g hx i hu)
    let F := B.val.filter fun z => L i z = L i u
    have sz : F.card = 2 := twoInBlock g B ub i
    have m : u ∈ F := mem_filter.mpr ⟨ub, rfl⟩
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (F.erase u).card by
      rw [card_erase_of_mem m, sz]; decide)
    obtain ⟨wu, wf⟩ := mem_erase.mp hw
    obtain ⟨wb, e⟩ := mem_filter.mp wf
    refine ⟨w, ml.mpr (e.trans (ml.mp hu)), fun D wd => p.2 B D w wb wd ▸ ub, ?_⟩
    have ne : L 0 w ≠ L 0 u := fun h => hi (g.unique w (B.property.1.1 wb) u wu i 0 e h)
    rw [chosenIff p f B wb, chosenIff p f B ub]
    constructor
    · exact fun a b => ne (a.trans b.symm)
    intro n
    obtain ⟨D, ds, dc, de⟩ := blockSplit g p f good B
    have eq : B.val \ D = B.val.filter fun z => L 0 z = L 0 u := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨zb, ez⟩ := mem_filter.mp hz
        exact mem_sdiff.mpr ⟨zb, fun t => n (ez.symm.trans
          ((chosenIff p f B zb).mp ((de z zb).mp t)))⟩
      · exact le_of_eq (by rw [card_sdiff_of_subset ds, B.property.1.2.1, dc, twoInBlock g B ub 0])
    by_contra nw
    have wd : w ∉ D := fun t => nw ((chosenIff p f B wb).mp ((de w wb).mp t))
    have wm : w ∈ B.val \ D := mem_sdiff.mpr ⟨wb, wd⟩
    rw [eq] at wm
    exact ne (mem_filter.mp wm).2
  have many (P : Pt k → Prop) [DecidablePred P]
      (flip : ∀ u ∈ R, ∃ w ∈ R, (∀ D : Blocks L T, w ∈ D.val → u ∈ D.val) ∧ (P w ↔ ¬ P u)) :
      2 ≤ (R.filter P).card := by
    -- A single opposite point cannot serve two pairs in different blocks.
    by_contra! lt
    have one : (R.filter P).card ≤ 1 := Nat.le_of_lt_succ lt
    have xr : x ∈ R := ml.mpr rfl
    obtain ⟨w, wr, -, ew⟩ := flip x xr
    have hit : ∃ z ∈ R, P z := by
      by_cases a : P x
      · exact ⟨x, xr, a⟩
      · exact ⟨w, wr, ew.mpr a⟩
    obtain ⟨z, zr, pz⟩ := hit
    obtain ⟨D, zd⟩ := p.1 z (fullLine g hx i zr)
    have sub : R ⊆ D.val := by
      intro u hu
      by_cases a : P u
      · have e := card_le_one.mp one u (mem_filter.mpr ⟨hu, a⟩) z (mem_filter.mpr ⟨zr, pz⟩)
        exact e.symm ▸ zd
      obtain ⟨v, vr, link, ev⟩ := flip u hu
      have e := card_le_one.mp one v (mem_filter.mpr ⟨vr, ev.mpr a⟩) z (mem_filter.mpr ⟨zr, pz⟩)
      exact link D (e.symm ▸ zd)
    have eq := eq_of_subset_of_card_le sub (by rw [D.property.1.2.1]; exact (g.size i _).ge)
    apply D.property.2
    refine ⟨i, L i x, ?_⟩
    intro u hu
    rw [← eq] at hu
    exact ml.mp hu
  have a := many (Chosen f) balance
  have b := many (fun u => ¬ Chosen f u) (by
    intro u hu
    obtain ⟨w, hw, n, e⟩ := balance u hu
    exact ⟨w, hw, n, not_congr e⟩)
  have cnt := R.card_filter_add_card_filter_not (Chosen f)
  have size : R.card = 4 := g.size _ _
  refine ⟨M, filter_subset _ _, ?_, fun _ hu => (mem_filter.trans (and_iff_right hu))⟩
  unfold M
  omega

lemma halfBound {P : Pt k → Prop} (ca : C.card = 4)
    (cut : ∃ M ⊆ C, M.card = 2 ∧ ∀ x ∈ C, (x ∈ M ↔ P x))
    (same : ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y) : (A ∩ C).card ≤ 2 := by
  obtain ⟨M, sub, sz, membership⟩ := cut
  by_cases hit : ∃ x ∈ A, P x
  · obtain ⟨x, hx, px⟩ := hit
    rw [← sz]
    apply card_le_card
    intro u hu
    obtain ⟨ua, uc⟩ := mem_inter.mp hu
    exact (membership u uc).mpr ((same x hx u ua).mp px)
  have le : A ∩ C ⊆ C \ M := by
    intro u hu
    obtain ⟨ua, uc⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨uc, fun m => hit ⟨u, ua, (membership u uc).mp m⟩⟩
  apply (card_le_card le).trans
  exact le_of_eq (by rw [card_sdiff_of_subset sub, ca, sz])

lemma halfPaint (g : Grid L T) (p : Partition L T) (f : Blocks L T → Fin k)
    (inj : Function.Injective f) (good : ∀ B, f B ∈ B.val.image (L 0))
    (onto : ∀ x ∈ T, ∃ B, f B = L 0 x) (sub : A ⊆ T)
    (same : ∀ x ∈ A, ∀ y ∈ A, Chosen f x ↔ Chosen f y) : Paint (edge L) 3 A := by
  have bound (x) (hx : x ∈ A) (i) : (A ∩ line L i (L i x)).card ≤ 2 :=
    halfBound (g.size _ _) (rowSplit g p f inj good onto (sub hx) i) same
  apply brooks (rev L)
  · intro x hx
    let F (i) := (A ∩ line L i (L i x)).erase x
    have one (i) : (F i).card ≤ 1 := by
      unfold F
      rw [card_erase_of_mem (mem_inter.mpr ⟨hx, ml.mpr rfl⟩)]
      have := bound x hx i
      omega
    have incl : nb (edge L) A x ⊆ univ.biUnion F := by
      intro z hz
      obtain ⟨za, zx, i, e⟩ := mn.mp hz
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_erase.mpr
        ⟨zx, mem_inter.mpr ⟨za, ml.mpr e.symm⟩⟩⟩
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ ∑ i, (F i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 1 := sum_le_sum fun i _ => one i
      _ = 3 := by simp
  intro C ca sz cl
  have le : C.card ≤ 2 := by
    by_cases row : Row L C
    · obtain ⟨i, a, all⟩ := row
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < C.card)
      refine le_trans ?_ (bound x (ca hx) i)
      exact card_le_card fun z hz => mem_inter.mpr ⟨ca hz, ml.mpr ((all z hz).trans (all x hx).symm)⟩
    let B : Blocks L T := ⟨C, ⟨ca.trans sub, sz, cl⟩, row⟩
    exact (card_le_card (show C ⊆ A ∩ B.val from fun _ m => mem_inter.mpr ⟨ca m, m⟩)).trans
      (halfBound sz (blockSplit g p f good B) same)
  omega

lemma six (g : Grid L T) (p : Partition L T) : Paint (edge L) 6 T := by
  classical
  obtain ⟨f, inj, good, onto⟩ := matching g p
  let A := T.filter (Chosen f)
  let B := T.filter fun x => ¬ Chosen f x
  obtain ⟨c, hc⟩ := halfPaint g p f inj good onto (A := A) (filter_subset _ _)
    (fun _ m _ n => iff_of_true (mem_filter.mp m).2 (mem_filter.mp n).2)
  obtain ⟨d, hd⟩ := halfPaint g p f inj good onto (A := B) (filter_subset _ _)
    (fun _ m _ n => iff_of_false (mem_filter.mp m).2 (mem_filter.mp n).2)
  let lo (a : Fin 3) : Fin 6 := ⟨a.val, by omega⟩
  let hi (a : Fin 3) : Fin 6 := ⟨a.val + 3, by omega⟩
  refine ⟨fun x => if Chosen f x then lo (c x) else hi (d x), ?_⟩
  intro x hx y hy xy e
  change (if Chosen f x then lo (c x) else hi (d x)) ≠
    (if Chosen f y then lo (c y) else hi (d y))
  split <;> rename_i u <;> split <;> rename_i w
  · intro eq
    have val : (c x).val = (c y).val := congrArg (fun t : Fin 6 => t.val) eq
    exact hc (mem_filter.mpr ⟨hx, u⟩) (mem_filter.mpr ⟨hy, w⟩) xy e (Fin.ext val)
  · intro eq
    have val : (c x).val = (d y).val + 3 := congrArg (fun t : Fin 6 => t.val) eq
    omega
  · intro eq
    have val : (d x).val + 3 = (c y).val := congrArg (fun t : Fin 6 => t.val) eq
    omega
  · intro eq
    have val : (d x).val + 3 = (d y).val + 3 := congrArg (fun t : Fin 6 => t.val) eq
    exact hd (mem_filter.mpr ⟨hx, u⟩) (mem_filter.mpr ⟨hy, w⟩) xy e
      (Fin.ext (Nat.add_right_cancel val))

lemma rowVertex (g : Grid L T) (ex : Exposure L T) (ne : T.Nonempty)
    (hp : ∀ v ∈ T, ∃ c : Color k, Good (edge L) (T.erase v) c)
    (sep : Separate L T)
    (rr : ∀ v ∈ T, ∀ c : Color k, Good (edge L) (T.erase v) c → ∀ a,
      ((nb (edge L) T v).filter fun w => c w = a).card = 1 ∨
      ((nb (edge L) T v).filter fun w => c w = a).card = 2) :
    ∃ v ∈ T, ∀ Q, Four L T Q → v ∈ Q → Row L Q := by
  by_contra! all
  obtain ⟨c, hc⟩ := six g (partitionOf g ex hp sep all)
  obtain ⟨v, hv⟩ := ne
  have del : Good (edge L) (T.erase v) c := by
    intro a m b n
    exact hc (mem_erase.mp m).2 (mem_erase.mp n).2
  have h := rr v hv c del (c v)
  have eq : ((nb (edge L) T v).filter fun w => c w = c v) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨m, e⟩ := mem_filter.mp hw
    obtain ⟨wt, wv, vw⟩ := mn.mp m
    exact hc hv wt wv.symm vw e.symm
  rw [eq, card_empty] at h
  omega

end RowProof

open RowProof

theorem OMA.solution : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k L sz _ T
  dsimp only
  intro hd rr ex ne hp sep
  have g : Grid L T := gridOf sz hd
  constructor
  · intro v hv c hc
    exact high (c := c) g ex hv hc
  · exact rowVertex g ex ne hp sep rr
