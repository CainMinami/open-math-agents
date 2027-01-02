import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @jmillertasirio. Reduction and seed: @drdedge.
/- High overlap for the three-common-point seed, directly, without
   dividing the third row into prescribed groups of encodings.

   Charge each external label to the first common point it uses. A
   missing point leaves at most three slots in a matching; internal
   owners and previously charged points consume some of these slots.
   Except when all three points are absent from the remaining rows,
   this forces one fourfold point and a second repeated point in a
   common row. Normalize those two points, then rule out the twelve
   possible next rows by zero sums and small incidence tests.

   In the remaining case, reapply the common-point result to another
   seed pair. A meeting on the fourth row pins a second point in each
   of seven labels, so the meetings must be distinct. Only six fit.

   All finite searches and arithmetic witnesses are verified here by
   the kernel. Neither a precomputed list of matchings nor the result
   of an external solver is assumed. -/

namespace Ferry
open Finset
abbrev I := Fin 6
abbrev C := I × I × I
abbrev Row := I → C
abbrev A := ℝ × ZMod 2
abbrev V := I → A
def Full (r : Row) : Prop :=
  Function.Surjective (fun i => (r i).1) ∧ Function.Surjective (fun i => (r i).2.1) ∧
    Function.Surjective (fun i => (r i).2.2)

def Laws (x y z : V) : Prop :=
  Function.Injective x ∧ Function.Injective y ∧ Function.Injective z

def ZeroAt (x y z : V) (t : C) : Prop := x t.1 + y t.2.1 + z t.2.2 = 0

def sep (t u : C) : Bool :=
  if t.1 == u.1 then t.2.1 != u.2.1 && t.2.2 != u.2.2
  else t.2.1 != u.2.1 || t.2.2 != u.2.2

lemma sep_ok {x y z : V} (h : Laws x y z) {t u : C}
    (ht : ZeroAt x y z t) (hu : ZeroAt x y z u) (hne : t ≠ u) : sep t u = true := by
  have e := ht.trans hu.symm
  unfold sep
  simp only [beq_iff_eq]
  split
  next he =>
    rw [he] at e
    simp only [Bool.and_eq_true, bne_iff_ne]
    constructor
    · intro hy
      rw [hy] at e
      exact hne (Prod.ext he (Prod.ext hy (h.2.2 (add_left_cancel e))))
    · intro hz
      rw [hz] at e
      exact hne (Prod.ext he (Prod.ext (h.2.1 (add_left_cancel (add_right_cancel e))) hz))
  next he =>
    simp only [Bool.or_eq_true, bne_iff_ne]
    by_contra! hc
    rw [hc.1,hc.2] at e
    exact he (h.1 (add_right_cancel (add_right_cancel e)))

def cells : List I := [0,1,2,3,4,5]
lemma mem_cells (i : I) : i ∈ cells := by revert i; decide
lemma inj_surj {f : I → I} (hf : Function.Surjective f) : Function.Injective f :=
  ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,rfl⟩).1

-- A row is a matching. Link says either equal or disjoint in each coordinate.
def Link (a b : C) : Prop :=
  (a.1 = b.1 ∨ a.2.1 = b.2.1 ∨ a.2.2 = b.2.2) → a = b

lemma link_symm {a b : C} (h : Link a b) : Link b a := by
  rintro (h1|h2|h3)
  · exact (h (Or.inl h1.symm)).symm
  · exact (h (Or.inr (Or.inl h2.symm))).symm
  · exact (h (Or.inr (Or.inr h3.symm))).symm

def On (r : Row) (c : C) := ∃ i, r i = c

-- Every one of seven labels meets u. If the point of u determines
-- another point of the label, these meetings are pairwise distinct.
lemma seven_into_six {W : Type} [Fintype W] (H : W → C → Prop) (u : Row)
    (hw : 6 < Fintype.card W) (hit : ∀ w, ∃ i, H w (u i))
    (one : ∀ w z a b, w ≠ z → H w a → H w b → H z a → H z b → a = b)
    (pin : ∀ i, ∃ c, u i ≠ c ∧ ∀ w, H w (u i) → H w c) : False := by
  choose f hf using hit
  have hinj : Function.Injective f := by
    intro w z e
    by_contra hn
    obtain ⟨c,hc,hp⟩ := pin (f w)
    have hz : H z (u (f w)) := e.symm ▸ hf z
    exact hc (one w z _ c hn (hf w) (hp w (hf w)) hz (hp z hz))
  exact (show ¬ Fintype.card W ≤ Fintype.card I by simpa using hw)
    (Fintype.card_le_of_injective f hinj)

end Ferry

namespace Ferry
open Finset
abbrev U := Fin 5
abbrev M := U ⊕ I
abbrev J := Fin 3
abbrev Rows := U → Row
abbrev Sets := M → C → Prop
abbrev own (i : U) : M := Sum.inl i
abbrev out (i : I) : M := Sum.inr i

def Apart (c d : C) : Prop := c.1 ≠ d.1 ∧ c.2.1 ≠ d.2.1 ∧ c.2.2 ≠ d.2.2
instance (c d : C) : Decidable (Apart c d) := by unfold Apart; infer_instance

def Quad (B : Rows) (c : C) := ∃ i, ∀ k, k ≠ i → On (B k) c

structure Facts (B : Rows) (H : Sets) : Prop where
  full : ∀ i, Full (B i)
  sums : ∃ x y z, Laws x y z ∧ ∀ i j, ZeroAt x y z (B i j)
  hit : ∀ i w, w ≠ own i → ∃ j, H w (B i j)
  miss : ∀ i j, ¬ H (own i) (B i j)
  disj : ∀ i j c, H (own i) c → H (own j) c → i = j
  link : ∀ w a b, H w a → H w b → Link a b
  one : ∀ w z a b, w ≠ z → H w a → H w b → H z a → H z b → a = b
  rare : ∀ a b, Quad B a → Quad B b → a = b

variable {B : Rows} {H : Sets}

lemma Facts.notOn (f : Facts B H) {i d} (h : H (own i) d) : ¬ On (B i) d := by
  rintro ⟨j,rfl⟩; exact f.miss i j h

lemma Facts.separate (f : Facts B H) {i j c d} (hc : On (B i) c) (hd : On (B j) d)
    (hne : c ≠ d) : sep c d = true := by
  obtain ⟨x,y,z,h,e⟩ := f.sums
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  exact sep_ok h (e _ _) (e _ _) hne

lemma Link.apart {c d : C} (h : Link c d) (hne : c ≠ d) : Apart c d :=
  ⟨fun e => hne (h (.inl e)), fun e => hne (h (.inr (.inl e))),fun e => hne (h (.inr (.inr e)))⟩

lemma Full.link {r : Row} (h : Full r) {c d} (hc : On r c) (hd : On r d) : Link c d := by
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  rintro (hx|hy|hz)
  · exact congrArg r (inj_surj h.1 hx)
  · exact congrArg r (inj_surj h.2.1 hy)
  · exact congrArg r (inj_surj h.2.2 hz)

-- When c is absent, its coordinates bar three *different* positions.
def room (r : Row) (c : C) : Finset C :=
  (univ.image r).filter (Apart c)

lemma in_room {r : Row} {c d : C} (h : On r d) (hcd : Apart c d) : d ∈ room r c := by
  obtain ⟨i,rfl⟩ := h
  exact mem_filter.mpr ⟨mem_image_of_mem r (mem_univ _),hcd⟩

lemma Facts.slots (f : Facts B H) {p i : U} {c} (hp : On (B p) c) (hc : ¬ On (B i) c) :
    (room (B i) c).card ≤ 3 := by
  obtain ⟨x,hx⟩ := (f.full i).1 c.1
  obtain ⟨y,hy⟩ := (f.full i).2.1 c.2.1
  obtain ⟨z,hz⟩ := (f.full i).2.2 c.2.2
  have hs (l) : sep (B i l) c = true := f.separate ⟨l,rfl⟩ hp (fun h => hc ⟨l,h⟩)
  have sx := hs x
  simp [sep,hx] at sx
  have xy : x ≠ y := fun e => sx.1 (e.symm ▸ hy)
  have xz : x ≠ z := fun e => sx.2 (e.symm ▸ hz)
  have yz : y ≠ z := by
    intro e; subst z
    have sy := hs y
    simp [sep,hy,hz] at sy
  have sub : room (B i) c ⊆ ({x,y,z}ᶜ : Finset I).image (B i) := by
    intro d hd
    obtain ⟨he,hp'⟩ := mem_filter.mp hd
    obtain ⟨l,_,rfl⟩ := mem_image.mp he
    refine mem_image_of_mem _ (mem_compl.mpr ?_)
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact hp'.1 hx.symm
    · exact hp'.2.1 hy.symm
    · exact hp'.2.2 hz.symm
  exact (card_le_card sub).trans (card_image_le.trans (by simp [card_compl,xy,xz,yz,I]))

end Ferry

namespace Ferry
open Finset
variable {B : Rows} {H : Sets} {p r : U} {b : J → U} {d : J → C}

-- d j is the common point assigned to the internal label of row b j.
structure Hub (B : Rows) (H : Sets) (p r : U) (b : J → U) (d : J → C) : Prop where
  diff : p ≠ r
  cover : ∀ k, k = p ∨ k = r ∨ ∃ j, k = b j
  outside : ∀ j, b j ≠ p ∧ b j ≠ r
  ib : Function.Injective b
  id : Function.Injective d
  both : ∀ j, On (B p) (d j) ∧ On (B r) (d j)
  data : ∀ j, H (own (b j)) (d j)
  all : ∀ w, w ≠ own p → w ≠ own r → ∃ j, H w (d j)

lemma hub_exists (f : Facts B H) (hne : p ≠ r) (hb : ∀ k, k = p ∨ k = r ∨ ∃ j, k = b j)
    (ho : ∀ j, b j ≠ p ∧ b j ≠ r) (ib : Function.Injective b)
    {g : J → C} (both : ∀ j, On (B p) (g j) ∧ On (B r) (g j))
    (all : ∀ w, w ≠ own p → w ≠ own r → ∃ j, H w (g j)) :
    ∃ d, Hub B H p r b d ∧ ∀ i, ∃ j, d i = g j := by
  choose u hu using fun j => all (own (b j)) (by simpa [own] using (ho j).1) (by simpa [own] using (ho j).2)
  have hi : Function.Injective (g ∘ u) := by
    intro a c e
    exact ib (f.disj (b a) (b c) _ (hu a) ((show g (u a) = g (u c) from e).symm ▸ hu c))
  have hs := ((Fintype.bijective_iff_injective_and_card u).mpr ⟨fun _ _ h => hi (congrArg g h),rfl⟩).2
  refine ⟨g ∘ u,⟨hne,hb,ho,ib,hi,fun j => both (u j),hu,?_⟩,fun i => ⟨_,rfl⟩⟩
  intro w hp hr
  obtain ⟨j,hj⟩ := all w hp hr
  obtain ⟨k,rfl⟩ := hs j
  exact ⟨k,hj⟩

lemma quota (f : Facts B H) {c} (hp : On (B p) c) {i : U} (hm : ¬ On (B i) c)
    (W : Finset M) (E : Finset C) (hit : ∀ w ∈ W, w ≠ own i ∧ H w c ∧ ∀ e ∈ E, ¬ H w e)
    (incl : E ⊆ room (B i) c) : W.card + E.card ≤ 3 := by
  classical
  choose! u hu using fun w hw => f.hit i w (hit w hw).1
  let t := fun w => B i (u w)
  have he (w) : c ≠ t w := fun h => hm ⟨_,h.symm⟩
  have hle : W.card ≤ (room (B i) c \ E).card := by
    apply card_le_card_of_injOn t
    · intro w hw
      have ha := (f.link _ _ _ (hit w hw).2.1 (hu w hw)).apart (he w)
      exact mem_sdiff.mpr ⟨in_room ⟨_,rfl⟩ ha,fun h => (hit w hw).2.2 _ h (hu w hw)⟩
    · intro w hw z hz eq
      by_contra hn
      exact he w (f.one w z c (t w) hn (hit w hw).2.1 (hu w hw) (hit z hz).2.1 (eq.symm ▸ hu z hz))
  rw [card_sdiff_of_subset incl] at hle
  have he' := card_le_card incl
  have := f.slots hp hm
  omega

-- Assign a label to the first of three points that it contains. Earlier
-- points present on this row are unavailable, as is the internal owner slot.
lemma slot_bound (f : Facts B H) (h : Hub B H p r b d) (i j : J)
    (hm : ¬ On (B (b i)) (d j)) (S : Finset I) (K : Finset J)
    (he : ∀ k ∈ K, On (B (b i)) (d k))
    (hs : ∀ w ∈ S, H (out w) (d j) ∧ ∀ k ∈ K, ¬ H (out w) (d k)) :
    S.card + (if i = j then 0 else 1) + K.card ≤ 3 := by
  let W := S.image out
  let E := K.image d
  have hne (k) (hk : k ∈ K) : j ≠ k := fun e => hm (e.symm ▸ he k hk)
  have sub : E ⊆ room (B (b i)) (d j) := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    exact in_room (he k hk) (((f.full p).link (h.both j).1 (h.both k).1).apart (h.id.ne (hne k hk)))
  have cardW : W.card = S.card := card_image_of_injective _ Sum.inr_injective
  have cardE : E.card = K.card := card_image_of_injective _ h.id
  have wt (w) (hw : w ∈ W) : w ≠ own (b i) ∧ H w (d j) ∧ ∀ e ∈ E, ¬ H w e := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    refine ⟨by simp [own,out],(hs _ hl).1,?_⟩
    intro e hmem
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
    exact (hs _ hl).2 k hk
  rw [← cardW,← cardE]
  split
  · rw [Nat.add_zero]; exact quota f (h.both j).1 hm W E wt sub
  next hji =>
    have hnot : own (b j) ∉ W := by simp [W,own,out]
    rw [← card_insert_of_notMem hnot]
    refine quota f (h.both j).1 hm _ _ ?_ sub
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · refine ⟨by simpa [own] using h.ib.ne (Ne.symm hji),h.data j,?_⟩
      intro e he'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp he'
      exact fun he'' => hne k hk (h.ib (f.disj _ _ _ he'' (h.data k)))
    exact wt w hw
end Ferry

namespace Ferry
open Finset
abbrev Mat := J → J → Bool

def capRow (m : Mat) (j : J) (E : Finset J) (i : J) :=
  if m i j then 6 else 3 - ((if i = j then 0 else 1) + (E.filter (fun k => m i k)).card)

def cap (m : Mat) (j : J) (E : Finset J) :=
  min (capRow m j E 0) (min (capRow m j E 1) (capRow m j E 2))

def possible (m : Mat) (j k l : J) : Prop :=
  6 ≤ cap m j ∅ + cap m k {j} + cap m l {j,k}
instance (m j k l) : Decidable (possible m j k l) := by unfold possible; infer_instance

def two (m : Mat) (j : J) : Prop := ∀ i, i ≠ j → m i j = true
instance (m j) : Decidable (two m j) := by unfold two; infer_instance

def pattern (m : Mat) (a t q : J) : Prop :=
  a ≠ t ∧ a ≠ q ∧ t ≠ q ∧ m a t = true ∧ m a q = true ∧ m t q = true ∧
    ∀ j, m q j = false
instance (m a t q) : Decidable (pattern m a t q) := by unfold pattern; infer_instance

def classified (m : Mat) : Prop := (∀ i j, m i j = false) ∨ ∃ a t q, pattern m a t q
instance (m) : Decidable (classified m) := by unfold classified; infer_instance

def covers (m : Mat) : Prop :=
    (∀ j k, two m j → two m k → j = k) →
    (∀ j k l, j ≠ k → j ≠ l → k ≠ l → possible m j k l) → classified m
instance (m) : Decidable (covers m) := by unfold covers; infer_instance

def build (a b c d e f : Bool) : Mat := ![![false,a,b],![c,false,d],![e,f,false]]

-- Check all six off-diagonal entries, in all six orders of charging.
set_option maxHeartbeats 2500000 in
lemma all_covered : ∀ a b c d e f, covers (build a b c d e f) := by decide +kernel

lemma classify (m : Mat) (hd : ∀ i, m i i = false) : covers m := by
  have e : m = build (m 0 1) (m 0 2) (m 1 0) (m 1 2) (m 2 0) (m 2 1) := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hd _
  rw [e]
  exact all_covered _ _ _ _ _ _

variable {B : Rows} {H : Sets} {p r : U} {b : J → U} {d : J → C}

lemma count_bound (f : Facts B H) (h : Hub B H p r b d) {m : Mat}
    (hm : ∀ i j, m i j = true ↔ On (B (b i)) (d j)) (S : Finset I) (j : J) (E : Finset J)
    (hs : ∀ w ∈ S, H (out w) (d j) ∧ ∀ k ∈ E, ¬ H (out w) (d k)) : S.card ≤ cap m j E := by
  have hc (i : J) : S.card ≤ capRow m j E i := by
    unfold capRow
    split
    · exact (card_le_univ S).trans (by decide)
    next h0 =>
      have hl := slot_bound f h i j (mt (hm i j).mpr h0) S (E.filter (fun k => m i k))
        (fun k hk => (hm i k).mp (mem_filter.mp hk).2)
        (fun w hw => ⟨(hs w hw).1,fun k hk => (hs w hw).2 k (mem_filter.mp hk).1⟩)
      omega
  exact le_min (hc 0) (le_min (hc 1) (hc 2))

lemma matrix_ok (f : Facts B H) (h : Hub B H p r b d) {m : Mat}
    (hm : ∀ i j, m i j = true ↔ On (B (b i)) (d j)) : classified m := by
  classical
  apply classify m
  · intro j
    exact Bool.eq_false_iff.mpr (mt (hm j j).mp (f.notOn (h.data j)))
  · have four (j) (hj : two m j) : Quad B (d j) := by
      refine ⟨b j,fun i hi => ?_⟩
      rcases h.cover i with rfl | rfl | ⟨k,rfl⟩
      · exact (h.both j).1
      · exact (h.both j).2
      · exact (hm k j).mp (hj k (fun he => hi (congrArg b he)))
    exact fun j k hj hk => h.id (f.rare _ _ (four j hj) (four k hk))
  intro j k l jk jl kl
  let P := fun u w => H (out w) (d u)
  let A := univ.filter (P j)
  let B' := univ.filter (fun w => ¬ P j w)
  have aa := count_bound f h hm A j ∅ (fun _ hw => ⟨(mem_filter.mp hw).2, by simp⟩)
  have bb := count_bound f h hm (B'.filter (P k)) k {j} (by
    intro w hw
    obtain ⟨h1,h2⟩ := mem_filter.mp hw
    exact ⟨h2,by simpa using (mem_filter.mp h1).2⟩)
  have cc := count_bound f h hm (B'.filter (fun w => ¬ P k w)) l {j,k} (by
    intro w hw
    obtain ⟨h1,hk⟩ := mem_filter.mp hw
    have hj := (mem_filter.mp h1).2
    obtain ⟨u,hu⟩ := h.all (out w) (by simp [own,out]) (by simp [own,out])
    have eqs : ∀ i j k l : J, j ≠ k → j ≠ l → k ≠ l → i = j ∨ i = k ∨ i = l := by decide
    rcases eqs u j k l jk jl kl with rfl | rfl | rfl
    · exact False.elim (hj hu)
    · exact False.elim (hk hu)
    · exact ⟨hu,by simpa [P] using And.intro hj hk⟩)
  have u : A.card + B'.card = 6 := (card_filter_add_card_filter_not (P j)).trans (card_fin 6)
  have v := card_filter_add_card_filter_not (s := B') (P k)
  unfold possible
  omega
end Ferry

namespace Ferry
open Finset
abbrev Line := List C

def Is (r : Row) (L : Line) : Prop := ∀ c, On r c ↔ c ∈ L

def compat (t u : C) := t == u || sep t u

-- List all perfect matchings satisfying individual conditions on their points.
def extend (P : C → Bool) (ys zs : List I) : List I → List Line
  | [] => [[]]
  | i :: is => ys.flatMap fun j => zs.flatMap fun k =>
      if P (i,j,k) then
        (extend P (ys.erase j) (zs.erase k) is).map ((i,j,k) :: ·)
      else []

lemma extend_complete (P : C → Bool) (p q : I → I)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hl : ∀ i, P (i,p i,q i) = true)
    (is ys zs : List I) (hn : is.Nodup) (hy : ∀ i ∈ is, p i ∈ ys) (hz : ∀ i ∈ is, q i ∈ zs) :
    (is.map fun i => (i,p i,q i)) ∈ extend P ys zs is := by
  induction is generalizing ys zs with
  | nil => simp [extend]
  | cons i is ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, extend, List.mem_flatMap]
    refine ⟨p i, hy i (by simp), q i, hz i (by simp), ?_⟩
    rw [if_pos (hl i)]
    apply List.mem_map.mpr
    refine ⟨_,ih _ _ hn ?_ ?_,rfl⟩
    · intro j hj
      exact (List.mem_erase_of_ne (hp.ne fun (e : j = i) => hne (e ▸ hj))).mpr (hy j (by simp [hj]))
    · intro j hj
      exact (List.mem_erase_of_ne (hq.ne fun (e : j = i) => hne (e ▸ hj))).mpr (hz j (by simp [hj]))

def rows (P : C → Bool) := extend P cells cells cells

lemma enum {P : C → Bool} {r : Row} (hr : Full r) (ht : ∀ t, On r t → P t = true) :
    ∃ a ∈ rows P, Is r a := by
  let e := Equiv.ofBijective (fun i => (r i).1) ⟨inj_surj hr.1,hr.1⟩
  let p := fun i => (r (e.symm i)).2.1
  let q := fun i => (r (e.symm i)).2.2
  have eq (i) : r (e.symm i) = (i,p i,q i) := Prod.ext (e.apply_symm_apply i) rfl
  refine ⟨_, extend_complete P p q ((inj_surj hr.2.1).comp e.symm.injective)
    ((inj_surj hr.2.2).comp e.symm.injective) (fun i => ht _ ⟨_,eq i⟩) cells cells cells
    (by decide) (fun i _ => mem_cells _) (fun i _ => mem_cells _), ?_⟩
  intro c
  constructor
  · rintro ⟨j,rfl⟩
    exact List.mem_map.mpr ⟨e j,mem_cells _,(eq _).symm.trans (congrArg r (e.symm_apply_apply j))⟩
  · intro hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨_,eq i⟩

variable {B : Rows} {H : Sets} {i : U}

def Known (B : Rows) (L : Line) := ∀ c ∈ L, ∃ i, On (B i) c
lemma Is.known {L : Line} (h : Is (B i) L) : Known B L := fun c hc => ⟨_,(h c).mpr hc⟩
lemma Known.add {L K} (h : Known B L) (k : Known B K) : Known B (L ++ K) := by
  intro c hc; exact (List.mem_append.mp hc).elim (h c) (k c)
lemma Facts.fit (f : Facts B H) {L : Line} (k : Known B L) {c} (hc : On (B i) c) :
    L.all (compat c) = true := by
  refine List.all_eq_true.mpr fun v hv => ?_
  obtain ⟨_,h⟩ := k _ hv
  by_cases he : c = v
  · simp [compat,he]
  simp [compat,f.separate hc h he]

lemma Is.force {r : Row} {L : Line} (hr : Full r) (h : Is r L) {c u}
    (hc : On r c) (hu : u ∈ L) : Link c u := hr.link hc ((h _).mpr hu)

-- Completing the row from just the six prescribed points.
lemma exactLine {r : Row} (h : Full r) {L : Line} (ha : ∀ t ∈ L, On r t)
    (hb : ∀ i, ∃ t ∈ L, t.1 = i) : Is r L := by
  refine fun c => ⟨fun hc => ?_,ha c⟩
  obtain ⟨u,hu,e⟩ := hb c.1
  rwa [← h.link (ha u hu) hc (Or.inl e)]

end Ferry

namespace Ferry
open Finset

/- Arithmetic certificates. The six-bit digits of w, minus 32, are
   signed multipliers on successive zero sums. Recompute each of the
   eighteen coefficients independently. -/
def col (p : C → I) : List C → ℕ → I → ℤ
  | [], _, _ => 0
  | t :: ts, w, i => (if p t == i then ((w % 64 : ℕ) : ℤ) - 32 else 0) + col p ts (w / 64) i

def evalCol (c : I → ℤ) (x : V) : A := ∑ i, c i • x i

lemma eval_cons (p : C → I) (t : C) (ts : List C) (w : ℕ) (x : V) :
    evalCol (col p (t :: ts) w) x = (((w % 64 : ℕ) : ℤ) - 32) • x (p t) +
      evalCol (col p ts (w / 64)) x := by
  simp [evalCol, col, add_smul, Finset.sum_add_distrib, ite_smul]

lemma total {x y z : V} {L : List C} (hl : ∀ t ∈ L, ZeroAt x y z t) (w : ℕ) :
    evalCol (col Prod.fst L w) x + evalCol (col (·.2.1) L w) y +
      evalCol (col (·.2.2) L w) z = 0 := by
  induction L generalizing w with
  | nil => simp [evalCol,col]
  | cons t ts ih =>
    rw [eval_cons,eval_cons,eval_cons]
    have hh := ih (fun t hm => hl _ (List.mem_cons_of_mem _ hm)) (w / 64)
    have h := hl t (by simp)
    unfold ZeroAt at h
    have he := congrArg (fun a => (((w % 64 : ℕ) : ℤ) - 32) • a) h
    simp only [smul_add, smul_zero] at he
    have hd := congrArg₂ (· + ·) he hh
    rw [zero_add] at hd
    exact Eq.trans (by abel) hd

def delta (i j : I) (k : ℕ) (a : I) : ℤ :=
  (if i == a then (k : ℤ) else 0) - (if j == a then (k : ℤ) else 0)

lemma eval_delta (i j : I) (k : ℕ) (x : V) :
    evalCol (delta i j k) x = (k : ℤ) • (x i - x j) := by
  simp [evalCol,delta,sub_smul,ite_smul,Finset.sum_sub_distrib, smul_sub]

def compareCol (p : C → I) (L : List C) (w : ℕ) (c : I → ℤ) : Bool :=
  cells.all fun i => col p L w i == c i

lemma compareCol_ok {p L w c} (h : compareCol p L w c = true) : col p L w = c := by
  exact funext fun i => eq_of_beq (List.all_eq_true.mp h i (mem_cells i))

def checkDiff (L : List C) (w s : ℕ) (i j : I) (k : ℕ) : Bool :=
  compareCol Prod.fst L w (delta i j (if s == 0 then k else 0)) &&
  compareCol (·.2.1) L w (delta i j (if s == 1 then k else 0)) &&
  compareCol (·.2.2) L w (delta i j (if s == 0 || s == 1 then 0 else k))

def pickAxis (x y z : V) (s : ℕ) := if s = 0 then x else if s = 1 then y else z

lemma checkDiff_ok {x y z : V} {L : List C} (hl : ∀ t ∈ L, ZeroAt x y z t)
    {w s i j k} (hc : checkDiff L w s i j k = true) :
    (k : ℤ) • (pickAxis x y z s i - pickAxis x y z s j) = 0 := by
  simp only [checkDiff, Bool.and_eq_true] at hc
  have h := total hl w
  rw [compareCol_ok hc.1.1, compareCol_ok hc.1.2, compareCol_ok hc.2,
    eval_delta,eval_delta,eval_delta] at h
  by_cases h0 : s = 0
  · subst s; simpa [pickAxis] using h
  by_cases h1 : s = 1
  · subst s; simpa [pickAxis] using h
  simpa [pickAxis, h0, h1] using h

lemma eq_real {u v : A} {k : ℕ} (hn : k ≠ 0) (he : (k : ℤ) • (u - v) = 0) : u.1 = v.1 := by
  have hr := congrArg Prod.fst he
  simp only [Prod.fst_zero, zsmul_eq_mul, Int.cast_natCast] at hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (Nat.cast_ne_zero.mpr hn))

lemma odd_eq {u v : A} {k : ℕ} (ho : k % 2 = 1) (he : (k : ℤ) • (u - v) = 0) : u = v := by
  refine Prod.ext (eq_real (by omega : k ≠ 0) he) ?_
  have hr := congrArg Prod.snd he
  have one : (k : ZMod 2) = 1 := ZMod.val_injective 2 (by rw [ZMod.val_natCast,ho]; decide)
  simpa [zsmul_eq_mul, one, sub_eq_zero] using hr

lemma too_many {x : V} (hx : Function.Injective x) {i j : I} (hij : i ≠ j) (hi : 0 ≠ i) (hj : 0 ≠ j)
    (h1 : (x 0).1 = (x i).1) (h2 : (x 0).1 = (x j).1) : False := by
  have diff (i j : I) (hn : i ≠ j) (he : (x i).1 = (x j).1) :
      (x i).2.val ≠ (x j).2.val := fun h => hn (hx (Prod.ext he (ZMod.val_injective _ h)))
  have e := diff 0 i hi h1
  have f := diff 0 j hj h2
  have g := diff i j hij (h1.symm.trans h2)
  have a := ZMod.val_lt (x 0).2
  have b := ZMod.val_lt (x i).2
  have c := ZMod.val_lt (x j).2
  omega

-- A single odd multiplier works on both factors. Alternatively two
-- nonzero multipliers suffice to force three equal real components.
def verify (L : List C) (v : ℕ) : Bool :=
  let k := v % 32
  let w := v / 32
  if k % 2 == 1 then
    let i : I := Fin.ofNat 6 (w / 3)
    let j : I := Fin.ofNat 6 (w / 18)
    i != j && checkDiff L (w / 108) (w % 3) i j k
  else
    let d := w % 32
    let i : I := Fin.ofNat 6 (w / 32)
    let j : I := Fin.ofNat 6 (w / 192)
    k != 0 && d != 0 && i != j && 0 != i && 0 != j &&
      checkDiff L (w / 1152) 0 0 i k && checkDiff L (w / 1152 / 64^27) 0 0 j d

lemma verify_ok {x y z : V} {L : List C} (h : Laws x y z)
    (hl : ∀ t ∈ L, ZeroAt x y z t) {v : ℕ} (hv : verify L v = true) : False := by
  unfold verify at hv
  dsimp only at hv
  split at hv
  next ho =>
    obtain ⟨ne,hc⟩ := Bool.and_eq_true _ _ |>.mp hv
    have hi (s) : Function.Injective (pickAxis x y z s) := by
      unfold pickAxis; split
      · exact h.1
      split
      · exact h.2.1
      · exact h.2.2
    exact (bne_iff_ne.mp ne) (hi _ (odd_eq (eq_of_beq ho) (checkDiff_ok hl hc)))
  next =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hv
    obtain ⟨⟨⟨⟨⟨⟨hk,hd⟩,hij⟩,hi⟩,hj⟩,hi'⟩,hj'⟩ := hv
    exact too_many h.1 hij hi hj (eq_real hk (checkDiff_ok hl hi'))
      (eq_real hd (checkDiff_ok hl hj'))
end Ferry

namespace Ferry
open Finset

def diag (i : I) : C := (i,i,i)
def low : Line := [(0,0,0),(1,1,1),(2,2,2)]
def red : Line := [(3,3,3),(4,4,4),(5,5,5)]
def sky : Line := [(3,4,5),(4,5,3),(5,3,4)]
def leftRow := low ++ red
def rightRow := low ++ sky
def seed : Line := [(0,0,0),(1,1,1),(2,2,2),(3,3,3),(3,4,5),(4,4,4),(4,5,3),(5,3,4),(5,5,5)]
def anchor : Line := [(0,0,0),(1,1,1),(2,3,5),(3,2,4),(4,5,3),(5,4,2)]
lemma seed_mem (c : C) : c ∈ seed ↔ c ∈ leftRow ∨ c ∈ rightRow := by
  simp only [seed,leftRow,rightRow,low,red,sky,List.mem_append,List.mem_cons,List.not_mem_nil]; tauto

lemma low_hit {B : Rows} {H : Sets} (f : Facts B H) {i j}
    (hi : Is (B i) leftRow) (hj : Is (B j) rightRow) {w} (wi : w ≠ own i) (wj : w ≠ own j) :
    ∃ t ∈ low, H w t := by
  obtain ⟨u,hu⟩ := f.hit i w wi
  obtain ⟨v,hv⟩ := f.hit j w wj
  have h : ∀ c ∈ red, ∀ d ∈ sky, ¬ Link c d := by
    simp [red,sky,Link]
  rcases List.mem_append.mp ((hi _).mp ⟨u,rfl⟩) with a | a
  · exact ⟨_,a,hu⟩
  rcases List.mem_append.mp ((hj _).mp ⟨v,rfl⟩) with b | b
  · exact ⟨_,b,hv⟩
  exact False.elim (h _ a _ b (f.link _ _ _ hu hv))
def code (r : Row) : ℕ := ∑ j, ((r j).2.1.val + 8 * (r j).2.2.val) * 64 ^ (r j).1.val

def decode (n : ℕ) (i : I) : C := (i,Fin.ofNat 6 ((n/64^i.val)%8),Fin.ofNat 6 ((n/64^i.val/8)%8))

-- From a sum in base 64, recover the summand at position i.
lemma position (q : ℕ → ℕ) (hb : ∀ i, q i < 64) {m i : ℕ} (hi : i < m) :
    ((∑ j ∈ range m, q j * 64^j) / 64^i) % 64 = q i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : i = m
    · subst i
      have bound (k : ℕ) : ∑ j ∈ range k, q j * 64 ^ j < 64 ^ k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, pow_succ]
          have ht := Nat.mul_le_mul_right (64^k) (show q k ≤ 63 from Nat.le_of_lt_succ (hb k))
          omega
      rw [mul_comm (q m), Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (bound m),zero_add,Nat.mod_eq_of_lt (hb _)]
    · have hi' : i < m := by omega
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi'
      rw [show q m * 64 ^ m = 64^i * (64 * (q m * 64^d)) by
        conv_lhs => rhs; rhs; rw [hd]
        rw [pow_add,pow_succ]; ring,
        Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
      exact ih hi'

lemma from_code {r : Row} {n : ℕ} (h : Full r) (hc : code r = n) (i : I) :
    ∃ j, r j = decode n i := by
  let e := Equiv.ofBijective (fun j => (r j).1) ⟨inj_surj h.1, h.1⟩
  let q : ℕ → ℕ := fun a =>
    let t := r (e.symm (Fin.ofNat 6 a))
    t.2.1.val + 8 * t.2.2.val
  have hf (a : I) : Fin.ofNat 6 a.val = a := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt a.isLt
  have hq (a : I) : q a = (r (e.symm a)).2.1.val + 8 * (r (e.symm a)).2.2.val := by
    simp only [q,hf]
  have hb (a) : q a < 64 := by unfold q; dsimp; omega
  have he : n = ∑ j ∈ range 6, q j * 64 ^ j := by
    rw [← hc,code, ← Fin.sum_univ_eq_sum_range (fun j => q j * 64 ^ j)]
    apply Fintype.sum_equiv e
    intro j
    rw [hq,e.symm_apply_apply]
    rfl
  have hs : n / 64^i.val % 64 = (r (e.symm i)).2.1.val + 8 * (r (e.symm i)).2.2.val := by
    rw [he,position q hb i.isLt,hq]
  refine ⟨e.symm i,Prod.ext (e.apply_symm_apply i) (Prod.ext ?_ ?_)⟩
  · apply Fin.ext
    change _ = (n / 64^i.val % 8) % 6
    omega
  · apply Fin.ext
    change _ = (n / 64^i.val / 8 % 8) % 6
    omega

end Ferry

namespace Ferry
open Finset

-- It suffices to keep a small subset of a label meeting the required rows.
-- Reuse a point already chosen whenever it meets the next row.
def apartB (a b : C) := a.1 != b.1 && a.2.1 != b.2.1 && a.2.2 != b.2.2
def avoid (x y : Line) := x.all (fun t => !y.contains t)
def picks (ban : Line) (x : Line) : List Line → List Line
  | [] => [x]
  | L :: ls => if avoid x L then L.flatMap fun c =>
      if !ban.contains c && x.all (apartB c) then picks ban (c :: x) ls else []
    else picks ban x ls

def PartOf (h : C → Prop) (x : Line) := ∀ t ∈ x, h t
def Hits (h : C → Prop) (L : Line) := ∃ t ∈ L, h t
lemma picks_ok {h : C → Prop} (hl : ∀ c d, h c → h d → Link c d)
    {ban : Line} (hb : ∀ c ∈ ban, ¬h c) {ls : List Line} (hs : ∀ L ∈ ls, Hits h L)
    {x : Line} (hx : PartOf h x) : ∃ y ∈ picks ban x ls, PartOf h y := by
  induction ls generalizing x with
  | nil => exact ⟨_,by simp [picks],hx⟩
  | cons L ls ih =>
    have htail : ∀ l ∈ ls, Hits h l := fun l hm => hs _ (List.mem_cons_of_mem _ hm)
    rw [picks]
    split
    next he =>
      obtain ⟨c,hc,hh⟩ := hs L (by simp)
      have ha : (!ban.contains c && x.all (apartB c)) = true := by
        simp only [Bool.and_eq_true,List.all_eq_true]
        have hn : c ∉ ban := fun h' => hb c h' hh
        refine ⟨by simp [hn],fun d hd => ?_⟩
        have ne : c ≠ d := by
          intro eq
          rw [← eq] at hd
          simpa [hc] using List.all_eq_true.mp he c hd
        simpa [apartB,Apart,and_assoc] using (hl _ _ hh (hx _ hd)).apart ne
      obtain ⟨y,hy,hp⟩ := ih htail (x := c :: x) (by
        intro t h; rcases List.mem_cons.mp h with rfl|h; exact hh; exact hx _ h)
      exact ⟨y,List.mem_flatMap.mpr ⟨c,hc,by rw [if_pos ha];exact hy⟩,hp⟩
    exact ih htail hx

-- Compatibility between labels: at most one shared point. Between
-- distinct internal labels we can use the stronger test of disjointness.
def joint : Line → Line → Bool
  | [], _ => true
  | c :: cs, y => if y.contains c then cs.all (fun d => d == c || !y.contains d) else joint cs y

lemma joint_ok {H : Sets} {w z : M} {x y : Line}
    (one : ∀ a b, H w a → H w b → H z a → H z b → a = b)
    (hx : PartOf (H w) x) (hy : PartOf (H z) y) : joint x y = true := by
  induction x with
  | nil => rfl
  | cons c cs ih =>
    have ht : PartOf (H w) cs := fun _ hd => hx _ (List.mem_cons_of_mem _ hd)
    rw [joint]
    split
    next h =>
      refine List.all_eq_true.mpr fun d hd => ?_
      by_cases he : d ∈ y
      · have hh := one _ _ (ht _ hd) (hx c (by simp)) (hy _ he) (hy _ (List.contains_iff_mem.mp h))
        simp [hh]
      simp [he]
    exact ih ht

variable {B : Rows} {H : Sets}

def pairOK (X Y : List Line) := X.any fun x => Y.any fun y => avoid x y

def Supply (H : Sets) (w : M) (X : List Line) := ∃ x ∈ X, PartOf (H w) x

lemma pairOK_ok (f : Facts B H) {i j} (hne : i ≠ j) {X Y}
    (hi : Supply H (own i) X) (hj : Supply H (own j) Y) : pairOK X Y = true := by
  obtain ⟨x,hx,px⟩ := hi
  obtain ⟨y,hy,py⟩ := hj
  refine List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr ⟨y,hy,List.all_eq_true.mpr ?_⟩⟩
  intro c hc
  have h : c ∉ y := fun h => hne (f.disj i j c (px _ hc) (py _ h))
  simp [h]

-- Sort the six external representatives by a numerical key. Ties are
-- harmless: we retain all possible successors of equal key.
def key (x : Line) := x.foldl (fun n t => n*216 + t.1.val*36 + t.2.1.val*6 + t.2.2.val) 0

def seek : ℕ → List Line → List Line → List Line → List Line → List Line → Bool
  | 0, _, X,Y,Z,W => pairOK X Z && pairOK X W && pairOK Z W && pairOK X Y && pairOK Y Z && pairOK Y W
  | n+1, E, X,Y,Z,W => E.any fun e =>
    seek n (E.filter (fun d => decide (key e ≤ key d) && joint e d))
      (X.filter (joint e)) (Y.filter (joint e)) (Z.filter (joint e)) (W.filter (joint e))

lemma seek_ok (f : Facts B H) {i j k l : U} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) {S : Finset I} {E X Y Z W : List Line}
    (ext : ∀ a ∈ S, Supply H (out a) E)
    (hi : Supply H (own i) X) (hj : Supply H (own j) Y)
    (hk : Supply H (own k) Z) (hl : Supply H (own l) W) : seek S.card E X Y Z W = true := by
  classical
  suffices aux : ∀ n, ∀ (S : Finset I) E X Y Z W, S.card = n → (∀ a ∈ S, Supply H (out a) E) →
      Supply H (own i) X → Supply H (own j) Y → Supply H (own k) Z → Supply H (own l) W →
      seek n E X Y Z W = true from aux _ _ _ _ _ _ _ rfl ext hi hj hk hl
  intro n
  induction n with
  | zero =>
    intro S E X Y Z W _ _ hx hy hz hw
    simp only [seek, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨pairOK_ok f ik hx hz,pairOK_ok f il hx hw⟩,pairOK_ok f kl hz hw⟩,
      pairOK_ok f ij hx hy⟩,pairOK_ok f jk hy hz⟩,pairOK_ok f jl hy hw⟩
  | succ n ih =>
    intro S E X Y Z W hn hs hx hy hz hw
    unfold Supply at hs
    choose! v hv hp using hs
    obtain ⟨a,ha,hmin⟩ := exists_min_image S (fun i => key (v i)) (card_pos.mp (by omega))
    have step {u : U} {D} (hd : Supply H (own u) D) : Supply H (own u) (D.filter (joint (v a))) := by
      obtain ⟨d,hd,pd⟩ := hd
      have ne : out a ≠ own u := by simp [own,out]
      exact ⟨_,List.mem_filter.mpr ⟨hd,joint_ok (fun c d => f.one _ _ c d ne) (hp a ha) pd⟩,pd⟩
    rw [seek]
    refine List.any_eq_true.mpr ⟨_,hv a ha,ih (S.erase a) _ _ _ _ _ (by rw [card_erase_of_mem ha,hn];rfl)
      ?_ (step hx) (step hy) (step hz) (step hw)⟩
    intro b hb
    obtain ⟨ne,hb⟩ := mem_erase.mp hb
    have nz : out a ≠ out b := Sum.inr_injective.ne (Ne.symm ne)
    exact ⟨_,List.mem_filter.mpr ⟨hv b hb,Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (hmin b hb),
        joint_ok (fun c d => f.one _ _ c d nz) (hp a ha) (hp b hb)⟩⟩,hp b hb⟩
end Ferry

namespace Ferry
open Finset
variable {B : Rows} {H : Sets} {p r a t q : U} {L N : Line}

-- p,r are the two seeds; a,t,q are the other rows.
structure Frame (p r a t q : U) : Prop where
  pr : p ≠ r
  ap : a ≠ p
  ar : a ≠ r
  tp : t ≠ p
  tr : t ≠ r
  qp : q ≠ p
  qr : q ≠ r
  at' : a ≠ t
  aq : a ≠ q
  tq : t ≠ q
  cover : ∀ i, i = p ∨ i = r ∨ i = a ∨ i = t ∨ i = q

-- If all six external labels can coexist, every pair of internal labels
-- must still admit disjoint choices consistent with them. We only need
-- the six pairs among p, r, a and t, and never search the label of q.
def viable (L N : Line) :=
  seek 6 (picks [] [] [low,anchor,L,N])
    (picks leftRow [] [rightRow,anchor,L,N]) (picks rightRow [] [leftRow,anchor,L,N])
    (picks anchor [] [low,L,N]) (picks L [] [low,anchor,N])

lemma hitLine (f : Facts B H) {u w} {l} (hi : Is (B u) l) (hn : w ≠ own u) : Hits (H w) l := by
  obtain ⟨v,hv⟩ := f.hit u w hn
  exact ⟨_,(hi _).mp ⟨v,rfl⟩,hv⟩

lemma stock (f : Facts B H) {u} {l ls} (hi : Is (B u) l)
    (hs : ∀ K ∈ ls, Hits (H (own u)) K) : Supply H (own u) (picks l [] ls) := by
  refine picks_ok (f.link _) ?_ hs (by simp [PartOf])
  exact fun c hc h => f.notOn h ((hi _).mpr hc)

lemma viable_ok (f : Facts B H) (g : Frame p r a t q)
    (hp : Is (B p) leftRow) (hr : Is (B r) rightRow) (ha : Is (B a) anchor)
    (ht : Is (B t) L) (hq : Is (B q) N) : viable L N = true := by
  have ne {i j : U} (h : i ≠ j) : own i ≠ own j := Sum.inl_injective.ne h
  apply seek_ok f g.pr g.ap.symm g.tp.symm g.ar.symm g.tr.symm g.at' (S := univ)
  · intro u _
    have h (i : U) : out u ≠ own i := by simp [own,out]
    refine picks_ok (f.link _) (by simp) ?_ (by simp [PartOf])
    simp
    exact ⟨low_hit f hp hr (h _) (h _),hitLine f ha (h _),hitLine f ht (h _),hitLine f hq (h _)⟩
  · apply stock f hp
    simp
    exact ⟨hitLine f hr (ne g.pr),hitLine f ha (ne g.ap.symm),hitLine f ht (ne g.tp.symm),hitLine f hq (ne g.qp.symm)⟩
  · apply stock f hr
    simp
    exact ⟨hitLine f hp (ne g.pr.symm),hitLine f ha (ne g.ar.symm),hitLine f ht (ne g.tr.symm),hitLine f hq (ne g.qr.symm)⟩
  · apply stock f ha
    simp
    exact ⟨low_hit f hp hr (ne g.ap) (ne g.ar),hitLine f ht (ne g.at'),hitLine f hq (ne g.aq)⟩
  · apply stock f ht
    simp
    exact ⟨low_hit f hp hr (ne g.tp) (ne g.tr),hitLine f ha (ne g.at'.symm),hitLine f hq (ne g.tq)⟩
end Ferry

namespace Ferry
open Finset
def paired (f : List C → ℕ → Bool) : List (List C) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: t, w :: ws => f a w && paired f t ws

lemma paired_ok {f as ws} (h : paired f as ws = true) {a} (ha : a ∈ as) : ∃ w, f a w = true := by
  induction as generalizing ws with
  | nil => simp at ha
  | cons b bs ih =>
    cases ws with
    | nil => simp [paired] at h
    | cons w ws =>
      simp only [paired,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl|hb
      · exact ⟨_,h.1⟩
      · exact ih h.2 hb


def firstPoint : C := (0,0,0)
def nextPoint : C := (1,1,1)
def repeated : C := (4,5,3)
def touches (s c : C) := c == s || apartB s c
lemma touch_ok {s c} (h : Link s c) : touches s c = true := by
  by_cases e : c = s
  · simp [touches,e]
  have a := h.apart (Ne.symm e)
  simp [touches,apartB,a.1,a.2.1,a.2.2]

def optionsT := rows fun c => touches firstPoint c && c != nextPoint && (seed ++ anchor).all (compat c)
def optionsQ (L : Line) := rows fun c => !low.contains c &&
  !(c == repeated && L.contains repeated) && (seed ++ anchor ++ L).all (compat c)

def checked (L : Line) (ws : List ℕ) := paired
  (fun N w => if w == 0 then !viable L N else verify (seed ++ anchor ++ L ++ N) w)
  (optionsQ L) ws

def Segment (L : Line) := ∃ B H p r a t q, Facts B H ∧ Frame p r a t q ∧
    Is (B p) leftRow ∧ Is (B r) rightRow ∧ Is (B a) anchor ∧ Is (B t) L ∧
    On (B t) firstPoint ∧ ∀ c ∈ low, ¬ On (B q) c

variable {B : Rows} {H : Sets} {p r a t q : U} {L : Line}

lemma known_seed (hp : Is (B p) leftRow) (hr : Is (B r) rightRow) : Known B seed := by
  intro c h
  exact ((seed_mem c).mp h).elim (hp.known c) (hr.known c)

lemma impossible (f : Facts B H) (h : Known B L) {w} (hv : verify L w = true) : False := by
  obtain ⟨x,y,z,law,s⟩ := f.sums
  refine verify_ok law ?_ hv
  intro c hc
  obtain ⟨i,j,rfl⟩ := h c hc
  exact s _ _

lemma early {w} (hv : verify (seed ++ anchor ++ L) w = true) : ¬Segment L := by
  rintro ⟨B,H,p,r,a,t,q,f,_,hp,hr,ha,ht,_⟩
  exact impossible f (((known_seed hp hr).add ha.known).add ht.known) hv

lemma late {ws} (hv : checked L ws = true) : ¬Segment L := by
  rintro ⟨B,H,p,r,a,t,q,f,g,hp,hr,ha,ht,ft,no⟩
  have h := ((known_seed hp hr).add ha.known).add ht.known
  have lq (c) (hc : On (B q) c) : c ∉ low := fun e => no _ e hc
  have avoid4 (c) (hc : On (B q) c) : ¬(c = repeated ∧ repeated ∈ L) := by
    rintro ⟨eq,he⟩; subst c
    have h1 : Quad B firstPoint := by
      refine ⟨q, fun i hi => ?_⟩
      rcases g.cover i with rfl|rfl|rfl|rfl|rfl
      · exact (hp _).mpr (by decide)
      · exact (hr _).mpr (by decide)
      · exact (ha _).mpr (by decide)
      · exact ft
      · contradiction
    have h2 : Quad B repeated := by
      refine ⟨p, fun i hi => ?_⟩
      rcases g.cover i with rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact (hr _).mpr (by decide)
      · exact (ha _).mpr (by decide)
      · exact (ht _).mpr he
      · exact hc
    exact (by decide : firstPoint ≠ repeated) (f.rare _ _ h1 h2)
  obtain ⟨N,hm,hq⟩ := enum (P := fun c => !low.contains c &&
    !(c == repeated && L.contains repeated) && (seed ++ anchor ++ L).all (compat c))
    (f.full q) (fun c hc => by
      refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨by simp [lq c hc],?_⟩,f.fit h hc⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
      exact avoid4 c hc)
  obtain ⟨w,hw⟩ := paired_ok hv hm
  split at hw
  · simp [viable_ok f g hp hr ha ht hq] at hw
  · exact impossible f (h.add hq.known) hw
end Ferry

namespace Ferry
def mid0 : Line := [(0,0,0),(1,2,3),(2,4,1),(3,5,2),(4,1,5),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid0_ok : ¬Segment mid0 :=
  early (w := 149336469121522967678427386897991405517729) (by decide +kernel)

def mid1 : Line := [(0,0,0),(1,2,3),(2,5,1),(3,4,5),(4,1,2),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid1_ok : ¬Segment mid1 :=
  late (ws :=
    [0,
     0,
     0,
     10262092801800665533786396981614273290361022572020707,
     10262323978000372394496821672771713747006899797471745,
     0,
     0,
     0,
     10262324015926883881763126543216795006996205557401217,
     0,
     0,
     10252380584854991735480615496164510125105491873439361,
     10277048261938183244524317324249343191891479917979875,
     10262478159265704056017287529623804845730834770782435,
     10262325220167124584892774288590538483717301769225857,
     0,
     10262244536070996336146251958000403259750154254304131,
     10262168668935830934966324469807338275055588413162657,
     10262168668935830934966324469807338275055588413162657,
     0,
     0,
     0,
     10262245702384725569533596763380113642442202383495329,
     10262245702384725569533596763380113642442202383495329,
     10262245702384725569533596763380113642442202383495329,
     10262323997110630120776725764299325345502548772668385,
     10262171077122308393456118545244718747945036575781313,
     10262171077122308393456118545244718747945036575781313,
     0,
     0,
     10262323978000372394496821656196207391900662357668097,
     10252380584854991735480615496164510125105491873439361,
     10277048261938183244524317324249343191891479917979875,
     10267179493761215813816087950467427983934493540631521,
     10257314357415228218776705953805866079646526758302721,
     10262245721200979330793810039050875934989257403945857,
     0,
     10262168668935830934966324469807338275055588413162657,
     10262168668935830934966324469807338275055588413162657,
     0,
     0,
     10262323996816626155757034948442475066776435306118049,
     10262323978000372394496821672771713746773059061526977,
     10261550892810329413859555232662447755521660316060583,
     0,
     10262323978000372394496821656196207391900662357668097,
     0,
     10262249372142216909992750875349578742178363803621635,
     10262323997110630138300727678174867156356626086249537,
     10262243293904244163274301256057120333893829596131491,
     10262245721200979330793810039050875934989257403945857,
     10257313153174987515647058175536117683021700154110209,
     10262323997110630138300727678174867156356626086249537,
     10262323997110630138300727678174867156356626086249537,
     0,
     0,
     0,
     0,
     0,
     10262245721200979330793810039050875934989257403945857,
     10262244460511977326359520569364810124411474785104035,
     0,
     0,
     0,
     10262323978000372394496821656196207391900662357668097,
     0,
     0,
     0,
     10257313152880983550627367375999766941870542075838849,
     10247445589826268717834045715239364642608347958202531,
     10262015692498747906341075509864902988768993105399971,
     10262171058306054614671903355698414644310063505805665,
     0,
     0,
     10262246944551477759655736832974134473790703419106177,
     10262246944551477759655736832974134473790703419106177,
     10262246944551477759655736832974134473790703419106177,
     10262323978000372394496821672771713746773059061526977,
     0,
     0,
     10262248148497714515563508206015868006374411617850369,
     0,
     10262323978000372394496821656196207391900662357668097,
     10262323978000372394496821656196207391900662357668097,
     10262323978000372394496821656196207391900662357668097,
     0,
     10262245721200979330793810039050875934989257403945857,
     10262246906624966272663244541904869829375830551017123,
     10262171058306054614671903355698414644310063505805665,
     10261785664090520482229848137870669746206290231812903,
     0,
     10262479401138452263048109760460320393745103018141827,
     10257305871284782048957973227443344168965863736455335,
     0,
     10262325201350870841156562893899313082588218065789921,
     0,
     10262325220167124584892774272015032128844905065367169,
     10262244497850480901384258185574014504666274777120289,
     10262169873176071637822159701852282766084673345266465,
     0,
     10262248148791718480583199021872717312323005572596705,
     0,
     0,
     0,
     10262249353325963130934723172474475653319060925814273,
     10262323978000372394496821656196207391900662357668097,
     10262248129681460772101109374124952865479682630506051,
     10262248129975464701798983848901919563794327018513569,
     10247445571010014956847644985283390675740953691017379,
     10257313152880983550627367359679268377073106199363969,
     10267181921057950980787971706803585613178331469292609,
     10262325220167124584892774272015032128844905065367169,
     0,
     10262089169381677733030164144774129962310348633394273,
     10262325201350870823632561012919776191404087484720289,
     0,
     10262171058306054614671903355698414644310063505805665,
     0,
     10262014507074760982269455467366262601608664903127203,
     0,
     10262245664752218064810984622667423499255624967983267,
     0,
     10267183107069945870494602219104107641699735494822019,
     10257313134358733754386844932761360310378375526027809,
     10262248129975464719322985762777461374648404332094529,
     10257313134358733754386844932761360310378375526027809,
     10277047038881688797658458233655885588349859779233827,
     10247446756434001934312708309395053453942420860596387,
     10262089169381677733030164144774129962310348633394273,
     10262325201350870823632561012919776191404087484720289,
     10262171058306054614671903355698414644310063505805665,
     10262171058306054614671903355698414644310063505805665,
     10262248187012233897547378416821284335244202908199043,
     10262325220167124584892774288590538483717301769225857,
     0,
     0,
     10262246944551477742131734951994597582606515761947521,
     10262323978000372394496821672771713747006899797471745,
     10262323996816626155757034948442475066776435306118049,
     0,
     0,
     10267181921351954945807662506339936354563273207420321,
     10262323978000372394496821672771713746773059061526977,
     10262248129975464701798983848901919563794269942424545,
     10262323997110630102978911353670490903361232487424961,
     10262325220167124584892774288590538483717301769225857,
     0,
     10262325220167124584892774288590538483717301769225857,
     10262248129975464701798983848901919563794269942424545,
     10277048261938183244524317324249343191891308689713379,
     10257776730982927491985115440081320803032364996190119,
     0,
     10262324015926883881763126543216795006996205557401217,
     0,
     10267179512577469557004674285860058283850785119642401,
     10262246944551477759655736865870139393460593075528769,
     10262246944551477759655736865870139393460593075528769,
     10262246944551477759655736865870139393460593075528769,
     10262323997110630120502913267546032714449150536950849,
     10262323978000372394496821672771713746773059061526977,
     10262323978000372394496821672771713746773059061526977,
     10262094006040906201046603359250536187362681525920643,
     0,
     10262784037462862925705993802531004872732579234320935,
     10261705036149149587566091192411859622170801838256295,
     10261705036149149587566091192411859622170801838256295,
     0,
     0,
     10262325220167124584892774288590538483717301769225857,
     10277044649217461081741930856241609435304242426775587,
     0,
     10262323997110630120502913267546032714449150536950849,
     10247446812882763164699904805832822246149968096948483,
     10272114489083942796208536067071636496199344030933985,
     0,
     10257302257682047991937951752398421323075848976587047,
     10262171058306054614671903355698414644310063505805665,
     10267181921057950980787971706803585613178331469292609,
     0,
     0,
     0,
     0,
     0,
     10272115675095937650319537741793991075406781797468291,
     10257313134358733754386844932761360310144534790083009,
     10262325220167124584892774288590538483717301769225857,
     10267176972383211875864954156857341499121876908925735,
     10257314357415228218776705953805866079646526758302721,
     0,
     10247446812882763164699904805832822246149968096948483,
     10272114489083942796208536067071636496199344030933985,
     10262249372142216909992750875349578742178363803621635,
     0,
     0,
     0,
     10262323997110630102978911337094984548488835783566209,
     10272115675095937650319537741793991075406781797468387,
     10252378120219752975686179729055804448188126868787555,
     10262248148497714515563508206015868006374411617850369,
     10257313134358733736862843018885818499290457476502049,
     10262323997110630102978911337094984548488835783566209,
     10262322774054135638862862829379277764912695831012129,
     10262171058306054614671903355698414644310063505805665,
     10262171058306054614671903355698414644310063505805665,
     10257314300966466970865507461380047071746164811215203]) (by decide +kernel)

def mid2 : Line := [(0,0,0),(1,2,5),(2,4,1),(3,1,2),(4,5,3),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid2_ok : ¬Segment mid2 :=
  late (ws :=
    [10262324015926883899560940953845629448899970255178721,
     10262169854065813929340070037529011964602680283084257,
     0,
     0,
     10262248129681460754577107427098398344643203245652321,
     10267179512577469574802488729384897645661991061308193,
     0,
     10262169854065813929340070037529011964602680283084257,
     10267179512577469574802488729384897645661991061308481,
     0,
     10262169854065813929340070037529011964602680283084257,
     0,
     10262248129681460754577107427098398344643203245652321,
     0,
     10262248129681460754577107427098398344643203245652321,
     10267179512577469574802488729384897645661991061308193,
     10257313153174987515647058208432122602925430546477601,
     10272113266027448349342676959902672538252837431952161,
     0,
     10247446793478501491198124309077195783613200716303265,
     642080150139196826519986014630047391812546850489179335414043669019920539660391209081312440126955205892,
     0,
     0,
     0,
     10267180698001456516945735695841171460655589752456129,
     0,
     10262169854065813929340070037529011964602680283084257,
     10267179512577469574802488729384897645661991061308481,
     0,
     10262169854065813929340070037529011964602680283084257,
     10257314357415228218776705920909861159742796365935521,
     0,
     10262169872882067672802468885995433460136079390519553,
     10262246944257473812433860460642124529887099065881665,
     10267180698001456516945735695841171460655589752456033,
     10272112080897465354968931425332011558684322629605057,
     10272189133456617715816107793856892169694188871276033,
     10267179493761215813816087967042934339040730980435105,
     10272113266027448349342676959902672538252837431952161,
     10247446793478501491198124309077195783613200716303265,
     640849816839842197689829036188315181726431694089213982820574421898729708026106763832429808789685941384,
     0,
     10262246944551477777453551293074480190474306064630849,
     0,
     10267179512577469574802488712809391290789537281360769,
     0,
     10262169872882067672802468885995433460136079390519553,
     10262479325285429306587127025640299705503193516622625,
     10262246944257473812433860460642124529887099065881665,
     10262325201350870841430375406973104278205268518126657,
     10262248110865206993316894151427636052099859076723137,
     10262248110865206993316894151427636052099859076723137,
     10272113284843702092805075808369094033786179463299969,
     10262325182534617097967976541931176427799472706831137,
     10267178308043224888855335740949964066212371565490337,
     10262325182534617097967976541931176427799472706831137,
     0,
     0,
     10257314357415228218776705920909861159742796365935521,
     0,
     0,
     0,
     0,
     10262248129975464701798983832581420025985530894072641,
     10262246944551477742131734952249605372447750005564577,
     10262246944551477742131734935674099017575296225616769,
     10262246944551477742131734935674099017575296225616769,
     0,
     10262248129975464701798983832581420025985530894072641,
     10257313153174987515373245678782825052202142654337185,
     10262248129681460754577107427098398344880697757029281,
     10262248129975464701798983832581420998763050406093985,
     10262245740017233073982396390764004799936825595375969,
     10262248129975464701798983832581420998763050406093985,
     10262248129975464701798983832581420998763050406093985,
     0,
     10262248129681460754577107427098398344880697757029281,
     10262248129681460754577107427098398344880697757029281,
     0,
     0,
     10262248129975464701798983832581420998763050406093985,
     10257313153174987497849243764907283240880440944955649,
     10257314357415228218776705920909861159742796365935521,
     0,
     10257313153174987497849243764907283240880440944955841,
     10262246944551477759655736866125147183535610979001409,
     10262246944551477759655736866125147183535610979001409,
     10262246944551477759655736866125147183535610979001409,
     10262169854065813929340070037529011964602680283084257,
     0,
     10262323978000372394496821656196207391900605281579169,
     10262323978000372394496821656196207391900605281579169,
     10262402291836534653948227792044400135560891084412417,
     10262246944257473812433860460642124529887099065881665,
     10267180698001456499147921268891838453716894666826913,
     10257313153174987515373245678782825052202142654337185,
     0,
     10262248129681460754577107427098398344880697757029281,
     10262248129681460754577107427098398344880697757029281,
     0,
     0,
     640234652536830325758279065486864648849333599218668246567633069364891336522267450570890046602485052488,
     0,
     10257313153174987497849243764907283240880440944955649,
     0,
     10257313153174987497849243764907283240880440944955841,
     0,
     10257313153174987515373245678782825052202142654337185,
     10257313153174987515647058208432122602925430546477601,
     10262246944551477742131734951994597582372789178180481,
     0,
     0,
     10262248110865206993316894151427636052099859076723137,
     10262248129975464701798983832326413208688089578709889,
     10262246944257473777112044136137748276424138147345409,
     10267179512577469557004674302180556848648278072206113,
     10262248129975464701798983848901919563560543358657697,
     0,
     10267180698001456534469737609716713271977291461837601,
     10267181902535701202619076170947306054647038704498081,
     10262248129975464701798983832326413208688089578709889,
     10262248129681460754577107427098398344880697757029281,
     10252378157264252567619599572809528965066076512054369,
     639927295793540347892179388912642994134742465391766019170735262403819740131890390770843395862667605256,
     0,
     10262245740311237056526089137071902271845791379596065,
     10262245740311237056526089137071902271845791379596065,
     10267179512577469574802488712809391290789537281360769,
     639311676219098883052125057988843982226211866246630878902524498831116764031498393381368802988440937732,
     10262248129975464719322985762777461374648404332094529,
     10262168649825573190888605967650892234652463888667169,
     0,
     0,
     10262169854065813929340070037529011964602680283084257,
     0,
     10262403457856259958185323115643713502128896226030017,
     10262248110865206993316894151427636052099859076723137,
     10262246944257473777112044136137748276424138147345409,
     10262171039783804854027009750293183251739085494396065,
     10262246944257473777112044136137748276424138147345409,
     10262325201350870841430375406973104278439109254071169,
     10262167483217839956885941525156663661729246310330625,
     10267179512577469557004674302180556848648278072206209,
     10257313153174987497849243764907283241114281680900353,
     10262322830502896904298063235680638583901032903713665,
     639311676219098883052125057988843982226211866246630878902524498831116764031498393381368802988440937732,
     10267180698001456534469737609716713271977291461837601,
     10257313134358733754386844932761360310378375526027809,
     0,
     10257314338598974457516492661814605222302035861377569,
     10252380566038737974220402220493747832558493929078305,
     10262248129975464719322985762777461374648404332094529,
     10252378157264252567619599572809528965066076512054369,
     10257313134358733754386844932761360310378375526027809,
     639927143186953151374327265422023547221513236743604283126139337731008435094235881477188883486780306562,
     639927143186953151374327265422023547221513236743604283126139337731008435094235881477188883486780306562,
     0,
     10267180698001456516671923199087878829836032252683329,
     10262168649825573190888605967650892234652463888667169,
     10262248129681460754577107427098398344880697757029281,
     0,
     10262323997110630102978911353670490903361289563514017,
     10267179493761215796018273556159092106824510943896417,
     0,
     10262245740311237039002087239516859025555366282634081,
     10262169872882067672802468885995433460136079390519553,
     10262402253910023166955735467569114990858411281065025,
     10262246944257473812433860460642124529887099065881665,
     10262323997110630102978911353670490903361289563514017,
     10262169872882067672802468885995433460136079390519553,
     10267179512577469557004674302180556848648278072206209,
     10257313153174987497849243764907283241114281680900353,
     10262323997110630102978911353670490903361289563514017,
     0,
     0,
     0,
     0,
     0,
     10257313153174987497849243764907283240880440944955649,
     10262248129681460754577107427098398344880697757029281,
     0,
     0,
     10257313153174987497849243764907283240880440944955841,
     10281980829376167164405878837321674758700652365579041,
     0,
     10262248129975464701798983848901919563326702622712897,
     0,
     10267180698001456516945735695841171460655589752456065,
     10262248111159210940812583069984449901832988761891809,
     10272115656279683889333136962876521413445500616935457,
     10257313134358733736862843018885818499056673816646177,
     0,
     10262246944257473777112044136137748276424138147345409,
     0,
     10257313153174987497849243764907283240880440944955649,
     10277048261350175332008937556684667326464791642080033,
     10267180716817710295729950885387475564524346482288321,
     10267180698001456534469737609716713271743507801981985,
     10272114489083942796208536067071636496199344030934177,
     10272112080603461389949240576324149542757037455107233,
     0,
     639926992945364715714480480501656927795404005549695382815999357843072294531761320267995205388520006728,
     10267180698001456516945735695841171460655589752456065,
     10257313134358733754386844932761360310144534790083009,
     0,
     10257314338598974457516492661814605222068195125432769,
     10257314338598974457516492645239098867195798421573889,
     10267180698001456534469737609716713271743450725893185,
     0,
     10262246944257473777112044136137748276424138147345409,
     10262246944257473777112044136137748276424138147345409,
     10267180698001456516945735695841171460655589752456129,
     10257313134358733736862843002310312144184220022546945,
     10272114489083942796208536067071636496199344030934177,
     10272112080603461389949240576324149542757037455107233,
     10257313153174987497849243764907283240880440944955841,
     0,
     0,
     0,
     0,
     10257313134358733736862843002310312144184220022546945,
     10267179493761215796018273523263087186920780551529345,
     10252380566038737974220402220493747832558493929078305,
     10267180698001456499147921268891838453716894666826913,
     10262246944257473812433860460642124529887099065881665,
     10267180698001456516945735695841171460655589752456033,
     10267180698001456516945735695841171460655589752456161,
     10257313134358733736862843002310312144184220036698369,
     10267179512577469557278486815509355834574073011783361,
     0,
     10262246944257473777112044136137748276424138147345409,
     10257314338598974475314307072188431874134493507203329]) (by decide +kernel)

def mid3 : Line := [(0,0,0),(1,2,5),(2,4,3),(3,5,1),(4,1,2),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid3_ok : ¬Segment mid3 :=
  early (w := 149336469121522951102922004569216401429377) (by decide +kernel)

def mid4 : Line := [(0,0,0),(1,3,2),(2,1,4),(3,4,5),(4,5,3),(5,2,1)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid4_ok : ¬Segment mid4 :=
  late (ws :=
    [0,
     10262248148791718462785384611498890660256650114738273,
     10262324015926883863965312099691955644951215955878689,
     10262248129681460754577107459994403264784428149396545,
     10262248129681460754577107459994403264784428149396545,
     0,
     10262246944551477742131734952249605372447692929475745,
     10262248129975464701798983865477425918432882080462529,
     0,
     0,
     0,
     10262248129975464701798983865477425918432882080462529,
     10262322811392639213613787932514690949550388294603201,
     10262324015926883863965312099691955644951215955878753,
     0,
     10262169835249560150829667393952503976488545133900033,
     10262248129975464701798983865477425918432940062516385,
     10262248129975464701798983865477425918432940062516385,
     0,
     10262324015926883863965312099691955644951215955878945,
     10262324015926883881763126543216795006996205557400641,
     10262325201350870823632561012919776191170246748775201,
     10262248129975464701798983865477425918432940062516385,
     10262245740017233073982396357867999879799311543153089,
     0,
     10262324015926883863965312099691955644951215955879073,
     10262248148791718462785384594923384305150412674934881,
     0,
     10262169835249560150829667393952503976488545133900321,
     0,
     10262399901584299096433765793082501044207731716804769,
     10262246944257473812433860427746119609983368673514401,
     10262169835249560150829667393952503976488545133900033,
     0,
     10262248129975464719596798292426758925371692224234561,
     10262402291836534653948227841515911410103120368604577,
     0,
     0,
     10262248110865206993316894184323640972237373128945825,
     10262323997110630120776725780619823910300041725232001,
     10262324015926883863965312099691955644951215955879073,
     10262248148791718462785384594923384305150412674934881,
     0,
     10262324015926883863965312083116449290078762175931265,
     0,
     10262324015926883881763126510320790087092475165033409,
     10262169835249560150829667393952503976488545133900321,
     10262322811392639213613787932514690949550388294603201,
     10262476972959705182671714103201691657706204199719073,
     10262248129681460754577107459994403264784428149396545,
     0,
     10262248129975464719596798275851252570499238444286849,
     639927295793540347892179393015261878520965894134578645354402473893740613688202379473837184517435962632,
     10262248148791718462785384594923384305150412674934881,
     10262248129975464719596798275851252570499238444286849,
     10262245740017233073982396357867999879799311543153089,
     10262324015926883863965312083116449290078762175931265,
     0,
     10261934988998357984640397741562728613870476826586017,
     10262402291542530706726351419712390191657172579009409,
     10262324015926883881489313980671492536369187272894561,
     0,
     639926992945364715714480480501656927809989265720580977990107601519141048611963782700050149458978866248,
     10262093967820390784630049073327083330972931558063649,
     10262401087302289985525076701164509801933958137578273,
     0,
     10262169854065813929613882550602803160453571471365025,
     10262323997110630120502913251225534149651714660476065,
     10262323997110630120502913251225534149651714660476065,
     10262169835249560168353669274932040867672732791058881,
     0,
     10262248110865206993316894184323640972237373128945825,
     10262248110865206993316894184323640972237373128945825,
     10262323997110630138300727678174867156590466822194241,
     10262169835249560168353669291507547222778970230862369,
     10262324015926883881489313980671492536369187272894561,
     0,
     639936604997026304751564482966705977801168670024044713831190290611752437832888092734031853823644583172,
     10262093967820390784630049073327083330972931558063649,
     10262401087302289985525076701164509801933958137578273,
     10262324015926883881489313980671492536369187272893505,
     10262324015926883881489313980671492536369187272893505,
     10262324015926883881489313980671492536369187272893505,
     0,
     10262248129975464737120800173406295816789663541249089,
     0,
     10262323997110630138300727661599360801718013042246529,
     0,
     639936604997026304751564482966705977801168670024044713831190290611752437832888092734031853823644583172,
     10252458841948388764203317945997205032445280993440193,
     10262248129975464737120800173406295816789663541249089,
     10262248129975464737120800173406295816789663541249089,
     10262323997110630138300727661599360801718013042246529,
     10261937379250593595000677929688042285073234741235873,
     639927143186953151374327261319404662776948767317249703839660646693387783041331187374916480760657360002,
     639927143186953151374327261319404662776948767317249703839660646693387783041331187374916480760657360002,
     0,
     10262401087596293986140396371175032912068857979090337,
     10262248110865206993316894184323640972237373128946017,
     10262248129975464737120800173406295816789663541249089,
     10262091559339909360572939139054757015485749532892705,
     10262245740017233073982396357867999879799311543153089,
     10262322830208892921480557910506940076099931486621857,
     10262325201350870841156562893899313082588218065789729,
     10257315524022961452779370445516598137270967681569025,
     10267180698001456534469737609716713271977291461837697,
     10262322830502896904024250623918832628338950538330913,
     10262324015926883881763126526641288652123808853542593,
     0,
     0,
     10262169854065813929613882550602803160453571471365025,
     10262248110865206993316894184323640972003589469090209,
     10262168668935830934966324469807338275289429149107361,
     10262246944551477777453551260178475270804473484297249,
     0,
     10262246944257473812433860427746119609983368673514401,
     10262324015926883899287128407620825543541780170556289,
     10262168631009319447700019648578760499767448922075585,
     0,
     10257237267223568353480729957642086521300917213311425,
     0,
     0,
     10262248111159210976134399443705329639997230101447553,
     10262245740017233073982396357867999879799311543153089,
     10262322830208892921480557910506940076099931486621857,
     10262326367958604057635225520951006813826021360550785,
     10262324015926883881763126543216795006996205557400641,
     10252381770278978677350049982187989873843242357521953,
     10262169835249560150829667393952503976488545133900321,
     0,
     0,
     639912423672951065140669890516284419482160179655826709094064413306853556072302729736268934261238203528,
     10262168631009319447700019632003254144894995142127873,
     10262169835249560150829667393952503976488545133900033,
     10262246944257473812433860427746119609983368673514401,
     10262246944257473812433860427746119609983368673514401,
     0,
     10257314357415228218776705953805866079646526758302785,
     10267179493761215813816087966787926548965770153051009,
     0,
     10262325201350870823632561012919776191170246748775201,
     10257314338304970510294616256331582568419740288401889,
     0,
     10257314338598974475314307105084436794038223899570433,
     10257314338598974475314307105084436794038223899570433,
     0,
     10262169854065813929613882550602803160453571471365025,
     10262169854065813929613882550602803160453571471365025,
     10262323997110630102978911369990989468158725425837185,
     10262169835249560150829667393952503976488545133900321,
     10262323997110630120502913267546032714449150536950849,
     10262323997110630120502913267546032714449150536950849,
     10262323997110630102978911369990989468158725425837185,
     10262169835249560150829667393952503976488545133900033,
     10262246944257473812433860427746119609983368673514401,
     10262246944257473812433860427746119609983368673514401,
     10262168631009319447700019648578760499767448922075585,
     10262323997110630120502913267546032714449150536950849,
     10262168631009319429902205221629427492828696760357409,
     0,
     0,
     0,
     0,
     10262325201350870823632561012919776191170246748775201,
     10262323997110630120502913267546032714449150536950849,
     10262169835249560168353669291507547222778970230862369,
     0,
     10262324015926883863965312099691955644951215955878689,
     0,
     10262248129681460754577107459994403264546933638019425,
     0,
     0,
     10262169834955556185809976561520148315667497399206369,
     10262169854065813929613882550602803160216076959988065,
     10262171020379543127679411047543628064638974467055329,
     10262248129681460754577107459994403264546933638019425,
     0,
     639892899416450850571947994386579331780145432284608213357951791782330445407400401961404594446025090308,
     10262168649825573208686420361704220321687485658018145,
     10262324015926883881489313980671492536369187272893217,
     10262168649825573208686420361704220321687485658018049,
     0,
     10257313152880983550627367359679268377306946935308769,
     0,
     10262248129681460754577107459994403264546933638019425,
     10262169835249560168353669274932040867672732791058881,
     10257314338304970510294616256331582568419740288401889,
     0,
     0,
     0,
     0,
     10262248129681460754577107459994403264784428149396545,
     0,
     10262245740311237021204272763351022533681607116129441,
     10262246944551477759655736849549640828429316463109185,
     10267179531687727283010765847738372331155521806898689,
     10262246944551477759655736849549640828429316463109185,
     10257314338598974457516492678135103786865631001907649,
     10262169834955556185809976561520148315667497399206369,
     10262171020379543127679411047543628064638974467055329,
     0,
     0,
     639922188147866614908559348895314766609998097818163898780564673704346565798258742860694342506683294792,
     10262324015926883863965312099691955644951215955878753,
     10262246944257473812433860427746119609983368673514401,
     10262324015926883881489313980671492536369187272893217,
     10262168649825573208686420361704220321687485658018049,
     0,
     10257314338304970510294616256331582568419740288401889,
     10262324015926883863965312099691955644951215955878945,
     0,
     0,
     10262245740311237039002087173724849185747905497899905,
     0,
     0,
     0,
     10262246944257473812433860427746119609983368673514401,
     10262091559339909360572939139054757015485749532892705,
     10262324015926883881489313980671492536369187272893505,
     10262168631009319429902205205053921137722459320553633,
     10262324015926883881489313980671492536369187272893505,
     10257313134358733736862843018885818499056673816645889,
     10267179512577469557004674269539559718819508507223201,
     10262324015926883881489313980671492536369187272893505,
     10252380584854991735480615512485008689902984826003169,
     0,
     10257313153174987497849243764907283240880440944955553,
     10262248129681460754577107459994403264784428149396545,
     10272190337402854453652252177148982434871006532355233,
     10262168649825573208686420361704220321687485658018049,
     0,
     0]) (by decide +kernel)

def mid5 : Line := [(0,0,0),(1,3,2),(2,5,4),(3,4,5),(4,2,1),(5,1,3)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid5_ok : ¬Segment mid5 :=
  early (w := 149263551475814727814681559528324048204897) (by decide +kernel)

def mid6 : Line := [(0,0,0),(1,4,3),(2,2,2),(3,5,1),(4,1,5),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid6_ok : ¬Segment mid6 :=
  late (ws :=
    [0,
     10262248129681459632767173486822337951473934051685857,
     10257313153174988637183179635634391800481303063540161,
     0,
     0,
     0,
     0,
     10262245702384726673545716342243843078642656808382625,
     10262245702384725552009594898721075316289291338756449,
     0,
     10267179493761215796292086086063397447622759663420577,
     10257311930118495277079250706782414453105617535873185,
     0,
     0,
     10267180698001456516945735728737176380559320144823361,
     10262246944257472673099924557019011050382506554929985,
     10247446812294754148172405475979923299395336252197793,
     10267180698001456516945735728737176380559320144823265,
     0,
     10262245702090721586989904049713213300362006164258977,
     10262248129681459632767173486822337951473934051685857,
     0,
     10257313153174988637183179635634391800481303063539873,
     10262245721200980434805929617914605371189711828833057,
     0,
     10267179493761216917828207529586164237432446356970305,
     10262246944551478881465670822721706141739810560820289,
     10262245702384726673545716342243843078642656808382625,
     10262248167607973363105721178775952686905209341494433,
     10262245702384725552009594898721075316055507678900673,
     10262245702384726673545716325923344513611380195963329,
     10267179493761216917828207529586165209976125133046849,
     0,
     10257313153174988637183179635634391800481303063540033,
     10257313153174987515647058208432122602925430546477601,
     10267179493761216917828207529586164237432446356970305,
     0,
     0,
     0,
     10252380584854990631468495950196785608808767840919457,
     10257313153174988637183179635634391800481303063540225,
     10267180698001456516945735728737176380559320144823265,
     0,
     10262248129681459632767173486822337951473934051685857,
     10257313153174988637183179635634391800481303063540161,
     10257313153174987515647058175536117683021700154110305,
     0,
     10262248129681459632767173486822337951473934051685857,
     10262248167607973363105721178775952686905209341494433,
     10257313153174987515647058175536117683021700154110305,
     10262245702384725552009594898721075316289291338756449,
     0,
     10267179493761215796292086069487891092750305883472865,
     642080150139196895363314878824407328912905992619147953632300586480754540769116117700268471037050631432,
     0,
     10267180698001456516945735728737176380559320144823361,
     10257313153174987515647058175536117683021700154110369,
     10242513020918266146962157192513650837716013474117921,
     10252380584854990631468495950196785608808767840919457,
     10267179493467211831272395253376033996726751101342497,
     0,
     0,
     10257313153174988637183179635634391800481303063539873,
     0,
     0,
     10267179493467211831272395253376033996726751087408353,
     10262245702090721586989904066288719655234459944206721,
     10262245702090721586989904066288719655234402868117889,
     0,
     10267180698001455395135801739244612502451390170637473,
     0,
     0,
     10262168649531569226142727664612826334245902468850273,
     10262323996816626155757034964762974604351390694396929,
     0,
     0,
     0,
     10267179493467211831272395253376033996726751087408353,
     0,
     10272113246917191709824703030116541195689339407978753,
     10262324015926882760227005083118520889536602634037089,
     10262323996816626155757034964762974604351390694396929,
     10262248148791717358773265032380153434215075598410625,
     639927147880283829879694639633387636021506122238275253082634566998696031707508200202771599222620173444,
     0,
     10262248148791717358773265032380153434215075598410721,
     10257313153174987515373245645886820132298412261970081,
     0,
     0,
     10262245721200980434805929617914605371189711828833057,
     10262248167901976206315478038036243034649603714422369,
     10262324035037142729305339515976879687527060357134017,
     10262246944551477759655736833229142263865721322579105,
     0,
     10262248148791718480309386475902921196568441068037185,
     10262245702090721586989904066288719655234402868117889,
     0,
     0,
     10257313153174988637183179635634391800481303063540033,
     10272113246917191709824703030116541195689339407978753,
     10262323996816626155757034964762974604351390694396929,
     10262245702384726673545716325923344513845220931908129,
     10257313153174988637183179635634391800481303063540225,
     0,
     639927000113694246379937226695111898673947961028476014930649970370198197772829870955214842907102426376,
     0,
     10262248148791717358773265032380153434215075598410721,
     10257313153174987515373245645886820132298412261970081,
     10262246944257472673099924557019011050382506554929985,
     10262248129681459632767173486822337951473934051685857,
     0,
     10257314376525485962306799380343218453805582545953761,
     0,
     0,
     10262248129975464719322985729881456454978457599583201,
     0,
     10262322792576386556639506749036457079129582638616833,
     10262245721200980434805929617914605371189711828833057,
     10262171058306053510659783793155183772907102033482177,
     10257313153174988637183179635634391800481303063539873,
     0,
     0,
     0,
     10262248148791718480309386475902921196568441068037185,
     10262246944257472673099924557019011050382506554929985,
     10257313134358734876196778889612927058657535935230305,
     10262399826319286278310216410758955891274699649773921,
     10262325201350870841156562893899313082588218065789729,
     10262172300178799510213992040826356664550625096307137,
     10257311911302242637628971387963218908837780000714913,
     10267181921057949876775852127939856177211660704260897,
     0,
     10257313153174987515647058208432122602925430546477601,
     0,
     10262244497850483109408497294339977682674761845292577,
     10262245702090721586989904066288719655234402868117889,
     0,
     10262245702384726673545716342243843078642656808382625,
     10262248129975463597786864302679187257422585082520545,
     10262245702384725552009594898721075316289291338756449,
     10262322792576386556639506749036457079129582638616833,
     10262248129975463597786864302679187257422585082520545,
     0,
     0,
     10262245721200980434805929617914605371189711828833057,
     0,
     10267180698001456516945735728737176380559320144823361,
     10262248129975463597786864302679187257422585082520545,
     639927147953616845283415662241274611377431617161130386569103331587909245439167566946501084775408612616,
     0,
     10262246944257472673099924557019011050382506554929985,
     10267180698001456516945735728737176380559320144823265,
     10262246944257472673099924557019011050382506554929985,
     0,
     10262248148791717358773265048700651999246352210830785,
     10257313134358734876196778905933425623451318036055681,
     10262248148791718480583199021872717312323005572597185,
     0,
     10262249353031958079426914707949937287055309396091681,
     0,
     10262245702384726673545716342243843078642656808382625,
     10262248129975464719322985762777461374648404332094529,
     10262245702384724430199660925549010002978854317134369,
     0,
     0,
     0,
     0,
     10257313134358734876196778905933425623451318036055681,
     10267180698001456516945735728737176380559320144823361,
     10257313134358733754386844932761360310378375526027809,
     10262245702384726673545716325923344513845220931908129,
     10262248129975463597786864319254693612295038862468257,
     10262248129975464719322985762777461374648404332094529,
     10262246944257472673099924557019011050382506554929985,
     10257313134358733754386844932761360310378375526027809,
     10267180698001456516945735728737176380559320144823265,
     10262246944257472673099924557019011050382506554929985,
     0,
     0,
     0,
     10262245721200980434805929617914605371189711828833057,
     10262246944551476638119615406026873066309791729427617,
     10267179474650958070012181977960279494254656908276033,
     10262248148791717358773265048700651999012511474885697,
     10262171077416311236665875355033497820679463116538657,
     0,
     10262245702384724430199660925549010002978854317134369,
     10262322774054135638862862895171287604720099539657505,
     10262169835249559029019733420780438663178051036189025,
     10257313153174988637183179635634391800481303063539873,
     10267179474944960913495751383190365957519775049819105,
     0,
     10262323997110628998966791824023264952095785067324577,
     0,
     10262246944551476638119615406026873066075950993482689,
     0,
     10262323997110628998966791824023264952095785067324577,
     10262246944257472673099924557019011050382506554929985,
     10257237286039820992657196713915979594941736463962465,
     10252379361798498392626875902322273553393270234316321,
     638388702156365840931416256354017358103464208340374509568246249960279986509768754041980742887771350280,
     10277047057109934593557473519702552516184464904086305,
     0,
     10262248129681459632767173486822337951473934051685857,
     0,
     10257311929824490190523438397931286110027531015274209,
     10267184348648686801017000137591703840458914511295905,
     10267179474650958070012181977705271704179696080892065,
     0,
     10267179474650958070012181977705271704179696080892065,
     10262248129975463597786864319254693612061198126523457,
     10262245702384724430199660925549010002978854317134369,
     10267180698001455395135801739244612502451390170637473,
     10267180716817709156396015014660367004923484363703745,
     10257313134358733754386844932761360310144534790083009,
     10262245702384726673545716325923344513611380195963329,
     0,
     10252379361798498392626875902322273553393270234316321,
     639619335718897733161811795268732621875611369128215604606867948607653368723016148761276882753303602244,
     10277047057109934593557473519702552516184464904086305,
     0,
     10262248129681459632767173486822337951473934051685857,
     0,
     10252378138448001068050881200591543436718130659708001,
     10262248148791717358773265048700651999012511474885697,
     10262171077416311236665875355033497820679463116538657,
     0,
     10267179474650958070012181977705271704179696080892161,
     10252379362092500114574323847454085899198785466429601,
     10262169835249559029019733420780438663178051036189025,
     10262245702384724430199660925549010002978854317134369,
     10262245702384725552009594898721075316055507678900673,
     10262168631009319429902205205053921137722459320553633,
     10262325220167123480606842179822503706952382284669825,
     10262168631009319429902205205053921137722459320553729,
     10257314376231481997287108564486369147856988591206945,
     10267181921057949876775852127939856177211660704260897,
     639619335718897733161811795268732621875611369128215604606867948607653368723016148761276882753303602244,
     10262245702384726673545716325923344513611380195963329,
     10277049466472424564767855863518783280920169964468897,
     640849816839841986720540470706193755965848848635712434350605328843963201331578520011922616396968768642,
     10267179493761214674482152096315825779439868861850785,
     640849816839841986720540470706193755965848848635712434350605328843963201331578520011922616396968768642,
     10267179493761214674482152096315825779439868861850785,
     10257313134358732632850723472663086192918715540509025,
     0,
     0,
     10267179493761214674482152096315825779439868861850785,
     10257237286039820992657196713915979594941736463962465]) (by decide +kernel)

def mid7 : Line := [(0,0,0),(1,4,3),(2,5,1),(3,1,2),(4,2,5),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid7_ok : ¬Segment mid7 :=
  early (w := 149336469121522983998926924472946793796609) (by decide +kernel)

def mid8 : Line := [(0,0,0),(1,5,2),(2,1,3),(3,4,5),(4,2,1),(5,3,4)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid8_ok : ¬Segment mid8 :=
  late (ws :=
    [0,
     0,
     0,
     0,
     10257313115248476028380753354307539907499719927078497,
     10262249391252474635998842437227892789950724886677635,
     0,
     0,
     0,
     10262015673682494146176112352791330899115089653510403,
     10262322811392639213613787932514690949550388294603105,
     10262015673682494146176112352791330899115089653510403,
     10262245721200979330793810071946880854892987796313185,
     0,
     0,
     10262245721200979330793810071946880854892987796313185,
     0,
     0,
     0,
     0,
     10257314357415228218776705920909861159742796365935585,
     10262326462627880740034605141145403701344450027071713,
     10262402329763046141214532629338468686039015868213377,
     0,
     0,
     0,
     10262245721200979348591624515471720216470353002034179,
     10257313134358733736862843018885818499290457476502049,
     10262324015926883881763126510320790087326315900978145,
     10262481790802679925571193922818607366249377837713443,
     10257314357415228218776705920909861159742796365935585,
     10262399901584299114231580236607340406018937658470753,
     10261710944452830466652292827294048759055424885567655,
     10257313115248476028380753337987041342702226974514913,
     10257237248113310627200825833218470002901537845747617,
     10297468734222382989523860495713943576215805759492647,
     10257313152880983550627367359679268377073048217527457,
     0,
     10262249391252474635998842437227892789950724886677731,
     10262326462627880740034605141145403701344450027071713,
     10262402329763046141214532629338468686039015868213377,
     0,
     0,
     10262248129975464701798983832326413208688032502621057,
     10262322811392639213613787932514690949550388294603105,
     10262015673682494146176112352791330899115089653510403,
     10262245721200979330793810071946880854892987796313185,
     0,
     10262168611899061703896113626855108525152548208844513,
     10262327648051867681904039610848384885518491218446369,
     10257314338598974457516492645239098867195741345484961,
     10257314338598974457516492645239098867195741345484961,
     10262248129975464701798983832326413208688032502621057,
     0,
     10257313134358733754660657429514652941197933025800449,
     10262324015926883881763126526641288652123751777453025,
     0,
     0,
     0,
     10262091559339909360572939139054757015251965873037217,
     10263028611129251680266514428292429642006098187555367,
     10272113284843702092805075792048595468754959926969217,
     10262399902172307044270961901472051727661033127859811,
     10262092763580150063976399414077798042930133636857473,
     0,
     10262404606529751201402145806929398701278291813623847,
     10262245721200979330793810071946880854892987796313185,
     10262245721200979330793810071946880854892987796313185,
     10262323997110630120502913251225534149651714660476065,
     10262014450625999699310253196405863455999906542063971,
     0,
     0,
     0,
     0,
     0,
     10262399902172307044270961901472051727661033127859811,
     10262092763580150063976399414077798042930133636857473,
     0,
     10262245721200979348591624515471720216470353002034179,
     10262245664752218012238978946832807905565433792106755,
     0,
     0,
     10257313134358733772184659343390194752285851075326305,
     10262168649531569226142727664867834124554704046113249,
     10262248129975464719322985729881456454978457599583201,
     10262323997110630138300727678174867156356626086249537,
     10262479344689691032660913247957060826581182920665219,
     10262014450625999699310253196405863455999906542063875,
     10262323997110630138300727678174867156356626086249537,
     10262245721200979330793810071946880854892987796313185,
     10262245721200979330793810071946880854892987796313185,
     0,
     10262245759421494800603807639228348312248972980180579,
     0,
     10262245721200979330793810071946880854892987796313185,
     10257313115248476028380753354307539907499719927078497,
     10262246944551477777453551276498973835601909360772065,
     0,
     10262245721200979330793810071946880854892987796313185,
     10262015673682494146176112352791330899115089653510403,
     10262168631009319447700019648578760499533608186130689,
     10262245721200979330793810071946880854892987796313185,
     0,
     10261775898160814389754338649269426936202677855801511,
     0,
     10257313134358733772184659359965701107158304855273921,
     10262245721200979330793810071946880854892987796313185,
     10262245721200979330793810071946880854892987796313185,
     10267179493761215813816087966787926548731986493195137,
     10257313152880983550627367359679268377073048217527457,
     0,
     0,
     10262245721200979330793810071946880854892987796313185,
     10262248167901976206315478070677240164712156939261537,
     10262324035037141607495405558870305149406722780403201,
     10262246944551477759655736849549640828896997934998689,
     0,
     0,
     10262248148791718480309386492223419761599717680456481,
     0,
     10262250557860207851656067459266203094296189455927331,
     10262245721200979330793810071946880854892987796313185,
     0,
     10262168631009319429902205221629427492828696760357409,
     10262249353325963148184912540380221348886198130636193,
     10257313134358733754386844916440861745580939649552929,
     10257313134358733772184659359965701107158304855273921,
     0,
     0,
     10262409556380506271000312978465685965104287357219367,
     10217845270628086280146572439936304052197179084591271,
     10277047095330450080617660487785770588777362797021411,
     10262245721200979330793810071946880854892987796313185,
     0,
     10267179512577469557278486815509355834574073011782529,
     10267180716817710277658323928533837216787345601045281,
     10262324015926883881763126526641288652123751777452929,
     10262245721200979330793810071946880854892987796313185,
     10262248148791718498107200952578773268358281153366211,
     10262091559339909360572939139054757015251965873037217,
     10262324015632879916743435694463940781377721946231905,
     10262478159265704055195849973571917113698428070496291,
     10262168631009319447700019648578760499533608186130881,
     0,
     10262168631009319447700019665154266854406061966078401,
     10262245721200979330793810071946880854892987796313185,
     10262245721200979330793810071946880854892987796313185,
     0,
     10262245721200979330793810071946880854892987796313185,
     10262245721200979330793810071946880854892987796313185,
     0,
     0,
     10272343332950195136818522510229590095236694658091043,
     0,
     10272113284843702092805075808369094033552395803444097,
     10262323997110630120502913267546032714449150536950849,
     10262013246385758960858789159168740856112129220309347,
     10262093949592144918087401138016656106838794748322595,
     10262016859400485017469608817348500295497791604507521,
     10262399845723545707918316431521154176467305095034275,
     10262323997110630120502913267546032714449150536950849,
     10262168631009319429902205221629427492828696760357409,
     10262321569813894936007027679446841678488507560117121,
     10262168631009319447700019665154266854406061966078401,
     10262245721200979330793810071946880854892987796313185,
     10262248092342957161754555400260359522250854896001827,
     0,
     0,
     0,
     0,
     10257314357415228218776705920909861159742796365935585,
     0,
     0,
     0,
     0,
     10272113284843702092805075792048595468754959926969217,
     10262478178081957816182250686697376935384738222671907,
     10262478178081957816182250686697376935384738222671907,
     10262324015632879916743435694463940781377721946231905,
     0,
     10257313115248476028380753337987041342702226974514913,
     0,
     10252381732940475137647128641011650472041606680137891,
     0,
     0,
     10262402329763046140940720099689171135315727976073249,
     10262246944551477759655736832974134473790703419106273,
     10262246944551477759655736832974134473790703419106273,
     0,
     10257314357415228218776705920909861159742796365935585,
     10272113284843702092805075792048595468754959926969217,
     10262246944257473794636046033947799313023364807636643,
     0,
     0,
     10252378176668514312038825231902706919519483106013539,
     10262168631009319429902205205053921137722459320553729,
     10227717688570275306211715886674024946986138912993447,
     10296782204387649720299729533343450246142062516810279,
     10257313115248476028380753337987041342702226974514913,
     10262092725653638576983907089857520688068831001037921,
     10262246944551477759655736832974134473790760495195169,
     10257237248113310627200825833218470002901537845747617,
     0,
     10267179512283465592258795999652506528625479057036385,
     0]) (by decide +kernel)

def mid9 : Line := [(0,0,0),(1,5,2),(2,1,4),(3,4,5),(4,3,1),(5,2,3)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid9_ok : ¬Segment mid9 :=
  early (w := 149263551475814711494182994496989453948705) (by decide +kernel)

def mid10 : Line := [(0,0,0),(1,5,4),(2,1,3),(3,4,5),(4,3,2),(5,2,1)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid10_ok : ¬Segment mid10 :=
  early (w := 149263551475814694918676639624593655837665) (by decide +kernel)

def mid11 : Line := [(0,0,0),(1,5,4),(2,2,2),(3,4,5),(4,3,1),(5,1,3)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
lemma mid11_ok : ¬Segment mid11 :=
  late (ws :=
    [10262169834955484407224391630093215394569115191550817,
     10262169854065885690401653038504896719506906987476193,
     0,
     10262169854065885690401653038504896719506906987476193,
     10262248148791790258894971423905360472773003639407393,
     0,
     10262248148791790258894971423905360472773003639407777,
     10262245702090649808404319134861786734369918472495969,
     0,
     0,
     0,
     10262171039489944428106861807540556520346410529173665,
     0,
     10262399882767973539337778267550571409771398532280481,
     639927147880297467466540781234508023573654297800537222192899190429194737100582224242607758284509295748,
     0,
     0,
     10262245702090649808404319134861786734136077736551265,
     0,
     10262169854065885690401653038504896719506906987476193,
     0,
     10262248148791790258894971423905360472773003639407393,
     10262324015926883881763126543216795006996205557400641,
     0,
     10257313152880911772041782444572834021006057680216929,
     10267179493467211831272395220480029076823020695041249,
     0,
     0,
     10262246944551549538241321764656075184964046454146209,
     10262248148791790258894971407329854117900549859460065,
     0,
     0,
     0,
     10262245721200907534684223226389398332631783787836225,
     0,
     0,
     0,
     10262169835249631929141439763089142217034812808344097,
     10262168631009319430176017718382720123648254260130337,
     10262168631009319430176017718382720123648254260130337,
     10262246944257402016324273648235654717370802617300065,
     10262326443223690862368598976618460775376932451271457,
     10262168612193137447501389341242885832295793978880161,
     10262168612193137447501389341242885832295793978880161,
     10267181921058022776897558502889556860897192041399265,
     10262169816139302424549763252953381102982928326532641,
     10252150499409923320606656829290619791958701406194593,
     10267256602769129440098464725548677204007600606299105,
     10262246944257545573221630948544218088940434595926817,
     10262248148791790258894971423905360472773003639407777,
     10262245702090649808404319134861786734369918472495969,
     0,
     10262169835249560150829667361056499056584814741533089,
     0,
     0,
     10262171039489944428106861807540556520346410529173665,
     0,
     10262399882767973539337778267550571409771398532280481,
     639927147953648666319389981703571823794158428108282118694840450827918758517403271772575363610214282504,
     0,
     10262248129975536497908570661308389375842999071294529,
     10262248129975536497908570661308389375842999071294529,
     10262171039783948393400365136726204811987015763641313,
     10262245702384725552009594865825070396151777286533569,
     10262246944257545573221630948544218088940434595926817,
     10262248148791790258894971407329854117900549859460065,
     10262169835249560150829667361056499056584814741533185,
     0,
     10257313152880911772041782444572834021006057680216929,
     0,
     10262245721200907534684223226389398332631783787836225,
     0,
     0,
     0,
     10262245721200907534684223226389398332631783787836225,
     10262324015926812103177541611789862085897880425833441,
     0,
     0,
     10262016877334942271725697503547315282014755458239393,
     10262324015926812103177541611789862085897880425833633,
     0,
     10262246944257402016324273648235654717370802617300065,
     10262169835249560150829667361056499056584814741533025,
     0,
     10262245702384653773424009967294142394957182547333665,
     10262245702384653773424009950718636040084728767385857,
     10262323997110558342191140865768397344074113297523777,
     10262014431809602346104678792420446379632422616551585,
     0,
     10262324015926812103177541611789862085897880425833441,
     10262015673094557994448503056808250028178141767125921,
     0,
     10262249353032102758134205948789568842106722983535681,
     10262169835249631929141439763089142217034812808343873,
     10262092763580150063976399414077798042930133636857665,
     10262169854065885690401653038504896719506907001410337,
     0,
     10262169835249631929141439763089142217034812808344097,
     10262245702384653773424009967294142394957125471244641,
     10262246944257402016324273648235654717370802617300065,
     10262246944257402016324273648235654717370802617300065,
     10262169835249560150829667361056499056584814741533025,
     0,
     10262245702384653773424009967294142394957182547333665,
     10262323997110630120502913251225534149651714660476065,
     639951024101211670353707112257460333293026892901533310914299252373374382948252958075343949337518814472,
     0,
     0,
     10262324015926812103177541611789862085897880425833633,
     10262249353032102758134205948789568842106722983535681,
     10262323997110558342191140849192890988964165005981953,
     10262092763580150063976399414077798042930133636857665,
     10262169835249560150829667361056499056584814741533089,
     10262248148791718480583199021872717312323005572597153,
     10262245702384653773424009967294142394957125471244641,
     0,
     10262246944257402016324273648235654717370802617300065,
     10262245702384725552009594865825070396385560946389345,
     0,
     10262323997110558342191140849192890988964165005981953,
     10262248129975464719322985729881456454978457599583201,
     10262169835249560150829667361056499056584814741532929,
     10262246944257545573221630948544218088940434595926817,
     10262322792576313656243987860757957409518256361902241,
     10262323997110558342191140849192890989201659517576161,
     10262169835249560150829667361056499056584814741533185,
     10262169835249488372244082462525571055156379266388417,
     0,
     0,
     0,
     0,
     0,
     10262245702384653773424009983614640959754618423808449,
     0,
     0,
     0,
     0,
     10262324015926812103177541628110360650929157038253185,
     0,
     10262246944257545573221630948544218088940434595926817,
     10262326443517694827114477279401518885474692293825953,
     10262248148791718480309386508798926116705955120260065,
     10262324015926812103177541628110360650929157038253025,
     10262172281362764449592710370692498279157189461864609,
     10262172281362764449592710370692498279157189461864609,
     10267183162930914576695179467819133990083008213517281,
     10257313134358661976075072530983724940003338286600641,
     0,
     10262248129975464719322985762777461374648404332094529,
     10262248129975464719322985762777461374882187991950465,
     10262245721200907534684223226389398332631783787836225,
     10272192746177411620767012832302500795394637856126657,
     10257236081799509615227896145883337973887234605126081,
     10262246944551405981343964480668010378191793275904993,
     10262324015926883881489314013567497456272917665260321,
     10262324015926883881763126543216795006996205557400641,
     10262169835249631929141439762834134426959851980959905,
     0,
     10262245702384653773424009983614640959754618423808449,
     10262091540817659547082227311335098333320151262367905,
     10262168630715315465156326885695356672752245698052289,
     10262168631009247651590432819596784332378641617457505,
     639892899416446373552994820269573389287450839195229688026544636453295833843673564480224168120755225864,
     10262479381734118828484746295624814095973998575592321,
     0,
     0,
     10262168611899133482481698525386036526347200024133537,
     10262246944257402016324273648235654717370802617300065,
     10262248148791718480309386508798926116705955120259873,
     10262245702384725552009594865825070396385560946389345,
     0,
     0,
     10262324015926883881489314013567497456272917665260321,
     10262325239277454106734640166377037503027578968618401,
     10262248148791790258894971407329854117900549859460065,
     639931800107870535736095606944799243214082892360696702831390629506985819569770558788112771078829782084,
     10262169835249631929141439762834134426959851980959905,
     0,
     10262245702384653773424009983614640959754618423808449,
     10262323997110630120502913267546032714449150536950849,
     639931800107870535736095606944799243214082892360696702831390629506985819569770558788112771078829782084,
     639912423672964491758227464583973939051443275051410053887931345742063047659311860822087419359424332930,
     10262479381734118828484746295624814095973998575592321,
     10262322792576313656243987860757957409518256361902241,
     639912423672964491758227464583973939051443275051410053887931345742063047659311860822087419359424332930,
     10262323997110630120502913267546032714449150536950849,
     10262168631009319429902205221629427492828696760357409,
     0,
     10262168611899061704169926139928899720769598661181249,
     10262245702384653773424009967294142394957125471244641,
     10262245702384653773424009967294142394957125471244641,
     10262246944257402016324273648235654717370802617300065,
     10262326443517694827114477279401518885474692293825953,
     10262248148791718480309386508798926116705955120260065,
     10262325238983378363403176931912038681990373903057793,
     10262171058306126411055302681433683442518428310196673,
     10262171058306126411055302681433683442518428310196673,
     10267180698001528295257508097618806831030626991883329,
     10262245702384725552009594865825070396385560946389345,
     0,
     10262323997110630120502913267546032714449150536950849,
     10267179493761215796018273556414099896899471771280545,
     0,
     10262246944551405981343964480668010377958009616049217,
     0,
     0,
     10262168631009247651590432803276285767347364099073089,
     10262246944551405981343964464092504023085555836101601,
     10262246944551405981343964464092504023085555836101601,
     0,
     10262245702090721586989904049713213300362006164259009,
     10262245702384653773424009983614640959754618423808449,
     0,
     10262245721200907534684223226389398332631783787836225,
     10262168631009247651590432819596784332144857957601729,
     0,
     10262324015926812103177541611789862085897880425833441,
     10262168631009247651590432819596784332144857957601729,
     0,
     10262324015926812103177541611789862085897880425833633,
     10262245721200907534684223226389398332631783787836225,
     10262245702090721586989904033392714735564513211695297,
     10262248167607900462984014869363254052952177961706369,
     10262245702384725552009594865825070396151777286533569,
     10262168631009247651590432803276285767347364099073089,
     0,
     10262324015926883881489314013567497456272917665260321,
     10262246944551477759655736866125147183535610979001505,
     10262246944551477759655736866125147183535610979001505,
     10262246944551477759655736866125147183535610979001505,
     10262245702090649808404319134861786734369918472495969,
     0,
     0,
     0,
     10262245721200907534684223226389398332631783787836225,
     0,
     0,
     10262324015926812103177541611789862085897880425833441,
     639927000113698792242219279365643873764636298556522125981772603789287715473305021030216414946374333704,
     0,
     10262324015926812103177541611789862085897880425833633,
     0,
     10262245721200907534684223226389398332631783787836225,
     10257313115248476028380753321411534987829887346744865,
     10257313115248476028380753321411534987829887346744865,
     10257311930118349476835837989524010215563381502669153,
     10262169835249488372244082462525571055156379266388417,
     10262324015926883881489314013567497456272917665260321,
     10262246944257545573221630948544218088940434595926817]) (by decide +kernel)

lemma exclude : ∀ L ∈ optionsT, ¬Segment L := by
  rw [show optionsT = [mid0,mid1,mid2,mid3,mid4,mid5,mid6,mid7,mid8,mid9,mid10,mid11] by decide +kernel]
  simp [mid0_ok, mid1_ok, mid2_ok, mid3_ok, mid4_ok, mid5_ok, mid6_ok, mid7_ok, mid8_ok, mid9_ok, mid10_ok, mid11_ok]
end Ferry

namespace Ferry
open Finset

-- Independent changes of names on the three axes do not affect the
-- additive or incidence constraints. The five row indices are unchanged.
def digit (n : ℕ) (i : I) := Fin.ofNat 6 (n/6^i.val)
def px (s : ℕ) := digit s
def py (s : ℕ) := digit (s/6^6)
def pz (s : ℕ) := digit (s/6^12)
def move (s : ℕ) (c : C) : C := (px s c.1, py s c.2.1, pz s c.2.2)
def perm (x : I → I) : Bool := cells.all (fun i => cells.all fun j => i == j || x i != x j)
def legal (s : ℕ) : Bool := perm (px s) && perm (py s) && perm (pz s)
def carries (s : ℕ) (L N : Line) := N.all fun d => L.any fun c => move s c == d

def sends (s : ℕ) (L N : Line) := legal s && carries s L leftRow && carries s N rightRow

def moved (s : ℕ) (B : Rows) : Rows := fun i j => move s (B i j)

lemma perm_ok {x} (h : perm x = true) : Function.Bijective x := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro i j e
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h i (mem_cells _)) j (mem_cells _)
  simpa [e] using ht

lemma legal_ok {s} (h : legal s = true) : Function.Bijective (px s) ∧
    Function.Bijective (py s) ∧ Function.Bijective (pz s) := by
  simp only [legal,Bool.and_eq_true] at h
  exact ⟨perm_ok h.1.1,perm_ok h.1.2,perm_ok h.2⟩
lemma move_inj {s} (h : legal s = true) : Function.Injective (move s) := by
  obtain ⟨x,y,z⟩ := legal_ok h
  intro a b e
  exact Prod.ext (x.1 (congrArg Prod.fst e)) (Prod.ext (y.1 (congrArg (·.2.1) e)) (z.1 (congrArg (·.2.2) e)))

variable {B : Rows} {H : Sets} {s : ℕ} {p r a t q : U}

lemma on_move (h : legal s = true) {u c} : On (moved s B u) (move s c) ↔ On (B u) c :=
  ⟨fun ⟨j,e⟩ => ⟨j,move_inj h e⟩, fun ⟨j,e⟩ => ⟨j,congrArg (move s) e⟩⟩

lemma transport (f : Facts B H) (h : legal s = true) : ∃ G, Facts (moved s B) G := by
  obtain ⟨u,v,w⟩ := legal_ok h
  let G : Sets := fun m c => ∃ d, H m d ∧ move s d = c
  have inv {x : I → I} (hx : Function.Bijective x) : ∃ y, Function.Injective y ∧ ∀ i, y (x i) = i :=
    ⟨(Equiv.ofBijective x hx).symm,(Equiv.ofBijective x hx).symm.injective,
      (Equiv.ofBijective x hx).symm_apply_apply⟩
  have lift {c} (hc : Quad (moved s B) c) : ∃ d, Quad B d ∧ move s d = c := by
    obtain ⟨i,hc⟩ := hc
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨l,rfl⟩ := hc j hj
    exact ⟨B j l,⟨i,fun k hk => (on_move h).mp (hc k hk)⟩,rfl⟩
  refine ⟨G,⟨fun i => ⟨u.2.comp (f.full i).1,v.2.comp (f.full i).2.1,w.2.comp (f.full i).2.2⟩,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨x,y,z,hh,hs⟩ := f.sums
    obtain ⟨X,Xi,Xe⟩ := inv u
    obtain ⟨Y,Yi,Ye⟩ := inv v
    obtain ⟨Z,Zi,Ze⟩ := inv w
    refine ⟨x ∘ X,y ∘ Y,z ∘ Z,⟨hh.1.comp Xi,hh.2.1.comp Yi,hh.2.2.comp Zi⟩,?_⟩
    intro i j
    simpa only [ZeroAt,moved,move,Function.comp_apply,Xe,Ye,Ze] using hs i j
  · intro i m he
    obtain ⟨j,hj⟩ := f.hit i m he
    exact ⟨j,_,hj,rfl⟩
  · rintro i j ⟨d,hd,e⟩
    exact f.miss i j ((move_inj h e) ▸ hd)
  · rintro i j _ ⟨c,hc,rfl⟩ ⟨d,hd,e⟩
    exact f.disj i j c hc ((move_inj h e) ▸ hd)
  · rintro m _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩ (e|e|e)
    · exact congrArg _ (f.link _ _ _ hc hd (.inl (u.1 e)))
    · exact congrArg _ (f.link _ _ _ hc hd (.inr (.inl (v.1 e))))
    · exact congrArg _ (f.link _ _ _ hc hd (.inr (.inr (w.1 e))))
  · rintro m n _ _ ne ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩ ⟨e,he,ee⟩ ⟨g,hg,eg⟩
    exact congrArg _ (f.one m n c d ne hc hd ((move_inj h ee) ▸ he) ((move_inj h eg) ▸ hg))
  · intro c d hc hd
    obtain ⟨x,hx,rfl⟩ := lift hc
    obtain ⟨y,hy,rfl⟩ := lift hd
    exact congrArg _ (f.rare _ _ hx hy)

def spans (L : Line) := ∀ i : I, ∃ t ∈ L, t.1 = i
instance (L : Line) : Decidable (spans L) := by unfold spans; infer_instance

lemma pull {L N : Line} (h : carries s L N = true) {c} (hc : c ∈ N) : ∃ u ∈ L, move s u = c := by
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  exact ⟨u,hu,eq_of_beq he⟩

lemma moveLine {L N : Line} (h : legal s = true) (full : Full (moved s B p))
    (hi : Is (B p) L) (ht : carries s L N = true) (hc : spans N) : Is (moved s B p) N := by
  refine exactLine full ?_ hc
  intro c hm
  obtain ⟨u,hu,rfl⟩ := pull ht hm
  exact (on_move h).mpr ((hi _).mpr hu)

lemma renamePair {L N : Line} (f : Facts B H) (hp : Is (B p) L) (hr : Is (B r) N)
    (hs : sends s L N = true) : ∃ G, Facts (moved s B) G ∧ Is (moved s B p) leftRow ∧ Is (moved s B r) rightRow := by
  simp only [sends,Bool.and_eq_true] at hs
  obtain ⟨G,fg⟩ := transport f hs.1.1
  exact ⟨G,fg,moveLine hs.1.1 (fg.full _) hp hs.1.2 (by decide),moveLine hs.1.1 (fg.full _) hr hs.2 (by decide)⟩

lemma Frame.swap (g : Frame p r a t q) : Frame r p a t q := by
  exact ⟨g.pr.symm,g.ar,g.ap,g.tr,g.tp,g.qr,g.qp,g.at',g.aq,g.tq,fun i => by have := g.cover i; tauto⟩
lemma Frame.change (g : Frame p r a t q) : Frame p a r t q := by
  exact ⟨g.ap.symm,g.pr.symm,g.ar.symm,g.tp,g.at'.symm,g.qp,g.aq.symm,g.tr.symm,g.qr.symm,g.tq,
    fun i => by have := g.cover i; tauto⟩
end Ferry

namespace Ferry
open Finset

def anchors : List ℕ := [97500170596470,95148943327590,64587171281190,78692368096950,83393915619390,66937491534750,
    97434865726680,95083638457800,64521866411400,78627063227160,83328610749600,66872186664960,
    97489286451505,95138059182625,64576287136225,78681483951985,83383031474425,66926607389785,
    97413097436750,95061870167870,64500098121470,78605294937230,83306842459670,66850418375030,
    97358676711925,95007449443045,64445677396645,78550874212405,83252421734845,66795997650205,
    97347792566960,94996565298080,64434793251680,78539990067440,83241537589880,66785113505240]
def swaps : List ℕ := [37125818475615,22954661731185,6563391370335,4147514290545]

def choicesA (x y z : C) := rows fun c => touches x c && touches y c && c != z && seed.all (compat c)

def aligns (x y : C) (L : Line) (s : ℕ) :=
  move s x == firstPoint && move s y == nextPoint && carries s low low && carries s L anchor &&
  (sends s leftRow rightRow || sends s rightRow leftRow)

-- Two common points, one of them fourfold. Check all orders of the
-- common points, and all completions of the first extra matching.
set_option maxHeartbeats 2500000 in
lemma align_check : (low.all fun x => low.all fun y => low.all fun z =>
    x == y || x == z || y == z ||
    (choicesA x y z).all (fun L => anchors.any (aligns x y L))) = true := by decide +kernel

lemma normalize {x y z : C} (hx : x ∈ low) (hy : y ∈ low) (hz : z ∈ low)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {L : Line} (hL : L ∈ choicesA x y z) :
    ∃ s, move s x = firstPoint ∧ move s y = nextPoint ∧ carries s low low = true ∧
      carries s L anchor = true ∧ (sends s leftRow rightRow = true ∨ sends s rightRow leftRow = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp align_check _ hx) _ hy) _ hz
  simp only [Bool.or_eq_true, beq_iff_eq, xy, xz, yz, false_or] at h
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp h L hL)
  exact ⟨s,by simpa only [aligns,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc] using hs⟩

-- With no low point the three overlaps must all lie in red or all
-- in sky: any red point clashes with every sky point. Complete just
-- that half rather than enumerating every matching which avoids low.
def common (L N : Line) := (L.filter fun c => N.contains c).length

def turnOK (F L : Line) (s : ℕ) := sends s (low ++ F) L && carries s F low &&
    F.all (fun c => low.contains (move s c))

def halfRows (F : Line) := rows fun c => F.all (touches c) && !low.contains c && seed.all (compat c)

def canTurn (F : Line) := (halfRows F).all fun L => swaps.any (turnOK F L)

lemma red_turn : canTurn red = true := by decide +kernel
lemma sky_turn : canTurn sky = true := by decide +kernel
end Ferry

namespace Ferry
open Finset

variable {B : Rows} {H : Sets} {p r a t q : U}

def Excluded := ∀ L ∈ optionsT, ¬ Segment L

lemma anchored (ex : Excluded) (f : Facts B H) (g : Frame p r a t q)
    (hp : Is (B p) leftRow) (hr : Is (B r) rightRow) (ha : Is (B a) anchor)
    (hy : On (B t) firstPoint) (hz : ¬ On (B t) nextPoint)
    (hq : ∀ c ∈ low, ¬ On (B q) c) : False := by
  have h : ∀ c, On (B t) c → (touches firstPoint c && c != nextPoint &&
      (seed ++ anchor).all (compat c)) = true := by
    intro c hc
    have ne : c ≠ nextPoint := fun e => hz (e ▸ hc)
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨touch_ok ((f.full t).link hy hc),bne_iff_ne.mpr ne⟩,
        f.fit ((known_seed hp hr).add ha.known) hc⟩
  obtain ⟨L,hm,ht⟩ := enum (f.full t) h
  exact ex L hm ⟨B,H,p,r,a,t,q,f,g,hp,hr,ha,ht,hy,hq⟩

lemma high (ex : Excluded) (f : Facts B H) (g : Frame p r a t q)
    (hp : Is (B p) leftRow) (hr : Is (B r) rightRow)
    {x y z : C} (hx : x ∈ low) (hy : y ∈ low) (hz : z ∈ low)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ax : On (B a) x) (ay : On (B a) y) (az : ¬On (B a) z)
    (tx : On (B t) x) (ty : ¬On (B t) y) (hq : ∀ c ∈ low, ¬ On (B q) c) : False := by
  have h : ∀ c, On (B a) c → (touches x c && touches y c && c != z &&
      seed.all (compat c)) = true := by
    intro c hc
    have ne : c ≠ z := fun e => az (e ▸ hc)
    simp only [Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨⟨touch_ok ((f.full a).link ax hc),touch_ok ((f.full a).link ay hc)⟩,ne⟩,
      f.fit (known_seed hp hr) hc⟩
  obtain ⟨L,hm,ha⟩ := enum (f.full a) h
  obtain ⟨s,hsx,hsy,hd,hl,he⟩ := normalize hx hy hz xy xz yz hm
  have finish {i j R S} (gi : Frame i j a t q) (hi : Is (B i) R) (hj : Is (B j) S)
      (hs : sends s R S = true) : False := by
    obtain ⟨G,fg,h0,h1⟩ := renamePair f hi hj hs
    have le : legal s = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).1
    apply anchored ex fg gi h0 h1 (moveLine le (fg.full _) ha hl (by decide))
    · rw [← hsx]; exact (on_move le).mpr tx
    · rw [← hsy]; exact mt (on_move le).mp ty
    · intro c hc
      obtain ⟨u,hu,rfl⟩ := pull hd hc
      exact mt (on_move le).mp (hq _ hu)
  exact he.elim (finish g hp hr) (finish g.swap hr hp)

def Clean (r : Row) (L : Line) := ∀ c ∈ L, ¬ On r c

def tri (a t q : U) : J → U := ![a,t,q]
def core : J → C := ![(0,0,0),(1,1,1),(2,2,2)]
lemma core_eq (c : C) : c ∈ low ↔ ∃ j, c = core j := by
  simp only [low,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩; fin_cases j <;> decide

lemma hub_any (f : Facts B H) (g : Frame p r a t q) (hp : Is (B p) leftRow) (hr : Is (B r) rightRow) :
    ∃ d, Hub B H p r (tri a t q) d ∧ ∀ c, c ∈ low ↔ ∃ j, c = d j := by
  have cover (i) : i = p ∨ i = r ∨ ∃ j, i = tri a t q j := by
    rcases g.cover i with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨0,h⟩)
    · exact .inr (.inr ⟨1,h⟩)
    · exact .inr (.inr ⟨2,h⟩)
  have other (j) : tri a t q j ≠ p ∧ tri a t q j ≠ r := by
    fin_cases j
    · exact ⟨g.ap,g.ar⟩
    · exact ⟨g.tp,g.tr⟩
    · exact ⟨g.qp,g.qr⟩
  have tri_inj : Function.Injective (tri a t q) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [tri,g.at',g.aq,g.tq,g.at'.symm,g.aq.symm,g.tq.symm]
  have both (j) : On (B p) (core j) ∧ On (B r) (core j) := by
    have hm := (core_eq _).mpr ⟨j,rfl⟩
    exact ⟨(hp _).mpr (List.mem_append_left _ hm),(hr _).mpr (List.mem_append_left _ hm)⟩
  obtain ⟨d,h,hd⟩ := hub_exists f g.pr cover other tri_inj both (by
    intro w wi wj
    obtain ⟨u,hu,hw⟩ := low_hit f hp hr wi wj
    obtain ⟨j,rfl⟩ := (core_eq _).mp hu
    exact ⟨_,hw⟩)
  choose v hv using hd
  have hv' : Function.Injective v := fun i j eq => h.id ((hv i).trans ((congrArg core eq).trans (hv j).symm))
  have hs := ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv',rfl⟩).2
  refine ⟨d,h,fun c => (core_eq c).trans ⟨?_,?_⟩⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,rfl⟩ := hs j
    exact ⟨k,(hv k).symm⟩
  · rintro ⟨j,rfl⟩;exact ⟨_,hv j⟩

-- Applying the capacity matrix to ANY two rows of the seed type
-- now shows their intersection occurs nowhere else.
lemma clean (ex : Excluded) (f : Facts B H) (g : Frame p r a t q)
    (hp : Is (B p) leftRow) (hr : Is (B r) rightRow) (u) (up : u ≠ p) (ur : u ≠ r) :
    Clean (B u) low := by
  classical
  obtain ⟨d,h,hd⟩ := hub_any f g hp hr
  let b := tri a t q
  let m : Mat := fun i j => decide (On (B (b i)) (d j))
  have hm (i j) : m i j = true ↔ On (B (b i)) (d j) := decide_eq_true_iff
  rcases matrix_ok f h hm with zero|⟨i,j,k,ij,ik,jk,ij',ik',jk',hk⟩
  · intro c hc huc
    obtain ⟨l,rfl⟩ := (hd _).mp hc
    obtain ⟨w,rfl⟩ := ((h.cover u).resolve_left up).resolve_left ur
    exact Bool.false_ne_true ((zero w l).symm.trans ((hm _ _).mpr huc))
  have g' : Frame p r (b i) (b j) (b k) := by
    refine ⟨g.pr,(h.outside i).1,(h.outside i).2,(h.outside j).1,(h.outside j).2,
      (h.outside k).1,(h.outside k).2,h.ib.ne ij,h.ib.ne ik,h.ib.ne jk,?_⟩
    intro z
    rcases h.cover z with h'|h'|⟨l,rfl⟩
    · exact .inl h'
    · exact .inr (.inl h')
    have cover3 : ∀ i j k l : J, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by decide
    rcases cover3 i j k l ij ik jk with rfl|rfl|rfl <;> simp [b]
  have mem (i) := (hd (d i)).mpr ⟨i,rfl⟩
  apply False.elim
  refine high ex f g' hp hr (mem k) (mem j) (mem i) (h.id.ne jk.symm) (h.id.ne ik.symm) (h.id.ne ij.symm)
    ((hm _ _).mp ik') ((hm _ _).mp ij') (f.notOn (h.data i)) ((hm _ _).mp jk') (f.notOn (h.data j)) ?_
  intro c hc he
  obtain ⟨l,rfl⟩ := (hd _).mp hc
  exact Bool.false_ne_true ((hk l).symm.trans ((hm _ _).mpr he))
end Ferry

namespace Ferry
open Finset

-- A meeting with the fourth row determines a second point. Indeed, for a
-- point outside the seed and agreeing with none of its triples in two
-- places, at most one point on one of the two halves is available.
def pin (L : Line) (c : C) := L.any fun d => c != d &&
  L.all (fun v => !touches c v || v == d)

def pinned (F : Line) := cells.all fun i => cells.all fun j => cells.all fun k =>
  let c := (i,j,k)
  !((low ++ F).all (sep c)) || pin low c || pin F c

lemma red_pin : pinned red = true := by decide +kernel
lemma sky_pin : pinned sky = true := by decide +kernel

lemma pin_ok {L : Line} {c : C} (h : pin L c = true) :
    ∃ d, c ≠ d ∧ ∀ v ∈ L, Link c v → v = d := by
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨hn,hs⟩ := (Bool.and_eq_true _ _).mp hd
  refine ⟨_,bne_iff_ne.mp hn,fun v hv l => ?_⟩
  simpa [touch_ok l] using List.all_eq_true.mp hs v hv

lemma pinned_ok {F : Line} (h : pinned F = true) {c : C} (hsep : (low ++ F).all (sep c) = true) :
    pin low c = true ∨ pin F c = true := by
  obtain ⟨i,j,k⟩ := c
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (mem_cells _)) j
    (mem_cells _)) k (mem_cells _)
  simp only [hsep,Bool.not_true,Bool.false_or,Bool.or_eq_true] at e
  exact e

variable {B : Rows} {H : Sets} {p r a t q : U} {L F : Line} {s : ℕ}

lemma mark {K} {c : C} {W : Type} {w : W → M} (f : Facts B H) (h : pin K c = true)
    (hw : ∀ i, Hits (H (w i)) K) : ∃ d, c ≠ d ∧ ∀ i, H (w i) c → H (w i) d := by
  obtain ⟨d,ne,e⟩ := pin_ok h
  refine ⟨d,ne,fun i hi => ?_⟩
  obtain ⟨v,hv,hh⟩ := hw i
  exact (e _ hv (f.link _ _ _ hi hh)) ▸ hh

-- The six external labels and the internal label omitting q meet all of
-- p,r,a,t. A pinned meeting on t cannot be shared by two such labels.
lemma crowd (f : Facts B H) (g : Frame p r a t q) (hp : Is (B p) (low ++ F)) (hf : pinned F = true)
    (ct : Clean (B t) low) (cf : Clean (B t) F)
    (hits : ∀ w, w ≠ own p → w ≠ own r → w ≠ own a → Hits (H w) low ∧ Hits (H w) F) : False := by
  let w : Option I → M := fun i => i.elim (own q) out
  have inj : Function.Injective w := by
    intro i j;cases i <;> cases j <;> simp [w,own,out]
  have neq (i) {u} (hu : q ≠ u) : w i ≠ own u := by cases i <;> simp [w,own,out,hu]
  have markBoth (i) := hits (w i) (neq i g.qp) (neq i g.qr) (neq i g.aq.symm)
  refine seven_into_six (fun i => H (w i)) (B t) (by simp [I])
    (fun i => f.hit t _ (neq i g.tq.symm)) (fun i j c d h => f.one _ _ c d (inj.ne h)) ?_
  intro j
  have hs : (low ++ F).all (sep (B t j)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    apply f.separate (show On (B t) (B t j) from ⟨j,rfl⟩) ((hp _).mpr hc)
    intro eq
    exact (List.mem_append.mp hc).elim (fun h => ct _ h ⟨j,eq⟩) (fun h => cf _ h ⟨j,eq⟩)
  rcases pinned_ok hf hs with h|h
  · exact mark (w := w) f h (fun i => (markBoth i).1)
  · exact mark (w := w) f h (fun i => (markBoth i).2)

-- The new seed pair enforces the same common-point rule before transport.
lemma hitsHalf (f : Facts B H) (hp : Is (B p) (low ++ F)) (ha : Is (B a) L)
    (ht : turnOK F L s = true) {w} (wp : w ≠ own p) (wa : w ≠ own a) : Hits (H w) F := by
  simp only [turnOK,Bool.and_eq_true] at ht
  obtain ⟨G,fg,h0,h1⟩ := renamePair f hp ha ht.1.1
  have le : legal s = true := by
    have h := ht.1.1; simp only [sends,Bool.and_eq_true] at h; exact h.1.1
  obtain ⟨x,y,z⟩ := legal_ok le
  obtain ⟨i,hi⟩ := f.hit p _ wp
  obtain ⟨j,hj⟩ := f.hit a _ wa
  have back {c} (hc : H w c) (hm : move s c ∈ low) : Hits (H w) F := by
    obtain ⟨u,hu,he⟩ := pull ht.1.2 hm
    exact ⟨c,move_inj le he ▸ hu,hc⟩
  rcases List.mem_append.mp ((h0 _).mp ⟨i,rfl⟩) with h|h
  · exact back hi h
  rcases List.mem_append.mp ((h1 _).mp ⟨j,rfl⟩) with h'|h'
  · exact back hj h'
  have clash : ∀ c ∈ red, ∀ d ∈ sky, ¬ Link c d := by simp [red,sky,Link]
  apply False.elim
  apply clash _ h _ h'
  rintro (e|e|e)
  · exact congrArg (move s) (f.link _ _ _ hi hj (.inl (x.1 e)))
  · exact congrArg (move s) (f.link _ _ _ hi hj (.inr (.inl (y.1 e))))
  · exact congrArg (move s) (f.link _ _ _ hi hj (.inr (.inr (z.1 e))))

lemma again (ex : Excluded) (f : Facts B H) (g : Frame p r a t q) (hp : Is (B p) (low ++ F))
    (ha : Is (B a) L) (ht : turnOK F L s = true) : Clean (B t) F := by
  simp only [turnOK,Bool.and_eq_true] at ht
  obtain ⟨G,fg,h0,h1⟩ := renamePair f hp ha ht.1.1
  intro c hc h
  obtain ⟨j,rfl⟩ := h
  exact clean ex fg g.change h0 h1 _ g.tp g.at'.symm _
    (List.contains_iff_mem.mp (List.all_eq_true.mp ht.2 _ hc)) ⟨j,rfl⟩

def overlap (r s : Row) := (univ.filter fun j => ∃ l, r j = s l).card

lemma ov_le {r a : Row} {R L : Line} (f : Full r) (h : Is r R) (ha : Is a L) :
    overlap r a ≤ common R L := by
  have inj : Function.Injective r := fun _ _ e => inj_surj f.1 (congrArg Prod.fst e)
  have le : overlap r a ≤ (R.filter fun c => L.contains c).toFinset.card := by
    apply card_le_card_of_injOn r
    · intro i hi
      obtain ⟨j,e⟩ := (mem_filter.mp hi).2
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(h _).mp ⟨i,rfl⟩,
        List.contains_iff_mem.mpr ((ha _).mp ⟨j,e.symm⟩)⟩)
    · exact inj.injOn
  exact le.trans (List.toFinset_card_le _)

lemma wholeHalf {a : Row} (fa : Full a) (ha : Is a L) (na : Clean a low)
    (hs : 3 ≤ common leftRow L + common rightRow L) :
    (∀ c ∈ red, On a c) ∨ (∀ c ∈ sky, On a c) := by
  have empty {K} (h : Clean a K) : K.filter (fun c => L.contains c) = [] := by
    refine List.filter_eq_nil_iff.mpr fun c hc hm => h c hc ((ha _).mpr ?_)
    exact List.contains_iff_mem.mp hm
  have all_of_length {K : Line} (h : K.length ≤ (K.filter fun c => L.contains c).length) :
      ∀ c ∈ K, On a c := by
    have eq := List.filter_sublist.eq_of_length_le h
    exact fun c hc => (ha _).mpr (List.contains_iff_mem.mp (List.filter_eq_self.mp eq c hc))
  simp only [leftRow,rightRow,common,List.filter_append,empty na,List.nil_append] at hs
  by_cases h : ∃ c ∈ red, On a c
  · obtain ⟨c,hc,ho⟩ := h
    have bad : ∀ u ∈ red, ∀ v ∈ sky, ¬ Link u v := by simp [red,sky,Link]
    have no : Clean a sky := fun d hd hd' => bad _ hc _ hd (fa.link ho hd')
    rw [empty no, List.length_nil,Nat.add_zero] at hs
    exact .inl (all_of_length (K := red) hs)
  · have no : Clean a red := fun c hc ho => h ⟨c,hc,ho⟩
    rw [empty no, List.length_nil,Nat.zero_add] at hs
    exact .inr (all_of_length (K := sky) hs)

lemma turn (f : Facts B H) (hp : Is (B p) leftRow) (hr : Is (B r) rightRow)
    (na : Clean (B a) low) (hc : ∀ c ∈ F, On (B a) c) (ht : canTurn F = true) :
    ∃ N s, Is (B a) N ∧ turnOK F N s = true := by
  obtain ⟨N,hm,ha⟩ := enum (P := fun c => F.all (touches c) && !low.contains c && seed.all (compat c))
    (f.full a) (fun c h => by
      simp only [Bool.and_eq_true,List.all_eq_true]
      exact ⟨⟨fun d hd => touch_ok ((f.full a).link h (hc d hd)),
        by simp [show c ∉ low from fun e => na _ e h]⟩,List.all_eq_true.mp (f.fit (known_seed hp hr) h)⟩)
  obtain ⟨s,_,hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht N hm)
  exact ⟨N,s,ha,hw⟩

lemma finish (ex : Excluded) (f : Facts B H) (g : Frame p r a t q)
    (hp : Is (B p) leftRow) (hr : Is (B r) rightRow)
    (ho : 3 ≤ overlap (B p) (B a) + overlap (B r) (B a)) : False := by
  have na := clean ex f g hp hr _ g.ap g.ar
  have nt := clean ex f g hp hr _ g.tp g.tr
  let L := cells.map (B a)
  have ha : Is (B a) L := by
    intro c
    exact ⟨fun ⟨i,hi⟩ => List.mem_map.mpr ⟨i,mem_cells _,hi⟩,
      fun h => by obtain ⟨i,_,hi⟩ := List.mem_map.mp h; exact ⟨i,hi⟩⟩
  have hs := ho.trans (Nat.add_le_add (ov_le (f.full _) hp ha) (ov_le (f.full _) hr ha))
  rcases wholeHalf (f.full a) ha na hs with h|h
  · obtain ⟨_,_,hn,e⟩ := turn f hp hr na h red_turn
    exact crowd f g hp red_pin nt (again ex f g hp hn e)
      (fun _ wi wj wk => ⟨low_hit f hp hr wi wj,hitsHalf f hp hn e wi wk⟩)
  · obtain ⟨_,_,hn,e⟩ := turn f hp hr na h sky_turn
    exact crowd f g.swap hr sky_pin nt (again ex f g.swap hr hn e)
      (fun _ wi wj wk => ⟨low_hit f hp hr wj wi,hitsHalf f hr hn e wi wk⟩)
end Ferry

namespace Ferry
open Finset
lemma solution (B : Rows) {H : Sets} (f : Facts B H) (e0 : code (B 0) = 48929514048)
    (e1 : code (B 1) = 38079111744)
    (ho : 3 ≤ overlap (B 0) (B 2) + overlap (B 1) (B 2)) : False := by
  have left : Is (B 0) leftRow := by
    refine exactLine (f.full _) ?_ (by decide)
    have chk : ∀ c ∈ leftRow, decode 48929514048 c.1 = c := by simp [leftRow,low,red]; decide
    intro c hc
    obtain ⟨j,hj⟩ := from_code (f.full _) e0 c.1
    exact ⟨j,hj.trans (chk _ hc)⟩
  have right : Is (B 1) rightRow := by
    refine exactLine (f.full _) ?_ (by decide)
    have chk : ∀ c ∈ rightRow, decode 38079111744 c.1 = c := by simp [rightRow,low,sky]; decide
    intro c hc
    obtain ⟨j,hj⟩ := from_code (f.full _) e1 c.1
    exact ⟨j,hj.trans (chk _ hc)⟩
  have g : Frame 0 1 2 3 4 := by constructor <;> decide
  exact finish exclude f g left right ho
end Ferry

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro B H full sums hit miss _ disj link one rare _ h0 h1 ho
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := sums
  exact Ferry.solution B (H := H) ⟨full,⟨x,y,z,⟨hx,hy,hz⟩,hs⟩,hit,miss,disj,link,one,rare⟩ h0 h1 ho
