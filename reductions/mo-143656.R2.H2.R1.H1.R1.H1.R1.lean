import OMAReductions.R_mo_143656_R2_H2_R1_H1_R1

-- Credit: @PythonProgrammer77
-- Uses the geometric and recoloring lemmas of @dywsy21 and the reductions of @Eloitor.

/-!
Pairs at a deletion and exchange of two color palettes

This is the five-color step in the linear case of MO 143656.
The boundary and exterior clique lemmas in @dywsy21's reduction apply
to arbitrary palette sizes. The transfer argument here adapts its
move_unique to five colors and keeps track of every class size.

At a vertex of degree five, four pairs would force a configuration
on nine points. Two of the four boundary members must be nonadjacent.
Coordinate equalities force all eight members of the pairs onto two
parallel fibers. Both are then full. An exterior occurrence of the
remaining color has at most two neighbors on each of these fibers
and none elsewhere, violating minimum degree five.

Independently, optimize the number of classes with three or more
members at any deletion. If a pair remains, each of the other classes
contributes its size plus three times its number of points missing that
pair. Each contribution is at most six and their sum is at least
four times the order minus 51. Thus the order is at most eighteen.

The remaining large-order case has a balanced coloring at every
deletion. At the marked deletion we maximize the size of a part
using three colors, leaving two colors for the remainder. This
bounds the degree in the remainder and forces the opposite-side
condition in the exchange problem below.
-/

namespace OMA.R_mo_143656_R2_H2_R1_H1_R1_H1_R1

open OMA.R_mo_143656_R2_H2_R1_H1_R1 Finset

section Rows

variable {V : Type} [DecidableEq V] {T : Finset V} {L : Fin 3 → V → V}
    {E : V → V → Prop} {x : V}
    (edge : ∀ p q, E p q ↔ ∃ h, L h p = L h q)
    (cap : ∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)

set_option maxHeartbeats 3800000 in
include edge cap lin in
/-- Four pairs, each with one endpoint at the boundary. The other endpoints
form a clique. Any two nonadjacent boundary points jointly see that clique.
In a linear system on three coordinates, two parallel fibers cover all eight
points. We split on coordinate equalities only, with no bound on the ambient
vertex set. -/
lemma twoRows (hx : x ∈ T) (I : Finset (Fin 5)) (four : I.card = 4)
    (U W : Fin 5 → V)
    (tu : ∀ i ∈ I, U i ∈ T) (tw : ∀ i ∈ I, W i ∈ T)
    (ux : ∀ i ∈ I, x ≠ U i)
    (uu : Set.InjOn U ↑I) (ww : Set.InjOn W ↑I)
    (uw : ∀ i ∈ I, ∀ j ∈ I, U i ≠ W j)
    (inward : ∀ i ∈ I, E x (U i))
    (outward : ∀ i ∈ I, ¬ E x (W i))
    (mates : ∀ i ∈ I, ¬ E (U i) (W i))
    (cl : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → E (W i) (W j))
    (joint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ k ∈ I,
      E (U i) (U j) ∨ E (U i) (W k) ∨ E (U j) (W k)) :
    ∃ t y z, ∀ i ∈ I,
      (L t (U i) = L t y ∨ L t (U i) = L t z) ∧
      (L t (W i) = L t y ∨ L t (W i) = L t z) := by
  have hole : ∃ p ∈ I, ∃ q ∈ I, p ≠ q ∧ ¬ E (U p) (U q) := by
    by_contra! complete
    have sub : insert x (I.image U) ⊆ T := by
      simpa [insert_subset_iff, hx, image_subset_iff] using tu
    have clique : (↑(insert x (I.image U)) : Set V).Pairwise E := by
      intro a ha b hb ab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_image] at ha hb
      rcases ha with rfl | ⟨i, hi, rfl⟩ <;> rcases hb with rfl | ⟨j, hj, rfl⟩
      · exact (ab rfl).elim
      · exact inward j hj
      · obtain ⟨k, e⟩ := (edge _ _).mp (inward i hi)
        exact (edge _ _).mpr ⟨k, e.symm⟩
      · exact complete i hi j hj (fun h => ab (congrArg U h))
    have h := clique_bound edge cap lin _ sub clique
    have out : x ∉ I.image U := by
      rintro hh
      obtain ⟨i, hi, e⟩ := mem_image.mp hh
      exact ux i hi e.symm
    rw [card_insert_of_notMem out, card_image_iff.mpr uu, four] at h
    omega
  obtain ⟨p, hp, q, hq, pq, non⟩ := hole
  obtain ⟨i, xu⟩ := (edge _ _).mp (inward p hp)
  obtain ⟨j, xv⟩ := (edge _ _).mp (inward q hq)
  have ij : i ≠ j := by
    rintro rfl
    exact non ((edge _ _).mpr ⟨i, xu.symm.trans xv⟩)
  obtain ⟨t, it, jt, all⟩ :
      ∃ t : Fin 3, i ≠ t ∧ j ≠ t ∧ ∀ k : Fin 3, k = i ∨ k = j ∨ k = t := by
    revert ij
    exact (by decide : ∀ a b : Fin 3, a ≠ b →
      ∃ t : Fin 3, a ≠ t ∧ b ≠ t ∧ ∀ k : Fin 3, k = a ∨ k = b ∨ k = t) i j
  have test (a b : V) :
      E a b ↔ L i a = L i b ∨ L j a = L j b ∨ L t a = L t b := by
    rw [edge]
    constructor
    · rintro ⟨k, e⟩
      rcases all k with rfl | rfl | rfl <;> simp [e]
    · rintro (e | e | e)
      · exact ⟨i, e⟩
      · exact ⟨j, e⟩
      · exact ⟨t, e⟩
  have thin {a b : V} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) :
      (L i a = L i b → L j a ≠ L j b) ∧ (L i a = L i b → L t a ≠ L t b) ∧
      (L j a = L j b → L t a ≠ L t b) :=
    ⟨fun h g => ab (lin _ ha _ hb _ _ ij h g), fun h g => ab (lin _ ha _ hb _ _ it h g),
      fun h g => ab (lin _ ha _ hb _ _ jt h g)⟩
  have two : ((I.erase p).erase q).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨pq.symm, hq⟩), card_erase_of_mem hp, four]
  obtain ⟨m, n, mn, rest⟩ := card_eq_two.mp two
  have rm : m ∈ (I.erase p).erase q := by simp [rest]
  have rn : n ∈ (I.erase p).erase q := by simp [rest]
  simp only [mem_erase] at rm rn
  obtain ⟨mq, mp, hm⟩ := rm
  obtain ⟨nq, np, hn⟩ := rn
  have splitI (k) (hk : k ∈ I) : k = p ∨ k = q ∨ k = m ∨ k = n := by
    by_cases a : k = p
    · exact .inl a
    by_cases b : k = q
    · exact .inr (.inl b)
    have h : k ∈ (I.erase p).erase q := mem_erase.mpr ⟨b, mem_erase.mpr ⟨a, hk⟩⟩
    exact .inr (.inr (by simpa [rest] using h))
  simp only [test] at non inward outward mates cl joint
  have badp := mates p hp
  have badq := mates q hq
  have extp := outward p hp
  have extq := outward q hq
  have extm := outward m hm
  have extn := outward n hn
  have epq := cl p hp q hq pq
  have epm := cl p hp m hm mp.symm
  have epn := cl p hp n hn np.symm
  have eqm := cl q hq m hm mq.symm
  have eqn := cl q hq n hn nq.symm
  have emn := cl m hm n hn mn
  have hpqp := joint p hp q hq pq p hp
  have hpqq := joint p hp q hq pq q hq
  have hpqm := joint p hp q hq pq m hm
  have hpqn := joint p hp q hq pq n hn
  have lupwq := thin (tu p hp) (tw q hq) (uw p hp q hq)
  have lupwm := thin (tu p hp) (tw m hm) (uw p hp m hm)
  have lupwn := thin (tu p hp) (tw n hn) (uw p hp n hn)
  have luqwp := thin (tu q hq) (tw p hp) (uw q hq p hp)
  have luqwm := thin (tu q hq) (tw m hm) (uw q hq m hm)
  have luqwn := thin (tu q hq) (tw n hn) (uw q hq n hn)
  have lwpwq := thin (tw p hp) (tw q hq) (fun e => pq (ww hp hq e))
  have lwpwm := thin (tw p hp) (tw m hm) (fun e => mp.symm (ww hp hm e))
  have lwpwn := thin (tw p hp) (tw n hn) (fun e => np.symm (ww hp hn e))
  have lwqwm := thin (tw q hq) (tw m hm) (fun e => mq.symm (ww hq hm e))
  have lwqwn := thin (tw q hq) (tw n hn) (fun e => nq.symm (ww hq hn e))
  have lwmwn := thin (tw m hm) (tw n hn) (fun e => mn (ww hm hn e))
  -- The two boundary points p and q see complementary pairs in the third direction.
  have layout : L t (U p) = L t (W q) ∧ L t (U q) = L t (W p) ∧
      ((L t (U p) = L t (W m) ∧ L t (U q) = L t (W n)) ∨
       (L t (U p) = L t (W n) ∧ L t (U q) = L t (W m))) := by
    grind (splits := 1000) only
  have xm := inward m hm
  have xn := inward n hn
  have badm := mates m hm
  have badn := mates n hn
  have hpmp := joint p hp m hm mp.symm p hp
  have hpmq := joint p hp m hm mp.symm q hq
  have hpmm := joint p hp m hm mp.symm m hm
  have hpmn := joint p hp m hm mp.symm n hn
  have hpnp := joint p hp n hn np.symm p hp
  have hpnq := joint p hp n hn np.symm q hq
  have hpnm := joint p hp n hn np.symm m hm
  have hpnn := joint p hp n hn np.symm n hn
  have hqmp := joint q hq m hm mq.symm p hp
  have hqmq := joint q hq m hm mq.symm q hq
  have hqmm := joint q hq m hm mq.symm m hm
  have hqmn := joint q hq m hm mq.symm n hn
  have hqnp := joint q hq n hn nq.symm p hp
  have hqnq := joint q hq n hn nq.symm q hq
  have hqnm := joint q hq n hn nq.symm m hm
  have hqnn := joint q hq n hn nq.symm n hn
  have hmnp := joint m hm n hn mn p hp
  have hmnq := joint m hm n hn mn q hq
  have hmnm := joint m hm n hn mn m hm
  have hmnn := joint m hm n hn mn n hn
  have lxup := thin hx (tu p hp) (ux p hp)
  have lxuq := thin hx (tu q hq) (ux q hq)
  have lxum := thin hx (tu m hm) (ux m hm)
  have lxun := thin hx (tu n hn) (ux n hn)
  have lupum := thin (tu p hp) (tu m hm) (fun e => mp.symm (uu hp hm e))
  have lupun := thin (tu p hp) (tu n hn) (fun e => np.symm (uu hp hn e))
  have luqum := thin (tu q hq) (tu m hm) (fun e => mq.symm (uu hq hm e))
  have luqun := thin (tu q hq) (tu n hn) (fun e => nq.symm (uu hq hn e))
  have lumun := thin (tu m hm) (tu n hn) (fun e => mn (uu hm hn e))
  have lumwp := thin (tu m hm) (tw p hp) (uw m hm p hp)
  have lumwq := thin (tu m hm) (tw q hq) (uw m hm q hq)
  have lumwn := thin (tu m hm) (tw n hn) (uw m hm n hn)
  have lunwp := thin (tu n hn) (tw p hp) (uw n hn p hp)
  have lunwq := thin (tu n hn) (tw q hq) (uw n hn q hq)
  have lunwm := thin (tu n hn) (tw m hm) (uw n hn m hm)
  -- The two remaining boundary points are forced onto those same two fibers.
  have cover : (L t (U p) = L t (U m) ∨ L t (U q) = L t (U m)) ∧
      (L t (U p) = L t (U n) ∨ L t (U q) = L t (U n)) := by
    grind (splits := 1000) only
  refine ⟨t, U p, U q, ?_⟩
  intro k hk
  rcases splitI k hk with rfl | rfl | rfl | rfl <;> grind only


include edge lin in
/-- A vertex outside two parallel fibers sees at most four points in their union. -/
lemma outsideRows (S : Finset V) (sub : S ⊆ T) (t : Fin 3) (a b z : V)
    (cover : ∀ v ∈ S, L t v = L t a ∨ L t v = L t b)
    (za : L t z ≠ L t a) (zb : L t z ≠ L t b) (near : ∀ v ∈ S, E z v) :
    S.card ≤ 4 := by
  have bound (p : V) (off : L t z ≠ L t p) :
      (S.filter (fun v => L t v = L t p)).card ≤ 2 :=
    off_fiber edge lin _ (Subset.trans (filter_subset _ _) sub)
      (fun _ h => (mem_filter.mp h).2) off (fun v h => near v (mem_filter.mp h).1)
  refine le_trans (card_le_card (t := (S.filter (fun v => L t v = L t a)) ∪
    (S.filter (fun v => L t v = L t b))) ?_) ?_
  · intro v hv
    rcases cover v hv with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, e⟩)
  · exact (card_union_le _ _).trans (Nat.add_le_add (bound a za) (bound b zb))

end Rows

section Transfer

variable {V : Type} [DecidableEq V] {T : Finset V} {E : V → V → Prop} {x : V}
    (sym : ∀ v w, E v w → E w v)
    (bad : ¬ ∃ c : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    {c : V → Fin 5}
    (proper : (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (twice : ∀ y ∈ T, ∀ d : V → Fin 5,
      (↑(T.erase y) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ a, 2 ≤ ((T.erase y).filter (fun v => d v = a)).card)

include sym bad proper twice in
/-- Put the unique boundary color of u on x and delete u. All class sizes
are unchanged. Two members of size-two classes outside the new boundary
must be adjacent by the exterior clique lemma. -/
lemma transfer [DecidableRel E] {u v w : V} (hu : u ∈ T.erase x)
    (hv : v ∈ T.erase x) (hw : w ∈ T.erase x)
    (only : ∀ y ∈ T.erase x, E x y → c y = c u → y = u)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (sv : ((T.erase x).filter fun y => c y = c v).card = 2)
    (sw : ((T.erase x).filter fun y => c y = c w).card = 2) :
    E u v ∨ E u w ∨ E v w := by
  by_cases e : E u v
  · exact .inl e
  by_cases g : E u w
  · exact .inr (.inl g)
  let d := fun y => if y = x then c u else c y
  have hd : (↑(T.erase u) : Set V).Pairwise (fun y z => E y z → d y ≠ d z) := by
    intro y hy z hz yz adj
    have old (p) (hp : p ∈ T.erase u) (px : p ≠ x) : p ∈ T.erase x :=
      mem_erase.mpr ⟨px, mem_of_mem_erase hp⟩
    have fresh (p) (hp : p ∈ T.erase u) (px : p ≠ x) (ep : E x p) : c p ≠ c u :=
      fun eq => ne_of_mem_erase hp (only p (old p hp px) ep eq)
    by_cases h : y = x
    · subst y
      simpa [d, yz.symm] using (fresh z hz yz.symm adj).symm
    by_cases f : z = x
    · subst z
      simpa [d, h] using fresh y hy h (sym _ _ adj)
    simpa [d, h, f] using proper (old y hy h) (old z hz f) yz adj
  have huT := mem_of_mem_erase hu
  have sz {p} (hp : p ∈ T.erase x)
      (sp : ((T.erase x).filter fun y => c y = c p).card = 2) :
      ((T.erase u).filter fun y => d y = d p).card = 2 := by
    have eq : d p = c p := if_neg (ne_of_mem_erase hp)
    rw [eq]
    refine Nat.le_antisymm ?_ (twice u huT d hd (c p))
    rw [← sp]
    apply card_le_card_of_injOn (fun y => if y = x then u else y)
    · intro y hy
      obtain ⟨h, he⟩ := mem_filter.mp hy
      by_cases k : y = x
      · subst y
        exact mem_filter.mpr ⟨by simpa using hu, by simpa [d] using he⟩
      · simp only [if_neg k]
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨k, mem_of_mem_erase h⟩, by simpa [d, k] using he⟩
    · intro y hy z hz eq'
      have a := ne_of_mem_erase (mem_filter.mp hy).1
      have b := ne_of_mem_erase (mem_filter.mp hz).1
      dsimp only at eq'
      split at eq' <;> split at eq' <;> grind
  exact .inr (.inr (exterior_clique sym bad hd twice
    (mem_erase.mpr ⟨uv.symm, mem_of_mem_erase hv⟩)
    (mem_erase.mpr ⟨uw.symm, mem_of_mem_erase hw⟩) vw e g (sz hv sv) (sz hw sw)))

end Transfer

section Obstruction
variable {V : Type} [DecidableEq V] {T : Finset V} {L : Fin 3 → V → V}
    {E : V → V → Prop} [DecidableRel E] {x : V}
    (edge : ∀ p q, E p q ↔ ∃ h, L h p = L h q)
    (cap : ∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    (bad : ¬ ∃ c : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (hx : x ∈ T) (five : ((T.erase x).filter (E x)).card = 5)
    (low : ∀ y ∈ T, 5 ≤ ((T.erase y).filter (E y)).card)
    (twice : ∀ y ∈ T, ∀ d : V → Fin 5,
      (↑(T.erase y) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ a, 2 ≤ ((T.erase y).filter (fun v => d v = a)).card)

include edge cap lin bad hx five low twice in
/-- Every four colors at a degree-five deletion occupy at least nine vertices. -/
lemma fourColors {c : V → Fin 5}
    (proper : (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (d : Fin 5) : 9 ≤ ((T.erase x).filter (fun v => c v ≠ d)).card := by
  have sym : ∀ v w, E v w → E w v := by
    intro v w h
    obtain ⟨i, hi⟩ := (edge v w).mp h
    exact (edge w v).mpr ⟨i, hi.symm⟩
  let I := univ.erase d
  have four : I.card = 4 := by simp [I]
  let H := (T.erase x).filter (fun v => c v ∈ I)
  have same : (T.erase x).filter (fun v => c v ≠ d) = H := by
    ext v
    simp [H, I]
  rw [same]
  by_contra! small
  have size : H.card = 8 ∧
      ∀ i ∈ I, ((T.erase x).filter fun v => c v = i).card = 2 := by
    have count := sum_card_fiberwise_eq_card_filter (T.erase x) I c
    change _ = H.card at count
    have sum : ∑ _i ∈ I, (2 : ℕ) = 8 := by simp [four]
    have ge : 8 ≤ H.card := by
      rw [← count, ← sum]
      exact sum_le_sum fun i _ => twice x hx c proper i
    refine ⟨by omega, fun i hi => ?_⟩
    have h := twice x hx c proper i
    by_contra! ne
    have lt := sum_lt_sum (s := I) (f := fun _ => (2 : ℕ))
      (g := fun j => ((T.erase x).filter fun v => c v = j).card)
      (fun j _ => twice x hx c proper j) ⟨i, hi, by omega⟩
    omega
  choose U hu near cu using boundary_full sym bad proper
  let N := (T.erase x).filter (E x)
  have boundary (i) : U i ∈ N := mem_filter.mpr ⟨hu i, near i⟩
  have unq : Set.InjOn c (↑N) := by
    apply injOn_of_card_image_eq
    have full : N.image c = univ := eq_univ_of_forall fun i =>
      mem_image.mpr ⟨U i, boundary i, cu i⟩
    rw [full]
    simpa using five.symm
  have other (i) : ∃ v ∈ T.erase x, v ≠ U i ∧ c v = i := by
    obtain ⟨v, hv, vne⟩ := exists_mem_ne (twice x hx c proper i) (U i)
    exact ⟨v, (mem_filter.mp hv).1, vne, (mem_filter.mp hv).2⟩
  choose W hw diff cw using other
  have far (i) : ¬ E x (W i) := fun e => diff i
    (unq (mem_filter.mpr ⟨hw i, e⟩) (boundary i) ((cw i).trans (cu i).symm))
  have uu : Function.Injective U := Function.LeftInverse.injective cu
  have ww : Function.Injective W := Function.LeftInverse.injective cw
  have uw (i j) : U i ≠ W j := fun h => far j (h ▸ near i)
  have smallU (i) (hi : i ∈ I) :
      ((T.erase x).filter fun v => c v = c (U i)).card = 2 := by
    rw [cu]
    exact size.2 i hi
  have smallW (i) (hi : i ∈ I) :
      ((T.erase x).filter fun v => c v = c (W i)).card = 2 := by
    rw [cw]
    exact size.2 i hi
  have joint (i) (_hi : i ∈ I) (j) (hj : j ∈ I) (ij : i ≠ j) (k) (hk : k ∈ I) :
      E (U i) (U j) ∨ E (U i) (W k) ∨ E (U j) (W k) :=
    transfer sym bad proper twice (hu i) (hu j) (hw k)
      (fun _ h e eq => unq (mem_filter.mpr ⟨h, e⟩) (boundary i) eq)
      (uu.ne ij) (uw i k) (uw j k) (smallU j hj) (smallW k hk)
  obtain ⟨t, a, b, rows⟩ := twoRows edge cap lin hx I four U W
    (fun i _ => mem_of_mem_erase (hu i)) (fun i _ => mem_of_mem_erase (hw i))
    (fun i _ => (ne_of_mem_erase (hu i)).symm) uu.injOn ww.injOn
    (fun i _ j _ => uw i j) (fun i _ => near i) (fun i _ => far i)
    (fun i _ e => proper (hu i) (hw i) (uw i i) e ((cu i).trans (cw i).symm))
    (fun i hi j hj ij => exterior_clique sym bad proper twice (hw i) (hw j)
      (ww.ne ij) (far i) (far j) (smallW i hi) (smallW j hj)) joint
  let F := fun y => T.filter (fun v => L t v = L t y)
  have incl : H ⊆ F a ∪ F b := by
    intro v hv
    obtain ⟨hv, hi⟩ := mem_filter.mp hv
    have cover : L t v = L t a ∨ L t v = L t b := by
      rcases mate_only (hu (c v)) (hw (c v)) (diff (c v))
          ((cw _).trans (cu _).symm) (smallU _ hi) v hv (cu _).symm with eq | eq
      · exact eq.symm ▸ (rows _ hi).2
      · exact eq.symm ▸ (rows _ hi).1
    simp only [F, mem_union, mem_filter]
    exact cover.imp (fun e => ⟨mem_of_mem_erase hv, e⟩) (fun e => ⟨mem_of_mem_erase hv, e⟩)
  have full : H = F a ∪ F b := eq_of_subset_of_card_le incl
    ((card_union_le _ _).trans ((Nat.add_le_add (cap t a) (cap t b)).trans size.1.ge))
  have outside : W d ∉ H := by simp [H, I, cw]
  have z := mem_of_mem_erase (hw d)
  rw [full] at outside
  have offA : L t (W d) ≠ L t a := fun h =>
    outside (mem_union_left _ (mem_filter.mpr ⟨z, h⟩))
  have offB : L t (W d) ≠ L t b := fun h =>
    outside (mem_union_right _ (mem_filter.mpr ⟨z, h⟩))
  let S := (T.erase (W d)).filter (E (W d))
  have cover : ∀ v ∈ S, L t v = L t a ∨ L t v = L t b := by
    intro v hv
    obtain ⟨h, e⟩ := mem_filter.mp hv
    have vx : v ≠ x := fun he => far d (he ▸ sym _ _ e)
    have old : v ∈ T.erase x := mem_erase.mpr ⟨vx, mem_of_mem_erase h⟩
    have nd : c v ≠ d := fun eq =>
      proper old (hw d) (ne_of_mem_erase h) (sym _ _ e) (eq.trans (cw d).symm)
    have m : v ∈ H := mem_filter.mpr ⟨old, mem_erase.mpr ⟨nd, mem_univ _⟩⟩
    rw [full] at m
    exact (mem_union.mp m).imp (fun h : v ∈ F a => (mem_filter.mp h).2)
      (fun h : v ∈ F b => (mem_filter.mp h).2)
  have le := outsideRows edge lin S
    (fun _ h => mem_of_mem_erase (mem_filter.mp h).1) t a b (W d) cover offA offB
    (fun _ h => (mem_filter.mp h).2)
  exact absurd ((low _ z).trans le) (by decide)

end Obstruction

section Balance

variable {V : Type} [DecidableEq V] {T : Finset V} {L : Fin 3 → V → V}
    {E : V → V → Prop} [DecidableRel E] {x : V}
    (edge : ∀ p q, E p q ↔ ∃ h, L h p = L h q)
    (sym : ∀ v w, E v w → E w v)
    {c : V → Fin 5}
    (proper : (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (twice : ∀ d : V → Fin 5,
      (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ a, 2 ≤ ((T.erase x).filter (fun v => d v = a)).card)
    (best : ∀ d : V → Fin 5,
      (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      (univ.filter fun a => 3 ≤ ((T.erase x).filter (fun v => c v = a)).card).card ≥
      (univ.filter fun a => 3 ≤ ((T.erase x).filter (fun v => d v = a)).card).card)

omit [DecidableRel E] in
include sym proper in
/-- Any subset of a second color missing both members of a pair can move
into the pair's color in one operation. -/
lemma mergeInto {a b : Fin 5} (M : V → Prop) [DecidablePred M]
    (safe : ∀ v ∈ T.erase x, c v = b → M v → ∀ w ∈ T.erase x, c w = a → ¬ E v w) :
    let d := fun v => if c v = b ∧ M v then a else c v
    (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
  intro d v hv w hw vw e
  dsimp [d]
  split <;> split
  · next h g => exact (proper hv hw vw e (h.1.trans g.1.symm)).elim
  · next h _ => exact fun eq => safe v hv h.1 h.2 w hw eq.symm e
  · next _ g => exact fun eq => safe w hw g.1 g.2 v hv eq (sym _ _ e)
  · exact proper hv hw vw e

include edge proper in
/-- A point meets at most three vertices in any one color. -/
lemma threeTouches (b : Fin 5) (p : V) :
    (((T.erase x).filter (fun v => c v = b)).filter (E p)).card ≤ 3 := by
  rw [show 3 = (univ : Finset (Fin 3)).card by simp]
  refine count_layers _ _ (fun v j => L j p = L j v) ?_ ?_
  · intro v hv
    obtain ⟨i, e⟩ := (edge _ _).mp (mem_filter.mp hv).2
    exact ⟨i, mem_univ _, e⟩
  · intro v hv w hw i _ ev ew
    obtain ⟨vs, cv⟩ := mem_filter.mp (mem_filter.mp hv).1
    obtain ⟨ws, cw⟩ := mem_filter.mp (mem_filter.mp hw).1
    exact Classical.byContradiction fun h =>
      proper vs ws h ((edge _ _).mpr ⟨i, ev.symm.trans ew⟩) (cv.trans cw.symm)

include edge sym proper twice best in
/-- In a coloring maximizing the number of classes of size at least three,
fix a pair and another class B. If m members of B miss the pair, then
|B| + 3m ≤ 6. Indeed two contacts are compulsory, a miss in a class of
size four or more improves the coloring, and each endpoint sees at most
three members of B. -/
lemma weighted {a b : Fin 5} (ab : a ≠ b) {p q : V} (pq : p ≠ q)
    (pair : (T.erase x).filter (fun v => c v = a) = {p, q}) :
    let B := (T.erase x).filter (fun v => c v = b)
    B.card + 3 * (B.filter (fun v => ¬(E p v ∨ E q v))).card ≤ 6 := by
  intro B
  let hit := fun v => E p v ∨ E q v
  have safe (v) (hv : v ∈ T.erase x) (_ : c v = b) (miss : ¬hit v)
      (w) (hw : w ∈ T.erase x) (cw : c w = a) : ¬ E v w := by
    have m : w ∈ (T.erase x).filter (fun v => c v = a) := mem_filter.mpr ⟨hw, cw⟩
    rw [pair] at m
    simp only [mem_insert, mem_singleton] at m
    rcases m with rfl | rfl
    · exact fun e => miss (.inl (sym _ _ e))
    · exact fun e => miss (.inr (sym _ _ e))
  have lo : 2 ≤ (B.filter hit).card := by
    let d := fun v => if c v = b ∧ ¬hit v then a else c v
    refine (twice d (mergeInto sym proper (fun v => ¬hit v) safe) b).trans (card_le_card ?_)
    intro v hv
    obtain ⟨hv, eq⟩ := mem_filter.mp hv
    dsimp [d] at eq
    split at eq
    · exact (ab eq).elim
    · next h =>
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv, eq⟩,
          Classical.byContradiction (fun m => h ⟨eq, m⟩)⟩
  have hi : (B.filter hit).card ≤ 6 := by
    have sub : B.filter hit ⊆ B.filter (E p) ∪ B.filter (E q) := by
      intro v hv
      obtain ⟨h, e | e⟩ := mem_filter.mp hv
      · exact mem_union_left _ (mem_filter.mpr ⟨h, e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h, e⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (threeTouches edge proper b p) (threeTouches edge proper b q)))
  have sum := card_filter_add_card_filter_not (s := B) hit
  by_cases little : B.card ≤ 3
  · change B.card + 3 * (B.filter fun v => ¬hit v).card ≤ 6
    omega
  have none : (B.filter fun v => ¬hit v).card = 0 := by
    by_contra! pos
    obtain ⟨z, hz⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    obtain ⟨hz, miss⟩ := mem_filter.mp hz
    obtain ⟨zx, cz⟩ := mem_filter.mp hz
    let d := fun v => if c v = b ∧ v = z then a else c v
    have hd := mergeInto sym proper (a := a) (b := b) (fun v => v = z)
      (by rintro v h eq rfl; exact safe v h eq miss)
    let G := fun f : V → Fin 5 => univ.filter fun i =>
      3 ≤ ((T.erase x).filter (fun v => f v = i)).card
    have sub : G c ⊆ G d := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_cases jb : j = b
      · subst j
        have zB : z ∈ B := mem_filter.mpr ⟨zx, cz⟩
        refine le_trans (b := (B.erase z).card) ?_ (card_le_card ?_)
        · rw [card_erase_of_mem zB]
          omega
        · intro v h
          obtain ⟨ne, hb⟩ := mem_erase.mp h
          simpa [d, ne, B] using hb
      · refine (mem_filter.mp hj).2.trans (card_le_card ?_)
        intro v h
        obtain ⟨h, e⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨h, by simp [d, e, jb]⟩
    have old : a ∉ G c := by simp [G, pair, pq]
    have fresh : a ∈ G d := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      let A := (T.erase x).filter (fun v => c v = a)
      have out : z ∉ A := by simp [A, cz, ab.symm]
      refine le_trans (b := (insert z A).card) ?_ (card_le_card ?_)
      · rw [card_insert_of_notMem out, show A = {p, q} from pair]
        simp [pq]
      · intro v hv
        rcases mem_insert.mp hv with rfl | h
        · exact mem_filter.mpr ⟨zx, by simp [d, cz]⟩
        · obtain ⟨h, e⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨h, by simp [d, e]⟩
    exact old ((eq_of_subset_of_card_le sub (best d hd)).symm ▸ fresh)
  change B.card + 3 * (B.filter fun v => ¬hit v).card ≤ 6
  omega

include edge sym proper twice best in
/-- The four weighted estimates give |T| - 3 + 3(|T| - 16) ≤ 24.
The deleted vertex consumes at least one of the fourteen available
incidences of the two members of the pair. -/
lemma smallIfPair (hx : x ∈ T)
    (high : ∀ y ∈ T, ((T.erase y).filter (E y)).card ≤ 7)
    (full : ∀ a, ∃ v ∈ T.erase x, E x v ∧ c v = a)
    (a : Fin 5) (size : ((T.erase x).filter (fun v => c v = a)).card = 2) :
    T.card ≤ 18 := by
  obtain ⟨p, q, pq, pair⟩ := card_eq_two.mp size
  have data : ∀ u ∈ ({p,q} : Finset V), u ∈ T.erase x ∧ c u = a := by
    rw [← pair]
    exact fun _ hu => mem_filter.mp hu
  obtain ⟨hp, cp⟩ := data p (by simp)
  obtain ⟨hq, cq⟩ := data q (by simp)
  let hit := fun v => E p v ∨ E q v
  let Z := (T.erase x).filter (fun v => c v ≠ a)
  have nz : Z.card + 3 = T.card := by
    have eq := card_filter_add_card_filter_not (s := T.erase x) (fun v => c v = a)
    rw [size, card_erase_of_mem hx] at eq
    change 2 + Z.card = _ at eq
    omega
  let N := fun y => (T.erase y).filter (E y)
  have sub : insert x (Z.filter hit) ⊆ N p ∪ N q := by
    intro v hv
    have info : v ∈ T ∧ c v ≠ a ∧ hit v ∨ v = x := by
      rcases mem_insert.mp hv with e | h
      · exact .inr e
      obtain ⟨h, e⟩ := mem_filter.mp h
      obtain ⟨h, ne⟩ := mem_filter.mp h
      exact .inl ⟨mem_of_mem_erase h, ne, e⟩
    rcases info with ⟨mem, ne, e | e⟩ | eq
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun h => ne (h.symm ▸ cp), mem⟩, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun h => ne (h.symm ▸ cq), mem⟩, e⟩)
    · subst v
      obtain ⟨w, hw, e, ew⟩ := full a
      have m : w ∈ (T.erase x).filter (fun v => c v = a) := mem_filter.mpr ⟨hw, ew⟩
      rw [pair, mem_insert, mem_singleton] at m
      rcases m with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr
          ⟨(ne_of_mem_erase hp).symm, hx⟩, sym _ _ e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr
          ⟨(ne_of_mem_erase hq).symm, hx⟩, sym _ _ e⟩)
  have hits : (insert x (Z.filter hit)).card ≤ 14 :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (high _ (mem_of_mem_erase hp)) (high _ (mem_of_mem_erase hq))))
  rw [card_insert_of_notMem (by simp [Z])] at hits
  let I := univ.erase a
  let M := Z.filter (fun v => ¬hit v)
  have sum := card_filter_add_card_filter_not (s := Z) hit
  change (Z.filter hit).card + M.card = Z.card at sum
  have count (S : Finset V) (subS : S ⊆ Z) :
      S.card = ∑ b ∈ I, (S.filter (fun v => c v = b)).card :=
    card_eq_sum_card_fiberwise (f := c) fun _ h =>
      mem_erase.mpr ⟨(mem_filter.mp (subS h)).2, mem_univ _⟩
  have each (b) (hb : b ∈ I) :
      (Z.filter (fun v => c v = b)).card + 3 * (M.filter (fun v => c v = b)).card ≤ 6 := by
    have ba := ne_of_mem_erase hb
    have eq : Z.filter (fun v => c v = b) = (T.erase x).filter (fun v => c v = b) := by
      ext v
      simp only [Z, mem_filter]
      grind only
    dsimp only [M]
    rw [filter_comm (fun v => ¬hit v), eq]
    exact weighted edge sym proper twice best ba.symm pq pair
  have all := sum_le_sum each
  rw [sum_add_distrib, ← Finset.mul_sum, ← count Z (Subset.refl _),
    ← count M (filter_subset _ _), sum_const, show I.card = 4 by simp [I], smul_eq_mul] at all
  omega

end Balance

section Partition

variable {V : Type} [DecidableEq V] {T S : Finset V} {E : V → V → Prop}
    [DecidableRel E] {x : V} {L : Fin 3 → V → V}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (sym : ∀ v w, E v w → E w v)
    (bad : ¬ ∃ c : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include edge sym bad in
/-- A large obstruction admits a coloring with no pairs after *each* deletion. -/
lemma balanced [Fintype V] (hx : x ∈ T) (big : 19 ≤ T.card)
    (high : ∀ y ∈ T, ((T.erase y).filter (E y)).card ≤ 7)
    (good : ∃ c : V → Fin 5,
      (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (twice : ∀ d : V → Fin 5,
      (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ a, 2 ≤ ((T.erase x).filter (fun v => d v = a)).card) :
    ∃ c : V → Fin 5, (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) ∧
      ∀ a, 3 ≤ ((T.erase x).filter (fun v => c v = a)).card := by
  classical
  let D := univ.filter fun c : V → Fin 5 =>
    (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w)
  let G := fun f : V → Fin 5 => univ.filter fun i =>
    3 ≤ ((T.erase x).filter (fun v => f v = i)).card
  obtain ⟨c₀, hc₀⟩ := good
  obtain ⟨c, hc, best⟩ := exists_max_image D (fun d => (G d).card)
    ⟨c₀, mem_filter.mpr ⟨mem_univ _, hc₀⟩⟩
  have proper := (mem_filter.mp hc).2
  refine ⟨c, proper, fun a => ?_⟩
  by_contra! small
  have ge := twice c proper a
  have le := smallIfPair edge sym proper twice
    (fun d hd => best d (mem_filter.mpr ⟨mem_univ _, hd⟩)) hx high
    (boundary_full sym bad proper) a (by omega)
  omega

omit [DecidableRel E] in
/-- Separate three colors from the other two. -/
lemma separate {c : V → Fin 5}
    (proper : (T : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (large : ∀ a, 3 ≤ (T.filter (fun v => c v = a)).card) :
    ∃ S ⊆ T, 9 ≤ S.card ∧
      (∃ d : V → Fin 3, (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) ∧
      ∃ f : V → Fin 2, (↑(T \ S) : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := by
  let I : Finset (Fin 5) := {0, 1, 2}
  let S := T.filter fun v => c v ∈ I
  have size : 9 ≤ S.card := by
    have h := sum_le_sum (s := I) (fun a _ => large a)
    rw [sum_const, show I.card = 3 by decide, smul_eq_mul,
      sum_card_fiberwise_eq_card_filter] at h
    exact h
  let g := fun i : Fin 5 => (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  let f := fun i : Fin 5 => (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  have ggood : ∀ a ∈ I, ∀ b ∈ I, g a = g b → a = b := by decide
  have fgood : ∀ a : Fin 5, a ∉ I → ∀ b : Fin 5, b ∉ I → f a = f b → a = b := by decide
  refine ⟨S, filter_subset _ _, size, ⟨fun v => g (c v), ?_⟩, fun v => f (c v), ?_⟩
  · intro v hv w hw vw e eq
    obtain ⟨h, a⟩ := mem_filter.mp hv
    obtain ⟨k, b⟩ := mem_filter.mp hw
    exact proper h k vw e (ggood _ a _ b eq)
  · intro v hv w hw vw e eq
    obtain ⟨h, a⟩ := mem_sdiff.mp hv
    obtain ⟨k, b⟩ := mem_sdiff.mp hw
    exact proper h k vw e (fgood _ (fun m => a (mem_filter.mpr ⟨h, m⟩))
      _ (fun m => b (mem_filter.mpr ⟨k, m⟩)) eq)

omit [DecidableRel E] in
/-- Join a three-coloring and a two-coloring on complementary parts. -/
lemma combine {d : V → Fin 3} {f : V → Fin 2}
    (hd : (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (hf : (↑(T \ S) : Set V).Pairwise (fun v w => E v w → f v ≠ f w)) :
    ∃ c : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → c v ≠ c w) := by
  let k := (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5)
  refine ⟨fun v => k (if v ∈ S then .inl (d v) else .inr (f v)), ?_⟩
  intro v hv w hw ne e eq
  have t := k.injective eq
  split at t <;> split at t
  · exact hd ‹v ∈ S› ‹w ∈ S› ne e (Sum.inl.inj t)
  · contradiction
  · contradiction
  · exact hf (mem_sdiff.mpr ⟨hv, ‹v ∉ S›⟩)
      (mem_sdiff.mpr ⟨hw, ‹w ∉ S›⟩) ne e (Sum.inr.inj t)

include sym bad in
omit [DecidableRel E] in
/-- A largest three-colorable part with bipartite remainder after deletion
meets every remaining vertex in all three colors, for every coloring of the
part. This holds at x too, since adding x would color the whole graph. -/
lemma saturated (sub : S ⊆ T.erase x)
    (good : ∃ f : V → Fin 2,
      (↑(T.erase x \ S) : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
    (top : ∀ A ⊆ T.erase x,
      (∃ d : V → Fin 3, (A : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) →
      (∃ f : V → Fin 2, (↑(T.erase x \ A) : Set V).Pairwise
        (fun v w => E v w → f v ≠ f w)) → A.card ≤ S.card)
    (d : V → Fin 3) (hd : (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (y) (hy : y ∈ T \ S) (b : Fin 3) : ∃ v ∈ S, E y v ∧ d v = b := by
  obtain ⟨f, hf⟩ := good
  obtain ⟨yt, ys⟩ := mem_sdiff.mp hy
  have no : ¬ ∃ g : V → Fin 3,
      (↑(insert y S) : Set V).Pairwise (fun v w => E v w → g v ≠ g w) := by
    rintro ⟨g, hg⟩
    by_cases yx : y = x
    · subst y
      have eq : T \ insert x S = T.erase x \ S := by
        ext v
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [← eq] at hf
      exact bad (combine hg hf)
    have incl : T.erase x \ insert y S ⊆ T.erase x \ S :=
      sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
    have le := top (insert y S) (insert_subset (mem_erase.mpr ⟨yx, yt⟩) sub)
      ⟨g, hg⟩ ⟨f, fun _ hv _ hw => hf (incl hv) (incl hw)⟩
    rw [card_insert_of_notMem ys] at le
    omega
  have e : (insert y S).erase y = S := erase_insert ys
  have h : (↑((insert y S).erase y) : Set V).Pairwise
      (fun v w => E v w → d v ≠ d w) := by rw [e]; exact hd
  simpa only [e] using boundary_full sym no h b

include sym bad in
/-- The leftover graph has maximum degree four. At x it has exactly
two neighbors. Those two are forced onto opposite sides in *every*
bipartition of the punctured remainder. -/
lemma residual (hx : x ∈ T) (five : ((T.erase x).filter (E x)).card = 5)
    (high : ∀ y ∈ T, ((T.erase y).filter (E y)).card ≤ 7)
    (sub : S ⊆ T.erase x) {d : V → Fin 3}
    (hd : (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (touch : ∀ y ∈ T \ S, ∀ b, ∃ v ∈ S, E y v ∧ d v = b)
    (good : ∃ f : V → Fin 2, (↑(T.erase x \ S) : Set V).Pairwise
      (fun v w => E v w → f v ≠ f w)) :
    let R := T \ S
    let M := fun y => (R.erase y).filter (E y)
    (M x).card = 2 ∧ (∀ y ∈ R, (M y).card ≤ 4) ∧
    (∀ f : V → Fin 2, (↑(R.erase x) : Set V).Pairwise (fun v w => E v w → f v ≠ f w) →
      ∀ b, ∃ v ∈ M x, f v = b) := by
  intro R M
  have xr : x ∈ R := mem_sdiff.mpr ⟨hx, fun h => (ne_of_mem_erase (sub h)) rfl⟩
  have cost (y) (hy : y ∈ R) :
      3 + (M y).card ≤ ((T.erase y).filter (E y)).card := by
    let H := S.filter (E y)
    have sz : 3 ≤ H.card := by
      have cover : univ ⊆ H.image d := by
        intro b _
        obtain ⟨v, hv, e, c⟩ := touch y hy b
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, e⟩, c⟩
      simpa using (card_le_card cover).trans card_image_le
    have dis : Disjoint H (M y) := disjoint_left.mpr fun _ h k =>
      (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp k).1)).2 (mem_filter.mp h).1
    refine (Nat.add_le_add_right sz _).trans ?_
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨vs, e⟩ := mem_filter.mp h
      have vy : v ≠ y := fun eq => (mem_sdiff.mp hy).2 (eq ▸ vs)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨vy, mem_of_mem_erase (sub vs)⟩, e⟩
    · obtain ⟨vs, e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase vs,
        (mem_sdiff.mp (mem_of_mem_erase vs)).1⟩, e⟩
  have no : ¬ ∃ f : V → Fin 2, (R : Set V).Pairwise
      (fun v w => E v w → f v ≠ f w) := by
    rintro ⟨f, hf⟩
    exact bad (combine hd hf)
  have forced (f : V → Fin 2)
      (hf : (↑(R.erase x) : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
      (b : Fin 2) : ∃ v ∈ M x, f v = b := by
    obtain ⟨v, hv, e, eq⟩ := boundary_full sym no hf b
    exact ⟨v, mem_filter.mpr ⟨hv, e⟩, eq⟩
  refine ⟨?_, ?_, forced⟩
  · obtain ⟨f, hf⟩ := good
    have eq : T.erase x \ S = R.erase x := by
      ext v
      simp only [R, mem_sdiff, mem_erase]
      tauto
    rw [eq] at hf
    have cover : univ ⊆ (M x).image f := fun b _ => mem_image.mpr (forced f hf b)
    have ge : 2 ≤ (M x).card := by simpa using (card_le_card cover).trans card_image_le
    have le := cost x xr
    omega
  · intro y hy
    have le := (cost y hy).trans (high y (mem_sdiff.mp hy).1)
    omega

end Partition

/-- The bounded problem. At most eighteen vertices, with two classes
of size at least three in every coloring at the marked deletion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : Fin 3 → Fin n → Fin n) (T : Finset (Fin n)) (x : Fin n),
    let E := fun v w => ∃ h, L h v = L h w
    let N := fun v => (T.erase v).filter (E v)
    let P := fun (y : Fin n) (d : Fin n → Fin 5) =>
      (↑(T.erase y) : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    (∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4) →
    (∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l → L h v = L h w → L l v = L l w → v = w) →
    13 ≤ T.card → T.card ≤ 18 → x ∈ T → (N x).card = 5 →
    (∀ y ∈ T, 5 ≤ (N y).card ∧ (N y).card ≤ 7) →
    (∀ y ∈ T, ∃ d, P y d) →
    (∀ y ∈ T, ∀ d, P y d → ∀ a, 2 ≤ ((T.erase y).filter (fun v => d v = a)).card) →
    (∀ d, P x d → ∀ a, 9 ≤ ((T.erase x).filter (fun v => d v ≠ a)).card) →
    ∃ d : Fin n → Fin 5, (T : Set _).Pairwise (fun v w => E v w → d v ≠ d w)

/-- The unbounded exchange problem. S has maximum size among the
three-colorable sets leaving a bipartite remainder after deletion of x.
Every point outside it sees all three colors in every coloring of S.
The two neighbors remaining at x are forced onto opposite sides.
Find a new partition into three and two colors which includes x. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Fin 3 → Fin n → Fin n) (T : Finset (Fin n)) (x : Fin n)
    (S : Finset (Fin n)),
    let E := fun v w => ∃ h, L h v = L h w
    let N := fun v => (T.erase v).filter (E v)
    let P := fun (y : Fin n) (d : Fin n → Fin 5) =>
      (↑(T.erase y) : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    let Q := fun (A : Finset (Fin n)) (d : Fin n → Fin 3) =>
      (A : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    let B := fun (A : Finset (Fin n)) (d : Fin n → Fin 2) =>
      (A : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    let R := T \ S
    let M := fun y => (R.erase y).filter (E y)
    (∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4) →
    (∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l → L h v = L h w → L l v = L l w → v = w) →
    19 ≤ T.card → x ∈ T → (N x).card = 5 →
    (∀ y ∈ T, 5 ≤ (N y).card ∧ (N y).card ≤ 7) →
    (∀ y ∈ T, ∃ d, P y d ∧ ∀ a, 3 ≤ ((T.erase y).filter (fun v => d v = a)).card) →
    (∀ y ∈ T, ∀ d, P y d → ∀ a, 2 ≤ ((T.erase y).filter (fun v => d v = a)).card) →
    (∀ d, P x d → ∀ a, 9 ≤ ((T.erase x).filter (fun v => d v ≠ a)).card) →
    S ⊆ T.erase x → 9 ≤ S.card → (∃ d, Q S d) → (∃ f, B (T.erase x \ S) f) →
    (∀ A ⊆ T.erase x, (∃ d, Q A d) → (∃ f, B (T.erase x \ A) f) → A.card ≤ S.card) →
    (∀ d, Q S d → ∀ y ∈ R, ∀ b, ∃ v ∈ S, E y v ∧ d v = b) →
    (M x).card = 2 → (∀ y ∈ R, (M y).card ≤ 4) →
    (∀ f, B (R.erase x) f → ∀ b, ∃ v ∈ M x, f v = b) →
    ∃ A : Finset (Fin n), A ⊆ T ∧ (∃ d, Q A d) ∧ ∃ f, B (T \ A) f

theorem main : H1 → H2 → OMA.R_mo_143656_R2_H2_R1_H1_R1.H1 := by
  intro finite exchange n L T x E N P cap lin init hx five deg punct twice
  by_contra bad
  have edge (v w) : E v w ↔ ∃ h, L h v = L h w := Iff.rfl
  have sym (v w) (e : E v w) : E w v := by
    obtain ⟨i, h⟩ := e
    exact ⟨i, h.symm⟩
  have high (y) (hy : y ∈ T) := (deg y hy).2
  have four (d) (hd : P x d) (a) : 9 ≤ ((T.erase x).filter (fun v => d v ≠ a)).card :=
    fourColors edge cap lin bad hx five (fun y h => (deg y h).1) twice hd a
  have order : 13 ≤ T.card := by
    obtain ⟨d, hd⟩ := punct x hx
    let F := fun a => (T.erase x).filter (fun v => d v = a)
    have someLarge : ∃ a, 3 ≤ (F a).card := by
      by_contra! no
      have sum := sum_le_sum (s := univ) (fun i _ => Nat.le_of_lt_succ (no i))
      have eq : (T.erase x).card = ∑ i, (F i).card :=
        card_eq_sum_card_fiberwise (f := d) (t := univ) (fun _ _ => mem_univ _)
      rw [← eq, card_erase_of_mem hx, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at sum
      omega
    obtain ⟨a, ha⟩ := someLarge
    have eq := card_filter_add_card_filter_not (s := T.erase x) (fun v => d v = a)
    rw [card_erase_of_mem hx] at eq
    have ge := four d hd a
    change 9 ≤ ((T.erase x).filter (fun v => ¬ d v = a)).card at ge
    dsimp only [F] at ha
    omega
  by_cases small : T.card ≤ 18
  · exact bad (finite n L T x cap lin order small hx five deg punct twice four)
  have big : 19 ≤ T.card := by omega
  have each (y) (hy : y ∈ T) :=
    balanced edge sym bad hy big high (punct y hy) (twice y hy)
  obtain ⟨c, proper, sizes⟩ := each x hx
  obtain ⟨A, subA, sizeA, three, two⟩ := separate proper sizes
  classical
  let D := (T.erase x).powerset.filter (fun S : Finset (Fin n) =>
    (∃ d : Fin n → Fin 3, (S : Set _).Pairwise (fun v w => E v w → d v ≠ d w)) ∧
    ∃ f : Fin n → Fin 2, (↑(T.erase x \ S) : Set _).Pairwise (fun v w => E v w → f v ≠ f w))
  have mem : A ∈ D := mem_filter.mpr ⟨mem_powerset.mpr subA, three, two⟩
  obtain ⟨S, hS, top⟩ := exists_max_image D card ⟨A, mem⟩
  obtain ⟨powers, q, b⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp powers
  have sz := sizeA.trans (top A mem)
  have touch := saturated sym bad sub b
    (fun U u g f => top U (mem_filter.mpr ⟨mem_powerset.mpr u, g, f⟩))
  obtain ⟨d, hd⟩ := q
  obtain ⟨twoX, bounded, pinned⟩ := residual sym bad hx five high sub hd (touch d hd) b
  obtain ⟨_, _, ⟨_, hg⟩, _, hf⟩ := exchange n L T x S cap lin big hx five deg each twice four
    sub sz ⟨d, hd⟩ b (fun U u g f => top U (mem_filter.mpr ⟨mem_powerset.mpr u, g, f⟩))
    touch twoX bounded pinned
  exact bad (combine hg hf)

end OMA.R_mo_143656_R2_H2_R1_H1_R1_H1_R1
