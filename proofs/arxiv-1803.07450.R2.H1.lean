import OMAReductions.R_arxiv_1803_07450_R2

/-!
# Equitable list coloring through maximum degree eight

This formalizes a known result for arbitrary finite simple graphs.
For maximum degree at most seven see Kierstead and Kostochka,
Equitable list coloring of graphs with bounded degree, J. Graph
Theory 74 (2013), Theorem 4(a). For k ≥ 9 see Peng and Wu,
https://hexagonmath.org/pdf/2612.01027v1, Theorem 1. See also
https://hexagonmath.org/pdf/2612.01828v1 by the latter authors.

We adapt the degree-eight proof uniformly to r = min 8 (k - 1).
At capacity two we use independent pairs and Hall's theorem. At
higher capacities we induct on the number of vertices, allowing
the list size to change. This lets us use all blocked colors as
the heavy palette when every blocked vertex lists them. Otherwise
at least one extra payment is forced. A single sum over the
terminal classes then suffices in the high-charge case.

The conclusion is H1 of reduction R2. The remaining regimes of
the total-graph conjecture are separate hypotheses.
-/

/-!
Numerical endgame for equitable list coloring through degree eight.
Based on Peng and Wu, Equitable list coloring at maximum degree eight,
https://hexagonmath.org/pdf/2612.01027v1, Sections 3–5. We count an extra
payment for an omitted inaccessible name and use one terminal inequality
also when the lists are longer than the degree bound plus one.
-/
namespace EquitableEight

/-- Parameters of the accessible forest. The names b and m count the
inaccessible colors and their heavy subset. The remaining list budget
is a, and g measures the surplus over r + 1. -/
structure Bounds (r g b m a c t q s : ℕ) : Prop where
  degree : r ≤ 8
  budget : a + b = r + 1 + g
  cut : b < r
  heavy : m ≤ b
  short : c + 2 ≤ a
  roots : q ≤ t
  full : t ≤ c
  capacity : 3 ≤ s
  space : 2 * q * s + 1 ≤ a * s + q
  terminal : a + g + 1 ≤ m + t
  solo : a + 2 * g + 1 ≤ 2 * m

variable {r g b m a c t q s : ℕ}

lemma Bounds.small (h : Bounds r g b m a c t q s) : a ≤ 5 ∧ q ≤ 2 := by
  have ha : a ≤ 5 := by
    have := h.degree
    have := h.budget
    have := h.heavy
    have := h.solo
    omega
  refine ⟨ha, ?_⟩
  by_contra! hq
  have aux : 3 * (2*q - 5) ≤ (2*q - 5)*s := by
    rw [mul_comm 3]
    exact Nat.mul_le_mul_left _ h.capacity
  rw [Nat.sub_mul] at aux
  have := h.space
  have := Nat.mul_le_mul_right s ha
  omega

/-- The low-charge case forces three witnesses. Here x is the size of
the independent set minus s, and u counts incidences at repeated recipients. -/
lemma Bounds.low (h : Bounds r g b m a c t q s) (hl : b + m < r) :
    a = 5 ∧ m = 3 ∧ c = 3 ∧ t = 3 ∧ g = 0 := by
  have := h.budget
  have := h.degree
  have := h.heavy
  have := h.short
  have := h.full
  have := h.solo
  have := h.terminal
  omega

lemma repeated_contradiction {x u : ℕ} (hl : r * (2*x+5) ≤ (r-1)*u)
    (hu : u+1 ≤ 3*x) (hc : u ≤ 3*r) (hr : r ≤ 8) (hp : 0 < r) : False := by
  have hs : 8 * (2*x+5) ≤ 7*u := by
    have hv : r * (2*x+5) + u ≤ r*u := by
      rw [Nat.sub_mul, one_mul] at hl
      have := Nat.mul_le_mul_right u hp
      change 1 * u ≤ r * u at this
      rw [one_mul] at this
      omega
    have hw := Nat.mul_le_mul_right u hr
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith
  omega

/-- The terminal charge bound. There are N vertices in terminal classes.
The extra unit on the left occurs if the heavy palette omits a color.
One witness per nonterminal root has a better degree estimate, with
subtree sizes adding up to at most c + q. -/
lemma Bounds.high (h : Bounds r g b m a c t q s) (hh : r ≤ b + m)
    {N cap : ℕ} (hc : cap = max r (b + m - 2*g))
    (hn : N + 1 ≤ (a-t)*s + q)
    (charge : (a-t)*((b+m)*s+2) + (if m < b then 1 else 0) + q*(cap+a) ≤
      cap*N + q*r + c + q) : False := by
  have hf := h.full
  have hsh := h.short
  have hsm := h.small
  have hrt := h.roots
  have hs := h.capacity
  have hcap : cap ≤ b+m := by omega
  have hcN := Nat.mul_le_mul_left cap hn
  have eq : (a-t)*((b+m)*s+2) =
      cap*((a-t)*s) + (b+m-cap)*((a-t)*s) + 2*(a-t) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hcap]
    ring
  rw [eq] at charge
  rw [Nat.mul_add, mul_one, Nat.mul_add, mul_comm cap q] at hcN
  rw [Nat.mul_add q, ← add_assoc] at charge
  have hq : q = 2 := by
    by_contra hne
    have h01 : q = 0 ∨ q = 1 := by omega
    rcases h01 with hq | hq <;> subst q <;> omega
  subst q
  have hdeg := h.degree
  have hbud := h.budget
  have hsol := h.solo
  have hhv := h.heavy
  have hterm := h.terminal
  have hcut := h.cut
  have gap : 6 * (b+m-cap) ≤ (b+m-cap)*((a-t)*s) := by
    rw [mul_comm 6]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (show 2 ≤ a-t by omega) hs)
  split_ifs at charge <;> omega

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph

variable {V : Type} [Fintype V] {k : ℕ}

/-- The second seat in the same part. -/
def mate (u : Fin k × Bool) : Fin k × Bool := (u.1, !u.2)

lemma mate_symm {u v : Fin k × Bool} (h : u = mate v) : v = mate u := by
  subst u
  simp [mate]

lemma mate_eq {u v : Fin k × Bool} (hne : u ≠ v) (h : u.1 = v.1) : u = mate v := by
  obtain ⟨a,p⟩ := u
  obtain ⟨b,q⟩ := v
  change a = b at h
  subst b
  cases p <;> cases q <;> simp_all [mate]

/-- Swap the first seat of a conflicting pair with a seat which avoids
both sets of forbidden neighbors. The second seat stays fixed. -/
lemma find_swap (G : SimpleGraph V) [DecidableRel G.Adj] (hd : G.maxDegree < k)
    (f : V ↪ Fin k × Bool) {x y : V} (e : G.Adj x y) :
    ∃ u, u ≠ f x ∧ u ≠ f y ∧
      (∀ v, G.Adj x v → u ≠ mate (f v)) ∧ (∀ v, G.Adj y v → u ≠ f v) := by
  classical
  let A := (G.neighborFinset x).image (fun v => mate (f v))
  let B := (G.neighborFinset y).image f
  have ha : A.card < k := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (G.degree_le_maxDegree _) hd
  have hb : B.card < k := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (G.degree_le_maxDegree _) hd
  have small : (insert (f y) (A ∪ B)).card < (univ : Finset (Fin k × Bool)).card := by
    have := card_union_le A B
    have := card_insert_le (f y) (A ∪ B)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_insert, mem_union, not_or, not_or] at hu
  have hby : ∀ v, G.Adj y v → u ≠ f v := fun v hv h =>
    hu.2.2 (mem_image.mpr ⟨v, (G.mem_neighborFinset y v).mpr hv, h.symm⟩)
  exact ⟨u, hby x e.symm, hu.1, fun v hv h =>
    hu.2.1 (mem_image.mpr ⟨v, (G.mem_neighborFinset x v).mpr hv, h.symm⟩), hby⟩

omit [Fintype V] in
lemma safe_swap (G : SimpleGraph V) (f : V ↪ Fin k × Bool) {x y : V}
    (pair : f x = mate (f y)) {u : Fin k × Bool} (uy : u ≠ f y)
    (hx : ∀ v, G.Adj x v → u ≠ mate (f v)) (hy : ∀ v, G.Adj y v → u ≠ f v)
    {a b : V} (e : G.Adj a b)
    (he : Equiv.swap (f x) u (f a) = mate (Equiv.swap (f x) u (f b))) :
    f a ≠ f x ∧ f a ≠ u := by
  constructor
  · intro h
    have ax := f.injective h
    subst a
    rw [Equiv.swap_apply_left] at he
    by_cases hb : f b = u
    · rw [hb, Equiv.swap_apply_right, ← mate_symm pair] at he
      exact uy he
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne e.ne.symm) hb] at he
    exact hx b e he
  · intro h
    rw [h, Equiv.swap_apply_right] at he
    have hb : f y = Equiv.swap (f x) u (f b) := (mate_symm pair).trans (mate_symm he).symm
    by_cases bx : f b = f x
    · rw [bx, Equiv.swap_apply_left] at hb
      exact uy hb.symm
    rw [Equiv.swap_apply_of_ne_of_ne bx (fun heq => e.ne (f.injective (h.trans heq.symm)))] at hb
    have := f.injective hb
    subst b
    exact hy a e.symm h.symm

/-- A graph on at most 2k vertices of degree less than k can be
partitioned into k independent parts of size at most two. -/
theorem independent_pairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree < k) (hn : Fintype.card V ≤ 2*k) :
    ∃ f : V ↪ Fin k × Bool, ∀ x y, G.Adj x y → (f x).1 ≠ (f y).1 := by
  classical
  let bad := fun f : V ↪ Fin k × Bool =>
    univ.filter fun x => ∃ y, G.Adj x y ∧ (f x).1 = (f y).1
  have hsize : Fintype.card V ≤ Fintype.card (Fin k × Bool) := by
    simpa [Fintype.card_prod, mul_comm] using hn
  obtain ⟨f₀⟩ := Function.Embedding.nonempty_of_card_le hsize
  obtain ⟨f, _, opt⟩ := univ.exists_min_image (fun f => (bad f).card) ⟨f₀, mem_univ _⟩
  refine ⟨f, ?_⟩
  intro x y e he
  have pair := mate_eq (f.injective.ne e.ne) he
  obtain ⟨u, _, uy, hx, hy⟩ := find_swap G hd f e
  let g := f.trans (Equiv.swap (f x) u).toEmbedding
  have same : ∀ a b, G.Adj a b → (g a).1 = (g b).1 → g a = f a ∧ a ≠ x := by
    intro a b hab eq
    have h := mate_eq (g.injective.ne hab.ne) eq
    obtain ⟨hne,hnu⟩ := safe_swap G f pair uy hx hy hab h
    exact ⟨Equiv.swap_apply_of_ne_of_ne hne hnu, fun h => hne (congrArg f h)⟩
  have lt : bad g ⊂ bad f := by
    constructor
    · intro a ha
      obtain ⟨ha,b,hab,eq⟩ := mem_filter.mp ha
      have hb := (same b a hab.symm eq.symm).1
      rw [(same a b hab eq).1, hb] at eq
      exact mem_filter.mpr ⟨ha,b,hab,eq⟩
    · intro sub
      obtain ⟨_,b,hab,eq⟩ := mem_filter.mp
        (sub (mem_filter.mpr ⟨mem_univ x,y,e,he⟩))
      exact (same x b hab eq).2 rfl
  exact (not_lt_of_ge (opt g (mem_univ g))) (card_lt_card lt)

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph

variable {V : Type} {k : ℕ}

/-- Hall gives distinct representatives when every list has at least d
colors and any larger subfamily contains two disjoint lists. -/
lemma hall_large (S : Finset V) (L : V → Finset ℕ) (d : ℕ)
    (size : ∀ x ∈ S, d ≤ (L x).card)
    (large : ∀ T : Finset S, d < T.card → ∃ x ∈ T, ∃ y ∈ T,
      Disjoint (L x) (L y) ∧ T.card ≤ 2*d) :
    ∃ c : V → ℕ, (∀ x ∈ S, c x ∈ L x) ∧ Set.InjOn c S := by
  classical
  let l : S → Finset ℕ := fun x => L x
  have cond : ∀ T : Finset S, T.card ≤ (T.biUnion l).card := by
    intro T
    have sub : ∀ x ∈ T, L x ⊆ T.biUnion l :=
      fun x hx _ hz => mem_biUnion.mpr ⟨x,hx,hz⟩
    by_cases h : d < T.card
    · obtain ⟨x,hx,y,hy,dis,ht⟩ := large T h
      have le := card_le_card (union_subset (sub x hx) (sub y hy))
      rw [card_union_of_disjoint dis] at le
      have := size x x.property
      have := size y y.property
      omega
    rcases T.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    exact (le_of_not_gt h).trans ((size x x.property).trans (card_le_card (sub x hx)))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective l).mp cond
  refine ⟨fun x => if h : x ∈ S then f ⟨x,h⟩ else 0, ?_, ?_⟩
  · intro x hx
    simp only [dif_pos hx]
    exact mem ⟨x,hx⟩
  · intro x hx y hy h
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (inj h)

lemma part_size (f : V ↪ Fin k × Bool) (S : Finset V)
    (I : Finset (Fin k)) (inI : ∀ x ∈ S, (f x).1 ∈ I) :
    S.card ≤ 2 * I.card := by
  have h : Set.MapsTo f S (↑(I ×ˢ (univ : Finset Bool))) := by
    intro x hx
    exact mem_product.mpr ⟨inI x hx, mem_univ _⟩
  have le := card_le_card_of_injOn f h f.injective.injOn
  simpa [card_product, mul_comm] using le

/-- Remove a part with a common color, and forbid its color in the rest.
Once no such part remains, distinct representatives suffice. -/
lemma choose_parts (f : V ↪ Fin k × Bool) (I : Finset (Fin k)) (S : Finset V)
    (L : V → Finset ℕ) (inI : ∀ x ∈ S, (f x).1 ∈ I)
    (size : ∀ x ∈ S, I.card ≤ (L x).card) :
    ∃ c : V → ℕ, (∀ x ∈ S, c x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → (f x).1 = (f y).1 := by
  classical
  induction I using Finset.strongInductionOn generalizing S L with
  | _ I ih =>
    by_cases common : ∃ i ∈ I, ∃ a : ℕ, ∀ x ∈ S, (f x).1 = i → a ∈ L x
    · obtain ⟨i,hi,a,ha⟩ := common
      let R := S.filter fun x => (f x).1 ≠ i
      have rest : ∀ x ∈ R, (f x).1 ∈ I.erase i := by
        intro x hx
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2, inI x (mem_filter.mp hx).1⟩
      have sz : ∀ x ∈ R, (I.erase i).card ≤ ((L x).erase a).card := by
        intro x hx
        rw [card_erase_of_mem hi]
        exact (Nat.sub_le_sub_right (size x (mem_filter.mp hx).1) 1).trans
          pred_card_le_card_erase
      obtain ⟨c,mem,eq⟩ := ih _ (erase_ssubset hi) R (fun x => (L x).erase a) rest sz
      refine ⟨fun x => if (f x).1 = i then a else c x, ?_, ?_⟩
      · intro x hx
        dsimp only
        split
        · exact ha x hx ‹_›
        · exact (mem_erase.mp (mem x (mem_filter.mpr ⟨hx, ‹_›⟩))).2
      · intro x hx y hy e
        dsimp only at e
        split_ifs at e with ix iy iy
        · exact ix.trans iy.symm
        · exact ((mem_erase.mp (mem y (mem_filter.mpr ⟨hy,iy⟩))).1 e.symm).elim
        · exact ((mem_erase.mp (mem x (mem_filter.mpr ⟨hx,ix⟩))).1 e).elim
        · exact eq x (mem_filter.mpr ⟨hx,ix⟩) y (mem_filter.mpr ⟨hy,iy⟩) e
    have large : ∀ T : Finset S, I.card < T.card → ∃ x ∈ T, ∃ y ∈ T,
        Disjoint (L x) (L y) ∧ T.card ≤ 2 * I.card := by
      intro T ht
      obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht
        (f := fun x : S => (f x).1) (fun z _ => inI z z.property)
      refine ⟨x,hx,y,hy,disjoint_left.mpr ?_, ?_⟩
      · intro a ax ay
        apply common
        refine ⟨(f x).1, inI x x.property,a,?_⟩
        intro z _ hz
        by_cases zx : z = (x : V)
        · exact zx.symm ▸ ax
        have h₁ := mate_eq (f.injective.ne zx) hz
        have h₂ := mate_eq (f.injective.ne (show (y : V) ≠ x from
          fun h => ne (Subtype.ext h.symm))) e.symm
        have zy := f.injective (h₁.trans h₂.symm)
        exact zy.symm ▸ ay
      · have le := card_le_univ T
        rw [Fintype.card_coe] at le
        exact le.trans (part_size f S I inI)
    obtain ⟨c,mem,inj⟩ := hall_large S L I.card size large
    exact ⟨c,mem,fun _ hx _ hy e => congrArg (fun z => (f z).1) (inj hx hy e)⟩

/-- The small-capacity case of equitable list coloring. The capacity
can be any upper bound giving enough total places, including zero. -/
theorem small_capacity [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree < k) (L : V → Finset ℕ) (hl : ∀ v, k ≤ (L v).card)
    {s : ℕ} (hs : s ≤ 2) (hn : Fintype.card V ≤ k*s) :
    ∃ c : V → ℕ, (∀ x, c x ∈ L x) ∧ (∀ x y, G.Adj x y → c x ≠ c y) ∧
      ∀ a, (univ.filter fun v => c v = a).card ≤ s := by
  classical
  by_cases h : s = 2
  · subst s
    rw [mul_comm] at hn
    obtain ⟨f,hf⟩ := independent_pairs G hd hn
    obtain ⟨c,mem,part⟩ := choose_parts f univ univ L (fun _ _ => mem_univ _) (by
      simpa using hl)
    refine ⟨c, fun x => mem x (mem_univ _), fun x y e eq =>
      hf x y e (part x (mem_univ x) y (mem_univ y) eq), ?_⟩
    intro a
    let T := univ.filter fun v => c v = a
    rcases T.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · change T.card ≤ 2
      simp [he]
    have hpart : ∀ y ∈ T, (f y).1 ∈ ({(f x).1} : Finset (Fin k)) := by
      intro y hy
      exact mem_singleton.mpr (part y (mem_univ _) x (mem_univ _)
        ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm))
    simpa using part_size f T _ hpart
  have h1 : Fintype.card V ≤ k := by
    have := Nat.mul_le_mul_left k (show s ≤ 1 by omega)
    omega
  obtain ⟨c,mem,inj⟩ := hall_large univ L k (fun x _ => hl x) (by
    intro T ht
    have hT := card_le_univ T
    rw [Fintype.card_coe, card_univ] at hT
    omega)
  refine ⟨c,fun x => mem x (mem_univ _), fun x y e eq =>
    e.ne (inj (mem_univ x) (mem_univ y) eq), ?_⟩
  intro a
  by_cases h0 : s = 0
  · subst s
    simpa using (card_filter_le (univ : Finset V) (fun v => c v = a)).trans
      ((card_univ).le.trans hn)
  apply le_trans _ (show 1 ≤ s by omega)
  exact card_le_one.mpr fun x hx y hy =>
    inj (mem_univ x) (mem_univ y) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end EquitableEight

/-! Work with an active vertex set in one fixed ambient graph. This lets
an induction on its size handle both the first insertion and deletion
inside the inaccessible colors, without changing ambient vertex types. -/

namespace EquitableEight
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

def fiber (S : Finset V) (f : V → ℕ) (i : ℕ) := S.filter fun v => f v = i

omit [Fintype V] [DecidableEq V] in
@[simp] lemma mem_fiber {S : Finset V} {f : V → ℕ} {i : ℕ} {v : V} :
    v ∈ fiber S f i ↔ v ∈ S ∧ f v = i := mem_filter

def nb (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  G.neighborFinset x ∩ S

@[simp] lemma mem_nb {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {x y : V} : y ∈ nb G S x ↔ G.Adj x y ∧ y ∈ S := by
  simp [nb]

structure Legal (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (f : V → ℕ) : Prop where
  listed : ∀ x ∈ S, f x ∈ L x
  proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

def Fits (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ) (s : ℕ) :=
  ∃ f, Legal G S L f ∧ ∀ i, (fiber S f i).card ≤ s

structure Near (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (e : ℕ) : Prop extends Legal G S L f where
  excess : (fiber S f e).card = s+1
  other : ∀ i, i ≠ e → (fiber S f i).card ≤ s

variable {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {L : V → Finset ℕ} {f : V → ℕ} {s k : ℕ}

lemma free_color (x : V) (f : V → ℕ) (h : (nb G S x).card < (L x).card) :
    ∃ i ∈ L x, ∀ y ∈ S, G.Adj x y → f y ≠ i := by
  obtain ⟨i, hi, out⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (f := f)) h)
  exact ⟨i, hi, fun y hy e eq => out (mem_image.mpr ⟨y, mem_nb.mpr ⟨e,hy⟩, eq⟩)⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Legal.extend {x : V} {a : ℕ} (old : Legal G S L f)
    (ha : a ∈ L x) (safe : ∀ y ∈ S, G.Adj x y → f y ≠ a) :
    Legal G (insert x S) L (Function.update f x a) := by
  constructor
  · intro y hy
    by_cases ey : y = x
    · subst y
      simpa using ha
    rw [Function.update_of_ne ey]
    exact old.listed y ((mem_insert.mp hy).resolve_left ey)
  · intro y hy z hz edge
    rcases mem_insert.mp hy with rfl | hy
    · rw [Function.update_self, Function.update_of_ne edge.ne.symm]
      exact (safe z ((mem_insert.mp hz).resolve_left edge.ne.symm) edge).symm
    by_cases yz : z = x
    · subst z
      rw [Function.update_self, Function.update_of_ne edge.ne]
      exact safe y hy edge.symm
    rw [Function.update_of_ne yz]
    by_cases yx : y = x
    · subst y
      rw [Function.update_self]
      exact (safe z ((mem_insert.mp hz).resolve_left yz) edge).symm
    rw [Function.update_of_ne yx]
    exact old.proper _ hy _ ((mem_insert.mp hz).resolve_left yz) edge

omit [Fintype V] in
lemma fiber_extend {x : V} (out : x ∉ S) (a i : ℕ) (f : V → ℕ) :
    fiber (insert x S) (Function.update f x a) i =
      if i = a then insert x (fiber S f i) else fiber S f i := by
  ext y
  by_cases yx : y = x
  · subst y
    by_cases ia : i = a <;> simp [ia, out, Ne.symm]
  rw [mem_fiber, Function.update_of_ne yx]
  split <;> simp [yx]

lemma near_of_delete {x : V} (hx : x ∈ S) (h : (nb G S x).card < (L x).card)
    (sub : Fits G (S.erase x) L s) (fail : ¬ Fits G S L s) :
    ∃ f e, Near G S L s f e := by
  obtain ⟨f, old, cap⟩ := sub
  obtain ⟨a, ha, safe⟩ := free_color x f h
  have legal := old.extend ha (fun y hy => safe y (mem_of_mem_erase hy))
  rw [insert_erase hx] at legal
  have sz := fiber_extend (notMem_erase x S) a a f
  rw [insert_erase hx, if_pos rfl] at sz
  have outside : x ∉ fiber (S.erase x) f a := by simp
  have count := congrArg Finset.card sz
  rw [card_insert_of_notMem outside] at count
  have other : ∀ i, i ≠ a → (fiber S (Function.update f x a) i).card ≤ s := by
    intro i ne
    have eq := fiber_extend (notMem_erase x S) a i f
    rw [insert_erase hx, if_neg ne] at eq
    rw [eq]
    exact cap i
  refine ⟨_,a,legal,?_,other⟩
  have large : ¬ (fiber S (Function.update f x a) a).card ≤ s := by
    intro le
    apply fail
    refine ⟨_,legal,fun i => ?_⟩
    by_cases e : i = a
    · rwa [e]
    exact other i e
  have := cap a
  omega

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V]

def short (S : Finset V) (s : ℕ) (f : V → ℕ) :=
  (S.image f).filter fun i => (fiber S f i).card < s

/-- A witness may move from i to a different, already used color j. -/
def Move (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (f : V → ℕ) (i j : ℕ) : Prop :=
  i ≠ j ∧ j ∈ S.image f ∧ ∃ v ∈ fiber S f i, j ∈ L v ∧
    ∀ w ∈ fiber S f j, ¬ G.Adj v w

noncomputable def accessible (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) :=
  (S.image f).filter fun i =>
    ∃ j ∈ short S s f, Relation.ReflTransGen (Move G S L f) i j

lemma maximize_nat {α : Type} (P : α → Prop) (score : α → ℕ)
    (w : ∃ x, P x) {n : ℕ} (bound : ∀ x, score x ≤ n) :
    ∃ x, P x ∧ ∀ y, P y → score y ≤ score x := by
  let Q := fun i => ∃ x, P x ∧ score x = i
  obtain ⟨u, hu⟩ := w
  obtain ⟨x,hx,eq⟩ := Nat.findGreatest_spec (P := Q) (bound u) ⟨u,hu,rfl⟩
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [eq]
  exact Nat.le_findGreatest (P := Q) (bound y) ⟨y,hy,rfl⟩

structure Extremal (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (e : ℕ) : Prop extends Near G S L s f e where
  mostShort : ∀ g i, Near G S L s g i → (short S s g).card ≤ (short S s f).card
  mostAccess : ∀ g i, Near G S L s g i → (short S s g).card = (short S s f).card →
    (accessible G S L s g).card ≤ (accessible G S L s f).card

omit [DecidableEq V] in
lemma pick_extremal {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ} {s : ℕ}
    (start : ∃ f e, Near G S L s f e) :
    ∃ f e, Extremal G S L s f e := by
  let P := fun f => ∃ e, Near G S L s f e
  obtain ⟨u,hu,top⟩ := maximize_nat P (fun f => (short S s f).card) start
    (n := S.card) (fun _ => (card_filter_le _ _).trans card_image_le)
  obtain ⟨f,⟨⟨e,he⟩,eq⟩,opt⟩ := maximize_nat
    (fun f => P f ∧ (short S s f).card = (short S s u).card)
    (fun f => (accessible G S L s f).card) ⟨u,hu,rfl⟩
    (n := S.card) (fun _ => (card_filter_le _ _).trans card_image_le)
  exact ⟨f,e,he,fun g i h => (top g ⟨i,h⟩).trans eq.ge,
    fun g i h same => opt g ⟨⟨i,h⟩, same.trans eq⟩⟩

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fixed capacity and variable list size on each induced subgraph. -/
def Solvable (S : Finset V) (s : ℕ) : Prop :=
  ∀ (k : ℕ) (L : V → Finset ℕ), S.card ≤ k*s →
    (∀ x ∈ S, (L x).card = k) →
    (∀ x ∈ S, (nb G S x).card ≤ 8 ∧ (nb G S x).card < k) → Fits G S L s

structure Obstruction (S : Finset V) (k s : ℕ) (L : V → Finset ℕ)
    (f : V → ℕ) (e : ℕ) : Prop extends Extremal G S L s f e where
  smaller : ∀ T, T ⊂ S → Solvable G T s
  capacity : 3 ≤ s
  places : S.card ≤ k*s
  sizes : ∀ x ∈ S, (L x).card = k
  degrees : ∀ x ∈ S, (nb G S x).card ≤ 8 ∧ (nb G S x).card < k
  fails : ¬ Fits G S L s

theorem solvable_of_no_obstruction (S : Finset V) {s : ℕ} (hs : 3 ≤ s)
    (no : ∀ T k L f e, Obstruction G T k s L f e → False) : Solvable G S s := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro k L places sizes degrees
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨fun _ => 0, ⟨by simp, by simp⟩, by simp [fiber]⟩
    by_contra fail
    have sub : Fits G (S.erase x) L s := by
      apply ih _ (erase_ssubset hx) k L (card_erase_le.trans places)
        (fun y hy => sizes y (mem_of_mem_erase hy))
      intro y hy
      have inc : nb G (S.erase x) y ⊆ nb G S y :=
        inter_subset_inter (Subset.refl _) (erase_subset _ _)
      obtain ⟨d1,d2⟩ := degrees y (mem_of_mem_erase hy)
      exact ⟨(card_le_card inc).trans d1, lt_of_le_of_lt (card_le_card inc) d2⟩
    have lt : (nb G S x).card < (L x).card := by rw [sizes x hx]; exact (degrees x hx).2
    obtain ⟨f,e,opt⟩ := pick_extremal (near_of_delete hx lt sub fail)
    exact no S k L f e ⟨opt,ih,hs,places,sizes,degrees,fail⟩

end EquitableEight

/-! Witnessed paths and recoloring, following Peng and Wu, Lemma 5. -/
namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {L : V → Finset ℕ}
  {f g : V → ℕ} {x : V} {a b i j : ℕ}

lemma Legal.restrict (h : Legal G S L f) (sub : T ⊆ S) : Legal G T L f :=
  ⟨fun y hy => h.listed y (sub hy),
    fun y hy z hz => h.proper y (sub hy) z (sub hz)⟩

lemma used_iff : i ∈ S.image f ↔ 0 < (fiber S f i).card := by
  simp [card_pos, Finset.Nonempty, mem_image]

lemma Move.source (h : Move G S L f a b) : a ∈ S.image f := by
  obtain ⟨_,_,v,hv,_⟩ := h
  exact used_iff.mpr (card_pos.mpr ⟨v,hv⟩)

variable [DecidableEq V]

lemma Legal.change (h : Legal G S L f) (hx : x ∈ S) (hi : i ∈ L x)
    (safe : ∀ y ∈ fiber S f i, ¬ G.Adj x y) : Legal G S L (Function.update f x i) := by
  have ext := (h.restrict (erase_subset x S)).extend hi (fun y hy edge eq =>
    safe y (mem_fiber.mpr ⟨mem_of_mem_erase hy,eq⟩) edge)
  rwa [insert_erase hx] at ext

lemma fiber_erase : fiber (S.erase x) f i = (fiber S f i).erase x := by
  ext y
  simp [and_assoc]

lemma card_fiber_erase (hx : x ∈ S) :
    (fiber (S.erase x) f i).card + (if i = f x then 1 else 0) = (fiber S f i).card := by
  rw [fiber_erase]
  split_ifs with he
  · exact card_erase_add_one (mem_fiber.mpr ⟨hx,he.symm⟩)
  rw [erase_eq_of_notMem (by simp [Ne.symm he]), add_zero]

lemma card_change (hx : x ∈ S) (f : V → ℕ) (b i : ℕ) :
    (fiber S (Function.update f x b) i).card + (if i = f x then 1 else 0) =
    (fiber S f i).card + (if i = b then 1 else 0) := by
  have up := fiber_extend (notMem_erase x S) b i f
  rw [insert_erase hx] at up
  rw [up]
  have := card_fiber_erase (f := f) (i := i) hx
  split_ifs with h
  all_goals try rw [card_insert_of_notMem (by simp)]
  all_goals (split_ifs at *; omega)

def Transfer (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (f : V → ℕ) (a b : ℕ) (g : V → ℕ) : Prop :=
  Legal G S L g ∧ fiber S g a ⊆ fiber S f a ∧
  ∀ i, (fiber S g i).card + (if i = a then 1 else 0) =
       (fiber S f i).card + (if i = b then 1 else 0)

/-- A path can repeat colors. Keep a transfer from each color already
seen on the suffix. When the next source repeats, reuse its transfer
instead of moving a second vertex from that class. -/
lemma transfer_path (h : Legal G S L f) (path : ReflTransGen (Move G S L f) a b) :
    ∃ g, Transfer G S L f a b g := by
  suffices aux : ∃ D : ℕ → Prop, D a ∧ ∀ i, D i → ∃ g, Transfer G S L f i b g ∧
      ∀ v ∈ S, g v ≠ f v → D (f v) ∧ D (g v) by
    obtain ⟨D,ha,all⟩ := aux
    obtain ⟨g,hg,_⟩ := all a ha
    exact ⟨g,hg⟩
  induction path using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨(· = b), rfl, ?_⟩
    rintro _ rfl
    exact ⟨f,⟨h,Subset.refl _,fun _ => rfl⟩,fun _ _ ne => (ne rfl).elim⟩
  | @head i j arc _ ih =>
    obtain ⟨D,dj,all⟩ := ih
    by_cases ri : D i
    · exact ⟨D,ri,all⟩
    refine ⟨fun c => c = i ∨ D c, Or.inl rfl, ?_⟩
    intro c hc
    rcases hc with eq | dc
    case inr =>
      obtain ⟨g,hg,changed⟩ := all c dc
      exact ⟨g,hg,fun w ws ne =>
        ⟨Or.inr (changed w ws ne).1,Or.inr (changed w ws ne).2⟩⟩
    subst c
    obtain ⟨g,hg,changed⟩ := all j dj
    obtain ⟨ij,_,v,hv,hlist,safe⟩ := arc
    obtain ⟨vs,vi⟩ := mem_fiber.mp hv
    have gv : g v = i := by
      rw [← vi]
      by_contra ne
      exact ri (vi ▸ (changed v vs ne).1)
    have new : Transfer G S L f i b (Function.update g v j) := by
      refine ⟨hg.1.change vs hlist (fun w hw => safe w (hg.2.1 hw)),?_,?_⟩
      · intro w hw
        obtain ⟨ws,wi⟩ := mem_fiber.mp hw
        by_cases wv : w = v
        · subst w
          exact hv
        rw [Function.update_of_ne wv] at wi
        by_cases same : g w = f w
        · exact mem_fiber.mpr ⟨ws,same.symm.trans wi⟩
        exact (ri (wi ▸ (changed w ws same).2)).elim
      intro c
      have step := card_change vs g j c
      rw [gv] at step
      have := hg.2.2 c
      omega
    refine ⟨_,new,fun w ws ne => ?_⟩
    by_cases wv : w = v
    · subst w
      rw [Function.update_self,vi]
      exact ⟨Or.inl rfl,Or.inr dj⟩
    rw [Function.update_of_ne wv] at ne ⊢
    exact ⟨Or.inr (changed w ws ne).1,Or.inr (changed w ws ne).2⟩

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {x : V} {s a b i j e : ℕ}

lemma short_access (hi : i ∈ short S s f) : i ∈ accessible G S L s f :=
  mem_filter.mpr ⟨(mem_filter.mp hi).1,i,hi,.refl⟩

lemma access_of_move (h : Move G S L f i j) (hj : j ∈ accessible G S L s f) :
    i ∈ accessible G S L s f := by
  obtain ⟨_,a,ha,p⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h.source,a,ha,p.head h⟩

lemma accessible_used (h : i ∈ accessible G S L s f) : i ∈ S.image f :=
  (mem_filter.mp h).1

lemma Near.used (h : Near G S L s f e) : e ∈ S.image f := by
  rw [used_iff,h.excess]
  omega

lemma Near.full (h : Near G S L s f e) (hi : i ∈ S.image f)
    (hn : i ∉ short S s f) (ne : i ≠ e) : (fiber S f i).card = s := by
  exact (h.other i ne).antisymm (le_of_not_gt fun lt => hn (mem_filter.mpr ⟨hi,lt⟩))

variable [DecidableEq V]

lemma Near.inaccessible (h : Near G S L s f e) (fail : ¬ Fits G S L s) :
    e ∉ accessible G S L s f := by
  intro he
  obtain ⟨_,i,hi,p⟩ := mem_filter.mp he
  obtain ⟨g,hg,_,sizes⟩ := transfer_path h.toLegal p
  refine fail ⟨g,hg,fun j => ?_⟩
  have sz := sizes j
  have lt := (mem_filter.mp hi).2
  have := h.excess
  split_ifs at sz with je ji ji
  all_goals first | have := h.other j je | skip
  all_goals subst_vars; omega

/-- If the list coloring fits and i is accessible, one can free a place
at i without adding any new vertex of that color. -/
lemma free_place (h : Legal G S L f) (cap : ∀ c, (fiber S f c).card ≤ s)
    (hi : i ∈ accessible G S L s f) :
    ∃ g, Legal G S L g ∧ fiber S g i ⊆ fiber S f i ∧ (fiber S g i).card < s ∧
      ∀ c, (fiber S g c).card ≤ s := by
  obtain ⟨_,j,hj,p⟩ := mem_filter.mp hi
  obtain ⟨g,hg,sub,sizes⟩ := transfer_path h p
  have lt := (mem_filter.mp hj).2
  refine ⟨g,hg,sub,?_,fun c => ?_⟩
  · have := cap i
    have sz := sizes i
    split_ifs at sz <;> subst_vars <;> omega
  have := cap c
  have sz := sizes c
  split_ifs at sz <;> subst_vars <;> omega

end EquitableEight

/-! The first extremal choice. See Peng and Wu, Lemma 7 and Proposition 12. -/
namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {x : V} {s i j e : ℕ}

lemma mem_short : i ∈ short S s f ↔ 0 < (fiber S f i).card ∧ (fiber S f i).card < s := by
  rw [short,mem_filter,used_iff]

variable [DecidableEq V]

lemma Near.transfer_to_short (h : Near G S L s f e)
    (hx : x ∈ S) (hi : i ∈ L x) (small : (fiber S f i).card < s)
    (safe : ∀ w ∈ fiber S f i, ¬ G.Adj x w) (fail : ¬ Fits G S L s) :
    f x ≠ e ∧ Near G S L s (Function.update f x i) e := by
  have legal := h.toLegal.change hx hi safe
  have he := h.excess
  have ine : i ≠ e := by rintro rfl; omega
  have eq := card_change hx f i e
  rw [if_neg ine.symm] at eq
  have rest : ∀ j, j ≠ e → (fiber S (Function.update f x i) j).card ≤ s := by
    intro j ne
    have tmp := card_change hx f i j
    have := h.other j ne
    split_ifs at tmp <;> subst_vars <;> omega
  have ne : f x ≠ e := by
    intro bad
    rw [if_pos bad.symm] at eq
    refine fail ⟨_,legal,fun j => ?_⟩
    by_cases je : j = e
    · subst j
      omega
    exact rest j je
  rw [if_neg ne.symm] at eq
  exact ⟨ne,legal,by omega,rest⟩

/-- Moving to a class of size ≤ s−2 preserves every short color, and
makes both endpoints short whenever the donor has at least two vertices. -/
lemma Extremal.short_pair (h : Extremal G S L s f e) (fail : ¬ Fits G S L s)
    (hx : x ∈ S) (big : 2 ≤ (fiber S f (f x)).card)
    (hi : i ∈ L x) (small : (fiber S f i).card + 1 < s) (ne : f x ≠ i)
    (safe : ∀ w ∈ fiber S f i, ¬ G.Adj x w) :
    f x ∈ short S s f ∧ i ∈ short S s f := by
  obtain ⟨xe,near⟩ := h.toNear.transfer_to_short hx hi (by omega) safe fail
  let g := Function.update f x i
  have src : f x ∈ short S s g := by
    rw [mem_short]
    have eq := card_change hx f i (f x)
    rw [if_pos rfl, if_neg ne] at eq
    have := h.other (f x) xe
    unfold g
    omega
  have dst : i ∈ short S s g := by
    rw [mem_short]
    have eq := card_change hx f i i
    rw [if_neg ne.symm, if_pos rfl] at eq
    unfold g
    omega
  have sub : short S s f ⊆ short S s g := by
    intro j hj
    by_cases ji : j = i
    · rwa [ji]
    by_cases jx : j = f x
    · rwa [jx]
    have eq := card_change hx f i j
    rw [if_neg ji, if_neg jx, add_zero, add_zero] at eq
    rwa [mem_short,show (fiber S g j).card = _ from eq,← mem_short]
  rw [eq_of_subset_of_card_le sub (h.mostShort g e near)]
  exact ⟨src,dst⟩

lemma Extremal.no_unused (h : Extremal G S L s f e) (fail : ¬ Fits G S L s)
    (hs : 3 ≤ s) (hx : x ∈ S) (big : 2 ≤ (fiber S f (f x)).card) :
    L x ⊆ S.image f := by
  intro i hi
  by_contra out
  have empty : (fiber S f i).card = 0 := Nat.eq_zero_of_not_pos (mt used_iff.mpr out)
  have ne : f x ≠ i := fun eq => out (mem_image.mpr ⟨x,hx,eq⟩)
  have safe : ∀ w ∈ fiber S f i, ¬ G.Adj x w := by
    intro w hw
    exact (out (used_iff.mpr (card_pos.mpr ⟨w,hw⟩))).elim
  exact out (mem_filter.mp (h.short_pair fail hx big hi (by omega) ne safe).2).1

lemma Extremal.full_destination (h : Extremal G S L s f e) (fail : ¬ Fits G S L s)
    (hs : 3 ≤ s) (full : (fiber S f i).card = s) (arc : Move G S L f i j) :
    s ≤ (fiber S f j).card + 1 := by
  obtain ⟨ne,_,v,hv,hj,safe⟩ := arc
  obtain ⟨vs,vi⟩ := mem_fiber.mp hv
  subst i
  by_contra! small
  have := (mem_short.mp (h.short_pair fail vs (by omega) hj small ne safe).1).2
  omega

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {x : V} {s i j e : ℕ} {C D : Finset ℕ}

def region (S : Finset V) (f : V → ℕ) (C : Finset ℕ) :=
  S.filter fun x => f x ∈ C

@[simp] lemma mem_region : x ∈ region S f C ↔ x ∈ S ∧ f x ∈ C := mem_filter

lemma region_mono (h : C ⊆ D) : region S f C ⊆ region S f D :=
  fun _ hx => mem_region.mpr ⟨(mem_region.mp hx).1, h (mem_region.mp hx).2⟩

lemma fiber_region (hi : i ∈ C) : fiber (region S f C) f i = fiber S f i := by
  ext x
  simp only [mem_fiber,mem_region]
  grind

lemma fiber_of_unused (hi : i ∉ S.image f) : fiber S f i = ∅ := by
  exact card_eq_zero.mp (Nat.eq_zero_of_not_pos (mt used_iff.mpr hi))

lemma card_region (S : Finset V) (f : V → ℕ) (C : Finset ℕ) :
    (region S f C).card = ∑ i ∈ C, (fiber S f i).card := by
  classical
  have pair : (C : Set ℕ).PairwiseDisjoint (fiber S f) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy =>
      ne ((mem_fiber.mp hx).2.symm.trans (mem_fiber.mp hy).2)
  rw [← card_biUnion pair]
  congr 1
  ext x
  simp [and_comm]

noncomputable def blocked (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset ℕ) (s : ℕ) (f : V → ℕ) :=
  S.image f \ accessible G S L s f

noncomputable def forward (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset ℕ) (f : V → ℕ) (e : ℕ) :=
  (S.image f).filter fun i => ReflTransGen (Move G S L f) e i

structure Closed (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (e : ℕ) (C : Finset ℕ) : Prop where
  start : e ∈ C
  sub : C ⊆ blocked G S L s f
  step : ∀ ⦃i j⦄, i ∈ C → Move G S L f i j → j ∈ C

lemma mem_blocked : i ∈ blocked G S L s f ↔ i ∈ S.image f ∧ i ∉ accessible G S L s f :=
  mem_sdiff

lemma blocked_step (hi : i ∈ blocked G S L s f) (h : Move G S L f i j) :
    j ∈ blocked G S L s f :=
  mem_blocked.mpr ⟨h.2.1,fun hj => (mem_blocked.mp hi).2 (access_of_move h hj)⟩

lemma Closed.path (h : Closed G S L s f e C) (p : ReflTransGen (Move G S L f) e i) :
    i ∈ C := by
  induction p with
  | refl => exact h.start
  | tail _ arc ih => exact h.step ih arc

lemma Closed.used (h : Closed G S L s f e C) (hi : i ∈ C) : i ∈ S.image f :=
  (mem_blocked.mp (h.sub hi)).1

lemma blocked_size (h : Near G S L s f e) (hi : i ∈ blocked G S L s f) :
    (fiber S f i).card = s + if i = e then 1 else 0 := by
  obtain ⟨used,out⟩ := mem_blocked.mp hi
  split_ifs with eq
  · rw [eq,h.excess]
  rw [add_zero]
  exact h.full used (fun hs => out (short_access hs)) eq

lemma Closed.count (h : Closed G S L s f e C) (n : Near G S L s f e) :
    (region S f C).card = C.card * s + 1 := by
  rw [card_region]
  calc
    _ = ∑ i ∈ C, (s + if i = e then 1 else 0) :=
      sum_congr rfl fun i hi => blocked_size n (h.sub hi)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, smul_eq_mul]
      rw [sum_eq_single_of_mem e h.start (fun i _ ne => if_neg ne), if_pos rfl]

lemma Closed.meets (h : Closed G S L s f e C) (hx : x ∈ region S f C)
    (all : L x ⊆ S.image f) (hi : i ∈ L x) (out : i ∉ C) :
    ∃ w ∈ fiber S f i, G.Adj x w := by
  obtain ⟨xs,xc⟩ := mem_region.mp hx
  by_contra! miss
  exact out (h.step xc ⟨fun eq => out (eq ▸ xc), all hi, x,mem_fiber.mpr ⟨xs,rfl⟩,hi,miss⟩)

variable [DecidableEq V]

lemma Near.closed_blocked (h : Near G S L s f e) (fail : ¬ Fits G S L s) :
    Closed G S L s f e (blocked G S L s f) :=
  ⟨mem_blocked.mpr ⟨h.used,h.inaccessible fail⟩, Subset.refl _, fun _ _ => blocked_step⟩

lemma Near.closed_forward (h : Near G S L s f e) (fail : ¬ Fits G S L s) :
    Closed G S L s f e (forward G S L f e) :=
  ⟨mem_filter.mpr ⟨h.used,.refl⟩,
   fun _ hi => (h.closed_blocked fail).path (mem_filter.mp hi).2,
   fun _ _ hi arc => mem_filter.mpr ⟨arc.2.1,((mem_filter.mp hi).2).tail arc⟩⟩

lemma Closed.all_used (h : Closed G S L s f e C) (opt : Extremal G S L s f e)
    (fail : ¬ Fits G S L s) (hs : 3 ≤ s) (hx : x ∈ region S f C) : L x ⊆ S.image f := by
  obtain ⟨xs,xc⟩ := mem_region.mp hx
  apply opt.no_unused fail hs xs
  rw [blocked_size opt.toNear (h.sub xc)]
  omega

end EquitableEight

/-! Balancing the inaccessible classes after deleting one vertex.
See Peng and Wu, Proposition 8 and the equality case in Section 5. -/
namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {L : V → Finset ℕ} {f : V → ℕ} {x : V} {s i j e : ℕ} {C : Finset ℕ}

/-- The deleted vertex could have witnessed a move out of its class.
Stop at the first visit to that class. -/
lemma truncate_path {α : Type} {r t : α → α → Prop} {a b : α}
    (p : ReflTransGen r a b)
    (step : ∀ i j, ReflTransGen r a i → i ≠ b → r i j → t i j) :
    ReflTransGen t a b := by
  suffices aux : ∀ c, ReflTransGen r a c → ReflTransGen t a b ∨ ReflTransGen t a c by
    exact (aux b p).elim id id
  intro c path
  induction path with
  | refl => exact Or.inr .refl
  | @tail i j prev arc ih =>
    rcases ih with done | toI
    · exact Or.inl done
    by_cases eq : i = b
    · exact Or.inl (eq ▸ toI)
    exact Or.inr (toI.tail (step i j prev eq arc))

def Deletable (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (C : Finset ℕ) (x : V) : Prop :=
  Fits G ((region S f C).erase x) (fun v => L v ∩ C) s

lemma Closed.remaining (h : Closed G S L s f e C) (n : Near G S L s f e)
    (hx : x ∈ region S f C) (hi : i ∈ C) :
    (fiber ((region S f C).erase x) f i).card + (if i = f x then 1 else 0) =
      s + if i = e then 1 else 0 := by
  rw [card_fiber_erase hx,fiber_region hi,blocked_size n (h.sub hi)]

lemma Closed.delete_path (h : Closed G S L s f e C) (n : Near G S L s f e)
    (hs : 3 ≤ s) (hx : x ∈ region S f C) (p : ReflTransGen (Move G S L f) e (f x)) :
    ReflTransGen (Move G ((region S f C).erase x) (fun v => L v ∩ C) f) e (f x) := by
  apply truncate_path p
  intro i j prev ne arc
  have ic := h.path prev
  have jc := h.step ic arc
  obtain ⟨ij,_,v,hv,listed,safe⟩ := arc
  obtain ⟨vs,vi⟩ := mem_fiber.mp hv
  refine ⟨ij,used_iff.mpr ?_,v,mem_fiber.mpr ⟨?_,vi⟩,mem_inter.mpr ⟨listed,jc⟩,?_⟩
  · have eq := h.remaining n hx jc
    split_ifs at eq <;> omega
  · have vx : v ≠ x := by rintro rfl; exact ne vi.symm
    exact mem_erase.mpr ⟨vx, mem_region.mpr ⟨vs,vi ▸ ic⟩⟩
  intro w hw
  obtain ⟨ws,wj⟩ := mem_fiber.mp hw
  exact safe w (mem_fiber.mpr ⟨(mem_region.mp (mem_of_mem_erase ws)).1,wj⟩)

lemma Closed.delete_reachable (h : Closed G S L s f e C) (n : Near G S L s f e)
    (hs : 3 ≤ s) (hx : x ∈ region S f C) (p : ReflTransGen (Move G S L f) e (f x)) :
    Deletable G S L s f C x := by
  let T := (region S f C).erase x
  have sub : T ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
  have legal : Legal G T (fun v => L v ∩ C) f := by
    refine ⟨fun v hv => mem_inter.mpr ⟨n.listed v (sub hv),?_⟩,(n.toLegal.restrict sub).proper⟩
    exact (mem_region.mp (mem_of_mem_erase hv)).2
  obtain ⟨g,hg,_,sizes⟩ := transfer_path legal (h.delete_path n hs hx p)
  refine ⟨g,hg,fun i => ?_⟩
  by_cases hi : i ∈ C
  · have := h.remaining n hx hi
    have := sizes i
    unfold T at *
    omega
  have out : i ∉ T.image g := by
    intro used
    obtain ⟨w,hw,rfl⟩ := mem_image.mp used
    exact hi (mem_inter.mp (hg.listed w hw)).2
  rw [fiber_of_unused out,card_empty]
  exact Nat.zero_le _

end EquitableEight

/-! Degree and cut bounds (Peng and Wu, equations (1)–(3) and
Proposition 15). These hold for every closed palette. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {x : V} {k s e : ℕ} {C : Finset ℕ}

lemma nb_mono (x : V) (sub : T ⊆ S) : nb G T x ⊆ nb G S x :=
  inter_subset_inter (Subset.refl _) sub

lemma nb_split (x : V) (sub : T ⊆ S) :
    (nb G (S \ T) x).card + (nb G T x).card = (nb G S x).card := by
  have eq : nb G (S \ T) x = nb G S x \ nb G T x := by
    ext y
    simp only [mem_nb,mem_sdiff]
    grind
  rw [eq, card_sdiff_of_subset (nb_mono x sub),
      Nat.sub_add_cancel (card_le_card (nb_mono x sub))]

lemma nb_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (T : Finset V) :
    (nb G T x).card = ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  have eq : nb G T x = T.filter (G.Adj x) := by ext; simp [and_comm]
  rw [eq,← sum_filter]
  simp

lemma cut_count (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, (nb G T x).card = ∑ y ∈ T, (nb G S y).card := by
  simp_rw [nb_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [G.adj_comm x y]

def limit (k : ℕ) := min 8 (k-1)

lemma Obstruction.bound (o : Obstruction G S k s L f e) (hx : x ∈ S) :
    (nb G S x).card ≤ limit k := by
  obtain ⟨d,l⟩ := o.degrees x hx
  unfold limit
  omega

lemma Closed.lt_list (h : Closed G S L s f e C) (o : Obstruction G S k s L f e) :
    C.card < k := by
  have sub : region S f C ⊆ S := filter_subset _ _
  have le := (card_le_card sub).trans o.places
  rw [h.count o.toNear] at le
  exact Nat.lt_of_mul_lt_mul_right le

lemma Closed.outside (h : Closed G S L s f e C) (o : Obstruction G S k s L f e)
    (hx : x ∈ region S f C) :
    k - C.card ≤ (nb G (S \ region S f C) x).card := by
  have sub : L x \ C ⊆ (nb G (S \ region S f C) x).image f := by
    intro i hi
    obtain ⟨li,out⟩ := mem_sdiff.mp hi
    obtain ⟨w,hw,edge⟩ := h.meets hx (h.all_used o.toExtremal o.fails o.capacity hx) li out
    obtain ⟨ws,wi⟩ := mem_fiber.mp hw
    refine mem_image.mpr ⟨w,mem_nb.mpr ⟨edge,mem_sdiff.mpr ⟨ws,?_⟩⟩,wi⟩
    exact fun hw => out (wi ▸ (mem_region.mp hw).2)
  refine le_trans ?_ ((card_le_card sub).trans card_image_le)
  have le := card_le_card_sdiff_add_card (s := L x) (t := C)
  rw [o.sizes x (mem_region.mp hx).1] at le
  omega

lemma Closed.inside (h : Closed G S L s f e C) (o : Obstruction G S k s L f e)
    (hx : x ∈ region S f C) :
    (nb G (region S f C) x).card + k ≤ limit k + C.card := by
  have := o.bound (mem_region.mp hx).1
  have := h.outside o hx
  have := nb_split (G := G) x (show region S f C ⊆ S from filter_subset _ _)
  omega

lemma Closed.outside_count (h : Closed G S L s f e C) (o : Obstruction G S k s L f e) :
    (S \ region S f C).card < (k - C.card) * s := by
  have sub : region S f C ⊆ S := filter_subset _ _
  have := card_le_card sub
  have := h.count o.toNear
  have := o.places
  rw [card_sdiff_of_subset sub,Nat.sub_mul]
  omega

lemma Closed.cut (h : Closed G S L s f e C) (o : Obstruction G S k s L f e) :
    C.card < limit k := by
  let T := region S f C
  let a := k - C.card
  have pos : 0 < a := Nat.sub_pos_of_lt (h.lt_list o)
  have le : T.card * a ≤ (S \ T).card * limit k := by
    calc
      _ = ∑ _ ∈ T, a := by simp
      _ ≤ ∑ x ∈ T, (nb G (S \ T) x).card := sum_le_sum fun _ hx => h.outside o hx
      _ = ∑ y ∈ S \ T, (nb G T y).card := cut_count G _ _
      _ ≤ ∑ _ ∈ S \ T, limit k := by
        refine sum_le_sum fun y hy => ?_
        exact (card_le_card (nb_mono y (show T ⊆ S from filter_subset _ _))).trans
          (o.bound (mem_sdiff.mp hy).1)
      _ = _ := by simp
  have lt : C.card * (a*s) < (limit k) * (a*s) := by
    calc
      _ = (C.card * s) * a := by rw [mul_assoc, mul_comm s a]
      _ < T.card * a := by
        apply Nat.mul_lt_mul_of_pos_right _ pos
        exact Nat.lt_of_succ_le (h.count o.toNear).ge
      _ ≤ _ := le
      _ ≤ a*s * limit k := Nat.mul_le_mul_right _ (h.outside_count o).le
      _ = _ := mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right lt

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {x : V} {k s e : ℕ} {C : Finset ℕ}

/-- When all vertices in the region list every color in it, the
induction hypothesis applies internally with this smaller list size. -/
lemma Closed.delete_uniform (h : Closed G S L s f e C) (o : Obstruction G S k s L f e)
    (all : ∀ y ∈ region S f C, C ⊆ L y) (hx : x ∈ region S f C) :
    Deletable G S L s f C x := by
  let T := region S f C
  have sub : T ⊆ S := filter_subset _ _
  have ss : T.erase x ⊂ S := by
    refine (ssubset_iff_of_subset ((erase_subset x T).trans sub)).mpr ?_
    exact ⟨x,sub hx,notMem_erase _ _⟩
  apply o.smaller _ ss C.card (fun v => L v ∩ C)
  · rw [card_erase_of_mem hx,h.count o.toNear,Nat.add_sub_cancel]
  · intro y hy
    rw [inter_eq_right.mpr (all y (mem_of_mem_erase hy))]
  intro y hy
  have yt : y ∈ T := mem_of_mem_erase hy
  have le := card_le_card (nb_mono (G := G) y (erase_subset x T))
  have deg := h.inside o yt
  have pk := h.lt_list o
  unfold T at *
  unfold limit at deg
  omega

/-- We use the entire inaccessible palette when the lists allow it.
Otherwise some inaccessible vertex pays for an extra accessible color. -/
structure Heavy (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (e : ℕ) (C : Finset ℕ) : Prop extends Closed G S L s f e C where
  delete : ∀ x ∈ region S f C, Deletable G S L s f (blocked G S L s f) x
  extra : C.card < (blocked G S L s f).card →
    ∃ x ∈ region S f (blocked G S L s f), ¬ blocked G S L s f ⊆ L x

theorem Obstruction.heavy (o : Obstruction G S k s L f e) :
    ∃ C, Heavy G S L s f e C := by
  let B := blocked G S L s f
  have h := o.toNear.closed_blocked o.fails
  by_cases all : ∀ y ∈ region S f B, B ⊆ L y
  · exact ⟨B,h,fun _ hx => h.delete_uniform o all hx,fun lt => (lt_irrefl _ lt).elim⟩
  push Not at all
  have hf := o.toNear.closed_forward o.fails
  refine ⟨_,hf,?_,fun _ => all⟩
  intro x hx
  exact h.delete_reachable o.toNear o.capacity (region_mono hf.sub hx)
    (mem_filter.mp (mem_region.mp hx).2).2

end EquitableEight

/-! Paste the balanced coloring back into the graph. The unchanged
classes can then participate in further path shifts. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {L : V → Finset ℕ} {f : V → ℕ} {s e : ℕ} {C : Finset ℕ} {y z : V}

lemma Deletable.balance (del : Deletable G S L s f C y) (n : Near G S L s f e)
    (he : e ∈ C) (hy : y ∈ region S f C) :
    ∃ g, Legal G (S.erase y) L g ∧ (∀ i, (fiber (S.erase y) g i).card ≤ s) ∧
      ∀ i, i ∉ C → fiber (S.erase y) g i = fiber S f i := by
  obtain ⟨u,hu,cap⟩ := del
  let T := (region S f C).erase y
  let g := fun x => if f x ∈ C then u x else f x
  have inside : ∀ x ∈ S.erase y, f x ∈ C → x ∈ T := by
    intro x hx xc
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_region.mpr ⟨mem_of_mem_erase hx,xc⟩⟩
  have which : ∀ x ∈ S.erase y, g x ∈ C ↔ f x ∈ C := by
    intro x hx
    unfold g
    split_ifs with hc
    · exact iff_of_true (mem_inter.mp (hu.listed x (inside x hx hc))).2 hc
    rfl
  have legal : Legal G (S.erase y) L g := by
    constructor
    · intro x hx
      unfold g
      split_ifs with hc
      · exact (mem_inter.mp (hu.listed x (inside x hx hc))).1
      exact n.listed x (mem_of_mem_erase hx)
    intro x hx w hw edge eq
    have iff : f x ∈ C ↔ f w ∈ C := by rw [← which x hx,eq,which w hw]
    unfold g at eq
    by_cases hc : f x ∈ C
    · rw [if_pos hc,if_pos (iff.mp hc)] at eq
      exact hu.proper x (inside x hx hc) w (inside w hw (iff.mp hc)) edge eq
    rw [if_neg hc,if_neg (mt iff.mpr hc)] at eq
    exact n.proper x (mem_of_mem_erase hx) w (mem_of_mem_erase hw) edge eq
  have fixed : ∀ i, i ∉ C → fiber (S.erase y) g i = fiber S f i := by
    intro i out
    ext x
    rw [mem_fiber,mem_fiber]
    constructor
    · rintro ⟨hx,eq⟩
      have xc : f x ∉ C := fun hc => out (eq ▸ (which x hx).mpr hc)
      exact ⟨mem_of_mem_erase hx,by simpa [g,xc] using eq⟩
    rintro ⟨hx,rfl⟩
    have xy : x ≠ y := by rintro rfl; exact out (mem_region.mp hy).2
    exact ⟨mem_erase.mpr ⟨xy,hx⟩,if_neg out⟩
  refine ⟨g,legal,fun i => ?_,fixed⟩
  by_cases ic : i ∈ C
  · refine le_trans (card_le_card ?_) (cap i)
    intro x hx
    obtain ⟨xs,eq⟩ := mem_fiber.mp hx
    have xc := (which x xs).mp (eq.symm ▸ ic)
    exact mem_fiber.mpr ⟨inside x xs xc, by simpa [g,xc] using eq⟩
  rw [fixed i ic]
  exact n.other i (fun eq => ic (eq ▸ he))

/-- A solo edge is directed from the paying vertex y to its unique
neighbor z of the listed accessible color. -/
structure Solo (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (y z : V) : Prop where
  payer : y ∈ region S f (blocked G S L s f)
  recipient : z ∈ region S f (accessible G S L s f)
  offered : f z ∈ L y
  edge : G.Adj y z
  only : ∀ w ∈ fiber S f (f z), G.Adj y w → w = z

structure Exchange (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (y z : V) (g : V → ℕ) : Prop
    extends Solo G S L s f y z, Legal G (S.erase z) L g where
  cap : ∀ i, (fiber (S.erase z) g i).card ≤ s
  unused : ∀ i, i ∉ S.image f → fiber (S.erase z) g i = ∅
  same : ∀ i ∈ accessible G S L s f,
    (fiber (S.erase z) g i).card = (fiber S f i).card
  changed : ∀ i ∈ accessible G S L s f, fiber (S.erase z) g i =
    if i = f z then insert y ((fiber S f i).erase z) else fiber S f i

lemma Solo.exchange (solo : Solo G S L s f y z) (n : Near G S L s f e)
    (fail : ¬ Fits G S L s) (del : Deletable G S L s f (blocked G S L s f) y) :
    ∃ g, Exchange G S L s f y z g := by
  obtain ⟨u,hu,cap,fixed⟩ := del.balance n (n.closed_blocked fail).start solo.payer
  obtain ⟨ys,yb⟩ := mem_region.mp solo.payer
  obtain ⟨zs,za⟩ := mem_region.mp solo.recipient
  have eq : ∀ i ∈ accessible G S L s f, fiber (S.erase y) u i = fiber S f i :=
    fun i hi => fixed i (fun hb => (mem_blocked.mp hb).2 hi)
  let T := (S.erase y).erase z
  have out : y ∉ T := fun hy => notMem_erase y S (mem_of_mem_erase hy)
  have seteq : insert y T = S.erase z := by
    unfold T
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨solo.edge.ne,ys⟩)]
  have safe : ∀ w ∈ T, G.Adj y w → u w ≠ f z := by
    intro w hw edge col
    apply (mem_erase.mp hw).1
    apply solo.only w _ edge
    rw [← eq _ za]
    exact mem_fiber.mpr ⟨mem_of_mem_erase hw,col⟩
  have legal := (hu.restrict (erase_subset z (S.erase y))).extend solo.offered safe
  rw [seteq] at legal
  let g := Function.update u y (f z)
  have inst : ∀ i, fiber (S.erase z) g i =
      if i = f z then insert y ((fiber (S.erase y) u i).erase z)
      else (fiber (S.erase y) u i).erase z := by
    intro i
    have := fiber_extend out (f z) i u
    unfold T at this seteq
    rw [seteq,fiber_erase (S := S.erase y)] at this
    exact this
  have changed : ∀ i ∈ accessible G S L s f, fiber (S.erase z) g i =
      if i = f z then insert y ((fiber S f i).erase z) else fiber S f i := by
    intro i hi
    rw [inst i,eq i hi]
    split_ifs with ne
    · rfl
    rw [erase_eq_of_notMem (by simp [Ne.symm ne])]
  have same : ∀ i ∈ accessible G S L s f,
      (fiber (S.erase z) g i).card = (fiber S f i).card := by
    intro i hi
    rw [changed i hi]
    split_ifs with he
    · have yout : y ∉ (fiber S f i).erase z := by
        intro hy
        have yi := (mem_fiber.mp (mem_of_mem_erase hy)).2
        exact (mem_blocked.mp yb).2 (yi.symm ▸ hi)
      rw [card_insert_of_notMem yout]
      exact card_erase_add_one (mem_fiber.mpr ⟨zs,he.symm⟩)
    rfl
  have unused : ∀ i, i ∉ S.image f → fiber (S.erase z) g i = ∅ := by
    intro i out
    have ne : i ≠ f z := fun eq => out (eq ▸ accessible_used za)
    have nb : i ∉ blocked G S L s f := fun h => out (mem_blocked.mp h).1
    rw [inst i,if_neg ne,fixed i nb,fiber_of_unused out,erase_empty]
  refine ⟨g,solo,legal,fun i => ?_,unused,same,changed⟩
  by_cases h : i = f z
  · subst i
    rw [same _ za,← eq _ za]
    exact cap _
  rw [inst i,if_neg h]
  exact card_erase_le.trans (cap i)

end EquitableEight

/-! Restoring the omitted vertex and applying both extremal choices.
This is the last part of the solo-edge argument in Peng and Wu,
Lemmas 7, 9 and 13. -/
namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T : Finset V}
  {L : V → Finset ℕ} {f g : V → ℕ} {s e i j : ℕ} {y z w : V}

lemma used_of_same (hi : i ∈ S.image f) (eq : fiber T g i = fiber S f i) :
    i ∈ T.image g := by
  rwa [used_iff,eq,← used_iff]

lemma Move.copy (arc : Move G S L f i j) (src : fiber T g i = fiber S f i)
    (dst : fiber T g j = fiber S f j) : Move G T L g i j := by
  refine ⟨arc.1,used_of_same arc.2.1 dst,?_⟩
  rw [src,dst]
  exact arc.2.2

lemma access_copy (same : ∀ i ∈ accessible G S L s f, fiber T g i = fiber S f i) :
    accessible G S L s f ⊆ accessible G T L s g := by
  intro i hi
  obtain ⟨_,j,hj,p⟩ := mem_filter.mp hi
  clear hi
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    have old : j ∈ accessible G S L s f := short_access hj
    apply short_access
    rwa [mem_short,same _ old,← mem_short]
  | @head a b arc p ih =>
    have hb : b ∈ accessible G S L s f := by
      refine mem_filter.mpr ⟨?_,j,hj,p⟩
      rcases p.cases_head with eq | ⟨_,first,_⟩
      · rw [eq]; exact (mem_filter.mp hj).1
      exact first.source
    exact access_of_move (arc.copy (same _ (access_of_move arc hb)) (same _ hb)) (ih arc.2.1)

variable [DecidableEq V]

lemma restore_near (legal : Legal G (S.erase z) L g)
    (cap : ∀ j, (fiber (S.erase z) g j).card ≤ s)
    (fail : ¬ Fits G S L s) (hz : z ∈ S) (li : i ∈ L z)
    (safe : ∀ w ∈ fiber (S.erase z) g i, ¬ G.Adj z w) :
    Near G S L s (Function.update g z i) i ∧ (fiber (S.erase z) g i).card = s := by
  have ext := legal.extend li (fun w hw edge eq => safe w (mem_fiber.mpr ⟨hw,eq⟩) edge)
  rw [insert_erase hz] at ext
  have eq := fiber_extend (notMem_erase z S) i i g
  rw [insert_erase hz,if_pos rfl] at eq
  have count := congrArg Finset.card eq
  rw [card_insert_of_notMem (by simp)] at count
  have other : ∀ j, j ≠ i → (fiber S (Function.update g z i) j).card ≤ s := by
    intro j ne
    have := fiber_extend (notMem_erase z S) i j g
    rw [insert_erase hz,if_neg ne] at this
    rw [this]
    exact cap j
  have full : (fiber (S.erase z) g i).card = s := by
    refine (cap i).antisymm (le_of_not_gt fun lt => ?_)
    refine fail ⟨_,ext,fun j => ?_⟩
    by_cases ji : j = i
    · subst j
      omega
    exact other j ji
  exact ⟨⟨ext,by omega,other⟩,full⟩

lemma restore_inaccessible (legal : Legal G (S.erase z) L g)
    (cap : ∀ j, (fiber (S.erase z) g j).card ≤ s)
    (fail : ¬ Fits G S L s) (hz : z ∈ S) (li : i ∈ L z)
    (safe : ∀ w ∈ fiber (S.erase z) g i, ¬ G.Adj z w) :
    i ∉ accessible G (S.erase z) L s g := by
  intro hi
  obtain ⟨u,hu,sub,lt,all⟩ := free_place legal cap hi
  have full := (restore_near hu all fail hz li (fun w hw => safe w (sub hw))).2
  omega

lemma Exchange.no_unused (ex : Exchange G S L s f y z g) (fail : ¬ Fits G S L s)
    (hs : 3 ≤ s) : L z ⊆ S.image f := by
  intro i li
  by_contra out
  have empty := ex.unused i out
  have full := (restore_near ex.toLegal ex.cap fail (mem_region.mp ex.recipient).1 li
    (by simp [empty])).2
  simp [empty] at full
  omega

lemma Exchange.preserved (ex : Exchange G S L s f y z g)
    (keep : accessible G S L s f ⊆ accessible G (S.erase z) L s g)
    (opt : Extremal G S L s f e) (fail : ¬ Fits G S L s)
    (li : i ∈ L z) (safe : ∀ w ∈ fiber (S.erase z) g i, ¬ G.Adj z w) :
    accessible G S L s (Function.update g z i) = accessible G S L s f ∧
    ∀ j ∈ accessible G S L s f, fiber S (Function.update g z i) j = fiber (S.erase z) g j := by
  have zs := (mem_region.mp ex.recipient).1
  have out := restore_inaccessible ex.toLegal ex.cap fail zs li safe
  have near := (restore_near ex.toLegal ex.cap fail zs li safe).1
  let u := Function.update g z i
  have fixed : ∀ j ∈ accessible G (S.erase z) L s g, fiber S u j = fiber (S.erase z) g j := by
    intro j hj
    have ne : j ≠ i := by rintro rfl; exact out hj
    have := fiber_extend (notMem_erase z S) i j g
    rwa [insert_erase zs,if_neg ne] at this
  have fixed' : ∀ j ∈ accessible G S L s f, fiber S u j = fiber (S.erase z) g j :=
    fun j hj => fixed j (keep hj)
  have sub : short S s f ⊆ short S s u := by
    intro j hj
    have ha : j ∈ accessible G S L s f := short_access hj
    rwa [mem_short,fixed' j ha,ex.same j ha,← mem_short]
  have eq := (opt.mostShort u i near).antisymm (card_le_card sub)
  exact ⟨(eq_of_subset_of_card_le (keep.trans (access_copy fixed))
    (opt.mostAccess u i near eq)).symm,fixed'⟩

/-- If all the old accessible colors survive the exchange, every other
solo payer at z must be adjacent to y. Otherwise its new class becomes
accessible, contradicting the second maximum. -/
lemma Exchange.adj_of_preserved [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (ex : Exchange G S L s f y z g) (o : Obstruction G S k s L f e)
    (keep : accessible G S L s f ⊆ accessible G (S.erase z) L s g)
    (other : Solo G S L s f w z) (ne : w ≠ y) : G.Adj w y := by
  by_contra missed
  obtain ⟨zs,za⟩ := mem_region.mp ex.recipient
  obtain ⟨ws,wb⟩ := mem_region.mp other.payer
  have lt : (nb G S z).card < (L z).card := by
    rw [o.sizes z zs]
    exact (o.degrees z zs).2
  obtain ⟨i,li,safe⟩ := free_color z g lt
  have ok : ∀ v ∈ fiber (S.erase z) g i, ¬ G.Adj z v := by
    intro v hv edge
    obtain ⟨vs,vi⟩ := mem_fiber.mp hv
    exact safe v (mem_of_mem_erase vs) edge vi
  obtain ⟨same,fixed⟩ := ex.preserved keep o.toExtremal o.fails li ok
  let u := Function.update g z i
  have outside : u w ∉ accessible G S L s f := by
    intro hw
    have mem : w ∈ fiber S u (u w) := mem_fiber.mpr ⟨ws,rfl⟩
    rw [fixed _ hw,ex.changed _ hw] at mem
    have : w ∈ fiber S f (u w) := by
      split_ifs at mem
      · exact mem_of_mem_erase ((mem_insert.mp mem).resolve_left ne)
      exact mem
    exact (mem_blocked.mp wb).2 ((mem_fiber.mp this).2.symm ▸ hw)
  have target : f z ∈ accessible G S L s u := by rw [same]; exact za
  have arc : Move G S L u (u w) (f z) := by
    refine ⟨fun eq => outside (eq ▸ za),accessible_used target,w,mem_fiber.mpr ⟨ws,rfl⟩,
      other.offered,?_⟩
    intro v hv edge
    rw [fixed _ za,ex.changed _ za,if_pos rfl] at hv
    rcases mem_insert.mp hv with rfl | hv
    · exact missed edge
    exact (mem_erase.mp hv).1 (other.only v (mem_of_mem_erase hv) edge)
  apply outside
  rw [← same]
  exact access_of_move arc target

end EquitableEight

/-! Paths to short classes and dominance, after Peng and Wu, Lemma 6.
A rank decreasing toward the short classes suffices. We use the actual
dominated sets in place of the possibly larger forest subtrees. -/
namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {s e i j d u : ℕ}

noncomputable def fulls (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) := accessible G S L s f \ short S s f

inductive Route (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) : ℕ → ℕ → Prop
  | stop {i : ℕ} : i ∈ short S s f → Route G S L s f i 0
  | step {i j n : ℕ} : Move G S L f i j → Route G S L s f j n → Route G S L s f i (n+1)

lemma Route.access {n : ℕ} (h : Route G S L s f i n) : i ∈ accessible G S L s f := by
  induction h with
  | stop hi => exact short_access hi
  | step arc _ ih => exact access_of_move arc ih

lemma has_route (hi : i ∈ accessible G S L s f) : ∃ n, Route G S L s f i n := by
  obtain ⟨_,a,ha,path⟩ := mem_filter.mp hi
  clear hi
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨_,.stop ha⟩
  | head arc _ ih =>
    obtain ⟨n,route⟩ := ih arc.2.1
    exact ⟨_,.step arc route⟩

structure Forest (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) where
  rank : ℕ → ℕ
  parent : ℕ → ℕ
  witness : ℕ → V
  down : ∀ i ∈ fulls G S L s f, rank (parent i) < rank i
  dest : ∀ i ∈ fulls G S L s f, parent i ∈ accessible G S L s f
  mem : ∀ i ∈ fulls G S L s f, witness i ∈ fiber S f i
  offer : ∀ i ∈ fulls G S L s f, parent i ∈ L (witness i)
  safe : ∀ i ∈ fulls G S L s f, ∀ w ∈ fiber S f (parent i), ¬ G.Adj (witness i) w

lemma forest_exists [Nonempty V] : Nonempty (Forest G S L s f) := by
  let r := fun i => if h : i ∈ accessible G S L s f then Nat.find (has_route h) else 0
  have chooseArc : ∀ i ∈ fulls G S L s f, ∃ j v, r j < r i ∧ j ∈ accessible G S L s f ∧
      v ∈ fiber S f i ∧ j ∈ L v ∧ ∀ w ∈ fiber S f j, ¬ G.Adj v w := by
    intro i hi
    obtain ⟨ha,ns⟩ := mem_sdiff.mp hi
    have path : Route G S L s f i (r i) := by
      simpa only [r,dif_pos ha] using Nat.find_spec (has_route ha)
    generalize eq : r i = n at path ⊢
    cases path with
    | stop hs => exact (ns hs).elim
    | @step _ j n arc p =>
      obtain ⟨_,_,v,hv,li,safe⟩ := arc
      refine ⟨j,v,?_,p.access,hv,li,safe⟩
      rw [show r j = _ from dif_pos p.access]
      exact Nat.lt_succ_of_le (Nat.find_min' (has_route p.access) p)
  choose! parent witness spec using chooseArc
  exact ⟨r,parent,witness,fun i hi => (spec i hi).1,fun i hi => (spec i hi).2.1,
    fun i hi => (spec i hi).2.2.1, fun i hi => (spec i hi).2.2.2.1,
    fun i hi => (spec i hi).2.2.2.2⟩

inductive Avoid (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (d : ℕ) : ℕ → Prop
  | stop {i : ℕ} : i ≠ d → i ∈ short S s f → Avoid G S L s f d i
  | step {i j : ℕ} : i ≠ d → Move G S L f i j → Avoid G S L s f d j → Avoid G S L s f d i

lemma Avoid.info (h : Avoid G S L s f d i) : i ≠ d ∧ i ∈ accessible G S L s f := by
  induction h with
  | stop ne hs => exact ⟨ne,short_access hs⟩
  | step ne arc _ ih => exact ⟨ne,access_of_move arc ih.2⟩

structure Dominates (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (d i : ℕ) : Prop where
  ne : i ≠ d
  acc : i ∈ accessible G S L s f
  forced : ¬ Avoid G S L s f d i

lemma Dominates.full (h : Dominates G S L s f d i) : i ∈ fulls G S L s f :=
  mem_sdiff.mpr ⟨h.acc,fun hs => h.forced (.stop h.ne hs)⟩

lemma Dominates.next (h : Dominates G S L s f d i) (arc : Move G S L f i j)
    (hj : j ∈ accessible G S L s f) (ne : j ≠ d) : Dominates G S L s f d j :=
  ⟨ne,hj,fun p => h.forced (.step h.ne arc p)⟩

variable (F : Forest G S L s f)
include F

lemma Forest.arc (hi : i ∈ fulls G S L s f) : Move G S L f i (F.parent i) :=
  ⟨fun eq => (F.down i hi).ne (congrArg F.rank eq.symm),accessible_used (F.dest i hi),
   F.witness i,F.mem i hi,F.offer i hi,F.safe i hi⟩

lemma Forest.avoid (hi : i ∈ accessible G S L s f) (lt : F.rank i < F.rank d) :
    Avoid G S L s f d i := by
  induction i using WellFounded.induction (measure F.rank).wf with
  | h i ih =>
    have ne : i ≠ d := fun eq => lt.ne (congrArg F.rank eq)
    by_cases hs : i ∈ short S s f
    · exact .stop ne hs
    have hf : i ∈ fulls G S L s f := mem_sdiff.mpr ⟨hi,hs⟩
    exact .step ne (F.arc hf) (ih _ (F.down i hf) (F.dest i hf) ((F.down i hf).trans lt))

lemma Dominates.lower (h : Dominates G S L s f d i) : F.rank d < F.rank i := by
  by_contra! le
  exact h.forced (.step h.ne (F.arc h.full)
    (F.avoid (F.dest i h.full) (lt_of_lt_of_le (F.down i h.full) le)))

lemma Dominates.child (h : Dominates G S L s f d i) :
    ∃ j, Dominates G S L s f d j ∧ F.parent j = d := by
  induction i using WellFounded.induction (measure F.rank).wf with
  | h i ih =>
    by_cases eq : F.parent i = d
    · exact ⟨i,h,eq⟩
    exact ih _ (F.down i h.full) (h.next (F.arc h.full) (F.dest i h.full) eq)

end EquitableEight

/-! A solo exchange preserves every path avoiding the recipient color.
When accessibility is lost, one of the fixed witnesses entering that
color must see the payer. See Peng and Wu, Lemmas 9 and 13. -/
namespace EquitableEight
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {L : V → Finset ℕ} {f g : V → ℕ} {s e i j : ℕ} {y z : V}

lemma Exchange.fixed (ex : Exchange G S L s f y z g)
    (hi : i ∈ accessible G S L s f) (ne : i ≠ f z) :
    fiber (S.erase z) g i = fiber S f i := by
  rw [ex.changed _ hi,if_neg ne]

lemma Exchange.keep_short (ex : Exchange G S L s f y z g) (hs : i ∈ short S s f) :
    i ∈ accessible G (S.erase z) L s g := by
  apply short_access
  rwa [mem_short,ex.same _ (short_access hs),← mem_short]

lemma Exchange.avoid (ex : Exchange G S L s f y z g) (p : Avoid G S L s f (f z) i) :
    i ∈ accessible G (S.erase z) L s g := by
  induction p with
  | stop _ hs => exact ex.keep_short hs
  | step ne arc tail ih =>
    exact access_of_move (arc.copy (ex.fixed (access_of_move arc tail.info.2) ne)
      (ex.fixed tail.info.2 tail.info.1)) ih

lemma Exchange.cannot (ex : Exchange G S L s f y z g) (fail : ¬ Fits G S L s)
    (hi : i ∈ accessible G S L s f) (ne : i ≠ f z) (li : i ∈ L z)
    (safe : ∀ w ∈ fiber S f i, ¬ G.Adj z w) :
    i ∉ accessible G (S.erase z) L s g := by
  apply restore_inaccessible ex.toLegal ex.cap fail (mem_region.mp ex.recipient).1 li
  rwa [ex.fixed hi ne]

lemma Exchange.dominates (ex : Exchange G S L s f y z g) (fail : ¬ Fits G S L s)
    (hi : i ∈ accessible G S L s f) (ne : i ≠ f z) (li : i ∈ L z)
    (safe : ∀ w ∈ fiber S f i, ¬ G.Adj z w) :
    Dominates G S L s f (f z) i :=
  ⟨ne,hi,fun p => ex.cannot fail hi ne li safe (ex.avoid p)⟩

variable (F : Forest G S L s f)
include F

lemma Exchange.not_witness (ex : Exchange G S L s f y z g) (fail : ¬ Fits G S L s)
    (hi : i ∈ fulls G S L s f) : F.witness i ≠ z := by
  intro eq
  have src := (mem_fiber.mp (F.mem i hi)).2
  rw [eq] at src
  have li := F.offer i hi
  have safe := F.safe i hi
  rw [eq] at li safe
  have lt : F.rank (F.parent i) < F.rank (f z) := by rw [src]; exact F.down i hi
  exact ex.cannot fail (F.dest i hi) (fun h => lt.ne (congrArg F.rank h))
    li safe (ex.avoid (F.avoid (F.dest i hi) lt))

/-- The bad children for a given payer. The parent map is fixed before
the payer and recipient are chosen. -/
def Forest.Good (y : V) (i : ℕ) : Prop :=
  ∀ j, Dominates G S L s f i j → F.parent j = i → ¬ G.Adj y (F.witness j)

lemma Exchange.keep (ex : Exchange G S L s f y z g) (fail : ¬ Fits G S L s)
    (good : F.Good y (f z)) :
    accessible G S L s f ⊆ accessible G (S.erase z) L s g := by
  intro i hi
  induction i using WellFounded.induction (measure F.rank).wf with
  | h i ih =>
    by_cases p : Avoid G S L s f (f z) i
    · exact ex.avoid p
    by_cases hs : i ∈ short S s f
    · exact ex.keep_short hs
    have hf : i ∈ fulls G S L s f := mem_sdiff.mpr ⟨hi,hs⟩
    have ha := F.dest i hf
    have next := ih _ (F.down i hf) ha
    have ne := (F.arc hf).1
    refine access_of_move ⟨ne,accessible_used next,F.witness i,?_,F.offer i hf,?_⟩ next
    · rw [ex.changed i hi]
      split_ifs
      · exact mem_insert_of_mem (mem_erase.mpr ⟨ex.not_witness F fail hf,F.mem i hf⟩)
      exact F.mem i hf
    intro w hw edge
    rw [ex.changed _ ha] at hw
    split_ifs at hw with eq
    · rcases mem_insert.mp hw with rfl | old
      · have dom : Dominates G S L s f (f z) i := ⟨fun h => ne (h.trans eq.symm),hi,p⟩
        exact good i dom eq edge.symm
      exact F.safe i hf w (mem_of_mem_erase old) edge
    exact F.safe i hf w hw edge

lemma Exchange.meets (ex : Exchange G S L s f y z g) (fail : ¬ Fits G S L s)
    (good : F.Good y (f z)) (hi : i ∈ accessible G S L s f)
    (ne : i ≠ f z) (li : i ∈ L z) : ∃ w ∈ fiber S f i, G.Adj z w := by
  by_contra! miss
  exact ex.cannot fail hi ne li miss (ex.keep F fail good hi)

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {s e i j d u : ℕ} {x : V}

noncomputable def inner (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) :=
  (accessible G S L s f).filter fun d => ∃ i, Dominates G S L s f d i

noncomputable def roots (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) := inner G S L s f ∩ short S s f

noncomputable def terminals (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) := accessible G S L s f \ inner G S L s f

noncomputable def below (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (d : ℕ) :=
  (fulls G S L s f).filter fun i => Dominates G S L s f d i

lemma mem_below : i ∈ below G S L s f d ↔ Dominates G S L s f d i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.full,h⟩⟩

lemma inner_access (hi : i ∈ inner G S L s f) : i ∈ accessible G S L s f :=
  (mem_filter.mp hi).1

lemma terminal_good (F : Forest G S L s f) (hi : i ∈ terminals G S L s f) :
    F.Good x i := by
  obtain ⟨ha,out⟩ := mem_sdiff.mp hi
  exact fun j h => (out (mem_filter.mpr ⟨ha,j,h⟩)).elim

lemma Avoid.bypass (h : Dominates G S L s f d i) (p : Avoid G S L s f d j) :
    Avoid G S L s f i j := by
  induction p with
  | stop ne hs =>
    exact .stop (by rintro rfl; exact h.forced (.stop ne hs)) hs
  | step ne arc tail ih =>
    exact .step (by rintro rfl; exact h.forced (.step ne arc tail)) arc ih

lemma Dominates.trans (h : Dominates G S L s f d i) (h' : Dominates G S L s f i j) :
    Dominates G S L s f d j := by
  have : Nonempty V := by
    obtain ⟨v,_,_⟩ := mem_image.mp (accessible_used h.acc)
    exact ⟨v⟩
  obtain ⟨F⟩ := forest_exists (G := G) (S := S) (L := L) (s := s) (f := f)
  have lt := (h.lower F).trans (h'.lower F)
  exact ⟨fun eq => lt.ne (congrArg F.rank eq.symm),h'.acc,fun p => h'.forced (p.bypass h)⟩

lemma inner_terminal (F : Forest G S L s f) (hd : d ∈ inner G S L s f) :
    ∃ i ∈ terminals G S L s f, Dominates G S L s f d i := by
  obtain ⟨_,i,hi⟩ := mem_filter.mp hd
  obtain ⟨j,hj,top⟩ := exists_max_image (below G S L s f d) F.rank ⟨i,mem_below.mpr hi⟩
  have dom := mem_below.mp hj
  refine ⟨j,mem_sdiff.mpr ⟨dom.acc,?_⟩,dom⟩
  intro h
  obtain ⟨_,a,ha⟩ := mem_filter.mp h
  exact (ha.lower F).not_ge (top a (mem_below.mpr (dom.trans ha)))

/-- If a short class is unavoidable, the first short class on any route
is that class. In particular two different roots cannot force the same color. -/
lemma Route.first {n : ℕ} (h : Route G S L s f i n) :
    ∃ a ∈ short S s f, ∀ d ∈ short S s f, a ≠ d → Avoid G S L s f d i := by
  induction h with
  | @stop a hs => exact ⟨a,hs,fun _ _ ne => .stop ne hs⟩
  | @step a b n arc _ ih =>
    by_cases ha : a ∈ short S s f
    · exact ⟨a,ha,fun _ _ ne => .stop ne ha⟩
    obtain ⟨j,hj,all⟩ := ih
    exact ⟨j,hj,fun d hd ne => .step (fun eq => ha (eq ▸ hd)) arc (all d hd ne)⟩

lemma Dominates.unique_root (h : Dominates G S L s f d i) (h' : Dominates G S L s f u i)
    (hd : d ∈ short S s f) (hu : u ∈ short S s f) : d = u := by
  obtain ⟨_,p⟩ := has_route h.acc
  obtain ⟨a,_,all⟩ := p.first
  have eq : a = d := by by_contra ne; exact h.forced (all d hd ne)
  by_contra ne
  exact h'.forced (all u hu (eq ▸ ne))

lemma below_disjoint : (roots G S L s f : Set ℕ).PairwiseDisjoint (below G S L s f) := by
  intro i hi j hj ne
  exact disjoint_left.mpr fun _ h h' => ne ((mem_below.mp h).unique_root
    (mem_below.mp h') (mem_inter.mp hi).2 (mem_inter.mp hj).2)

lemma below_sum : ∑ d ∈ roots G S L s f, (below G S L s f d).card ≤ (fulls G S L s f).card := by
  rw [← card_biUnion below_disjoint]
  refine card_le_card fun _ h => ?_
  obtain ⟨_,_,ha⟩ := mem_biUnion.mp h
  exact (mem_below.mp ha).full

/-- One marked terminal full color below each nonterminal short root. -/
structure Marks (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) where
  pick : ℕ → ℕ
  term : ∀ d ∈ roots G S L s f, pick d ∈ terminals G S L s f
  dom : ∀ d ∈ roots G S L s f, Dominates G S L s f d (pick d)

lemma Forest.marks (F : Forest G S L s f) : Nonempty (Marks G S L s f) := by
  choose! pick term dom using fun d (h : d ∈ roots G S L s f) => inner_terminal F (mem_inter.mp h).1
  exact ⟨pick,term,dom⟩

lemma Marks.inj (M : Marks G S L s f) : Set.InjOn M.pick ↑(roots G S L s f) := by
  intro d hd u hu eq
  have h := M.dom d hd
  rw [eq] at h
  exact h.unique_root (M.dom u hu) (mem_inter.mp hd).2 (mem_inter.mp hu).2

end EquitableEight

/-! The counts in Peng and Wu, Propositions 12 and 16. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {s e i j d k : ℕ}

lemma region_partition {A B : Finset ℕ} (sub : B ⊆ A) :
    (region S f (A \ B)).card + (region S f B).card = (region S f A).card := by
  simp only [card_region]
  exact sum_sdiff sub

lemma blocked_compl [DecidableEq V] :
    S \ region S f (blocked G S L s f) = region S f (accessible G S L s f) := by
  ext x
  rw [mem_sdiff,mem_region,mem_region,mem_blocked]
  by_cases h : x ∈ S
  · simp [h,show f x ∈ S.image f from mem_image_of_mem f h]
  simp [h]

lemma Marks.inner_le (M : Marks G S L s f) :
    (inner G S L s f).card ≤ (fulls G S L s f).card := by
  let I := inner G S L s f
  let R := roots G S L s f
  have sub : R ⊆ I := inter_subset_left
  have dis : Disjoint (I \ R) (R.image M.pick) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    exact (mem_sdiff.mp (M.term d hd)).2 (mem_sdiff.mp hi).1
  have le : (I \ R) ∪ R.image M.pick ⊆ fulls G S L s f := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨mem,out⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨inner_access mem,fun hs => out (mem_inter.mpr ⟨mem,hs⟩)⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact (M.dom d hd).full
  have := card_le_card le
  rwa [card_union_of_disjoint dis,card_image_of_injOn M.inj,
    card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)] at this

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (o : Obstruction G S k s L f e)
include o

lemma Obstruction.access_bound :
    (region S f (accessible G S L s f)).card < (k - (blocked G S L s f).card)*s := by
  rw [← blocked_compl]
  exact (o.toNear.closed_blocked o.fails).outside_count o

lemma Obstruction.full_size (hi : i ∈ fulls G S L s f) : (fiber S f i).card = s := by
  obtain ⟨ha,hs⟩ := mem_sdiff.mp hi
  exact o.toNear.full (accessible_used ha) hs (by rintro rfl; exact o.inaccessible o.fails ha)

lemma Obstruction.full_count :
    (region S f (fulls G S L s f)).card = (fulls G S L s f).card*s := by
  rw [card_region]
  exact (sum_congr rfl (fun i hi => o.full_size hi)).trans (by simp)

lemma Obstruction.full_lt :
    (fulls G S L s f).card < k - (blocked G S L s f).card := by
  have le := card_le_card (region_mono (S := S) (f := f)
    (show fulls G S L s f ⊆ accessible G S L s f from sdiff_subset))
  rw [o.full_count] at le
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt le o.access_bound)

variable (F : Forest G S L s f)
include F

lemma Obstruction.inner_size (hi : i ∈ inner G S L s f) :
    (fiber S f i).card + (if i ∈ roots G S L s f then 1 else 0) = s := by
  have ha := inner_access hi
  split_ifs with h
  · obtain ⟨_,j,hj⟩ := mem_filter.mp hi
    obtain ⟨v,hv,eq⟩ := hj.child F
    have arc := F.arc hv.full
    rw [eq] at arc
    exact (Nat.succ_le_of_lt (mem_short.mp (mem_inter.mp h).2).2).antisymm
      (o.toExtremal.full_destination o.fails o.capacity (o.full_size hv.full) arc)
  rw [add_zero]
  exact o.full_size (mem_sdiff.mpr ⟨ha,fun hs => h (mem_inter.mpr ⟨hi,hs⟩)⟩)

lemma Obstruction.inner_count :
    (region S f (inner G S L s f)).card + (roots G S L s f).card =
    (inner G S L s f).card*s := by
  have le : roots G S L s f ⊆ inner G S L s f := inter_subset_left
  have eq : (inner G S L s f).filter (· ∈ roots G S L s f) = roots G S L s f := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun hi => le hi))
  have := sum_congr (s₁ := inner G S L s f) rfl (fun i hi => o.inner_size F hi)
  rw [sum_add_distrib,← sum_filter,eq] at this
  simpa [card_region] using this

lemma Obstruction.terminal_bound :
    (region S f (terminals G S L s f)).card + 1 ≤
      (k - (blocked G S L s f).card - (inner G S L s f).card)*s + (roots G S L s f).card := by
  have sub : inner G S L s f ⊆ accessible G S L s f := filter_subset _ _
  have eq := region_partition (S := S) (f := f) sub
  have h := o.inner_count F
  have b := o.access_bound
  unfold terminals
  rw [Nat.sub_mul]
  omega

lemma Obstruction.root_space :
    2*(roots G S L s f).card*s + 1 ≤
      (k - (blocked G S L s f).card)*s + (roots G S L s f).card := by
  obtain ⟨M⟩ := F.marks
  let R := roots G S L s f
  have le : R.image M.pick ⊆ terminals G S L s f := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact M.term d hd
  have eq : (region S f (R.image M.pick)).card = R.card*s := by
    rw [card_region]
    have all : ∀ i ∈ R.image M.pick, (fiber S f i).card = s := by
      intro i hi
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      exact o.full_size (M.dom d hd).full
    rw [sum_congr rfl all,sum_const,smul_eq_mul,card_image_of_injOn M.inj]
  have count := card_le_card (region_mono (S := S) (f := f) le)
  rw [eq] at count
  have le' := Nat.mul_le_mul_right s (card_le_card
    (show R ⊆ inner G S L s f from inter_subset_left))
  have bound := o.terminal_bound F
  rw [Nat.sub_mul] at bound
  have h := Nat.mul_le_mul_right s (M.inner_le.trans o.full_lt.le)
  rw [Nat.two_mul,Nat.add_mul]
  unfold R at *
  omega

end EquitableEight

/-! Count incidences by their paying vertex. Each accessible color
met outside the solo colors uses a neighbor beyond the required one.
This gives Peng and Wu, equation (4). -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {s e i j k : ℕ} {y z w : V} {C : Finset ℕ}

noncomputable def solos (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (y : V) :=
  S.filter fun z => Solo G S L s f y z

lemma mem_solos : z ∈ solos G S L s f y ↔ Solo G S L s f y z :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_region.mp h.recipient).1,h⟩⟩

lemma solos_inj : Set.InjOn f ↑(solos G S L s f y) := by
  intro z hz w hw eq
  have a := mem_solos.mp hz
  have b := mem_solos.mp hw
  exact b.only z (mem_fiber.mpr ⟨(mem_region.mp a.recipient).1,eq⟩) a.edge

lemma card_inter_lower (C D : Finset ℕ) : C.card ≤ (C \ D).card + D.card :=
  card_le_card_sdiff_add_card

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

noncomputable def extras (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (L : V → Finset ℕ) (s : ℕ) (f : V → ℕ) (y : V) :=
  ((nb G S y).image f ∩ accessible G S L s f) \ (solos G S L s f y).image f

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma accessible_out (hi : i ∈ accessible G S L s f) (h : C ⊆ blocked G S L s f) :
    i ∉ C := fun hc => (mem_blocked.mp (h hc)).2 hi

lemma Closed.solo_count (h : Closed G S L s f e C) (o : Obstruction G S k s L f e)
    (hy : y ∈ region S f C) :
    k - (blocked G S L s f).card ≤
      (solos G S L s f y).card + (extras G S L s f y).card := by
  let B := blocked G S L s f
  have used := h.all_used o.toExtremal o.fails o.capacity hy
  have sub : L y \ B ⊆ (solos G S L s f y).image f ∪ extras G S L s f y := by
    intro i hi
    obtain ⟨li,out⟩ := mem_sdiff.mp hi
    have ha : i ∈ accessible G S L s f := by
      by_contra no
      exact out (mem_blocked.mpr ⟨used li,no⟩)
    obtain ⟨w,hw,edge⟩ := h.meets hy used li (fun hc => out (h.sub hc))
    obtain ⟨ws,wi⟩ := mem_fiber.mp hw
    by_cases hit : i ∈ (solos G S L s f y).image f
    · exact mem_union_left _ hit
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨mem_image.mpr ⟨w,mem_nb.mpr ⟨edge,ws⟩,wi⟩,ha⟩,hit⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn solos_inj] at le
  have low := card_inter_lower (L y) B
  rw [o.sizes _ (mem_region.mp hy).1] at low
  unfold B at *
  omega

lemma Closed.extra_neighbor (h : Closed G S L s f e C)
    (hy : y ∈ region S f C) (hi : i ∈ extras G S L s f y) (li : i ∈ L y) :
    2 ≤ (fiber (nb G S y) f i).card := by
  obtain ⟨mat,out⟩ := mem_sdiff.mp hi
  obtain ⟨hit,ha⟩ := mem_inter.mp mat
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
  obtain ⟨edge,zs⟩ := mem_nb.mp hz
  by_contra! small
  apply out
  refine mem_image.mpr ⟨z,mem_solos.mpr ⟨region_mono h.sub hy,
    mem_region.mpr ⟨zs,ha⟩,li,edge,?_⟩,rfl⟩
  intro w hw adj
  obtain ⟨ws,eq⟩ := mem_fiber.mp hw
  exact card_le_one.mp (show (fiber (nb G S y) f (f z)).card ≤ 1 by omega)
    w (mem_fiber.mpr ⟨mem_nb.mpr ⟨adj,ws⟩,eq⟩) z (mem_fiber.mpr ⟨hz,rfl⟩)

lemma sum_if_subset {α : Type} (A B : Finset α) (h : B ⊆ A) [DecidablePred (· ∈ B)] :
    (∑ i ∈ A, if i ∈ B then 1 else 0 : ℕ) = B.card := by
  have eq : A.filter (· ∈ B) = B := by ext; exact mem_filter.trans (and_iff_right_of_imp (fun hi => h hi))
  rw [← sum_filter,eq]
  simp

lemma Closed.extra_count (h : Closed G S L s f e C) (o : Obstruction G S k s L f e)
    (hy : y ∈ region S f C) :
    (extras G S L s f y).card + (nb G (region S f C) y).card + k ≤ limit k + C.card := by
  let A := S.image f \ C
  let T := extras G S L s f y
  have used := h.all_used o.toExtremal o.fails o.capacity hy
  have sub : L y \ C ⊆ A := fun _ hi => mem_sdiff.mpr
    ⟨used (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  have sub' : T ⊆ A := by
    intro i hi
    have ha := (mem_inter.mp (mem_sdiff.mp hi).1).2
    exact mem_sdiff.mpr ⟨accessible_used ha,accessible_out ha h.sub⟩
  have low : ∀ i ∈ A, (if i ∈ L y \ C then 1 else 0) + (if i ∈ T then 1 else 0) ≤
      (fiber (nb G S y) f i).card := by
    intro i hi
    split_ifs with hl he he
    · exact h.extra_neighbor hy he (mem_sdiff.mp hl).1
    · obtain ⟨li,out⟩ := mem_sdiff.mp hl
      obtain ⟨w,hw,edge⟩ := h.meets hy used li out
      obtain ⟨ws,wi⟩ := mem_fiber.mp hw
      exact card_pos.mpr ⟨w,mem_fiber.mpr ⟨mem_nb.mpr ⟨edge,ws⟩,wi⟩⟩
    · obtain ⟨w,hw,wi⟩ := mem_image.mp (mem_inter.mp (mem_sdiff.mp he).1).1
      exact card_pos.mpr ⟨w,mem_fiber.mpr ⟨hw,wi⟩⟩
    exact Nat.zero_le _
  have eq : region (nb G S y) f A = nb G (S \ region S f C) y := by
    ext w
    simp only [mem_region,mem_nb,mem_sdiff,A]
    have : w ∈ S → f w ∈ S.image f := fun hw => mem_image_of_mem f hw
    grind
  have le := sum_le_sum low
  rw [sum_add_distrib,sum_if_subset A _ sub,sum_if_subset A _ sub',← card_region,eq] at le
  have cnt := card_inter_lower (L y) C
  rw [o.sizes y (mem_region.mp hy).1] at cnt
  have := nb_split (G := G) y (show region S f C ⊆ S from filter_subset _ _)
  have := o.bound (mem_region.mp hy).1
  unfold T at le
  omega

end EquitableEight

/-! Count exceptional incidences via fixed witnesses. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {s e i j k : ℕ} {y z w : V} {C : Finset ℕ}

noncomputable def Forest.bad (F : Forest G S L s f) (y : V) :=
  (solos G S L s f y).filter fun z => ¬ F.Good y (f z)

noncomputable def Forest.marked [DecidableRel G.Adj] (F : Forest G S L s f) (y : V) :=
  (fulls G S L s f).filter fun i => G.Adj y (F.witness i)

lemma Forest.bad_count [DecidableRel G.Adj] (F : Forest G S L s f) (y : V) :
    (F.bad y).card ≤ (F.marked y).card := by
  have sub : (F.bad y).image f ⊆ (F.marked y).image F.parent := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    have no := (mem_filter.mp hz).2
    unfold Forest.Good at no
    push Not at no
    obtain ⟨i,dom,eq,adj⟩ := no
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨dom.full,adj⟩,eq⟩
  have inj : Set.InjOn f ↑(F.bad y) :=
    fun _ h _ h' => solos_inj (mem_filter.mp h).1 (mem_filter.mp h').1
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans card_image_le

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (F : Forest G S L s f) (o : Obstruction G S k s L f e) (H : Heavy G S L s f e C)
include F o H

lemma Heavy.no_witness (hy : y ∈ region S f C) (hi : i ∈ fulls G S L s f) :
    ¬ Solo G S L s f y (F.witness i) := by
  intro solo
  obtain ⟨g,ex⟩ := solo.exchange o.toNear o.fails (H.delete y hy)
  exact ex.not_witness F o.fails hi rfl

lemma Heavy.marked_extra (hy : y ∈ region S f C) :
    F.marked y ⊆ extras G S L s f y := by
  intro i hi
  obtain ⟨hf,edge⟩ := mem_filter.mp hi
  obtain ⟨ws,wi⟩ := mem_fiber.mp (F.mem i hf)
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_image.mpr
    ⟨_,mem_nb.mpr ⟨edge,ws⟩,wi⟩,(mem_sdiff.mp hf).1⟩,?_⟩
  intro hit
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
  have solo := mem_solos.mp hz
  have eq := solo.only _ (F.mem _ hf) edge
  apply H.no_witness F o hy hf
  rwa [eq]

lemma Heavy.unique_good {J : Finset V} (sub : J ⊆ region S f C)
    (ind : ∀ y ∈ J, ∀ w ∈ J, ¬ G.Adj y w)
    (hy : y ∈ J) (hw : w ∈ J) (a : Solo G S L s f y z) (b : Solo G S L s f w z)
    (good : F.Good y (f z)) : w = y := by
  obtain ⟨g,ex⟩ := a.exchange o.toNear o.fails (H.delete y (sub hy))
  by_contra ne
  exact ind w hw y hy (ex.adj_of_preserved o (ex.keep F o.fails good) b ne)

end EquitableEight

/-! Choose a maximal independent set containing the excess class.
Sum the degree inequality over this set. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S J : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k : ℕ} {C : Finset ℕ}

structure Team (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V → ℕ)
    (s : ℕ) (C : Finset ℕ) (J : Finset V) : Prop where
  sub : J ⊆ region S f C
  ind : ∀ y ∈ J, ∀ w ∈ J, ¬ G.Adj y w
  size : s < J.card
  cover : (region S f C).card ≤ ∑ y ∈ J, (1 + (nb G (region S f C) y).card)

lemma Closed.team (h : Closed G S L s f e C) (n : Near G S L s f e) :
    ∃ J, Team G S f s C J := by
  let T := region S f C
  let P := fun J : Finset V => J ⊆ T ∧ ∀ y ∈ J, ∀ w ∈ J, ¬ G.Adj y w
  have start : P (fiber S f e) := by
    constructor
    · intro y hy
      obtain ⟨ys,ye⟩ := mem_fiber.mp hy
      exact mem_region.mpr ⟨ys,ye ▸ h.start⟩
    intro y hy w hw edge
    obtain ⟨ys,ye⟩ := mem_fiber.mp hy
    obtain ⟨ws,we⟩ := mem_fiber.mp hw
    exact n.proper y ys w ws edge (ye.trans we.symm)
  have choice : ∃ J, P J ∧ ∀ I, P I → I.card ≤ J.card := by
    obtain ⟨J,hj,top⟩ := maximize_nat P Finset.card ⟨_,start⟩
      (fun I => card_le_univ I)
    exact ⟨J,hj,top⟩
  obtain ⟨J,⟨sub,ind⟩,top⟩ := choice
  have big := top _ start
  rw [n.excess] at big
  refine ⟨J,sub,ind,big,?_⟩
  let N := fun y => insert y (nb G T y)
  have cover : T ⊆ J.biUnion N := by
    intro v hv
    by_contra out
    have miss : ∀ y ∈ J, v ∉ N y := fun y hy hh => out (mem_biUnion.mpr ⟨y,hy,hh⟩)
    have vout : v ∉ J := fun h => miss v h (mem_insert_self _ _)
    have sep : ∀ y ∈ J, ¬ G.Adj y v :=
      fun y hy edge => miss y hy (mem_insert_of_mem (mem_nb.mpr ⟨edge,hv⟩))
    have good : P (insert v J) := by
      refine ⟨insert_subset hv sub,?_⟩
      intro y hy w hw edge
      rcases mem_insert.mp hy with ey | hyy <;> rcases mem_insert.mp hw with ew | hww <;> subst_vars
      · exact edge.ne rfl
      · exact sep w hww edge.symm
      · exact sep y hyy edge
      exact ind y hyy w hww edge
    have le := top _ good
    rw [card_insert_of_notMem vout] at le
    omega
  refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun y _ => ?_))
  rw [add_comm]
  exact card_insert_le _ _

lemma sum_columns {α β : Type} [DecidableEq β] (J : Finset α) (T : Finset β) (R : α → Finset β)
    (sub : ∀ y ∈ J, R y ⊆ T) :
    ∑ y ∈ J, (R y).card = ∑ z ∈ T, (J.filter fun y => z ∈ R y).card := by
  calc
    _ = ∑ y ∈ J, ∑ z ∈ T, if z ∈ R y then 1 else 0 :=
      sum_congr rfl fun y hy => (sum_if_subset _ _ (sub y hy)).symm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => by rw [← sum_filter]; simp

def gap (k : ℕ) := k - 1 - limit k

lemma Team.limit_extras (t : Team G S f s C J) (H : Heavy G S L s f e C)
    (o : Obstruction G S k s L f e) :
    (∑ y ∈ J, (extras G S L s f y).card) + (C.card*s + 1) + J.card * gap k ≤
      J.card*C.card := by
  have cover := t.cover
  rw [H.count o.toNear] at cover
  have bound : ∀ y ∈ J, (extras G S L s f y).card +
      (1 + (nb G (region S f C) y).card) + gap k ≤ C.card := by
    intro y hy
    have := H.extra_count o (t.sub hy)
    have := H.lt_list o
    unfold gap limit at *
    omega
  have := sum_le_sum bound
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at this cover
  omega

lemma Team.min_solos (t : Team G S f s C J) (H : Heavy G S L s f e C)
    (o : Obstruction G S k s L f e) :
    J.card * (k - (blocked G S L s f).card) ≤
      (∑ y ∈ J, (solos G S L s f y).card) + ∑ y ∈ J, (extras G S L s f y).card := by
  have := sum_le_sum (s := J) fun y hy => H.solo_count o (t.sub hy)
  simpa only [sum_add_distrib,sum_const,smul_eq_mul] using this

lemma Team.bad_le (t : Team G S f s C J) (H : Heavy G S L s f e C)
    (o : Obstruction G S k s L f e) (F : Forest G S L s f) :
    (∑ y ∈ J, (F.bad y).card) ≤ ∑ y ∈ J, (extras G S L s f y).card :=
  sum_le_sum fun y hy => (F.bad_count y).trans (card_le_card (H.marked_extra F o (t.sub hy)))

lemma Team.bad_capacity (t : Team G S f s C J) (o : Obstruction G S k s L f e)
    (F : Forest G S L s f) :
    (∑ y ∈ J, (F.bad y).card) ≤ (fulls G S L s f).card * limit k := by
  refine (sum_le_sum (s := J) fun y _ => F.bad_count y).trans ?_
  rw [sum_columns J (fulls G S L s f) F.marked (fun _ _ => filter_subset _ _)]
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => le_trans (card_le_card ?_) (o.bound (mem_fiber.mp (F.mem i hi)).1)
  intro y hy
  obtain ⟨yj,hit⟩ := mem_filter.mp hy
  exact mem_nb.mpr ⟨(mem_filter.mp hit).2.symm,(mem_region.mp (t.sub yj)).1⟩

end EquitableEight

/-! Recipient counts, including the repeated incidences in equation (11).
The sum of bad incidences suffices in place of the sum over repeated hits. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S J : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k : ℕ} {C : Finset ℕ}
  (t : Team G S f s C J) (H : Heavy G S L s f e C) (o : Obstruction G S k s L f e)
  (F : Forest G S L s f)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Forest.witness_inj : Set.InjOn F.witness ↑(fulls G S L s f) := by
  intro i hi j hj eq
  have h := (mem_fiber.mp (F.mem i hi)).2
  rw [eq,(mem_fiber.mp (F.mem j hj)).2] at h
  exact h.symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma Forest.witness_sub : (fulls G S L s f).image F.witness ⊆ region S f (accessible G S L s f) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨ws,wi⟩ := mem_fiber.mp (F.mem i hi)
  exact mem_region.mpr ⟨ws,by rw [wi]; exact (mem_sdiff.mp hi).1⟩

include t H o F

lemma Team.repeat_or_single (z : V) :
    (J.filter fun y => z ∈ solos G S L s f y).card ≤ 1 ∨
    (J.filter fun y => z ∈ solos G S L s f y) = (J.filter fun y => z ∈ F.bad y) := by
  by_cases good : ∃ y ∈ J, Solo G S L s f y z ∧ F.Good y (f z)
  · obtain ⟨y,hy,solo,ok⟩ := good
    left
    have sub : (J.filter fun w => z ∈ solos G S L s f w) ⊆ {y} := by
      intro w hw
      obtain ⟨wj,b⟩ := mem_filter.mp hw
      exact mem_singleton.mpr (H.unique_good F o t.sub t.ind hy wj solo (mem_solos.mp b) ok)
    simpa using card_le_card sub
  right
  ext y
  simp only [mem_filter,Forest.bad,mem_solos]
  exact ⟨fun ⟨hy,a⟩ => ⟨hy,a,fun ok => good ⟨y,hy,a,ok⟩⟩,fun h => ⟨h.1,h.2.1⟩⟩

lemma Team.witness_empty (z : V) (hz : z ∈ (fulls G S L s f).image F.witness) :
    (J.filter fun y => z ∈ solos G S L s f y).card = 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy =>
    H.no_witness F o (t.sub (mem_filter.mp hy).1) hi (mem_solos.mp (mem_filter.mp hy).2))

lemma Team.repeated :
    limit k * ((∑ y ∈ J, (solos G S L s f y).card) + (fulls G S L s f).card) ≤
      limit k * (region S f (accessible G S L s f)).card +
        (limit k - 1) * ∑ y ∈ J, (F.bad y).card := by
  let A := region S f (accessible G S L s f)
  let W := (fulls G S L s f).image F.witness
  let D := fun z => (J.filter fun y => z ∈ solos G S L s f y).card
  let U := fun z => (J.filter fun y => z ∈ F.bad y).card
  let r := limit k
  have count : ∀ z ∈ A, r * (D z + (if z ∈ W then 1 else 0)) ≤ r + (r-1)*U z := by
    intro z hz
    split_ifs with hw
    · have zero : D z = 0 := t.witness_empty H o F z hw
      rw [zero,zero_add,mul_one]
      exact Nat.le_add_right _ _
    rw [add_zero]
    rcases t.repeat_or_single H o F z with small | eq
    · exact (Nat.mul_le_mul_left r small).trans (by rw [mul_one]; omega)
    have le : D z ≤ r := by
      refine le_trans (card_le_card ?_) (o.bound (mem_region.mp hz).1)
      intro y hy
      obtain ⟨yj,hit⟩ := mem_filter.mp hy
      exact mem_nb.mpr ⟨(mem_solos.mp hit).edge.symm,(mem_region.mp (t.sub yj)).1⟩
    have same : U z = D z := congrArg Finset.card eq.symm
    rw [same,Nat.sub_mul,one_mul]
    omega
  have sub : ∀ y ∈ J, solos G S L s f y ⊆ A := fun _ _ _ hz => (mem_solos.mp hz).recipient
  have bad : ∀ y ∈ J, F.bad y ⊆ A := fun y hy _ hz => sub y hy (mem_filter.mp hz).1
  have le := sum_le_sum count
  rw [← mul_sum,sum_add_distrib,sum_if_subset A W F.witness_sub,
    sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_comm A.card] at le
  unfold W at le
  rw [card_image_of_injOn F.witness_inj] at le
  rw [sum_columns J A _ sub,sum_columns J A _ bad]
  exact le

lemma Team.simple :
    (∑ y ∈ J, (solos G S L s f y).card) ≤
      (region S f (accessible G S L s f)).card + ∑ y ∈ J, (F.bad y).card := by
  have le := t.repeated H o F
  have cut := H.cut o
  have b := Nat.mul_le_mul_right (∑ y ∈ J, (F.bad y).card) (Nat.sub_le (limit k) 1)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < limit k by omega)
  rw [Nat.mul_add] at le ⊢
  omega

end EquitableEight

/-! The terminal contribution to the independent-set estimate.
A marked terminal witness is reserved for every nonterminal root. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S J : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k : ℕ} {C : Finset ℕ}
  (t : Team G S f s C J) (H : Heavy G S L s f e C) (o : Obstruction G S k s L f e)
  (F : Forest G S L s f)

omit [Fintype V] [DecidableRel G.Adj] in
lemma Marks.witnesses (M : Marks G S L s f) :
    ∃ W ⊆ region S f (terminals G S L s f), W.card = (roots G S L s f).card ∧
      W ⊆ (fulls G S L s f).image F.witness := by
  let R := roots G S L s f
  have sub : R.image M.pick ⊆ fulls G S L s f := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact (M.dom d hd).full
  have inj : Set.InjOn F.witness ↑(R.image M.pick) :=
    fun _ hi _ hj => F.witness_inj (sub hi) (sub hj)
  refine ⟨(R.image M.pick).image F.witness,?_,?_,image_mono F.witness sub⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ws,wi⟩ := mem_fiber.mp (F.mem i (sub hi))
    refine mem_region.mpr ⟨ws,?_⟩
    rw [wi]
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact M.term d hd
  rw [card_image_of_injOn inj,card_image_of_injOn M.inj]

omit [Fintype V] [DecidableRel G.Adj] in
lemma solos_split (y : V) :
    (solos G S L s f y).card ≤ (inner G S L s f).card +
      (solos G S L s f y ∩ region S f (terminals G S L s f)).card := by
  let D := solos G S L s f y
  let T := region S f (terminals G S L s f)
  have sub : (D \ T).image f ⊆ inner G S L s f := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hd,out⟩ := mem_sdiff.mp hz
    obtain ⟨zs,za⟩ := mem_region.mp (mem_solos.mp hd).recipient
    by_contra no
    exact out (mem_region.mpr ⟨zs,mem_sdiff.mpr ⟨za,no⟩⟩)
  have inj : Set.InjOn f ↑(D \ T) :=
    fun _ h _ h' => solos_inj (mem_sdiff.mp h).1 (mem_sdiff.mp h').1
  have := card_le_card sub
  rw [card_image_of_injOn inj] at this
  exact (card_sdiff_add_card_inter D T).symm.le.trans (Nat.add_le_add_right this _)

include t H o F

lemma Team.terminal_hits :
    (∑ y ∈ J, (solos G S L s f y).card) + (roots G S L s f).card ≤
      J.card * (inner G S L s f).card + (region S f (terminals G S L s f)).card := by
  obtain ⟨M⟩ := F.marks
  obtain ⟨W,sub,size,wit⟩ := M.witnesses F
  let T := region S f (terminals G S L s f)
  let R := fun y => solos G S L s f y ∩ T
  have hits : ∀ z ∈ T, (J.filter fun y => z ∈ R y).card + (if z ∈ W then 1 else 0) ≤ 1 := by
    intro z hz
    have eq : (J.filter fun y => z ∈ R y) = (J.filter fun y => z ∈ solos G S L s f y) := by
      ext y
      simp only [mem_filter,R,mem_inter,and_iff_left hz]
    rw [eq]
    split_ifs with hw
    · rw [t.witness_empty H o F z (wit hw)]
    rw [add_zero]
    apply card_le_one.mpr
    intro y hy w hw
    obtain ⟨yj,ys⟩ := mem_filter.mp hy
    obtain ⟨wj,ws⟩ := mem_filter.mp hw
    exact H.unique_good F o t.sub t.ind wj yj (mem_solos.mp ws) (mem_solos.mp ys)
      (terminal_good F (mem_region.mp hz).2)
  have le := sum_le_sum hits
  rw [sum_add_distrib,sum_if_subset T W sub,size,
    ← sum_columns J T R (fun _ _ => inter_subset_right),sum_const,smul_eq_mul,mul_one] at le
  have split := sum_le_sum (s := J) (fun y _ => solos_split (G := G) (S := S)
    (L := L) (s := s) (f := f) y)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at split
  unfold R T at *
  omega

end EquitableEight

/-! Combine the two ways of counting incidences. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

private lemma terminal_arithmetic {a g t m s n D E : ℕ}
    (big : s ≤ n) (le : t ≤ a) (low : n*a ≤ D+E)
    (cost : E+(m*s+1)+n*g ≤ n*m) (cap : D+1 ≤ n*t+(a-t)*s) :
    a+g+1 ≤ m+t := by
  by_contra! bad
  have aux := Nat.mul_le_mul_left (n-s) (show m+t ≤ a+g by omega)
  rw [Nat.sub_mul] at cap
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add] at aux
  have := Nat.mul_le_mul_right (m+t) big
  have := Nat.mul_le_mul_right (a+g) big
  have := Nat.mul_le_mul_left s le
  simp only [Nat.mul_add] at *
  rw [mul_comm m s] at cost
  rw [mul_comm a s,mul_comm t s] at cap
  omega

private lemma solo_arithmetic {a g m s n D E N : ℕ}
    (big : s ≤ n) (low : n*a ≤ D+E) (cost : E+(m*s+1)+n*g ≤ n*m)
    (cap : D ≤ N+E) (bound : N < a*s) :
    a+2*g+1 ≤ 2*m := by
  by_contra! bad
  have aux := Nat.mul_le_mul_left (n-s) (show 2*m ≤ a+2*g by omega)
  have := Nat.mul_le_mul_right (2*m) big
  have := Nat.mul_le_mul_right (a+2*g) big
  simp only [Nat.sub_mul,Nat.two_mul,Nat.mul_add] at *
  rw [mul_comm m s] at cost
  rw [mul_comm a s] at bound
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S J : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k : ℕ} {C : Finset ℕ}
  (t : Team G S f s C J) (H : Heavy G S L s f e C) (o : Obstruction G S k s L f e)
  (F : Forest G S L s f)

include t H o F

lemma Team.terminal_ineq :
    k - (blocked G S L s f).card + gap k + 1 ≤ C.card + (inner G S L s f).card := by
  obtain ⟨M⟩ := F.marks
  apply terminal_arithmetic t.size.le (M.inner_le.trans o.full_lt.le)
    (t.min_solos H o) (t.limit_extras H o)
  have := o.terminal_bound F
  have := t.terminal_hits H o F
  omega

lemma Team.solo_ineq :
    k - (blocked G S L s f).card + 2 * gap k + 1 ≤ 2 * C.card :=
  solo_arithmetic t.size.le (t.min_solos H o) (t.limit_extras H o)
    ((t.simple H o F).trans (Nat.add_le_add_left (t.bad_le H o F) _)) o.access_bound

lemma Team.bounds (space : (fulls G S L s f).card + 2 ≤ k - (blocked G S L s f).card) :
    Bounds (limit k) (gap k) (blocked G S L s f).card C.card
      (k - (blocked G S L s f).card) (fulls G S L s f).card (inner G S L s f).card
      (roots G S L s f).card s := by
  obtain ⟨M⟩ := F.marks
  refine ⟨min_le_left _ _,?_,(o.closed_blocked o.fails).cut o,card_le_card H.sub,
    space,card_le_card inter_subset_left,M.inner_le,o.capacity,o.root_space F,
    t.terminal_ineq H o F,t.solo_ineq H o F⟩
  unfold gap limit
  omega

lemma Team.high (space : (fulls G S L s f).card + 2 ≤ k - (blocked G S L s f).card) :
    limit k ≤ (blocked G S L s f).card + C.card := by
  by_contra! low
  have b := t.bounds H o F space
  obtain ⟨a5,m3,c3,_,g0⟩ := b.low low
  have rep := t.repeated H o F
  have cnt := t.min_solos H o
  have cost := t.limit_extras H o
  have cap := t.bad_capacity o F
  have le := t.bad_le H o F
  have size := o.access_bound
  rw [a5,mul_comm] at cnt
  rw [a5] at size
  rw [m3,g0,mul_zero,mul_comm J.card] at cost
  rw [c3] at cap rep
  let D := ∑ y ∈ J, (solos G S L s f y).card
  let A := (region S f (accessible G S L s f)).card
  have big := t.size
  have aux : A + (2*(J.card-s)+5) ≤ D+3 := by
    unfold A D
    omega
  have h := Nat.mul_le_mul_left (limit k) aux
  rw [Nat.mul_add] at h
  have := b.cut
  exact repeated_contradiction (x := J.card-s) (u := ∑ y ∈ J, (F.bad y).card)
    (r := limit k) (by unfold A D at h; omega) (by omega) cap b.degree (by omega)

end EquitableEight

/-! An integral version of the charge in Peng and Wu, equation (7).
Count all incident edges from blocked vertices and one additional
unit per heavy solo edge. Each listed target thus receives at least
one unit, or at least two for a heavy payer. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k i : ℕ} {C T : Finset ℕ}
  {y z : V}

noncomputable def incoming (G : SimpleGraph V) (S : Finset V) (L : V → Finset ℕ)
    (s : ℕ) (f : V → ℕ) (C : Finset ℕ) (z : V) :=
  (region S f C).filter fun y => z ∈ solos G S L s f y

noncomputable def charge (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (L : V → Finset ℕ) (s : ℕ) (f : V → ℕ) (C : Finset ℕ) (z : V) :=
  (nb G (region S f (blocked G S L s f)) z).card + (incoming G S L s f C z).card

omit [Fintype V] [DecidableRel G.Adj] in
lemma mem_incoming : y ∈ incoming G S L s f C z ↔
    y ∈ region S f C ∧ Solo G S L s f y z := by
  rw [incoming,mem_filter,mem_solos]

lemma Obstruction.payment (o : Obstruction G S k s L f e)
    (hy : y ∈ region S f (blocked G S L s f)) (ha : i ∈ accessible G S L s f)
    (li : i ∈ L y) :
    1 ≤ (fiber (nb G S y) f i).card ∧
    2 ≤ (fiber (nb G S y) f i).card + (fiber (solos G S L s f y) f i).card := by
  have h := o.closed_blocked o.fails
  obtain ⟨v,hv,edge⟩ := h.meets hy (h.all_used o.toExtremal o.fails o.capacity hy)
    li (accessible_out ha h.sub)
  obtain ⟨vs,vi⟩ := mem_fiber.mp hv
  have hit : v ∈ fiber (nb G S y) f i := mem_fiber.mpr ⟨mem_nb.mpr ⟨edge,vs⟩,vi⟩
  have pos := card_pos.mpr ⟨v,hit⟩
  refine ⟨pos,?_⟩
  by_cases heavy : 2 ≤ (fiber (nb G S y) f i).card
  · omega
  subst i
  have solo : Solo G S L s f y v := by
    refine ⟨hy,mem_region.mpr ⟨vs,ha⟩,li,edge,?_⟩
    intro w hw adj
    obtain ⟨ws,wi⟩ := mem_fiber.mp hw
    exact card_le_one.mp (show (fiber (nb G S y) f (f v)).card ≤ 1 by omega)
      w (mem_fiber.mpr ⟨mem_nb.mpr ⟨adj,ws⟩,wi⟩) v hit
  have pos' : 0 < (fiber (solos G S L s f y) f (f v)).card :=
    card_pos.mpr ⟨v,mem_fiber.mpr ⟨mem_solos.mpr solo,rfl⟩⟩
  omega

lemma Obstruction.payments (o : Obstruction G S k s L f e)
    (hy : y ∈ region S f (blocked G S L s f)) (sub : T ⊆ accessible G S L s f) :
    (L y ∩ T).card ≤ (nb G (region S f T) y).card ∧
    2*(L y ∩ T).card ≤ (nb G (region S f T) y).card +
      (solos G S L s f y ∩ region S f T).card := by
  have eq : nb G (region S f T) y = region (nb G S y) f T := by
    ext w
    simp only [mem_region,mem_nb,and_assoc]
  have eq' : solos G S L s f y ∩ region S f T = region (solos G S L s f y) f T := by
    ext w
    simp only [mem_region,mem_inter,mem_solos]
    exact and_congr_right fun h => and_iff_right (mem_region.mp h.recipient).1
  have h : ∀ i ∈ L y ∩ T, 1 ≤ (fiber (nb G S y) f i).card ∧
      2 ≤ (fiber (nb G S y) f i).card + (fiber (solos G S L s f y) f i).card :=
    fun i hi => o.payment hy (sub (mem_inter.mp hi).2) (mem_inter.mp hi).1
  have a := sum_le_sum (s := L y ∩ T) fun i hi => (h i hi).1
  have b := sum_le_sum (s := L y ∩ T) fun i hi => (h i hi).2
  rw [sum_const,smul_eq_mul,mul_one,← card_region] at a
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← card_region,← card_region] at b
  rw [eq,eq']
  exact ⟨a.trans (card_le_card (region_mono inter_subset_right)),
    b.trans (Nat.add_le_add (card_le_card (region_mono inter_subset_right))
      (card_le_card (region_mono inter_subset_right)))⟩

lemma charge_split :
    ∑ z ∈ region S f T, charge G S L s f C z =
      (∑ y ∈ region S f (blocked G S L s f), (nb G (region S f T) y).card) +
      ∑ y ∈ region S f C, (solos G S L s f y ∩ region S f T).card := by
  unfold charge
  rw [sum_add_distrib,cut_count,sum_columns (region S f C) (region S f T)
    (fun y => solos G S L s f y ∩ region S f T) (fun _ _ => inter_subset_right)]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  simp only [incoming,mem_inter,and_iff_left hz]

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k p : ℕ} {C T : Finset ℕ}
  (H : Heavy G S L s f e C) (o : Obstruction G S k s L f e)
include H o

lemma Heavy.pay_lower (sub : T ⊆ accessible G S L s f)
    (all : ∀ y ∈ region S f (blocked G S L s f), p ≤ (L y ∩ T).card)
    (bonus : Prop) [Decidable bonus]
    (more : bonus → ∃ y ∈ region S f (blocked G S L s f), p < (L y ∩ T).card) :
    p * (((blocked G S L s f).card+C.card)*s+2) + (if bonus then 1 else 0) ≤
      ∑ z ∈ region S f T, charge G S L s f C z := by
  let B := region S f (blocked G S L s f)
  let D := region S f C
  let n := fun y => (nb G (region S f T) y).card
  let a := fun y => (solos G S L s f y ∩ region S f T).card
  have subB : D ⊆ B := region_mono H.sub
  have base : ∀ y ∈ B, p ≤ n y := fun y hy => (all y hy).trans (o.payments hy sub).1
  have both : ∀ y ∈ D, 2*p ≤ n y + a y := fun y hy =>
    (Nat.mul_le_mul_left 2 (all y (subB hy))).trans (o.payments (subB hy) sub).2
  have two := sum_le_sum both
  rw [sum_const,smul_eq_mul,sum_add_distrib] at two
  have rest := sum_le_sum (s := B \ D) fun y hy => base y (mem_sdiff.mp hy).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset subB,Nat.sub_mul] at rest
  have eq := sum_sdiff subB (f := n)
  have final : (B.card + D.card)*p + (if bonus then 1 else 0) ≤
      (∑ y ∈ B, n y) + ∑ y ∈ D, a y := by
    by_cases strict : ∃ y ∈ D, p < (L y ∩ T).card
    · have stronger : D.card*(2*p) < (∑ y ∈ D, n y) + ∑ y ∈ D, a y := by
        obtain ⟨y,hy,gt⟩ := strict
        rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
        exact sum_lt_sum both ⟨y,hy,(Nat.mul_lt_mul_of_pos_left gt (by decide : 0 < 2)).trans_le
          (o.payments (subB hy) sub).2⟩
      rw [Nat.two_mul,Nat.mul_add] at stronger
      rw [Nat.add_mul]
      split_ifs <;> omega
    have separate : (B.card-D.card)*p + (if bonus then 1 else 0) ≤ ∑ y ∈ B \ D, n y := by
      rw [← card_sdiff_of_subset subB,← smul_eq_mul,← sum_const]
      have low : ∀ y ∈ B \ D, p ≤ n y := fun y hy => base y (mem_sdiff.mp hy).1
      split_ifs with yes
      · obtain ⟨y,hy,gt⟩ := more yes
        have out : y ∉ D := fun hd => strict ⟨y,hd,gt⟩
        exact sum_lt_sum low ⟨y,mem_sdiff.mpr ⟨hy,out⟩,gt.trans_le (o.payments hy sub).1⟩
      rw [add_zero]
      exact sum_le_sum low
    rw [Nat.two_mul,Nat.mul_add] at two
    rw [Nat.sub_mul] at separate
    rw [Nat.add_mul]
    omega
  unfold B D at final
  rw [(o.closed_blocked o.fails).count o.toNear,H.count o.toNear] at final
  rw [charge_split]
  convert final using 2
  ring

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k i d : ℕ} {C D : Finset ℕ}
  {y z : V} (o : Obstruction G S k s L f e)
include o

lemma Obstruction.list_floor (hs : y ∈ S) (used : L y ⊆ S.image f) :
    k ≤ (L y ∩ accessible G S L s f).card + (L y ∩ blocked G S L s f).card := by
  have sub : L y ⊆ (L y ∩ accessible G S L s f) ∪ (L y ∩ blocked G S L s f) := by
    intro i hi
    by_cases a : i ∈ accessible G S L s f
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,a⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hi,mem_blocked.mpr ⟨used hi,a⟩⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rwa [o.sizes y hs] at le

lemma Obstruction.terminal_floor (hy : y ∈ region S f (blocked G S L s f)) :
    k ≤ (L y ∩ terminals G S L s f).card + (inner G S L s f).card +
      (L y ∩ blocked G S L s f).card := by
  have used := (o.closed_blocked o.fails).all_used o.toExtremal o.fails o.capacity hy
  have sub : L y ∩ accessible G S L s f ⊆ L y ∩ terminals G S L s f ∪ inner G S L s f := by
    intro i hi
    by_cases a : i ∈ inner G S L s f
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi).1,
      mem_sdiff.mpr ⟨(mem_inter.mp hi).2,a⟩⟩)
  exact (o.list_floor (mem_region.mp hy).1 used).trans
    (Nat.add_le_add_right ((card_le_card sub).trans (card_union_le _ _)) _)

lemma Heavy.terminal_payment (H : Heavy G S L s f e C)
    (le : (inner G S L s f).card ≤ k - (blocked G S L s f).card) :
    (k - (blocked G S L s f).card - (inner G S L s f).card) *
      (((blocked G S L s f).card + C.card)*s+2) +
      (if C.card < (blocked G S L s f).card then 1 else 0) ≤
      ∑ z ∈ region S f (terminals G S L s f), charge G S L s f C z := by
  refine H.pay_lower o (T := terminals G S L s f) sdiff_subset ?_ _ ?_
  · intro y hy
    have := o.terminal_floor hy
    have := card_le_card (inter_subset_right (s₁ := L y) (s₂ := blocked G S L s f))
    omega
  intro lt
  obtain ⟨y,hy,out⟩ := H.extra lt
  have strict : L y ∩ blocked G S L s f ⊂ blocked G S L s f :=
    ⟨inter_subset_right,fun h => out (h.trans inter_subset_left)⟩
  have := card_lt_card strict
  have := o.terminal_floor hy
  have := (o.closed_blocked o.fails).lt_list o
  exact ⟨y,hy,by omega⟩

lemma Obstruction.charge_degree (hz : z ∈ S) (used : L z ⊆ S.image f)
    (meet : ∀ i ∈ accessible G S L s f, i ∈ L z → i ∉ D → ∃ w ∈ fiber S f i, G.Adj z w) :
    (nb G (region S f (blocked G S L s f)) z).card + (k - (blocked G S L s f).card) ≤
      limit k + D.card := by
  let A := accessible G S L s f
  have sub : L z ∩ A ⊆ (nb G (region S f A) z).image f ∪ D := by
    intro i hi
    by_cases hd : i ∈ D
    · exact mem_union_right _ hd
    obtain ⟨li,ha⟩ := mem_inter.mp hi
    obtain ⟨w,hw,edge⟩ := meet i ha li hd
    obtain ⟨ws,wi⟩ := mem_fiber.mp hw
    exact mem_union_left _ (mem_image.mpr ⟨w,mem_nb.mpr
      ⟨edge,mem_region.mpr ⟨ws,wi ▸ ha⟩⟩,wi⟩)
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have := o.list_floor hz used
  have inter : (L z ∩ blocked G S L s f).card ≤ (blocked G S L s f).card :=
    card_le_card inter_subset_right
  have split := nb_split (G := G) z (show region S f (blocked G S L s f) ⊆ S from filter_subset _ _)
  rw [blocked_compl] at split
  have := o.bound hz
  unfold A at cnt
  omega

lemma Dominates.degree (dom : Dominates G S L s f d i) (hz : z ∈ fiber S f i) :
    (nb G (region S f (blocked G S L s f)) z).card + (k - (blocked G S L s f).card) ≤
      limit k + (below G S L s f d).card + 1 := by
  obtain ⟨zs,rfl⟩ := mem_fiber.mp hz
  have used := o.toExtremal.no_unused o.fails o.capacity zs
    ((show 2 ≤ s by have := o.capacity; omega).trans (o.full_size dom.full).ge)
  let D := insert d (below G S L s f d)
  have cnt : D.card ≤ (below G S L s f d).card + 1 := card_insert_le _ _
  rw [add_assoc]
  refine le_trans (o.charge_degree (D := D) zs used ?_) (Nat.add_le_add_left cnt _)
  intro j ha li out
  have ne : j ≠ d := by rintro rfl; exact out (mem_insert_self _ _)
  have nd : ¬ Dominates G S L s f d j := fun h => out (mem_insert_of_mem (mem_below.mpr h))
  have other : f z ≠ j := by rintro rfl; exact nd dom
  by_contra! miss
  exact nd (dom.next ⟨other,accessible_used ha,z,mem_fiber.mpr ⟨zs,rfl⟩,li,miss⟩ ha ne)

end EquitableEight

/-! Terminal solo vertices satisfy two simultaneous degree bounds.
For other vertices the charge is exactly their degree into B. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k i d : ℕ} {C : Finset ℕ}
  {z : V} (H : Heavy G S L s f e C) (o : Obstruction G S k s L f e)
  (F : Forest G S L s f)

def ceilingCharge (k b m : ℕ) := max (limit k) (b+m-2*gap k)

include H o F

lemma Heavy.solo_upper (hz : z ∈ region S f (terminals G S L s f))
    (pos : (incoming G S L s f C z).Nonempty) :
    charge G S L s f C z ≤ (blocked G S L s f).card + C.card - 2*gap k := by
  obtain ⟨y,hy⟩ := pos
  obtain ⟨yc,solo⟩ := mem_incoming.mp hy
  obtain ⟨zs,term⟩ := mem_region.mp hz
  obtain ⟨g,ex⟩ := solo.exchange o.toNear o.fails (H.delete y yc)
  have ok : F.Good y (f z) := terminal_good F term
  have a := o.charge_degree (D := {f z}) zs (ex.no_unused o.fails o.capacity)
    (fun i hi li out => ex.meets F o.fails ok hi (fun eq => out (mem_singleton.mpr eq)) li)
  rw [card_singleton] at a
  have sub : incoming G S L s f C z ⊆ insert y (nb G (region S f C) y) := by
    intro w hw
    obtain ⟨wc,other⟩ := mem_incoming.mp hw
    by_cases ne : w = y
    · exact mem_insert.mpr (Or.inl ne)
    exact mem_insert_of_mem (mem_nb.mpr
      ⟨(ex.adj_of_preserved o (ex.keep F o.fails ok) other ne).symm,wc⟩)
  have cnt := (card_le_card sub).trans (card_insert_le _ _)
  have := H.inside o yc
  have := H.lt_list o
  unfold charge gap limit at *
  omega

lemma Heavy.charge_upper (hz : z ∈ region S f (terminals G S L s f)) :
    charge G S L s f C z ≤ ceilingCharge k (blocked G S L s f).card C.card := by
  by_cases pos : (incoming G S L s f C z).Nonempty
  · exact (H.solo_upper o F hz pos).trans (le_max_right _ _)
  unfold charge
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty,add_zero]
  exact (card_le_card (nb_mono z (filter_subset _ _))).trans
    ((o.bound (mem_region.mp hz).1).trans (le_max_left _ _))

lemma Heavy.witness_upper (dom : Dominates G S L s f d i) :
    charge G S L s f C (F.witness i) + (k - (blocked G S L s f).card) ≤
      limit k + (below G S L s f d).card + 1 := by
  have empty : incoming G S L s f C (F.witness i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨yc,solo⟩ := mem_incoming.mp hy
    exact H.no_witness F o yc dom.full solo
  unfold charge
  rw [empty,card_empty,add_zero]
  exact dom.degree o (F.mem i dom.full)

lemma Heavy.terminal_upper :
    let N := region S f (terminals G S L s f)
    let cap := ceilingCharge k (blocked G S L s f).card C.card
    let q := (roots G S L s f).card
    (∑ z ∈ N, charge G S L s f C z) + q*(cap + (k - (blocked G S L s f).card)) ≤
      cap*N.card + q*limit k + (fulls G S L s f).card + q := by
  intro N cap q
  obtain ⟨M⟩ := F.marks
  let R := roots G S L s f
  let w := fun d => F.witness (M.pick d)
  let W := R.image w
  let ch := charge G S L s f C
  have inj : Set.InjOn w ↑R := fun _ hu _ hv eq => M.inj hu hv (F.witness_inj
    (M.dom _ hu).full (M.dom _ hv).full eq)
  have sub : W ⊆ N := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨ws,wi⟩ := mem_fiber.mp (F.mem _ (M.dom d hd).full)
    exact mem_region.mpr ⟨ws,by unfold w; rw [wi]; exact M.term d hd⟩
  have cnt : W.card = q := card_image_of_injOn inj
  have rest := sum_le_sum (s := N \ W) fun z hz => H.charge_upper o F (mem_sdiff.mp hz).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,cnt,Nat.sub_mul] at rest
  have marked := sum_le_sum (s := R) fun d hd => H.witness_upper o F (M.dom d hd)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at marked
  have split := sum_sdiff sub (f := ch)
  rw [show W = R.image w from rfl,sum_image inj] at split
  have belowCount := below_sum (G := G) (S := S) (L := L) (s := s) (f := f)
  rw [Nat.mul_add,mul_comm cap N.card]
  unfold w ch R at split
  unfold R at marked
  unfold W w R at rest
  have le := Nat.mul_le_mul_right cap (show q ≤ N.card from cnt ▸ card_le_card sub)
  unfold cap q at *
  omega

end EquitableEight

/-! If c = a - 1, there is room for just one short class. Every
blocked vertex must then list every accessible color. Adapt the
last-nonterminal argument in Peng and Wu, Appendix A of
https://hexagonmath.org/pdf/2612.01828v1. -/
namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {L : V → Finset ℕ}
  {f : V → ℕ} {s e k i : ℕ} {C : Finset ℕ} {y : V}

lemma short_sub : short S s f ⊆ accessible G S L s f := fun _ h => short_access h

lemma Forest.last (F : Forest G S L s f) (h : (inner G S L s f).Nonempty) :
    ∃ d ∈ inner G S L s f, below G S L s f d ⊆ terminals G S L s f ∧
      ∃ j ∈ terminals G S L s f, Dominates G S L s f d j := by
  obtain ⟨d,hd,top⟩ := exists_max_image _ F.rank h
  refine ⟨d,hd,?_,inner_terminal F hd⟩
  intro j hj
  have dom := mem_below.mp hj
  exact mem_sdiff.mpr ⟨dom.acc,fun hi => (dom.lower F).not_ge (top j hi)⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (o : Obstruction G S k s L f e) (F : Forest G S L s f)
include o F

lemma Obstruction.short_large (pos : 0 < (fulls G S L s f).card) :
    ∃ d ∈ short S s f, s ≤ (fiber S f d).card + 1 := by
  obtain ⟨i,hi,low⟩ := exists_min_image _ F.rank (card_pos.mp pos)
  have dest := F.dest i hi
  have hs : F.parent i ∈ short S s f := by
    by_contra out
    exact (F.down i hi).not_ge (low _ (mem_sdiff.mpr ⟨dest,out⟩))
  exact ⟨_,hs,o.toExtremal.full_destination o.fails o.capacity (o.full_size hi) (F.arc hi)⟩

lemma Obstruction.tight (tight : ¬ (fulls G S L s f).card + 2 ≤ k - (blocked G S L s f).card) :
    0 < (fulls G S L s f).card ∧
    (accessible G S L s f).card = k - (blocked G S L s f).card := by
  have cut := (o.closed_blocked o.fails).cut o
  unfold limit at cut
  have lt := o.full_lt
  have pos : 0 < (fulls G S L s f).card := by omega
  have eq : k - (blocked G S L s f).card = (fulls G S L s f).card + 1 := by omega
  obtain ⟨d,hd,large⟩ := o.short_large F pos
  have bound := o.access_bound
  rw [eq,Nat.add_mul,one_mul] at bound
  have part : (region S f (fulls G S L s f)).card + (region S f (short S s f)).card =
      (region S f (accessible G S L s f)).card := region_partition short_sub
  rw [o.full_count] at part
  have one : short S s f = {d} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hd,fun j hj => ?_⟩
    by_contra ne
    have sub : {j,d} ⊆ short S s f := insert_subset hj (singleton_subset_iff.mpr hd)
    have le := card_le_card (region_mono (S := S) (f := f) sub)
    rw [card_region,sum_pair ne] at le
    have := (mem_short.mp hj).1
    omega
  have all := card_sdiff_add_card_eq_card (show short S s f ⊆ accessible G S L s f from short_sub)
  change (fulls G S L s f).card + (short S s f).card = _ at all
  rw [show (short S s f).card = 1 by rw [one,card_singleton]] at all
  exact ⟨pos,all.symm.trans eq.symm⟩

omit F in
lemma Obstruction.lists_all (size : (accessible G S L s f).card = k - (blocked G S L s f).card)
    (hy : y ∈ region S f (blocked G S L s f)) : accessible G S L s f ⊆ L y := by
  have used := (o.closed_blocked o.fails).all_used o.toExtremal o.fails o.capacity hy
  have := o.list_floor (mem_region.mp hy).1 used
  have le : (L y ∩ blocked G S L s f).card ≤ (blocked G S L s f).card := card_le_card inter_subset_right
  have eq : L y ∩ accessible G S L s f = accessible G S L s f :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp eq

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S J : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {s e k i : ℕ} {C : Finset ℕ}
  (t : Team G S f s C J) (H : Heavy G S L s f e C) (o : Obstruction G S k s L f e)
  (F : Forest G S L s f)

include H o F

lemma Heavy.single (size : (accessible G S L s f).card = k - (blocked G S L s f).card)
    (hi : i ∈ terminals G S L s f)
    (deg : ∀ z ∈ fiber S f i, (nb G (region S f (blocked G S L s f)) z).card ≤
      (blocked G S L s f).card + C.card) : False := by
  have ha := (mem_sdiff.mp hi).1
  have lower := H.pay_lower o (T := {i}) (p := 1) (singleton_subset_iff.mpr ha)
    (fun y hy => card_pos.mpr ⟨i,mem_inter.mpr ⟨o.lists_all size hy ha,mem_singleton_self _⟩⟩)
    False (fun h => h.elim)
  have eq : region S f {i} = fiber S f i := by ext; simp
  rw [eq,one_mul,if_neg id,add_zero] at lower
  have upper : ∀ z ∈ fiber S f i, charge G S L s f C z ≤ (blocked G S L s f).card + C.card := by
    intro z hz
    by_cases pos : (incoming G S L s f C z).Nonempty
    · obtain ⟨zs,zi⟩ := mem_fiber.mp hz
      exact (H.solo_upper o F (mem_region.mpr ⟨zs,zi ▸ hi⟩) pos).trans (Nat.sub_le _ _)
    unfold charge
    rw [not_nonempty_iff_eq_empty.mp pos,card_empty,add_zero]
    exact deg z hz
  have cnt := sum_le_sum upper
  rw [sum_const,smul_eq_mul,mul_comm] at cnt
  have cap := o.other i (by rintro rfl; exact o.inaccessible o.fails ha)
  have le := Nat.mul_le_mul_left ((blocked G S L s f).card+C.card) cap
  omega

include t

lemma Team.space :
    (fulls G S L s f).card + 2 ≤ k - (blocked G S L s f).card := by
  by_contra tight
  obtain ⟨pos,size⟩ := o.tight F tight
  have term := t.terminal_ineq H o F
  have kl := (o.closed_blocked o.fails).lt_list o
  have rl : limit k < k := by unfold limit; omega
  by_cases some : (inner G S L s f).Nonempty
  · obtain ⟨d,_,sub,j,hj,dom⟩ := F.last some
    have cnt := card_le_card sub
    rw [terminals,card_sdiff_of_subset (show inner G S L s f ⊆ accessible G S L s f
      from filter_subset _ _)] at cnt
    have le := card_le_card (show inner G S L s f ⊆ accessible G S L s f from filter_subset _ _)
    apply H.single o F size hj
    intro z hz
    have := dom.degree o hz
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  have empty := not_nonempty_iff_eq_empty.mp some
  have ht : j ∈ terminals G S L s f := by
    rw [terminals,empty,sdiff_empty]
    exact (mem_sdiff.mp hj).1
  apply H.single o F size ht
  intro z hz
  have := (card_le_card (nb_mono (G := G) z (show region S f (blocked G S L s f) ⊆ S
    from filter_subset _ _))).trans (o.bound (mem_fiber.mp hz).1)
  rw [empty,card_empty] at term
  omega

lemma Team.impossible : False := by
  have space := t.space H o F
  have b := t.bounds H o F space
  have high := t.high H o F space
  have upper := H.terminal_upper o F
  have low := H.terminal_payment o (b.full.trans o.full_lt.le)
  exact b.high high (cap := ceilingCharge k (blocked G S L s f).card C.card)
    rfl (o.terminal_bound F) ((Nat.add_le_add_right low _).trans upper)

omit t H F in
theorem Obstruction.impossible : False := by
  obtain ⟨v,hv,_⟩ := mem_image.mp o.toNear.used
  let : Nonempty V := ⟨v⟩
  obtain ⟨F⟩ := forest_exists (G := G) (S := S) (L := L) (s := s) (f := f)
  obtain ⟨C,H⟩ := o.heavy
  obtain ⟨J,t⟩ := H.team o.toNear
  exact t.impossible H o F

end EquitableEight

namespace EquitableEight
open Finset SimpleGraph OMA.S_arxiv_1803_07450

theorem of_no_obstruction
    (no : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (S : Finset V) (k s : ℕ) (L : V → Finset ℕ)
      (f : V → ℕ) (e : ℕ), Obstruction G S k s L f e → False) :
    OMA.R_arxiv_1803_07450_R2.H1 := by
  classical
  intro V _ G _ k bound lt L hl
  let s := (Nat.card V + k - 1) / k
  have hk : 0 < k := by omega
  have places : Fintype.card V ≤ k * s := by
    rw [← Nat.card_eq_fintype_card]
    have := Nat.div_add_mod (Nat.card V + k - 1) k
    have := Nat.mod_lt (Nat.card V + k - 1) hk
    unfold s
    omega
  have fits : Fits G univ L s := by
    by_cases h : s ≤ 2
    · obtain ⟨f,mem,proper,cap⟩ := small_capacity G lt L (fun x => (hl x).ge) h places
      exact ⟨f,⟨fun x _ => mem x, fun x _ y _ => proper x y⟩,cap⟩
    have red := solvable_of_no_obstruction G univ (s := s) (by omega)
      (fun T j => no V G T j s)
    apply red k L (by rwa [card_univ]) (fun x _ => hl x)
    intro x _
    have le := G.degree_le_maxDegree x
    simp only [nb, inter_univ, card_neighborFinset_eq_degree]
    exact ⟨le.trans bound, lt_of_le_of_lt le lt⟩
  obtain ⟨f,hf,cap⟩ := fits
  refine ⟨f,fun x => hf.listed x (mem_univ x),
    fun x y => hf.proper x (mem_univ x) y (mem_univ y),fun a => ?_⟩
  have eq : {v | f v = a} = (fiber univ f a : Set V) := by ext; simp
  rw [eq, Set.ncard_coe_finset]
  exact cap a

end EquitableEight

theorem OMA.solution : OMA.R_arxiv_1803_07450_R2.H1 := by
  apply EquitableEight.of_no_obstruction
  intro V _ _ G _ S k s L f e h
  exact h.impossible
