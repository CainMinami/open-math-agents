import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1

/-
A finite check for profiles with at least eighteen small supports. The search
orders singleton supports first, and maximizes an integer over label permutations. Leaves
are refuted by Hall inequalities and triangles. Inspired by the support
approach and resolution checker in R4.H2.
-/
open SimpleGraph Finset
open scoped Classical

namespace PairSearch

abbrev Label := Fin 7
abbrev Row := Finset Label
abbrev Vertex := Fin 20

def readRow (x : Nat) : Row := univ.filter fun i => x.testBit i.val

def pack (a : Row) : Nat := ∑ i ∈ a, 2 ^ i.val

def size (x : Nat) : Nat :=
  (0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 >>> (x*3)) % 8

theorem pack_ok : ∀ a : Row, pack a < 128 ∧ readRow (pack a) = a ∧ size (pack a) = a.card := by
  decide +kernel

theorem read_size : ∀ x : Fin 128, (readRow x.val).card = size x.val := by
  decide +kernel

theorem read_or (x y : Nat) : readRow (x ||| y) = readRow x ∪ readRow y := by
  ext i
  simp [readRow, Nat.testBit_or]

theorem read_and (x y : Nat) : readRow (x &&& y) = readRow x ∩ readRow y := by
  ext i
  simp [readRow, Nat.testBit_and]

theorem bit_nonzero {x : Nat} (h : x ≠ 0) : ∃ j, x.testBit j = true := by
  by_contra! no
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [no i]

theorem overlap {x y : Nat} (hx : x < 128) (h : x &&& y ≠ 0) :
    ¬ Disjoint (readRow x) (readRow y) := by
  obtain ⟨i,hi⟩ := bit_nonzero h
  simp only [Nat.testBit_and, Bool.and_eq_true] at hi
  have small : i < 7 := by
    by_contra! big
    have hi' : x < 2 ^ i := Nat.lt_of_lt_of_le (show x < 2 ^ 7 from hx) (Nat.pow_le_pow_right (by decide) big)
    have := Nat.testBit_lt_two_pow hi'
    simp [hi.1] at this
  intro d
  let a : Label := ⟨i,small⟩
  have ha : a ∈ readRow x := mem_filter.mpr ⟨mem_univ _,hi.1⟩
  exact Finset.disjoint_left.mp d ha (mem_filter.mpr ⟨mem_univ _,hi.2⟩)

def covers (rows : List Nat) : List Nat → Nat
  | [] => 0
  | i :: is => rows.getD i 0 ||| covers rows is

theorem covers_low (rows : List Nat) (low : ∀ x ∈ rows, x < 128) (is : List Nat) :
    covers rows is < 128 := by
  induction is with
  | nil => unfold covers; decide
  | cons i is ih =>
    have x : rows.getD i 0 < 128 := by
      rw [List.getD_eq_getElem?_getD]
      cases eq : rows[i]? with
      | none => decide
      | some x => exact low x (List.mem_of_getElem? eq)
    exact Nat.or_lt_two_pow (n := 7) x ih

structure Facts where
  yes : Nat → Nat
  no : Nat → Nat → Bool

def Facts.Valid (f : Facts) (G : SimpleGraph Vertex) (v : Nat → Vertex) :=
  (∀ i j, (f.yes i).testBit j = true → G.Adj (v i) (v j)) ∧
  (∀ i j, f.no i j = true → ¬ G.Adj (v i) (v j))

def Facts.add (f : Facts) (a b : Nat) : Facts :=
  ⟨fun i => f.yes i ||| (if i == a then 2 ^ b else 0) ||| (if i == b then 2 ^ a else 0), f.no⟩

def Facts.ban (f : Facts) (a b : Nat) : Facts :=
  ⟨f.yes, fun i j => f.no i j || (i == a && j == b)⟩

variable {G : SimpleGraph Vertex} {v : Nat → Vertex} {f : Facts}

theorem Facts.Valid.add {a b : Nat} (h : f.Valid G v) (e : G.Adj (v a) (v b)) :
    (f.add a b).Valid G v := by
  refine ⟨fun i j t => ?_,h.2⟩
  simp only [Facts.add, Nat.testBit_or, Bool.or_eq_true] at t
  rcases t with (t|t)|t
  · exact h.1 _ _ t
  · split at t <;> simp_all only [Nat.testBit_two_pow, decide_eq_true_eq,
      Nat.zero_testBit, Bool.false_eq_true, beq_iff_eq]
  · split at t <;> simp_all only [Nat.testBit_two_pow, decide_eq_true_eq,
      Nat.zero_testBit, Bool.false_eq_true, beq_iff_eq]
    exact e.symm

theorem Facts.Valid.ban {a b : Nat} (h : f.Valid G v) (e : ¬ G.Adj (v a) (v b)) :
    (f.ban a b).Valid G v := by
  refine ⟨h.1,fun i j t => ?_⟩
  simp only [Facts.ban, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at t
  rcases t with t | ⟨rfl,rfl⟩
  · exact h.2 _ _ t
  · exact e

def blocked (rows : List Nat) (d : Facts) (a b i j : Nat) : Bool :=
  (i == a && j == b) || (rows.getD i 0 &&& rows.getD j 0 != 0) ||
    (d.yes i &&& d.yes j != 0) || d.no i j

def checkPairs (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: is => is.all (p i) && checkPairs p is

theorem pairs_spec {p : Nat → Nat → Bool} {is : List Nat} (h : checkPairs p is = true) :
    is.Pairwise (fun i j => p i j = true) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (ih h.2)

variable {A : Vertex → Row} {rows : List Nat}

structure Realizes (G : SimpleGraph Vertex) (A : Vertex → Row)
    (rows : List Nat) (v : Nat → Vertex) : Prop where
  tri : G.CliqueFree 3
  free : Gᶜ.CliqueFree 7
  apart : ∀ i j, G.Adj i j → Disjoint (A i) (A j)
  hall : ∀ I : Finset Vertex, Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card
  low : ∀ x ∈ rows, x < 128
  inj : Set.InjOn v {i | i < rows.length}
  eq : ∀ i, i < rows.length → A (v i) = readRow (rows.getD i 0)
  small : ∀ i, i < rows.length → rows.getD i 0 < 128

def test (r : List Nat) (d : Facts) (a b : Nat) (is : List Nat) : Bool :=
  decide (min 6 (size (covers r is)) < is.length) &&
  is.all (fun i => decide (i < r.length)) && checkPairs (fun i j =>
    decide (i < j) && blocked r d a b i j) is

theorem cover_member {i : Nat} {is : List Nat} (hi : i ∈ is) (r : List Nat) :
    readRow (r.getD i 0) ⊆ readRow (covers r is) := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rw [covers, read_or]
    rcases List.mem_cons.mp hi with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

theorem test_sound (g : Realizes G A rows v) (h : f.Valid G v)
    {a b : Nat} {is : List Nat} (ok : test rows f a b is = true) : G.Adj (v a) (v b) := by
  by_contra missing
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨lo,bd⟩,ps⟩ := ok
  have pw : is.Pairwise (fun i j => v i ≠ v j ∧ ¬G.Adj (v i) (v j)) := by
    apply (pairs_spec ps).imp_of_mem
    intro i j hi hj hp
    obtain ⟨lt,bl⟩ := Bool.and_eq_true_iff.mp hp
    refine ⟨fun e => (of_decide_eq_true lt : i < j).ne (g.inj (bd i hi) (bd j hj) e), ?_⟩
    simp only [blocked, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at bl
    rcases bl with ((⟨rfl,rfl⟩|t)|t)|t
    · exact missing
    · intro e
      have d := g.apart _ _ e
      rw [g.eq i (bd i hi), g.eq j (bd j hj)] at d
      exact overlap (g.small i (bd i hi)) t d
    · obtain ⟨k,hk⟩ := bit_nonzero t
      simp only [Nat.testBit_and, Bool.and_eq_true] at hk
      intro e
      exact G.isIndepSet_neighborSet_of_triangleFree g.tri (v k)
        (h.1 _ _ hk.1).symm (h.1 _ _ hk.2).symm e.ne e
    · exact h.2 _ _ t
  have mp : (is.map v).Pairwise (fun i j => i ≠ j ∧ ¬ G.Adj i j) :=
    List.pairwise_map.mpr pw
  have nd : (is.map v).Nodup := mp.imp (fun t => t.1)
  have free : Gᶜ.IsClique (is.map v).toFinset := by
    intro x hx y hy ne
    rw [mem_coe,List.mem_toFinset] at hx hy
    have h : (is.map v).Pairwise (fun x y => ¬ G.Adj x y) := mp.imp (fun t => t.2)
    refine ⟨ne, ?_⟩
    exact List.Pairwise.forall_of_forall_of_flip (fun i _ => G.loopless.irrefl i)
      h (h.imp fun t e => t e.symm) hx hy
  have sub : (is.map v).toFinset.biUnion A ⊆ readRow (covers rows is) := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    rw [g.eq i (bd i hi)] at hyx
    exact cover_member hi _ hyx
  have bound := (g.hall _ free).trans (card_le_card sub)
  rw [List.toFinset_card_of_nodup nd, List.length_map,
    show (readRow (covers rows is)).card = size (covers rows is) from
      read_size ⟨_,covers_low rows g.low is⟩] at bound
  have ub : (is.map v).toFinset.card ≤ 6 := by
    by_contra! too
    exact (g.free.mono (show 7 ≤ (is.map v).toFinset.card by omega)) _ ⟨free,rfl⟩
  rw [List.toFinset_card_of_nodup nd, List.length_map] at ub
  exact lo.not_ge (le_min ub bound)

def digits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => if x = 0 then [] else match x % 32 with
      | 0 => 0 :: digits k (x / 32)
      | i+1 => (i+1) :: digits k (x / 32)

def refute (r : List Nat) : Nat → Facts → List Nat → List Nat
  | 0, _, _ => []
  | _+1, _, [] => []
  | k+1, d, t :: ts =>
    let a := t / 32 % 32
    let b := t % 32
    if t < 1024 then
      refute r k (d.ban a b) (refute r k (d.add a b) ts)
    else if test r d a b (digits 7 (t / 1024)) then
      if a == b then ts else refute r k (d.add a b) ts
    else []

theorem refute_sound (g : Realizes G A rows v) (k : Nat) (d : Facts) (h : d.Valid G v)
    (ts : List Nat) : refute rows k d ts = [] := by
  induction k generalizing d ts with
  | zero => rfl
  | succ k ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [refute]
      split
      · by_cases e : G.Adj (v (t / 32 % 32)) (v (t % 32))
        · rw [ih _ (h.add e)]
          cases k <;> rfl
        · exact ih _ (h.ban e) _
      · split
        · rename_i ok
          have e := test_sound g h ok
          split
          · rename_i eq
            exact (e.ne (congrArg v (eq_of_beq eq))).elim
          · exact ih _ (h.add e) _
        · rfl

def emptyFacts : Facts := ⟨fun _ => 0,fun _ _ => false⟩

theorem eliminate (g : Realizes G A rows v) (ts : List Nat) :
    refute rows 120 emptyFacts ts = [] :=
  refute_sound g _ _ (by simp [Facts.Valid,emptyFacts]) _

def rank (x : Nat) := ((8 - size x) * 128) - x
def weight (x : Nat) := 2 ^ (5 * rank x)

def dest (p i : Nat) : Label := Fin.ofNat 7 ((p >>> (3*i)) % 8)
def transport (p : Nat) (a : Row) := a.image (fun i => dest p i.val)
def part (p x i : Nat) : Nat := if x.testBit i then 2 ^ (dest p i).val else 0
def move (p x : Nat) :=
  part p x 0 ||| part p x 1 ||| part p x 2 ||| part p x 3 |||
  part p x 4 ||| part p x 5 ||| part p x 6

theorem part_low (p x i : Nat) : part p x i < 2 ^ 7 := by
  unfold part
  split
  · exact Nat.pow_lt_pow_right (by decide) (dest p i).isLt
  · decide

theorem part_bit (p x i j : Nat) :
    (part p x i).testBit j = true ↔ x.testBit i = true ∧ (dest p i).val = j := by
  unfold part
  split <;> simp_all [Nat.testBit_two_pow]

theorem move_spec (p x : Nat) : readRow (move p x) = transport p (readRow x) := by
  ext i
  simp only [readRow, transport, mem_image, mem_filter, mem_univ, true_and, move,
    Nat.testBit_or, Bool.or_eq_true, part_bit, Fin.ext_iff]
  simp only [Fin.exists_fin_succ, Fin.val_zero, Fin.val_succ, Fin.exists_fin_zero,
    or_false, Nat.zero_add]
  simp only [or_assoc]

def permOK (p : Nat) := move p 127 == 127

theorem perm_inj {p : Nat} (h : permOK p = true) :
    Function.Injective (fun i : Label => dest p i.val) := by
  have u : readRow 127 = univ := by decide +kernel
  have eq := move_spec p 127
  rw [show move p 127 = 127 from eq_of_beq h,u] at eq
  have t : (univ.image (fun i : Label => dest p i.val)).card = (univ : Row).card :=
    congrArg Finset.card eq.symm
  intro i j e
  exact (Finset.card_image_iff.mp t) (mem_univ i) (mem_univ j) e

theorem repack : ∀ x : Fin 128, pack (readRow x.val) = x.val := by decide +kernel

theorem move_pack (p : Nat) (a : Row) : move p (pack a) = pack (transport p a) := by
  have low : move p (pack a) < 2 ^ 7 := by
    unfold move
    repeat' first | exact part_low _ _ _ | apply Nat.or_lt_two_pow
  have h := repack ⟨_,low⟩
  change pack (readRow (move p (pack a))) = move p (pack a) at h
  rw [move_spec, (pack_ok a).2.1] at h
  exact h.symm

def score (r : List Nat) := (r.map weight).sum
def better (r : List Nat) (x p : Nat) : Bool :=
  permOK p && decide (score r + 20 * weight x < score (r.map (move p)))

structure Good (G : SimpleGraph Vertex) (A : Vertex → Row) : Prop where
  tri : G.CliqueFree 3
  free : Gᶜ.CliqueFree 7
  apart : ∀ i j, G.Adj i j → Disjoint (A i) (A j)
  hall : ∀ I : Finset Vertex, Gᶜ.IsClique I → I.card ≤ (I.biUnion A).card
  pos : ∀ i, 1 ≤ (A i).card
  one : 4 ≤ (univ.filter fun i => (A i).card = 1).card
  pairs : 18 ≤ (univ.filter fun i => (A i).card ≤ 2).card
  cap : ∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6
  total : ∑ i, (A i).card ≤ 42

def value (A : Vertex → Row) := ∑ i, weight (pack (A i))

theorem Good.moved (h : Good G A) (p : Nat) (ok : permOK p = true) :
    Good G (transport p ∘ A) := by
  let σ := fun i : Label => dest p i.val
  have inj : Function.Injective σ := perm_inj ok
  have eq (i : Vertex) : ((transport p ∘ A) i).card = (A i).card :=
    card_image_of_injective _ inj
  refine ⟨h.tri,h.free, ?_, ?_, by simp only [eq]; exact h.pos, by simp only [eq]; exact h.one,
    by simp only [eq]; exact h.pairs, ?_, by simp only [eq]; exact h.total⟩
  · intro i j e
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨c,hc,he⟩ := mem_image.mp ht
    exact Finset.disjoint_left.mp (h.apart _ _ e) ha ((inj he) ▸ hc)
  · intro I hi
    have t : I.biUnion (transport p ∘ A) = (I.biUnion A).image σ := by
      ext x
      simp only [mem_biUnion, Function.comp_apply, transport, mem_image, σ]
      constructor
      · rintro ⟨i,hi,z,hz,rfl⟩
        exact ⟨z,⟨i,hi,hz⟩,rfl⟩
      · rintro ⟨z,⟨i,hi,hz⟩,rfl⟩
        exact ⟨i,hi,z,hz,rfl⟩
    rw [t,card_image_of_injective _ inj]
    exact h.hall I hi
  · intro y
    obtain ⟨x,rfl⟩ := (Finite.surjective_of_injective inj) y
    have e (i : Vertex) : σ x ∈ (transport p ∘ A) i ↔ x ∈ A i :=
      by change σ x ∈ (A i).image σ ↔ _; simp [inj.eq_iff]
    simp only [e]
    exact h.cap x

structure Prefix (G : SimpleGraph Vertex) (A : Vertex → Row) (r : List Nat)
    (b : Nat) (U : Finset Vertex) : Prop where
  good : Good G A
  best : ∀ B, Good G B → value B ≤ value A
  bound : ∀ i ∈ U, rank (pack (A i)) ≤ rank b
  repr : ∃ vs : List Vertex, vs.Nodup ∧ vs.toFinset = Uᶜ ∧ r = vs.map (pack ∘ A)

theorem Prefix.more {U : Finset Vertex} {b : Nat} (h : Prefix G A rows b U)
    {i : Vertex} (hi : i ∈ U) (top : ∀ j ∈ U, rank (pack (A j)) ≤ rank (pack (A i))) :
    Prefix G A (pack (A i) :: rows) (pack (A i)) (U.erase i) := by
  obtain ⟨vs,nd,ev,rfl⟩ := h.repr
  refine ⟨h.good,h.best,fun j hj => top j (mem_of_mem_erase hj),i::vs,?_,?_,rfl⟩
  · simpa only [List.nodup_cons, ← List.mem_toFinset,ev,mem_compl,not_not] using And.intro hi nd
  · ext j
    simp only [List.toFinset_cons,ev,mem_insert,mem_compl,mem_erase]
    tauto

variable {U : Finset Vertex} {b : Nat}

theorem Prefix.real (h : Prefix G A rows b U) : ∃ w, Realizes G A rows w := by
  obtain ⟨vs,nd,_,rfl⟩ := h.repr
  let w := fun i => vs.getD i 0
  have g (i : Nat) (hi : i < vs.length) : w i = vs[i] := by
    simp [w,List.getD_eq_getElem?_getD, hi]
  have eq (i : Nat) (hi : i < (vs.map (pack ∘ A)).length) :
      (vs.map (pack ∘ A)).getD i 0 = pack (A (w i)) := by
    simp only [List.length_map] at hi
    simp [g i hi,List.getD_eq_getElem?_getD,hi]
  refine ⟨w,h.good.tri,h.good.free,h.good.apart,h.good.hall,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (pack_ok _).1
  · intro i hi j hj e
    simp only [Set.mem_ofPred_eq,List.length_map] at hi hj
    rw [g i hi,g j hj] at e
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp nd
      (show vs.get ⟨i,hi⟩ = vs.get ⟨j,hj⟩ from e))
  · intro i hi
    rw [eq i hi,(pack_ok _).2.1]
  · intro i hi
    rw [eq i hi]
    exact (pack_ok _).1

theorem Prefix.sum_eq (h : Prefix G A rows b U) (f : Nat → Nat) :
    (rows.map f).sum + ∑ i ∈ U, f (pack (A i)) = ∑ i, f (pack (A i)) := by
  obtain ⟨vs,nd,ev,rfl⟩ := h.repr
  rw [List.map_map, ← List.sum_toFinset _ nd, ev]
  exact sum_compl_add_sum _ _

theorem Prefix.optimal (h : Prefix G A rows b U) (p : Nat) : better rows b p = false := by
  by_contra! no
  obtain ⟨ok,lt⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false no)
  have bot := h.sum_eq (weight ∘ move p)
  simp only [Function.comp_apply,move_pack] at bot
  rw [← List.map_map] at bot
  have ub := h.best _ (h.good.moved p ok)
  have bd : (∑ i ∈ U, weight (pack (A i))) ≤ 20 * weight b := by
    calc
      _ ≤ ∑ _ ∈ U, weight b := sum_le_sum fun i hi =>
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (h.bound i hi))
      _ ≤ 20 * weight b := by
        rw [sum_const,nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simpa using card_le_univ U)
  have low : score (rows.map (move p)) ≤ value (transport p ∘ A) :=
    (Nat.le_add_right _ _).trans bot.le
  have top : value A ≤ score rows + 20 * weight b := by
    unfold value
    rw [← h.sum_eq weight]
    exact Nat.add_le_add_left bd _
  exact (of_decide_eq_true lt).not_ge (low.trans (ub.trans top))

def hits : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, j => (x.testBit j).toNat + hits xs j

theorem hits_eq (r : List Nat) (j : Nat) : hits r j = (r.map fun x => (x.testBit j).toNat).sum := by
  induction r with
  | nil => rfl
  | cons x xs ih => rw [hits,ih,List.map_cons,List.sum_cons]

theorem Prefix.hits_le (h : Prefix G A rows b U) (y : Label) : hits rows y.val ≤ 6 := by
  rw [hits_eq]
  have lo := h.sum_eq (fun x => (x.testBit y.val).toNat)
  have eq (i : Vertex) : ((pack (A i)).testBit y.val).toNat =
      if y ∈ A i then (1 : Nat) else 0 := by
    have e : y ∈ readRow (pack (A i)) ↔ y ∈ A i := by rw [(pack_ok _).2.1]
    simp only [readRow, mem_filter, mem_univ, true_and] at e
    by_cases hy : y ∈ A i
    · simp [hy,e.mpr hy]
    · simp [hy,Bool.eq_false_iff.mpr (mt e.mp hy)]
  apply le_trans (Nat.le.intro lo)
  simp_rw [eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
  exact h.good.cap _

def masks : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

theorem masks_eq : masks = (List.range 127).map Nat.succ := by decide +kernel

def singleMasks : List Nat := [1,2,4,8,16,32,64]

theorem single_in : ∀ x : Fin 128, size x.val = 1 → x.val ∈ singleMasks := by decide +kernel

-- At a mixed level the trace uses numerical order across both sizes.
def smallMasks : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 96]

theorem small_in : ∀ x : Fin 128, 1 ≤ size x.val → size x.val ≤ 2 →
    x.val ∈ smallMasks := by decide +kernel

def options (n : Nat) (r : List Nat) (b : Nat) : List Nat :=
  if 16 < n then singleMasks.filter fun x => decide (rank x ≤ rank b)
  else if 2 < n then smallMasks.filter fun x => decide (rank x ≤ rank b)
  else
    let cost := (r.map size).sum
    masks.filter fun x => decide (rank x ≤ rank b) &&
      (decide (size x ≤ 2) || decide (cost + n * size x ≤ 42))

theorem ranks (x y : Fin 128) (h : rank y.val ≤ rank x.val) : size x.val ≤ size y.val := by
  have a : size x.val ≤ 7 := by
    rw [← read_size]
    simpa using card_le_univ (readRow x.val)
  have b : size y.val ≤ 7 := by
    rw [← read_size]
    simpa using card_le_univ (readRow y.val)
  unfold rank at h
  omega

theorem Prefix.next (h : Prefix G A rows b U) (hu : U.Nonempty) :
    ∃ i ∈ U, pack (A i) ∈ options U.card rows b ∧
    Prefix G A (pack (A i) :: rows) (pack (A i)) (U.erase i) := by
  obtain ⟨i,hi,top⟩ := exists_max_image U (fun j => rank (pack (A j))) hu
  refine ⟨i,hi,?_,h.more hi top⟩
  have small (j : Vertex) := (pack_ok (A j)).1
  have eq (j : Vertex) := (pack_ok (A j)).2.2
  have pos : 0 < size (pack (A i)) := by rw [eq]; exact h.good.pos i
  have ord (j : Vertex) (hj : j ∈ U) := ranks ⟨_,small i⟩ ⟨_,small j⟩ (top j hj)
  have bd := decide_eq_true (h.bound i hi)
  unfold options
  split
  · rename_i gt
    refine List.mem_filter.mpr ⟨single_in ⟨_,small i⟩ ?_,bd⟩
    have haveOne : ∃ j ∈ U, (A j).card = 1 := by
      by_contra! no
      have sub : (univ.filter fun j => (A j).card = 1) ⊆ Uᶜ := by
        intro j hj
        exact mem_compl.mpr fun e => no j e (mem_filter.mp hj).2
      have := h.good.one.trans (card_le_card sub)
      rw [card_compl,Fintype.card_fin] at this
      omega
    obtain ⟨j,hj,e⟩ := haveOne
    exact le_antisymm ((ord j hj).trans ((eq j).trans e).le) pos
  split
  · rename_i gt
    refine List.mem_filter.mpr ⟨small_in ⟨_,small i⟩ pos ?_,bd⟩
    have haveSmall : ∃ j ∈ U, (A j).card ≤ 2 := by
      by_contra! no
      have sub : (univ.filter fun j => (A j).card ≤ 2) ⊆ Uᶜ := by
        intro j hj
        exact mem_compl.mpr fun e => (no j e).not_ge (mem_filter.mp hj).2
      have := h.good.pairs.trans (card_le_card sub)
      rw [card_compl,Fintype.card_fin] at this
      omega
    obtain ⟨j,hj,e⟩ := haveSmall
    exact (ord j hj).trans ((eq j).le.trans e)
  · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨?_,h.bound i hi,?_⟩
    · have nz : pack (A i) ≠ 0 := fun e => by rw [e] at pos; exact absurd pos (by decide)
      rw [masks_eq]
      apply List.mem_map.mpr
      exact ⟨pack (A i) - 1,List.mem_range.mpr (by have := small i; omega),by omega⟩
    · right
      have bot : U.card * size (pack (A i)) ≤ ∑ j ∈ U, size (pack (A j)) := by
        simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
          sum_le_sum (s := U) (f := fun _ => size (pack (A i)))
            (g := fun j => size (pack (A j))) (fun j hj => ord j hj)
      refine (Nat.add_le_add_left bot _).trans ((h.sum_eq size).le.trans ?_)
      simp_rw [eq]
      exact h.good.total

def sweep (step : Nat → List Nat → List Nat) : List Nat → List Nat → List Nat
  | [], ts => ts
  | x :: xs, ts => sweep step xs (step x ts)

theorem sweep_hits {step : Nat → List Nat → List Nat} (zero : ∀ x, step x [] = [])
    {xs : List Nat} {x : Nat} (mem : x ∈ xs) (hx : ∀ ts, step x ts = []) (ts : List Nat) :
    sweep step xs ts = [] := by
  have z (ys : List Nat) : sweep step ys [] = [] := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [sweep,zero,ih]
  induction xs generalizing ts with
  | nil => contradiction
  | cons a xs ih =>
    rw [sweep]
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [hx,z]
    · exact ih mem _

abbrev Key := Nat × Nat × List Nat

def Closed (key : Key) : Prop :=
  ∀ {G : SimpleGraph Vertex} {A : Vertex → Row} {U : Finset Vertex},
    Prefix G A key.2.2 key.2.1 U → U.card = key.1 → False

def check (cuts : List Key) (n : Nat) (step : Nat → List Nat → List Nat → List Nat)
    (x : Nat) (r : List Nat) : List Nat → List Nat
  | [] => []
  | t :: ts =>
    if t = 0 then step x r ts
    else if t = 1 then refute r 120 emptyFacts ts
    else if t < 9 then if 6 < hits r (t-2) then ts else []
    else if t = 33554432 then if (n,x,r) ∈ cuts then ts else []
    else if better r x (t-9) then ts else []

def walk (cuts : List Key) : Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _ => []
  | n+1, x, r, ts =>
    sweep (fun y => check cuts n (walk cuts n) y (y::r)) (options (n+1) r x) ts

theorem walk_sound (cuts : List Key) (valid : ∀ c ∈ cuts, Closed c) (n : Nat) (h : Prefix G A rows b U) (e : U.card = n)
    (ts : List Nat) : walk cuts n b rows ts = [] := by
  induction n generalizing U b rows ts with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,hi,mem,g⟩ := h.next (card_pos.mp (by omega))
    rw [e] at mem
    rw [walk]
    refine sweep_hits (fun _ => rfl) mem ?_ ts
    intro data
    cases data with
    | nil => rfl
    | cons t ts =>
      rw [check]
      split
      · exact ih g (by rw [card_erase_of_mem hi,e]; rfl) _
      split
      · obtain ⟨v,hv⟩ := g.real
        exact eliminate hv _
      split
      · rename_i small
        have le : hits (pack (A i) :: rows) (t-2) ≤ 6 := g.hits_le ⟨t-2, by omega⟩
        rw [if_neg le.not_gt]
      · split
        · split
          · rename_i yes
            exact (valid _ yes g (by change (U.erase i).card = n; rw [card_erase_of_mem hi,e]; rfl)).elim
          · rfl
        · rw [g.optimal]
          rfl

theorem certify_block (k : Key) (cs : List Key) (data : List Nat)
    (prior : ∀ t ∈ cs, Closed t)
    (ok : (walk cs k.1 k.2.1 k.2.2 data).isEmpty = false) : Closed k := by
  intro G A U h e
  rw [walk_sound cs prior _ h e] at ok
  contradiction

theorem add_closed {c : Key} {cs : List Key} (h : Closed c) (t : ∀ x ∈ cs, Closed x) :
    ∀ x ∈ c::cs, Closed x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t _ hx

theorem nil_closed : ∀ x ∈ ([] : List Key), Closed x := by simp

theorem top_rank : ∀ i : Fin 128, 0 < size i.val → rank i.val ≤ rank 1 := by
  decide +kernel

private theorem pick {α : Type} [Fintype α] (P : α → Prop) (f : α → Nat)
    (a : α) (ha : P a) : ∃ b, P b ∧ ∀ c, P c → f c ≤ f b := by
  obtain ⟨b,hb,mb⟩ := exists_max_image (univ.filter P) f ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c hc => mb _ (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

theorem impossible (done : Closed (20,1,[]))
    (F : SimpleGraph Vertex) (P : Vertex → Row) (h : Good F P) : False := by
  obtain ⟨B,good,maxB⟩ := pick (Good F) value P h
  have init : Prefix F B [] 1 univ := by
    refine ⟨good,maxB,?_,⟨[],by simp⟩⟩
    intro i _
    exact top_rank ⟨_,(pack_ok (B i)).1⟩ (by
      change 0 < size (pack (B i))
      rw [(pack_ok _).2.2]
      exact good.pos i)
  exact done init (by change (univ : Finset Vertex).card = 20; simp)


private def dictionary : Nat := 0x695868000001a50da00006b1284b00001a93108d0009314610000028e51042a0009314621180001ca2084e0000728e52b80001cd5254d0009290410a40028c518400000b394410ac0001ee398ee000a314621180028c31042a00007b8e633c0028c41042a000720c201900001eb3908f01cb38c20000e5a8820804e00008398a63805a8a31046a016a394203a8003d8b20c6c000083906438059cc5080cb01683942042c0031051000c000c414410b000020f41d0f000b3946211c0020e40808701ec41020000f62ca20804f018b3104122c062d060810b00106b0a42340620e6080ec0189418204b00035261000d0009414202a000022928011000f398620000041ee418d0000f710621b80628a20804c018a3142033000020f41cf0000083882140062ce620c0000117a5073c40041e520c8f000938c201a400024f280af0000944a02c4000251780000012728a0000004e518000000009ca2000009ca30584004e518182000009ca30300000013940c000009ca2608000000d49881000003946284a600116a4810c4000251501510000929204c800024e284320000005c23680000011ea910000003ca8a80000011ad4a00009358000128bd04080004a2f38c200000945ec08000026c5a4200cc004a2f08000025183d4900000024d4109200126b0e31b40049681806800118384004000024c508520000041a66c000022e1806e02307b8e600000000e691ae00008394853800024c4010c00009b9a0000004a2b380f20013731605b8004a2c40111001362d4004c00026e518d3025182080000004dcd4110d00126b0c200000020d609b00000931425300002301005100008c0601c009460f394000013720a12cc00020e691b000009350043400024d59d6d00008b8e43b80002482009200128ace13c8004a2c4051100125a90004800496a480120000002d6328000008380000000024e13a400000940909000050c4002800246208000000062440030000001823260000006421d00001ac08000000d39820000051062080000000490411240001a91800d0000514611a80001ca2000e00005988122c00000a48d2a00007ac8003c0001872048c0000031655b000018b398cc00006a4e43a400018b20c8b000d48c201b400394710000000e5104023800394708000000e51020238003d681000000007ad264ac0001cd314cd000f594402bc0001a81886d0000729052b80001ca390ea000d6102023400000f5916f00008b0200440000106159001a8288200000001c30800001ee69c2000000020c4150c000f694202bc00020c1001000000358563407a5070800002518348000000026f2048f026f7348023928c08310400000f20c4013c0001ee51cef4a3061820000004dcc498d34a306282053128c1471840000128c1ab000004deb2016f00009bd89000004d892008900128a4614c8004daa2008a0000990601cc004dab2001300136b08004c00416828000026f735800000049aa380004a304146100000026e594b300136ad4052c004dea4011300137b5605bc00026e5956e00137a90054c00026f5a16f0000000000a000026f5a11300137b5606bc003d491842f025182461000004dea4813300137b58063c000011699b14a304986000128c1271800000137a9214cc004a2d505b14a3061c800000041ee0800000008a84004400022b10431020a4a020000003927080000000725044240001ac20c8c000e48c201b800000c48d2c000f52040000003d441008f00105a460000004165180b000005988022c0001a408000000f52020000003d440808f00116286000000020f5a95000008b1675b0004586180d1000061c8023000000f6198f00007142000128c1ec200004a307b4a000009460d2800000126a4a000009460d08000025183d0600007250730000001059c600013720e620000000093d263480002512049200128a481000004d882009300136aca02ac00025108000025183daa00009b98b5014e0013735605b8004dc9380f3001262d400480001e608000000082c400400001ea1044f000001cc0000000008304c80000020e23a0000001728ca0000005ce2280001862000c000069ca00340001a72842d0000720a00380001c82842e00007a4a003c0001e92842f0000828a00400001852000c00007a0200000002092843000008248000000022a280110000698a00000001a62842d000071ca00000001c72842e00007a0a00000001e82842f000e69c200000001231000900006ac621ac0038a20804e00006acc52b40001cc394ec000b2082022c0001cc1886c0000730e52b8002ce4080eb018520c200000040c20805000007b50633c0031050810c000072c621ac0034a20804d000072cc52b800022908011000f71c2000000358518000000e69860000003d8508000000f614400000001680800b000e58820000003d8308000000f610400000039630800e001069440000003d840800f00117184000000020a418d0000d5102000000396510000016728820000003d8608000001069c400000001eb398ef018830c200000001681000b0000005ccc2c000001710dd020c59840000e6a8c5184ce000083148530003dc8290a8000f2902003c0041461800a000f714611bc0001ec290ac0000620621b00001eb314cf00107982000000020b18850000059c2002c00394208000000e50c200380820c418400001139020244004107204f000006a5054340041840801001cd6142000000352408000000e51420000003d660800001672082000006b16410000000059c4002c00358410000000050c2002800014620c8a01ee69c62000003da818868001028c201c0003cc5184af00006b0621b00001630800b000059ca32ac003dc618000000061c611b00041840800c00005a8e632c000188390e800005a8832280031030806c00005a8410ac0001041004800116882000000020920850000c40c2000000352710000000d4904023400012518069000d49c200000035240808d00004944012400394810000000e514402b80001461806a01ee69ca4000003da8290a8000d2902003400418a1000000007b907438004187100f00000620601b00035250800001ee6942000007b9a5100000000824621400001a310000000068c410b400394408000000068c400340034c310000000f594200000038e41800001ca410200000001e5200000000794810bc07ad251000001882882000007358410000000059c4112d37b586100004dea4984000009bd83100000000000006c0000000001100008390412200939470800000008c149540004986080d20000939894c80034e40802d00106186004128c1c8280b14a3069c8024937a86208000001372d015cd379c620800000000000004009bcc310400026f71441000004dec3058f0008390402200020e5100a70012720a0048004a302000000128c0a0000004a2e280b100128b4806c8004a2e281d1025182d07000004a307ac0000009bc207cc09460d3801000137ad015cc004a2e401114de720c41000004a2d380f200128b5605b4004dcd60000026f51c40000004a2d384f200128b9014440002505a570000000000648004da7200930013720a02cc004dec1818f026f4144000008b54720011001272ca0048004a2b3840000136a8e03cc004a2d5856d4a3069c8100009b54410093026d51c403cc004a2d505520251835615b4072d051004b0000894200000002471043200008944014400022510400000091c200c8000247100520000005c19740001c31000e0000728832380002260801101a9308200000001e41042f01ee69020000000205180100000814610c000020b29090000062041130061cc508000460f720a40000049a9280b200126102024800498808112000d494200b528c1ea2040001ea4a0e143d373589100000000000004bd37358a10000000093dcb73d37358b1004b4a2a3982000128a4e5080004dac488204b0004a305055000128c1214c128c1e930400025183d4100136b169284004dcc59841000000000000d100127b9ab5c9373167104004dcc5a041001373162080134dcd62c4113528c1ea2900000000000012c0002306b1b04dcc5182000009460f280114d48388203cca4a0e208009025183cc000128c1ea280004dcd6082004c09460f520004d894082044c09a4c5104c94dcc3082033009460f4a0004d8a4082044c09a8c5104aa4dac288202b0a4a0e2080074d892906200009b98a2088e026d624a423409b98b1806e0251820c10c00049cd5054d4dcc5a840000004a306b1914a3079cc004534948310009001362c601b136b169188004dcd62c601b80049e628c72001183d284bc004a06290d0026c5904022c09b96a18800025179cc31c534948310069001283cc00480020e310068000083c601c000020f2008f4d2520c4000136b16910000026e6284000009a90610000001183128444004a0e300d00013730c0330004dab49c00001183ca423c09a8c41008a001373080238004a3028011026d494822cc004dca3084e000094080248000250300d000126b16004800000628000000001ca129c000007308c7000062d0742c0001883108c00006b0e63b00001ac20c6d00006a4821340001a9394ad000d208200000001cc4a12c00005982002c0001451800a0000514610a80001662000b0000598810ac003507290ed00006a0821340039283110e00105a90654000022f4a11100007a90633c0001872000c000061c810b00001c92000e000d414400000039282910e00007b4c52bc0020a3104280000734c52b8003d4208000000072420001059cc518400022c524621c407ad4920c6f316a4944002c082cc5104504168398a142c004588080314107314200400045ee5254e0189314410a400312831509316a498a23280041ee398cf0188394203b000022e6258e00105a4c54c000022e418d100008358b640001ca308065001162d060000049ab2097200126a440124004586104510000924200c809356a20800024d588200c914a0e608011001283d6a5bc06a8e61042a000d524e64a8d62d47308eb02307a5073c006a5060810d0011628e654400024f49cf2027183d4100138c1e608000024d4a0e10000002506ac00026e62c605cc004e3048400000e51c621380028e618800000f51c6213c00020f4010f0000820e03c00002503100000138188024c09bd460800002717982034409a92208133026f5082013c09c4c5080b301262882032409356820800024d4a0410c80002504a13000008c10044400458b3017100126ac820000049a9104320000941204c000024940112001273520000072d071880000138c18b5c40731271884c39ac5a0e3430e6b16938d2b001372c83000004e302909100126ad07000004a304a1114d4941820001372906180ce49ac59cc432c004a3062d904e0e4102024d38c1c90812e4e307202044528b1250801201ca41c6213800396a41d4b001269cc20000729271884e4a2a4942000116b125080ad4a2d524205340731271800000138398b74009b9831004c0013524404cc09358b4a00000138a4a04cc004e3078400024f69cc03bc09c60f30400024f6984013d383dc4080004dc62902033809c60908000025152420000004e0f310004e3071820338e6b0e51800339ac59c83230004e30080000000941e00000945a9314ad0013898a134c004e26284003ce620c4031cf735671816f025149420000004dcc28c0000128b4c52c8004a2a485520011624a00000049ed51c000011624a31a40045cd605b1024f69cc031c0935872880000009a84014c004e30500003d68390620000031271884c00008c1204c000022940111001383d4054007b9ab3816f001372d4852c0002504011200126ace05c800027050150001372d4052c0049ab41d7200009a90044c004dcc5240000128a4204c808b1490815100126b0e06480049ea0815200009c600000093dab300cb00137b9605cc000270781f0000082c8004000022c20011000c3082000000000a49d2a000d2882000000020610010000089c6004408b5671840041ca308200c127b1040803200126208004936a9251840000138b4e13cc00498a41800024f620800000941ec2019000009c4a31cc004e0d288b00250728401493735251840000128b8831c809314839800024c5a88022c004e2d384004da93146100137b5251846f00138a4a32c537b526284cf00009c5273cc004e2b485730013835264c00941ca300d20271734e10000941ca3000000138352634c09b9aa48553026d49ca1000004a2e41cf2498b51c20001383da92843049ec41c803bc004dab4852b024c5a90042d27b1482014f022b524e50000049ec414b200008bd697c400024f6253200007b54953c00020c501900000834c52c00000107b5f000008b90744400022e62d9100009314054800024e41cf200009398b5c8004da9280130000734c5000079482080af00007b949000004143081500209208204c0004589280114d2838c41000004ded30c6f4d2838c4004d371ca41880000137b5473bd33948310013358b38c20034004a2f5255101cc5a4e04ac004ded5856f4d8b49c6200007b56a3854b00127b5615c925188310400000f51c610bc0001ec5018f00008b140544f6ace30816f4dcb38c400000002516b0004da7188206cc09b0e51899335671882012d28c168205124ce620c4021c004e0b205734d4938c4054c004a0a301504d2730c40325339483100b300128c0c424809460e60400026c49c6213009b0e5188b301ab51c6052c0029041008a000a41840320d62ce30800c02517a8c05453730e3081934da73106231c09b8e5188a70013724a24cc09b987189930251624a04c8073127288a7398941c40431361ca4188a70013730a31b809bce6188c700137a8c254c09b127189334dea41c620000945aa3015101ed51cc231cf6a9071010d000a4984032528c168080000268390621a009b4e6189b300128c1ab6c133988310003026e49c62000004a0f50150001283da16c009bda7080ef01ab41c2043536290718800026d51c626cc0002505015000126ad4052c00024a4011200128bd4054537a9071015302517b4206c409460f081f0025182c205c8092cc41040000105a0810c00002305817100008c180640099c831000002693946200007b54730c6a4d8729062000062ce5180ab00126a8c004937a4e31012f000c5a4e04ac09bd4718800000c49ca31a4000000000a74dee38c4000000460e601d04dec38c4063d362ce3100000251834206c4093dcd081ae00128c1c174137b9871880000138316064009460b081714dcc59c6064c0000000003100008316064000022c581714dee61c6000137b0e31004f001382c205cc000270785f000106ac206c00045892885100127b420048004ded081b300137b8200000001cc398ec3907314200000001cd399ae01072882011c0001ed4190d00007b4831bc0001ee41c00001038c203c0004104081100010308203400001ed2084f000083d28000004504081110011494204c40044e3080f10000838a31c0062c820800000005102002800358718867000f3102033c0039a8208880000720e52b80039040800e01e839820000003da9419af000073483234003dc941d0e0000594800000001652042b018b3082000000390608000000d3948000007b9273140000e6288201180001cc41d0c000f49ca43bc0024e5080000010520c54400024e4080000010520a44400001ed394af000f724621a4003dc93980041ea49c620000044c3080714507314203c400456931531000083906340003d230800f01ac388200000031660800000007b1274b00001ec314af00008b9695b80041493993000008b9073c40001a91042d001051c20000003d262000001cd414400000001ca1042e000040c400200001041000800005986212c0001662908b01ac208200000001c72908e016831020000003d040800f01cd398620000039a7314ae000f58c201bc07acc4080cf000e5a9073ac0001cd5a96d000d514400280030c410000000e28820038003cc20800f000e28c200000038a310000000062441130003d8208000001068c200000041a208000001170c2000007b90618800000f720c52bc00418308070020c3102034000390510008000f62d284300001ee62d8e000e5944002c004123080100011510200000045440801101cd38820000083d28314000011520624440045c6180d1000f494812140041a610000000f624c433c003d472908a01ee520a400000020d62950000f624610b00041a910000000f624c44bc00020d314cd01ee41ca42a00034e51000501c83902003800390610000020f5a4c500000022e6ad7100106a8810b400022e5214e000d51c200000038e408000020d5a440000f625061852f00007b98b5bc0831261800c000f720611b80001cd41d0d0000834c433407b90729088000d390400100039070800e001151c20000003d2618000000082460040003d881886800106a4621a4000209394b0000e59c200000734e510000000b5104000006b0c41000001cd208200000001e72908f0000006950880734c20800000106a0621a00001ec41d0f0000620410b000408208010000f734c5000081482080b00000041aa6c00049aa3955200008bd695bc0024c50802900115a080044004dc8208933d262882029809460a49c004ce61882019d349cc2081334d8a30c41129362d4618573026a39862128004a30735b1026e6ac615b4004dcd41d0d0251838a42b8004a2e4a12e026b418621a009bd261886900137a4a213c0024e5100a7316a30c2002c099862080534dee30820138002d052088500007a44013d341862080004ca4188202cd33106208086026730c4019c941cc208027000c59061230e5a0820804b3d89288201300946092840000128c08100128c1492800000137b0a32cd37b14618553016a31060229331062080134de620c4123cc518a3080aa4a0c494204c0e62d461818e026d6286154d3734c3100134dee6a8c13353728c31044a4d8a314612a809bd862884f001182c805c13718a3104ae000b5106022809bd850819301ec28c201bd379cc3100004dea30c400000928e510400000b414810ac00022f2008f000c498a2130004a0f284b000128c18b5c8f6a8e20804d026f6a86154d28c147284004de939862001372883104934d4620c400000041aa1846d4dc628c402b809bca30806f02518288004409460e28400026f3146229809b8c41884e026e5106153809b96620d7300105a8831c0003145180aa00118388100009bdac0802c4d8b31060230004dee62d8e00127b4a12b409986208026001368c201b4004a2b2017200128b0a06453728c418800025182c80248004dcd5a9730012834a12b4004a305a9720251830a02c400460d2048d4dea30c4004c004a3062991000c59060230003165180ab001372c805cc004dec280b341cd51c20740000000000ee4d0730c410013418a3104a80012794200c8000250280b04dc730c400000941aa380f202506a8e0548004da710400000c51cc03b00031493012a02517b12064409460d41c0000137b58a63528c16820170026f6a4414cc09b96a1842b4dee5986212d37b8c3100134d4620c410013728c31040002518310700135a8c41884b4dec5986064c09bdcd5816d026f6a82053d3734c3100024dcb518605cc09bdc93012e0251838817400002301807100008c08024009ad062084b001183880240f49cc3104693d8a30c41130003147304ec000c524c14a80049893013200008bd063440049aa3815200115a0810ad3720c40803325073082008809bd2730533000094528001341cc31006800128c1273c809a8e6188674d661882000128c187284314d8a30c4100128c169080314dcd4186200009b12618869354730c2019cd5a8c30816d4a3051c203c4d5a8e6080eb4dab30c41089362d461855302518388074137b1661859300128c18a000004daa399534a303942029d37b4c3104224dcd30c41089372d46185734dcd50c201b4004a307b5b24dee4982033c004dcd380ee0011834e03c4004a0f605904dee6982033c08c1aa380f100128b8a424800460e4011049ac4944100000022f7319100093144111800022f4813100008bd605bc004a2f60591026f724c14b8004a2e58572024a28c410000002305015100008c1605c00041ee52400001150c2054408a48208131000083c621400924a20813200008bc821440928a308152000b41480214003d261000f4de93082013d28c1ec28400026f4984013c09b54610000025182d2800000460c5a951026f4984113c004a29281310251824a4000004de5080b34d8b31441000004da718473026c31441000004a304813100128c1204c009ad061040000128c1004400945cb401d2026c4984164c004a2e4011200128c1800013628e6104000189418204313728c4104004d6a3984100005a5060812b4dca4184100137a9261040000136a8e054c004dec481330012624a10b009bd8610400001162d406440028e61846600115a0810c40002515817200009458064408c1ea41c00001269ca03c809354508152000e5a0a02b9371882080004dec3082013d359882081734d893082064c09b12610193024d394610000928e518552000b520a0428000230380f100008c100441362d46101530000000000280041a718010022e5a0800440049e92801200008ad0600000026d380f3000f720822200001e8394af020f724e60000044e4080f100107a48222400022d52531000f4182000005a0820800000004944002404106208000000001480000000006204860000018a2298000000080000000728621380001eb2084f0000728c4238002ce51842b000d498410b40031062084800007ac6213c00022d28851000d625060000039462842e000e518a2128000229204310000928a10c8000000d616a00000418264009460718000024c4102000009460f5a96f01c8398a000000024d59cf20000931635b008c1ee3100000008b9685b800348310000016520c2000000000940d090000598611ac00000b5114b0000729054280001ac290ac000061c621b00000019394a01cd618200000001eb498cf00007ad0542c0039a5080ae0000039435380001c608000000c2902000000020810430000082040040004dee2008e00137b4806bc004ded6058f0011624c0000000011725d1016a4a020000000124100490000514601a80001ea4952a0000734a42b40001451004a000003544534004169100000010594402c0004d882049300136a4a12cc09460f08000025183d8a00000024f4992f00136a4a04cc004a306ad7200008244004007b9ac080000000006563280001830800000008248004000358610000000e69c6000000000938ce90000025044240028c4080ca0000828831c000020a41cf0000c590400000001e920c6f000d50c200000001a410000000e59420000003d86100000000798800000001ec0800f000f71420000003dc5100000000006a11b000000174422000f7182000000020b398d001ac5942000006b16510000000941c2000004906208000000d48c200000001cd1886d00007b4822340045a50800000007a080000073585100000000620832300001461044a000051441128000188310cc000062d073b00001a941509000062ca42ac00018b1042c014628c2000000394808000000f5a4400000518a2080000000818200c000418410090000f5a420000003d66080cf000059c4012c000227080110000710600000001a920c8d0000728a42b8002ce608000016629020000000230398f0000094106348000230398d1026f720410000945c8280b1001372c205cc09460d380000251839000000945ab3816d026f5a8205cc09bdcd081af00128b960744004a2d50152026f72040000000251384f200137b9a16bc004a2e585d100126b16000007ad4938000000070c400000001c31042e000079060000000205080100000790610bc000205200000000814810c0004a2f3000000128bca0001373582080334dcc5082053128c1e920c004cc52082024c6290620802300136208224d28c1ea28c0000128b5214c809460f1800f00128b941544004a0e6b192026c5188200009b5892088d026e628c4238004a2f6ad71001362c8022c002926104c9000093d473c8093946080000000798a00000001e62842f014941c2000000000b38ceb000062c621300020a410428000e288200000001ea414af000e4a0c54380001661842b000f524e54bc00020e41cf0000f514200000001c92042e00006b1074300020c5184000009394410a40020c518846000f524c54bc00020b394b00000724a31b80001a810000000f524c44bc0629050810a0000941284480024c20804900138c14100009c60f30000026e2906000000458b4197102518290144400000000132024d62d27000e6b1671884e39ac59ca32ad3718a4180ce027183dc17c527b5260812f4a30498204c0e6b167180000000944c58c80049a7308c702518282000127b4e60802700009c148540004a30314b000127b54753528b525080004a2d4982032400023062d71000f7358163c0039230800000007a8c31bc003d440800000105942000000392510000001059c2000000022d41cf1000f518400000001891042c00000069418c0030620800000007a48003c00020a2001000007a4a31bc0001cb41cee000089c80044003d251000000008ac610c40041461000000008ac60045172ce3080114ded4942004c004a2b20c72026d49461000000270498d3025159c831c9283d882009000128ad073c8004e2e6ad734dcd5a4a1000004a2e62d72025073106000004a0e6295200000000074c004e2b384f300009458b00009b5692857300009c0a22c0000270499300000000008cc00022e1885100009bca424c0001cc49d2c000073062138003d471800000094104022400022f28c71358b38c20000000230290b0026d51c620013725071880000128c0c5000093daa300004a306208100009b54718953001383981640004dcc49cee4a3041020001379ca3100af00008c12844409bd47189534ded38c206cc004168208500000939a00000001cc20c6e0008310202180020e30806800093942029c00020928010000d38c200340020c30806800083902022000414508000000d394200000040e4080f00000730c52b80039a818868000f724822240041420800000007b5284b40040a2080b0000f48c20000004144080100011594200000001862000000008354853400020d398d000083082012007350408000000b514200000039052000001ac3904000000018908000000b514400000000e6080000000410410a000000830cc80000020e43a0001ca408000000f2882003c041ca408000000b41820000049882080000000004b9328003d0408008000058c4002c00016820c8b000b28c400000001862908c000e28c20038003cc40800f000060c200300001c510000001049020024004123080000189310200000034e5100070000835274b40041a5100b0000089c200c40045c6100d10010290200400001cb2088e01ee41020000003dca41d0a000d51c4002800020908030001069c403c00039051000000007b0e63bc00022a0801100008b0e634406a8e40800001ee4142000006b0c208000000e28c202b80038820804e00008a0200440001c620c6e00007184000007b8e4080000000518410a80001e618000000081c800000044a208011025182c810013518620804a4d6a30c205cc941cc208028000c514612a8c5a8c3080004dee61820639372cc40817300093144011934a0e6101134a305208000137ad061886800128c1cd00009bd2710533026f6286164d37b4c3100134dc83986200009b9a71044d4a3051c2004009bd861884c4a3051c200440628c31004c3d8b518605bd3728c3100134dea31462000004ded6299300136a82054c09a4c518869026c3146213107b547081f04a0d51c206c809a8e618400026a30c41128004daa1846d00000000064d37b14618800025183527000004dcd5a96d4dee5186253c004a0d50152026f28c202cc0941aa081b200128b9605c8004a2f284b1024728c41000002d0520848026e418621a1341cc3100674d28398404cc004daa398cd00083904021cc5a8c30800c4dca30c4053937acc30816f00137b54100128c18728400026d398623cc09b546188004a3051c205440000000006700128ad2844809b4e6188004dcd5986200137b8c30806e000a20c2019000292308069316a30820000004a2928531001369c613cc0049892884900133082014d3628c51040002517a4a02c535a8c410400025172080248004dc80811300137a4204cc004dc8204934a307a4a000009b1261040000128bd204c409460b4000000128c1600000002492840000128c16a544062cc20802b00128ad00448e5a8c20802b00128c18a548062cc20802c00128b1204c40031683010c001372d005cc00025028cb04dec5184064c09acc410400001272d0044809b546101534a307a4a100009bd861004f026b310405cc004a2f48531026e598405cc002d0520485001051c610c000022b204314d8b30820000004a30504300000945615c8000251605910008308200000001a61884d000e69c6219c0040c4080d0000f720621a000020c4a110001130c20344001cc30806700073102021800001172dd1001049020040004545080000000824810c000020d52550000d310200000030a310000000d310600000038e52000000083982000000000930cc90000831052c000020c20850000083062140004e51584000000005d036800000070b2300000042f52c09460f3980001a4188200000000000016e0013731214b800024d518d202517a080000004dcc5856e0000006505500030c50800000007286003800000b48d2b01c839820000003dcd080004a305082012800026e208534a3051020228094609398004a3061c810000001ac41ced00007b9494bc00020b5194b00007b8c53380001661806b0000039655b800001182e11025183080000000251284b100137358163800458820000000004a0b84809316a480000000041876400001641800b0000006a448c003dc718000000e590200000001890800c000d60c200000001ee5a96e016a48c2000005148308000000f58c2003c00310608000000002903428049482080000000831473c0003104100080000734410b800020c5a16c016730c200000001e82908f0000824c52c0003945080ae000051840128003d66100cf000059c601ac0001881000c026f5944100000026f72dcf026f510410000945a7200920251835605b4004a2e58171026f5a040000000250731d039682882012c0045aa2800001cd60c200000001e41000f0000006aa328000001718d9000083d8b63c00022f6adaf025183d2700000022f28caf001283cc000000460e6b19100137354153409460828430000093cc31c80045a9280000000049ca74809358b50000000b3882000000018728c6c00006a0c31b40001c93908e000059cc52ac0030e2080000000724c31b800000b080000000514400000001cd4a12d0000724600000039220800000105a8e554000022f41cf1000093daa6bc0525020800049ed3082013c004a303000000137286200000027072d730000940c434009460a485304e29314204cce69ca41884e027181881244004dcc28cae00128a9210000002715255102718282000009454928400024f69cc231c09bdca1885300006a0810b40001ea2000f000b3082000000020b20430000061c6003000020b1843000008a08004400022c20431000082c600400001871800000006a080034002c82080000000510600280001aa1884d0000720200000001e61042f00007a4c31bc0001a72000d0000608200000001c41800e000089c810c40041460800000008284004000022d398d102507b08024009bdab4852b00138bdab6c4004a0c418000000000005cc000250628000013839aa54c0941ec401104ded5a4a1000004a2f62d7200138bdab5cc004a0f628004ded524a12a8004e2d48531001383daa6c0004a0f6299000000000084800022e398d100008b96a54400026f4a11300009bdac64c08394610000000001020000001ca41042700008a4a10000048c2080320009414402a0002925100aa4dcc59c6164c09ace41857300105a0831c0082d0408000000c49ca329c000000001114a306a08100009bce6188d3026c49c6200009bda71880000006a4621340024c5080a60009410202240001a730c6d00007a5052bc0030c408000000940c2000000014620c6a0008310200000039030800e000f4902003c0001c830c6e0000829052c000020d5a9700000618810b00030e50800001ac38c200000001e920000000d20820034051ca3080000000510600000001a52000d000069c821340030c41800000006a8c533400358608000000e41ca43b8003c830800f00008a8e52c400022c5253101cd38c200000001e828c6f000f4142000000020d6298d001049820000000209184300000718a00000001c62842e000079ca00000001e72842f01cd394200000734c308000000079c410bc0001e728c6f0000820610c000020831090000083ce63bc00022820400460d51c206c537a926188004cc518820298004dec28c6f4a3051c81001372d461880000137b4a12b400460e205d000128c0a02c4004a3020092026b3106212c0000000014f01cb418831a009b8c418893000000000218000000000f2026730c4119d28c1aa081524de730c4004ce5a8c31004b001369c41134f628c31004c026e5986212d3734c310400026f68c201b537b4c310400025183ca17c0e5a08308068000a398401280028e61806739641882012c09b126188000013720821393728c3100004dcb30c205cc004a2c4a1314dca41862000004ded6058d00137b54153c00022f4190f000f624c000000460f5240000137a4a12cc09bd861044f0000000000a800498928012026a398410000031693012b0013308200cc004a2f60191000094600000004dee680004dcb308205cc0049cb414ae000e388200000018a408085000e38c200380041220800000007a08213c0044a208051000f40c2003c00018920c8c0000624c53300038e508000014940c200000001671042b000002d0542c000125104290000004d58680001eb394af000f59cc212c00024e2885200009bcc214d28c1e7184004a307a02000128c1ec08000026c5a920000004a2c2049100136b161634004a2b1847200009410644000001160d910000045a76c400018b08000000002d0342c0618a4080000000694200000001eb1000f4a3039020000004dac204334a2a38c2054528b4e4081b1000003103430062d490800000007244113807358b080004a307a42000128c1ed08000024d4942000009b58b50000000004a2c8c800016308000000071c2000000206208000000e698400000001cb0800e0000005c58ac000001728220000005c8450002cc508000018b510200000000117adf100006a4a42b40001ca314ce0000028e33a800394308000000f58c2000000418408000000f58820000004182080000000729264a80001ac314cc000062020000073584080004dea48820000000011729d100137882000137b8a3104000000945014440035260800000128c14100009460f3842f001359c621cd3525020811300136a4a2134000183100000000714800000001870800c00006a06000000020b414b000006a0600340039260800000005986002c0001ac1884d0000735284380035020800000006a02000000020e398d000008bd8a63d37b9420804f00138bd41544004586284a600008b9ac6c400024e6b19200009c5cc64c003dcd51d4d00128b4c56c4003dcd30cce026f7282000000020b39090000b28c200000001892908c000002d4852c0001c820c6e0000828c42400001c41842e0000039ab6b800020a18010001159c60000004a2b41d11027159c610000000000021302716a4a1000000000002320000838621c000020e398f000008396a5c000001183a11000093ca42c800024f4a132000093dac6c8004988200000000724e52b809ad07185734ded59c616cc00000000171000d51cc331c00025152551018b310200000001cd20c6e00005942002c0001ed398cf00072082011c00414408000000069c8000000022d5a95100007208000000292408000000082820040073505080000000620621300020a3080000000594831ac00012310000000048c410a400396308000000071c831b80001ee20c6f000f4a0c543c05a0a208000000078c2003c0001aa1886d000f2882013c0001070800001cd3102000000000a4150a000000694b640001c518000000628c2019400020a208504a306a8200000000000014e020d51c200000941aa0815200137348123409acc4188003d851882013137b586188000012288200c8004a3049c004dcd30c40000002d06208860012835416c8004a0d505524dee6982033537b526188000000000000cc09b546105534dee3082000137a8c2080003d8a308200b137350610400000c498a21253734c410400026f314412cc0034c3080000000614831b00001640800b000f28c202bc0040a208050000039420000003d0208000010718820000004082080500149288200000031240800000007b1284bc000009390e900008b5273c528c1e820400025179c60000092d49400000000029244a800018408000000072840038069cc50800000009b986638000251398d24a3038c2000000026e69cf3026d62c8000000000185695024c5a86000006b16a0800000128c02000000026e5194e00000000034c0028830800000006a8200340000017046c000e690200000001840800c01ac590200000001880800c000e694400000001661044b0000830200400001ac1042d00007ad4752c093968280004de41882000128c1a720000026d5104124d37aca3104004ded60820000003d640800000008bdab5c400022f49d2f0013735214b809b9ac580000000690600000001ac4a10d000061c400000001ed5214d000d40c200000001ea3108f000061c610b000020f20c700000935263480002705211300126b1274b400027072dd000008b1052c400016610000000f518200000001ea1000f0000004b888c0945eb41d1100138292634c09c5ed384f3024e620800000001c82000e00009414854009b8e518800026720c41001362ce31040000009c16184c000229284310000000001a8004168200000000928c2000004ce3100530000000005c80020a40808500005946002c003d220800000082882012000020a204300006208201180001841800c0008288200000018a40800000007a8831bc0001e81884f0010288200400001e92084f0000720400000001e9180000000824c42400030c310000000d39040000003165100000000490410a40001e81800f0000004b81700001e71000f0000004d50880001ca20c6e0000514400280000000004c00128c0a400132906208093026f31462000000000000903cc51882029809b9aa1846d026931462000f624a308069001330c4014c09ad061880000000000004c004de9288b3026a3986200009a0c418868000c498a229937b4c310000000000000338004a304a000026e4184100009bd26104004ded3082000137acc20816f026f3144100137a8c510400000c498a1298f624c5080a60012735800000000c508000000520c20190003c820804f00094082000004a08208000000930820000002d0408000000060c400300001aa398ed00007148003800022d208510000939473c800026f59cf300008310634000000088d6c00136b1615b400025120c720000049e97c8002ca4080000000035655b40001871044c000082c200400001e9398cf000c58c200000039a5080000000820200400029280800000007b96a53c0001cd5252e00000000074400000000024022d51c800000001a91000d0000005ca34400000000073000083d8b5c0004da92893300136208244c0000128321200006a0a31b40001871000c0000839695b933148310053024d62ce00011731250812e0271818a12c00001ea1800f00005082000000308208000000081c600400001a7080000000005d018c00020a1043000128bd8b64409c5ed48531000079c80000004d641849300135a0e144c00354730c6a000d38820000002482080000000510610a8000168314cb0010694200000001c52042e000072082138051c8208000000060c410b000020608010000e414600000001ea1042f0000698831b4003cc3080cf0000794410bc00020c41cf0000e20820038003c820800f001283ca17c009bd861880000128c0a42c4e29062080ae00128c0a424937986208000026f69c4113409bdaa1846d001372c8324c09b547104f300128c1cd74009bdcd080000000924a200009b0c5188000000828e42400001e9314af00128c10700009b4e6104004dec59841000004dc82051300008c1e0000001c6208000000a388200000001a628c6d000f40c200000001c730c6e0010490200000001e8180000000825052c0000185200000000005d186800001282a120000031445300039a6080000000006a845000014908000000c4102000006b163080004a306ace05b400024f72d720000945214c80002515055100128c1e000000460f7000000007a8810bc00022d62d71000b20c200000001e61000f0000830c52c00002706a9b000009c5ab5cc0001a83108d0000724821380001c91000e00008b12634409bda7189b30000698800340001c83908e016a28c200000039020800000007a4e52bc0001c81800e000059ca422c003d260800000007a4810bc00016620c6b016828c2000000020b20850000d390600000624c3080000000620a42300001eb2908f01ac28c200000001280800000007b86213ce31062080864dc6188200000001e91000f4d8b4984100000000000130026b310415cc09b966105734d8b308205cd3628c2080004d6a3082000000023041cf100128c18b0000000000002200007ad073bc0001c71884e000071c400000001e83908f0000614810b00001aa290ad000093946348004dac4852d000004a2b8c928c1a6080cd4a3068c201b4071cc51000000006a04113400000d4912d00005a82000000000a4110a0000029254a8062d4308000000a3082000000001183211000093d4753ca4a0e208000000004a2d8c80001a80800d0013730a364c09bdca1886a00005882000009b5692840000007a8e423c0002304a13000008b0a2144000250785f0000b394200000001451042a00007a4e423c0001c82042e000a288200000028e508000000061862130003d84080000000624a42b00001a30800d00007902003c04a0e208000000b510200000001661000b0000710410b8000000000b03ca41882023c004dcb4197301ec498a31a4000000001314dec51841001372d461040001ec498a1298004a307b5f04dcd308200000020a40800001282902000000014310000000050c410a80038e308000000f4102000000016418000001030c203400001a620000000a38c200000001c7200000000690600340001cb314ce0000490400240000094150900008b52634400000b5154b0000041a86c13735820804c0013728c254c00024f30ccf001359c623cc000188398cc0000724200380001ea0800f01ed398621340001c91800e000f494200000001ea2084f000082d06341339483100004d2838c400000000000004d026f39862000003127288a7000073462138001ca208047000b31020000000165180000000690610b40001e81000f000c594200000001e83108f000a48c20000000001350940000004d4b6400020720430026e59862000000000001910000000003c409b8c4188004d8a4984100135a90610400000b41881218004dcb418ce00137b12633c0000127b1f2000820c200000028c508000000728820000041c8308000000071cc4238001ca408085000072d0743800016720c6b025183d69000004dcd38c0000009b9a76b80001ee51d4e00006982000000358510000000920c2000000358408000000b52420000000010725d04dea20c4100137b483104000000941694c800000170695000e49020000000187080000000828610c000025120c9100009c1aa54c0001ea394af000d51cc231c0002516b1b10000734e63b40001a72042d0000830e63400001a73108d0000798810bc0001a720c6d0000710200380001e50800f000071ca31b80734e4080000000690200340001a5200000000005d02500001e51842f0000818610c0000001a509400007a46213c0000000011200008c0831c400186208000000720c20000002d030800000000066ac440039ac0800002518308100000000e5154e000003d665bc0000000011300c520c400000002306b191000002d0442c0031050800000007a8610bc0001ea398cf022e624a00000030c308000000e40c200000001e91800f000931020000000207200100000824200400001e81042f000082cc52c000020b4a110000061c6213000018820c6c00000000054c09bcc5188b300137b12664c09b8c410400000004a0d848001c82080000009290200000001641842b0000004d4368000010689b0001373504000004a2c20592000a29020000004da9288b300006a0610b4004dca1886a001372c835cc00018608000000094507444000251314000000941484480028c40800000007a0810bc000144100000000720a31b800312608000000930c2000006b0c308000000058c400000001631042b0000694810b40001c620000000070c200380002070801001ac31020000000001ac094000079c6213c002d43080000000004d53440001c82908e026831062000000249284320000828e52c0083547180000000614200300945e820400025179c61000000000d6b0a000002d244ac002ce308000026f69c41000004a2a41cf2000004deb7cc0035050800000008c18b6400001a71800d000e414200000001e62000f00007a86213c0001a81000d4a3051c20000004da7104f30000000003bcc5a8c20802a00008ad052c40001c62000e0000045ec7c40001e81842f000000622c8c00026e6a5ae00128c1ac0000000106a5b000008316a54000018720c6c000071c8003806b0e4080000000618a31b00001651842b0000618200300001ec5254f018b28c200000001c61800000008c1cd74000000000152024f624a0000000001742d900e629020000000208204300000698810b400000b4992b4a307a0800000000107a9f000006142000000027152533000e49420000062cc3080000000610600000001e51000f0000694400000001e51800f0000000004cc0000000002600007a4c423c0002507b5f00128288200000001c718000000620c20190041ca20800000000011ac8c0000019116c00128a8615440038e61042e020c49860000004dca308d3000002d254ac000271785f10000031695b000000d6298d000928c200000001441000a00007a42003c000188314ac0000720c52b80001ca398ce0000724831b800000a4992a4dc41882024c004daa185530000000006c40002282043100000000033c000230735b10008208200000002082001000006a4831b40041893043000009bd8963c004a3052400000c5a8200000034e61884d0013898a12cc0001c93108e000d390200000001861800c000061ca42300001841842c000d61420000003164080000000714410b9379462080b3001372d0644c000207184300000941274c000000508000000003dc573c000010719d04a3079c60000004a2d205b10000031244b00001a90800d001372d0144c0000000002500116a8e10c40049cb404320000005ce2440030e30800000006942003400023029091000d38c200000028a308000000069ca31b40001c71000e00006a4c52b40001a92908d00007ace633c0001c91042e000048820000000000000f300007a4410bc0000000002c001069c610c00045c82043100127a4a10c8000000001b20000000007c000023041d10000d62c200000000107a1f00000045c674400000c5996c00136a8e13cc000251735d10000724610b8003d2408000000069c400340001c81000e0000618831b00001c9398ce00007a9073bc0001ea2908f0000940a31c80000000002b000620c200000024a20800000006984000000016808000000003da86bc003504080000000944c53440001e82000f0000510410a80001861800000006a0621340001a41042d00007a8c52bc0001c91884e022e5a08000003148308000000079c8003c00024f735d2000e41020000000165080000000720600000028e408000000071420038000206180100000728c52b8002d0620c684a304986100000026f72d730000031254b000000b5194b0000624e63b00001a71884d0000598410ac0001eb0800f00009456a5c400025073192000059c200000001651000b000b414200000001841000000007982003c0001851800c000079c2003c0001c41000e00009418a548004a305a800000079c610bc000010715d0000003d8763c000271731d10000004d418c00020c525300000720c42380001861000c000069c400000001871042c0000720621380002305a9510000000002980001c62042e0000718410b8000164100000000698600000001a941ced00006a0a42340001c9314ae000069c200340001a8314ad00000314753000312628c690000000005440001e72042f0000614600000001eb314af00009b98634c0000107a5f00000598200000001e61842f00137b1264cc0002517b9f1000004a2e8c80001c71042e0000049c774800000c5154c01cb4144112c00024a308520000720200380000118361100007a02003c00026f20c7300000000023c00020618850000072928438002cc30800000006a0831b40001a518000026e4186200009bd2618800000071c810b80000117a5f1000b3902000000016510000000069ca4234000000001d2000620820000000010729d000009bdcd6cc0001eb5252f0000941ab6c00001e91842f000071820038000001356590000714610b800024c288520008388200000001a60800d000089c821440000117a9f10000920a21480001a9398cd000c390200000001a7180000000414200000001e71800f0000614400000001ca2908e000071c600380001c61000e00e6208200000001641000b000003dc973c0000127a9f200007282003800024d51cf2000003d8863c000250310920000590200000001cb4a12e00006a0410b400000d61d8d0000035665b4000251525320000724a42380002507b5b200008ac8214400020a188500000694410b400000198a950000000006b800000a0800000007ad2843c0001aa41d0d0000590410ac00000d5154d0000005ce16400000e61d8e0000031465300028c30800000009b9a94cc00026e51cf3000050c200000001861842c00006984003403988308000000071c610b80001c70800e010730820000000251290b10000610410b00000138321300000000031c09460f62c0000009456a548000186100000000714400380001841000c00003102000000001382a130000039665b80000000004e0000049eb7c80001851000c00008c16a5c000000e6a1ae0000944c52c8000208208500000714600380001a61042d00004982000000000d5194d0000729073b80001a61800d00009418a6400001a51800d00009b58424c00026f6a9af00009bd894cc000001352230000408200000001851842c000051c2000000000c59d6c000004e2d8cc0001651042b000003dc673c09460f41c000000041eb7c0001462080000107208200000000000018e0000945cd6c800020b20c7000006944003400001071dd00000045c87440002506ad720000720610b800000b51d4b0000690400340002514a1310000614410b000025141cf200009bdaa54c00026d58c73000004dea7cc000012725d2000004de97cc00001393a530000004d5a280001460800000000182000000025049cf2000069c610b40001c81042e00008a082144000249288520000045a36c40001450800000007986003c00022b20c71000082d073c00001440800000009b988638039862080000000698610b400001072dd00000039675b8000012691b200008b0a31c4000002080000000694610b400024d30c720000930a31c800020a398d0000520c2000000000174223000004e0d84c0000a4080000000718610b800022c49cf1000049020000000001a522300c51882000000001171dd1000000611a5800000d5a16d0000006ae164000001ac223000040c2000000010408000000004e2b8cc0000019ab0a00008a4a2144000013932530000049c874800012308000000038c20000000000001f10000494200000001c61800e000003da96bc0000e20800000008ad0634400000c5a16c0000035675b40001a71042d000004e0b84c000001a568a0000004d53280398a2080000000618410b00000e40800000009b9675b80000138b233000004e4d94c000009080000000944a424800026e62113000093126348000007080000000041ec7c000026e59cf30000006b1a280002517b9d20000006a1a5400000d6218d0000006b132800000f6a9af00009452844800000e6218e0000945ac64800025162d9100009458b5c800000f729cf00000202000000000e6258e0007308200000000138ba330000005d1344000001a54d10000039a96b8000001744ca00c5208200000000830800000000069596400000d6258d000030c20000000001a54ca000004e4f94c02906208000000003dcb73c000001746590000005d1a2800000e6a9ae00003082000000000000005000028c200000018a208000000418820000000000000030005208200000000a2080000000006ae24400000000002000000000020000001ac659000000000010000001ac4d10000208200000000620800000000000001c000001a56910000000000180000017469100000000000400000000000

private def entry (i : Nat) : Nat := (dictionary >>> (46*i)) % 70368744177664

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x =>
    if x % 2 = 0 then entry (x % 32 / 2) :: unpack n (x >>> 5)
    else if x % 4 = 1 then entry (x % 16384 / 4) :: unpack n (x >>> 14)
    else (x % 281474976710656 / 4) :: unpack n (x >>> 48)

private def data0 : List Nat :=
  unpack 128 0x1852e8582906e40dd101c238c440000ea203faac12bfa2fe693a2c10b03a098830a9b08a9a238993afe4b0323d688622070482a8800801051100cad0e4449d32a49cd01944032b43911124ca927340651174a9ae889265480ca2040ca50e844d52e8504d03744032943a11ea4ba141340dd11942c0a8f525d081ba2030223508eb264eb012218880c088d42c06993ac04886222008020080219321e0973a03c88100053a201c5a2 ++
  unpack 128 0x10802008558900a44c82422000d220000851000c10009d1001070800268801668801e288000134400b344041944038d440040048c881c10106104c41852ea49cd01944016142f90a84059102003a8809b48a9a238a6ca82681ba200e2221685fa0328800808804200802008a00182030482e8800870400fb4aad60b470d4164131 ++
  unpack 128 0x20704400010a2001c20384126880009b4407081e41b583538f4e390a241a52754bad0304065101c20934400009a200092c18bfba9b8a0d23d88942fecb0520dc81ba2070438a88001604402464402ae423d0d14cb13884059100ab908f42a132c4e21016442c2a6da150996202c88055a82620c293aa4e680ca20156a09885fa4ea939a032880950012a02ad413106149d52734065100ab504c42fd27549cd019444 ++
  unpack 128 0x20f2168843a83aa6aa03c88802108021582838957a114881001144007840030400124400784000092200004510009d100014e880c10008110018910009d10000408800c48807208801e2880009b44032d44070809ba85120d2b07271080b220073a1e0843a03c88002688004a812a001344021080200803488006080c ++
  unpack 113 0x982001c20018207840041c2003820000451000491001c100002a880001a440027440040014e880c10084210040114400304060817510010f08007080e1071a20000491001c103821c2440040013688083c85a2176a0ea9aa80f22

private def key0 : Key := (10,34,[34,18,17,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof0 : Closed key0 :=
  certify_block key0 [] data0 nil_closed (by decide +kernel)

private def data1 : List Nat :=
  unpack 128 0x9c94d1475108a4403e80fa04200c10004910010420002288004e880042000348801e2880080026d1010c029c4a10ea6b29aa80f2260043c1087469d01e4408213512a741bd2e64e2101644bfe85f20de873202c88087f14e1d1014a99273406512ff2216880a23480ca204002c0880fe088184d343894d249c94d1475108a448420180417f52a553415fc50492a444bfabf7a9a0afe282495222 ++
  unpack 128 0xe08024a85f20de80b220013a2000055100aa110b4405019440800581100e2910309a6871219693929a28ea2114881001f407d03040012440000fa03e8004510009d100014e88003ef84000092200039d0f0421d01e4400124400013a20004950be41bd01644009b44001f407d0092a17c837a02c88003e80fa02a8442d101406510058110007d01c52206134d0e2450d ++
  unpack 128 0xaa200006910009d100100053a2038400704000932402865a0908810e0800015440008da1e084e203c88002a8800b00055485f23aa80b22040013688055288180114400304060817510010f08007080e1071a20000491001c103821c24400400136881e1000e10039d0f0421d01e440800922 ++
  unpack 128 0x1344021004010803488006080c1038220021c100075101c2093440000ea20020220100401004200d2203040e08810154440020444ec8803ae8800c488ac5100802008401244004001d2880000010000006c1000e1000c103c20020e1001c10000228800248800e0800 ++
  unpack 128 0x384003040f080070800025409503040210802100451000c1018205d44007840038400254004a81c20009a201004200840114406081751001951000811060220012a006544002044180880420084f08000114400784003040012440041c20009a20059a20013a2 ++
  unpack 42 0x206a440010842118200182010042108c1018201a4402108401144004182

private def key1 : Key := (11,18,[18,17,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof1 : Closed key1 :=
  certify_block key1 [key0] data1 (add_closed proof0 nil_closed) (by decide +kernel)

private def data2 : List Nat :=
  unpack 128 0x9f924a44dd02b45e90d24199179434d04945e10f240e5177418d026406d1520454c1025e6998207695aa5dac0fac5a97920688d5a4feb16a56e827225481622c893f303c95b21f889ba0568bd20cc8bca1a6824a2f087920728bba0c68132036884d92f1428d1ee4bc112a40b11644bbd13740ad17a434906645e517845dd063409901b44c58979a66081da56ab15a5e481a2356b15a2c8c0ea2f486922f2824a2f087920728bba0c681320368a901364bc50a347b92f044a902c45912ef44dd02b45e90d2419917945e1177418d026406d127022 ++
  unpack 128 0x15a2f486920cc8bca2f08bba0c681320368a09d620609907c42b50a347b982542f1630589d02c459161e40ed4e9588d02b45e94e4434906645e504945e103945dd063409901b4541d944c5ea74222a81625e681da56a89b284c86a25e481a235699920f897aa5e886a26628baa15a851a9ce9cca05e93fa57081a256e827225481622c89cc211093f249488a256c87e226e815a2f486920cc8bca1a6824a2f087920728bba0c68132036898b12f34cc103b4ad513650990d44bc903446ad62e60912f54bd10ad428d4e758b982349fd2b844a902c45918226085 ++
  unpack 128 0x6920cc8bca1a6824a2f087920728bba0c681320368a9482958c102f60a1631418d026406d10eca239a58c9631418d026406d11084210842108421084209b25e2851a3dc978225481622c8977a26e815a2f486920cc8bca2f08bba0c6813203688cc907c4bd52f4435133145d50ad428d1ee4e6502f49fd2b840d12b7413912a40b11644e6108849f924a44512b643f113740ad17a434906645e50d3412517843c903945dd063409901b454a42101364bc50a347b92f044a902c45912ef44dd ++
  unpack 128 0x39940bd27f4ae10344add04e44a902c4591398422127e49291144ad90fc44dd02b45e90d24199179434d04945e10f240e5177418d026406d15290842105a88aa058979a66081da56a959a1a881a2356b1b2c6a93fa57095ba09c89520588b22c68b19a4fc92530588e3272e8bb272c88a256c87e226e815a2f486920cc8bca1a6824a2f087920728bba0c6813203688bb52f240d182b48ad82a4ad513650990d44bc903446ad33241f12f54bd10d44cc517542b50a3539d63658d527f4ae12b7413912a40b116458d163349f924a4ad90fc44dd02b45e9 ++
  unpack 128 0x9b25e2851a3dc978225481622c8977a26e815a2f486920cc8bca2f08bba0c6813203688cc907c4bd52f4435133145d50ad428d1ee4e6502f49fd2b840d12b7413912a40b11644e6108849f924a44512b643f113740ad17a434906645e50d3412517843c903945dd063409901b454a0eca21d944666b1ca2ca9982076a74ac70b1ba072831a04c80da233358e51654cc103b53a563858dd4e640e5063409901b4426c978a1468f725e089520588b225de89ba0568bd21a483322f28bc22ee831a04c80da233241f12f54bd10d44cc517542b50a347b9 ++
  unpack 71 0x21364bc50a347b92f044a902c45912ef44dd02b45e90d2419917945e1177418d026406d119920f897aa5e886a26628baa15a851a3dc9cca05e93fa57081a256e827225481622c89cc211093f249488a256c87e226e815a2f486920cc8bca1a6824a2f087920728bba0c681320368a9484210

private def key2 : Key := (1,97,[97,80,72,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof2 : Closed key2 :=
  certify_block key2 [] data2 nil_closed (by decide +kernel)

private def data3 : List Nat :=
  unpack 128 0x42040ed129435122a40ed41f48a903b44a517540d139542f127d42b539442f127d40ad61f447504e46590d241991ac434d04948110f240e5026406d1211205ea10a84081da25286a245481da83e9152076894a2ea81a3024c08a72ab10302088ea09c8cb21a48332358869a09290221e481ca0c681320368a94842045481da726a7120689caa17893ea15a9ca217893ea056b0fa23a827232c8d621a6824a408879207281320368987903b4e4d80f412520443c9039603980d409901b4541d9449c089385063409901b454827022 ++
  unpack 128 0x1152076894a2ea81a272a85e24fa856a72885e24fa815a84688ea09c8cb21a48332358869a09290221e481ca04c80da2a52108410952b44acd176476d2b346b50344e5d0d44e590ad509111d4139196434906646b10d3412520443c9039418d026406d1272ac52b1425dc851b02eb13ac4c8ed2068a72ac4ab1220f8856b02cb11a84688ea09cb1129c88cb2358869a09290221e481ca04c80da2a5076510eca2136605507c588502f6051813538d0f240e5063409901b448421084210842108902f5085 ++
  unpack 128 0x206903b4e4d12a40b16264769034606507c606102b589562442b539442f127d40ad423447504e46591ac434d04948110f240e5026406d15283b288765131529c6879207280da262a538d0f25399039406d12108421084210842108410842108421084210842108421084210856686a284a8baa0689cba1a89cb215aa12223a827232c86920cc8d621a6824a4088792072831a04c80da242240bd421508103b44a50d448a903b507d ++
  unpack 105 0x1159a1a8a12a2ea81a272e86a272c856a84888ea09c8cb21a48332358869a09290221e481ca0c681320368908902f508542040ed129435122a40ed41f48a903b44a517540d139542f127d42b539442f127d40ad423447504e46590d241991ac434d04948110f240e5026406d15290842084a95a25668bb23b6959a35a81a272e86a272c856a84888ea09c8cb21a48332358869a09290221e481ca0c681320368a0712ee606d02c58a5628428d

private def key3 : Key := (1,96,[96,80,72,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof3 : Closed key3 :=
  certify_block key3 [] data3 nil_closed (by decide +kernel)

private def data4 : List Nat :=
  unpack 128 0x102a05e95ca0769162204844229481da25282720f283a209283c20ce81ca04c80da2a440acaca19a076a14a672b2aa9f688a3100b2b2852a7e21a88d5a1f8c3fa674c3f232ec3eb0f8856b0f6a1a238ca19a07699cacaaa7da2288f8a3e08d730f4b2a29deb20a22a8e32058c3ca74c8ed21f88e420cc83ca0e8824a0f0833a072831a04c80da228040ed39d538903444098784221197594d63e53e91aa4e6d04e440d02f44554f94e754e240d1102422119761dd42c594d28040ed22c4a0103b44a50fc41391c8419907941d104941e106740e5026406d119c22 ++
  unpack 128 0x6bd0344409088452903b466104e41e50744125078419d039409901b447348cba22a95a29fe9772146b2ca674b2c222a8162a008eda5689d323b481a273488aa32e99ca9fe83e215ac442674c43a32e815a9fc8e3267299e223a9cd310c99da9fa8cba22a851acb299d310ac422cb0c41a15a8e3274cb2ba3b4c4121f88272c44a7220cc83ca0e8824a0f0833a072831a04c80da2a0eca2421084081a05e88f250081da25281a240a817a57281da45888121108a52076894a09c83ca0e8824a0f0833a07281320368840d02f447928040ed12940d1 ++
  unpack 128 0x76d1f147c11ae46b534040d120540bd2b94cfd22c4409088452933f44a51c647c51f046b91764aed04e472106641e50744125078419d039418d026406d152867c88a25ee87e2204844229481da33088a285ab2fb11ea8229e48ed21f88e420cc83ca0e8824a0f0833a07281320368997988e597565c53f10d440d127b48b54e5623550353fd65b4a0d02b53d1088593d1744a09034623122b46b91aa49f11744e7d502540533d4a050ad596902c4ae91db40bd33c447504e472188b622906641e50744125078419d039418d026406d121aa2336622511e42f1 ++
  unpack 128 0x10340bd662542d10340bd6624af1195625128340ad661542d28340ad6614af10a350d934040d1102422114a542966044090884e7950a44090884e793a845d11ef4d0902c542550a4d0902c54253a842b55084aed04e419907941d104941e106740e5063409901b454a19c228934bb989240bd11e419907941d1049419d0396245890418d026406d119c2233844206817a23c85e235e81a2204844229481da33082720f283a209283c20ce81ca04c80da210340bd11e42f12f840d1102422114a40ed3a741393a542215074d05506440d02f44793415415 ++
  unpack 128 0x6a98a842b58a7629907847198a5419d039428d663418d026406d121aa210340bd11e42f11af40d1102422114a40ed198413907941d104941e106740e5026406d1141b14897c20689a131469d3a09c881a05e88aa146c513142c50313eb33274c8ed25009d42686b1fb13c8d72354a86a5789a0206888121108cba15ab32b13ab323138c4da67888ea75295e2a18a1831348d721a8a19a75095da09c8e43132c4c20cc83ca0e8824a0f0833a072831a04c80da2a5076510eca2136625d03b62590a3598d063409901b446708840d02f447950b6255 ++
  unpack 128 0x94a38c8f8a3e08d722ec95da09c8e420cc83ca0e8824a0f0833a072831a04c80da2a50cf91144bdd0fc62dd43440ed19853ed11453c943462d9343476d8b562d150d42f11af43f11c8419907941d104941e106740e5026406d132f20f888aa1468e32cbab2e2756a88b16699da15a81a2a20851a45aa87a754b34a3e08d72ca8a872056b3423b481a3164c58a35c8d524f88ba273ea812a0299ea502856acb48163160c57b15cc56acce8eda8688e3207699e223a95da09c8e4315883320f283a209283c20ce81ca0c681320368a2ad02c54258aa62a543340ed ++
  unpack 128 0x67a940a15aa8921108cba056a7f267299e223a941a056b3521469d4a178c5c2cae8ed21f895da09c8e420cc83ca0e8824a0f0833a072831a04c80da2a5076510eca23374e8d06740e501b4466e9d1a0cea73207280da24210842108421084210206817a23c85e235e81a2204844229481da33082720f283a209283c20ce81ca04c80da210340bd11e42f12f840d1102422114a40ed3a741393a542215074d05506440d02f447934154151db47c51f046b91ad4d01034481502f4ae533f48b1102422114a4cfd ++
  unpack 128 0x2b59a11da40d151253c119762f566453f98bc44a950c59811f147c166e62ed0d44d0902c4ae950c45d517447bd66747c51f046b966e46a927c45d139f54095014cf528142b55084aed04e472106641e50744125078419d039418d026406d121aa243544206817a23c85e235e81a2204844229481da33082720f283a209283c20ce81ca04c80da210340bd11e42f12f840d1102422114a40ed3a7413950f46bd66b47c11ae435127b465566d40bd1154ad166c54110a353bd02f445502c54012b44e991da40d18ba466166b47c11ae46a927c45d18b942211974ce5 ++
  unpack 128 0x44229481da33082720f283a209283c20ce81ca04c80da210340bd11e42f12f840d1102422114a40ed3a741393a542215074d05506440d02f447934154151db47c51f046b91ad4d01034481502f4ae533f48b1102422114a4cfd12947191f147c11ae45d92bb41391c8419907941d104941e106740e5063409901b454a08121108a520768cc2228881a05e88f21788d7a1f883ca0e8824a0f0833a072813203688e8902b62fd02f447943240ad22b422114a40ed12953f10d440d11ab543d3aa62f927b465566947c11ae597d66d40bd1154ad166c54110a35439 ++
  unpack 8 0x840d02f44790bc46bd0344409

private def key4 : Key := (1,73,[73,96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof4 : Closed key4 :=
  certify_block key4 [] data4 nil_closed (by decide +kernel)

private def data5 : List Nat :=
  unpack 128 0x19b319ac663196c65205899da9fac64a6868edb190a86a17897c21f8881a05e88aa9f29cea506815a758851a66c8162a0085e23b481a28508442ce4815a86094126869d4a5788ba2a26b38a4f8817ace099ea502856acca85e226eb37a23a8272390c63a0cc83ca0e8824a0f0833a072831a04c80da2010404128340ad8c642f11af40d18c541d1078419d039409901b4402080822aa88041010404133844020808202097ba06899f209c881a05e88f21788d7a0689ce2a26c622502c61a23a827239083320f283a209283c20ce81ca04c80da201040410104041 ++
  unpack 128 0xce293e205eb38267a940a15aa8929e08cba3b6815acde99e223a827239083320f283a209283c20ce81ca0c6813203688041010440d02f44790bc46bd034481502f4e9103b466104e41e50744125078419d039409901b4426c95d206893da146a7ba2e88caa9ec83ca0e8824a0f0833a072831a04c80da20104041155442aa880410104cdd3a3419d039406d10082020a10020808280104041400820208082206817a23c85e235e81a2864815a86281da33082720f283a209283c20ce81ca04c80da23a240bd02b59a9115428d3a942f11da4451 ++
  unpack 84 0x4020881a05e88f21788d7a068902a05e9d220768cc209c83ca0e8824a0f0833a07281320368881502f4ae503b48b18d8635d11563590a363558d4634d03b44a51144cd902c53f50ad63490bc4be10fc543902b48ad8d15999137634110340bd115428d4364d0d1db4a0d02b59cd33b465d0ad633d28263391ad4d0103450a108859c902b50c12824d0d3a94af1174544d

private def key5 : Key := (1,75,[75,96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof5 : Closed key5 :=
  certify_block key5 [] data5 nil_closed (by decide +kernel)

private def data6 : List Nat :=
  unpack 128 0xe710d459210ad591d11d413910253c1197615d42c40ad85642b54ed50a91c659193a048ad195591585561518534e8122b465564261491764451644590d6455911643590985150ad4ef5905115471902c614184f47690fc4c0cc83ca0e8824a0f0833a072831a04c80da20104041318c6318c6318c0208082c80c27309a8cab098c25a3b6b1fa056a77309486a30928d6a0689cfb090a76a854a14a850844273c81da458a1421109cf308e894b08c8d5273682720cc83ca0e8824a0f0833a072831a04c80da20104041318c6 ++
  unpack 128 0x10b964e40bd868619d866619564d45d11ef445142e44552b4619164c53b512a53b902c53c50fc618d02b61893a048ad11453cd174465517c618542a40b18604ae902f44551c6617d02f40d185e49ed195617502c6171176476d640616d85a616542b616102b46b54ee4e8564b592906641e50744125078419d039418d026406d10082020902a05e95ca0769162204844229481da25288a29e4a152852a16a1a88d5a1f883320f283a209283c20ce81ca04c80da201040411554402098c6318c6318c6010404142d50ad64944a94f140d1 ++
  unpack 41 0x46318c6318c6318c630082020a16a856b24a254a78a0689ce21a8b24215ab23a23a82720cc83ca0e8824a0f0833a072831a04c80da2

private def key6 : Key := (1,27,[27,96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof6 : Closed key6 :=
  certify_block key6 [] data6 nil_closed (by decide +kernel)

private def data7 : List Nat :=
  unpack 128 0x13e98f063bd8ee63b533b63b18eb40ad3a063a922b445127c45d1195540d333465d03463a519545f13a163a18e7419907941d104941e106740e5063409901b4466ec7320ce81ca03688bdd0344cf904e41e50744125078419d039409901b448420c6318c6318cd902c53d50bc46bd03450c902b50c503b466104e41e50744125078419d039409901b446318c610340bd11e4a0103b44a50344d0967740b167640ed22c4d0967740b167640ed12963954fa46a939b413906641e50744125078419d039409901b446 ++
  unpack 42 0x118c6318c6318c6318ccf0899e1152867c88a25ee87e20f283a209283c20ce81ca04c80da233359d1195540d3ab4ea951145f1

private def key7 : Key := (1,89,[89,96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof7 : Closed key7 :=
  certify_block key7 [] data7 nil_closed (by decide +kernel)

private def data8 : List Nat :=
  unpack 128 0xc6318c6318c020808226cb3e2cf69d5a754a88a45ab3eb1f095d206888121109cf2076c7ba09ca13acf4b3ca0cc83ca0e8824a0f0833a072831a04c80da213659f167b63d98f563d13aa48b513663cd02c63c96734ced19742b5034544122d4e8542e593902f59356464e8122b465511453cd17c50dd8f141f1115471964c50b911544514f345f11364ae9034544122d4e85427592d67a59e564a419907941d104941e106740e5063409901b44020808280104041400826318c6318041318c6300826 ++
  unpack 6 0x46318c6

private def key8 : Key := (1,90,[90,96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof8 : Closed key8 :=
  certify_block key8 [] data8 nil_closed (by decide +kernel)

private def data9 : List Nat :=
  unpack 110 0x294a402080829e881631b884429f081a2744815b1b6817a74882720f283a209283c20ce81ca04c80da21364ae903449ed0a353dd17446554f641e50744125078419d039418d026406d14a529008202099ba746833a07280da294a52010404144a52010652948041010636911553e539d40b14f540d18d950b102b50c504e419907941d104941e106740e5063409914a5201065294a4020ca52

private def key9 : Key := (1,78,[78,96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof9 : Closed key9 :=
  certify_block key9 [] data9 nil_closed (by decide +kernel)

private def data10 : List Nat :=
  unpack 128 0x8434cd120346b10d347b5842610527a444d1275a2318c6318c6318c631a529480410104a0103b4e7584040d110260fd088465d83e58f939c46a939b413906641e50744125078419d039409901b452948041318c6318c6318d2948041918c6318c6318c694a4020c8c6318c083d4925616585520346b10d347b583c60ed229444d15055511c8a232f49e9229444d150e4511c8a2 ++
  unpack 128 0x10842108318c631a52010646318d2318c691806318c6318c6318c634a5290082020881a05e88f250081da25281a240ac35205e95ca0769162204844229481da2529ce23549cda09cc34a0cc83ca0e8824a0f0833a07281320368a52900826318c6318c631a52900832318c6318c6318d2948041918c0a5000002000000e11584446a94de53b1 ++
  unpack 128 0x9cc3830de83320f283a209283c20ce81ca0c681320368804101054a5294a528c04eb449d6894a5294a5294a318c69294a5014a5294a5294a5294a5294a5294a52946318c6318c631a529008325294a5294a528c0a5055510aaa24ea61b986d61b12ee587586b50bd0d347b527a48a511344842108 ++
  unpack 128 0x1065294804194a406514bb965046590d2480d0d347b587661d5229444d1505551294a5294a52946318d2502945294a5294a528c6318041529405294a5294a5294a5294a5294a5294a518c6318c6318c6010404128340ad4f4422164f45d128240d143040b187461cd1aa49f11744e8902f61c902b4a050ad4e8902b61c502f4475 ++
  unpack 128 0x4804194a4020ca40000008000003a5000002000000e30912a63052ee594133446590d246b10d347b58c049e91134400001000000729480410104e9508853e165240d120540bd3a440ed198413907941d1049419d039409901b4426c95d206893da146a7ba2e88caa9ec83ca0e8824a0f0833a072831a04c80da294a5201040413374e8d06740e501b45294a40208082894a4020ca529008202099b2058a7aaca481a2864815a86281da33082720f283a209283c20ce81ca04c80da294a4020ca52 ++
  unpack 128 0x13d2452889a2318c631a52010646318c0318c6318c6318c631a529480410104bdd03449ed8e240bd1c94ead8e1638165b4ccd67446558df509d8de637506641e50744125078419d039418d026406d14a520104c6318c6318d2318c6348c0a5055510aaa251450bd0d347b51134520104e9508853e10bc46bd034481502f4e9103b466104e41e50744125078419d039409901b452900832 ++
  unpack 121 0x545280a52809d4c7e2354a6f31f6c7d2a2aa762cea8cb21a4901a358869a3da93d2452889a25294a05282aa88555128a285e869a3da889a251450bd0d363e51ed444d12108421084210842108318c631a5201064605286318c6300825ee81a267c82720f283a209283c20ce81ca04c80da20104041318c000000800000300000800000365149258e454554ec59d58e346590d2480d0d347b5

private def key10 : Key := (2,96,[96,80,68,66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof10 : Closed key10 :=
  certify_block key10 [key6,key4,key5,key9,key7,key8] data10 (add_closed proof6 (add_closed proof4 (add_closed proof5 (add_closed proof9 (add_closed proof7 (add_closed proof8 nil_closed)))))) (by decide +kernel)

private def data11 : List Nat :=
  unpack 128 0x94a402080824048880914a5290082020b09ac24bff2c26b092ffa86920ccbfe2ff6bfd2c22b0820c6813203688c6318c6318c6318c634a52900820209252900826318c6318c6318c631a529480410105fe511449f117449ed039465561158417f8418d026406d14a520104c6318c6318d205055511c8a232f49e9229444d1520722880401004 ++
  unpack 128 0x51014405194a402098c6318c6318c601440510144051918c6318c6318c601440510144051918c0a5210818c6318c6318c6318d294a402080824048a52900826318c6318c631a52900832318c6318c6318d2948041918c631806318c6318c6318c6318d2 ++
  unpack 128 0x30ca0769c925dac022c30b0ba0688d5a5d886920cc869a0928792072831a04c80da294a52010404120245294804194a52010404120245294804194a4020ca52948041010480914a5201065290083290200d1aa53790ad60092495859801585520358511ed60017ff48a5113454155446318c6300a202880a32318c60144c6318051300c6318c6318c6318c601440510144051 ++
  unpack 128 0x51900a202880a3201440510144051900a20014405101440510144051014652948041010586d61a445502c586503b4e4913658710d4585d03446ad0d241990d341250f240e5063409901b4402880a202880a202880a2028ca52010405101440510144051014405194a402080a202880a2028c805101440510144051014405194a402080a202880a20a521084a520104041202444048a529480410106021034601d02c601903b4e492ed6015618537d03446ad61b586911540b1 ++
  unpack 128 0x1084318c63180510144051918c6300a260529084206318c634a4020c8c631a46318c0318c6318c6318c631a52948041010480914a520104c6318c6318c634a52010646318c6318c691814a0aaa215545018b0ea15ac05b0148d53012901ac288f6a4f4914a2268805101440519480410144051 ++
  unpack 128 0xa202880a3290082028829484210900824048a5201065201064094a402080824048880914a5290082020976a9be81a3062915ac749c9226cb0e21a8a6fa0688d5b060c17a456b1d2724c1721a88d5a84e8f721a483321a6824a1e481ca0c681320368a5294804101061294a5201065294a4020ca5205282aa88555100000400000180000400000190842108421084210842108421084 ++
  unpack 128 0x5f51020800000800000383a60e583860dd63d58f12f645ed1c74cd560647ad10c44045210818c630294155442aa88c6318c6318c6318c663b44c768a9022a40d14e840b12f340ed2b54acd0d440d11ab41990d341250f240e5026406d118c631886318c662f53a111540b12f340ed2b544d942643512f240d11ab4349066434d04943c9039418d026406d11809d4c1b306ac1a2492c19a2f6c192668901a3da93d2452889a2 ++
  unpack 3 0x908

private def key11 : Key := (5,66,[66,48,40,36,34,24,20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof11 : Closed key11 :=
  certify_block key11 [key3,key2,key10] data11 (add_closed proof3 (add_closed proof2 (add_closed proof10 nil_closed))) (by decide +kernel)

private def data12 : List Nat :=
  unpack 128 0x2a8803b0829c101a01900445924b471d03744009d44001d44067f59f928450e120344311000950012a08ff4aad8fe4be51c350e50b54665206471d8fd41b903744067f59f928450e12034431100802100401007510108030400bd44004288400275102084001411010420080200884018230010a00000400000190101101004010044014 ++
  unpack 128 0x40210840100451000c1018230010f080070800308006101840e1010e934443cd12b4819019440200842009c10200228800f080060800848800f0800012440070401d8414708002688009488002688004a812a001344021080200803488006080c1180002144003840 ++
  unpack 128 0x41084010044200c10382200108038412688002854144200094880840015d10081d021002008401004013440420080201a9100042108460800608040108423040608c02108401a4400428c1000e1000c1000851001070800018406101840c ++
  unpack 128 0x421004708004881220608002488000247c20000491001c1000910184091000c200244091000aa20012242008048812206081c11000048810a2001c2000aa20012204880061001220018400488122004a44002448401004d1000910210060800248800420002288004e8800285414420002a880840013d10081d ++
  unpack 128 0x3040ba8800ca88004088301100802109e1000876828c1000e1000c103c2001c200382000045100049100050a81c2000061018406103040210840100451000c1018205d440078400384070838d100050a83c2001c2000c200184061038401044d1506945110fd405910080 ++
  unpack 91 0x40d488002108423040030402008421182030403488042108022880060800708006081e1000c1008401084011440030406081751000e10004d10080200842008a2

private def key12 : Key := (11,20,[20,18,9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof12 : Closed key12 :=
  certify_block key12 [key11] data12 (add_closed proof11 nil_closed) (by decide +kernel)

private def data13 : List Nat :=
  unpack 128 0x4c008210b444b122e447d0484403e80fa04200c1000491000062a1000114400274400210001a4400f14400018a03af40062a0bed138449d3ae452d0284059117da1c8893a75c8a5a05080b220210f51ca44d52fc45fd0304065121ea1d089aa5f88bfa06080ca2014320417da1c88bf275c8a5a05080b220f443d102084200820c008210b4640522e447d048448420080018a5f49d6ad02a1e2360880c5 ++
  unpack 128 0x1a320dc81ba203412298a8baa2c9a320dc81ba2200802130019a4289069460105a4079100931000fa03e818200092200007d01f4002288004e88002864003ef84000092200072d0f54345016440012440001120448007d01f403b889ca0c280ca20011203e80089000fa5f689c224e8d8a296814202c88bed0e4449d1b1452d028405910007d43d4729135459917f40c10194487a874226a8b322fe818203288050c8007d ++
  unpack 128 0x401098000d220018203040e088007081e41b640d38f4e390a241a590240c151640dd101c20934400143200214400384070824d100076280ec5070438a880009e4075e800851000e101a0d139449d01944002241091001c1000890011204480089028d23989a3aa308bfa06080ca2028d2398a8caa308bfa06080ca251a4ec1519546117f40c1019440682453124d5459 ++
  unpack 128 0x5f689c224eb422296814202c8880210980104216885da45c88fa0908800228800f08006080024880060800408800c488004e880028641e1000024880001144002744001d8a7629d8a1e2880009e4075e83c2000049100039687aa1a280b2200112024880002240890224004481c20482239492724128bfa06080ca200cda1c8893a296814202c8800268804 ++
  unpack 128 0x70400008a200092200382000055100003488004e880009e4075e81c2000089022408902240c1008421300011440030406081751001e1000e101c20e3440014320f08007080e1071a20000491001c103821c2440004f203af41e1000e10008900112044811202fb44e12bd5a1114b40a1016440 ++
  unpack 128 0x4d10080210042008a203040ba8800ca880040883011000890032a20010220c04402100427840002f20bc81820009220000c505e48405e417903040e0880003141792101796081c11000c505e4840124400018a090540062b0400384003040f080070800e080001144001244001432070800 ++
  unpack 97 0x81a9100042108460800608040108423040608069100842100451000062b0400384003040f080070800022408903040210802100451000c1018205d44007840038400224004481c2

private def key13 : Key := (10,18,[18,17,12,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof13 : Closed key13 :=
  certify_block key13 [] data13 nil_closed (by decide +kernel)

private def data14 : List Nat :=
  unpack 128 0x30a0dc880388885a17e80ca200ee2418830a0dc880044811204144400224041685aa33286aa364814202c88041685aa22486aa364814202c8882d18244490d546c9028405910146d07544591574bad030406510146d07547a91574bad0304065128da7648f522ae975a06080ca20123220105a16a8bf21aa8d9205080b2220b460917e43551b240a10164521483aa3e68aba5d68182032888401004c0242513a48bd2fd447d0484414e88050e95f228693923a884522 ++
  unpack 128 0x260050e871228693923a88452201a4400010a2001820013a2001820010220031220078a2000cb51004f114d42ed02844010444ed06940c110083920c44a106e4400f144000822276834a06088041c906225083722028ead0aa8e23d688071a88002464402464400214400021220005850be42a101644013c48350bb40a110242d0c143653884169016440448072d13b43450304401dc4831 ++
  unpack 128 0x51f483151e41b91003c5100013688065a881e100002488000e743c1087407910004910000448112013c45350bb40a110041113b41a503044012542f906f4059100089246440022403ba844a2b0882a30282d203c8803ba844a150882a30282d203c887750c142a1105460505a407910082d0a943cd0d546c9028405910082d0a942fd0d546c902840591105a1ca85fa1aa8d9205080b22004da200eea11286ca20a8c0a0b480f2221080 ++
  unpack 68 0x80451001e1000c1000491001e100002488000114400274400053a20108a4a290820b488039a8a6a3388142201282276907a06088004e88001cd453519c40a110094113b483d030440

private def key14 : Key := (9,36,[36,33,18,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof14 : Closed key14 :=
  certify_block key14 [] data14 nil_closed (by decide +kernel)

private def data15 : List Nat :=
  unpack 128 0x915645191354896925a459125a4168f510504651012a643691f340c123148c106e40dd10010d0214850b541e92a6436906e44d1c919a0f4918a0dc880891141d50f65a351de47ad14882d1887b2d168f5a20021a068a4400434082524731232459916740c1019444a494524648b322ce81820328808689453152048c523041b903744d12c87aa40918a460837206e8805fc88082524a2934a459916740c101944821004013003b44291159448105a407912008 ++
  unpack 128 0xb220129239492722cc8b3a06080ca2012923948f522cc8b3a06080ca22524ec91ea459916740c101944013d44021244e117e46c516840a101644421004c00afd0ae44b119d447d04844840182005ea200108000aa202212202148d08941192e643310304476a885a08c8b32060880852142a508b4a990da41b911a5a466845a46283722017f22017f22021000114402c04400210091b646991964619176459 ++
  unpack 128 0x5168b3a060880a46953a0f69732198818222ff442d07b459903044013d440442440f08000124400008a2005ea2000049100004e88000b6483504140a110010d01daa4a88ac22ce818220291a11282325cc866206088ed510b411916640c1100d2d34c43cd23041b91014850a9422d2a6436906e44696919a116918a0dc88008680bf910010d0109227095ea3628b4205080b220109227088923628b4205080b22212460911246c516840a1 ++
  unpack 53 0x80451001e1000c1001091001e10000248800e08029c88076c92aa69a8b420508812389c4a082a6b228a814223b642f904146c50284402ff4951

private def key15 : Key := (8,36,[36,33,24,20,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof15 : Closed key15 :=
  certify_block key15 [] data15 nil_closed (by decide +kernel)

private def data16 : List Nat :=
  unpack 128 0x1b483aa0dc81ba220084010040fe43c1098416910007101c40c1002f51000038b8404da42a50f344ad0da41b91004b510b411903044001c407100a7a466845a0dc88003880bf9100071200e203881823000038b4e216a8cca42a86d20dc880d3885aa0f490aa1b4837223b964d907a485506e44001c64d507543d91c747791eb44770c9a21ec8e3a3d688003881a2910007120ad217c861205088003880539100071 ++
  unpack 128 0x1c2000aa2009ea20195a1128ac24ac8662060880656844a08c92b21988182212d535d046495903044032942a50f348190da41b9100ca50a9422d206436906e4429eb02a11690320dc8804288805fc881c1003ed2ab582d1c3505920641d511648c106e40dd101c2300128083aa22c8f9a06081ba2049fa4689422120837221888025aa20a08c818220021a093e506993d64f193b64e993964e19375a7519948190da41d523041b903744069e5a7507a4819 ++
  unpack 128 0xf080060800848800f08000124400704014e4406080830953a5168a2219881822005b217c820a0508800408809b49c3a6a09a7a1b4837220075221683da06088027a880884880e10004d1002cd1002f51001284854a1e68ab205080ca204a0a3e892ba77a818206e88016c906a082814220021a001344021080200803488006080c11800021440 ++
  unpack 128 0xd2200182030460004f16a142ed16940a11004f16a141051694b0d0284528a89720828b4a586814220180a20010a2001c20096a2168232060880396b5021a287ea060880396b50208c87eaa568182214f48cd08b41b9101a6d100851100b110b546650d540a101944035141d5116455d03040dd101c2300058885aa2fc86aa05080ca2944477d169650d2c340a111004200842cb4fa2b688fa2000e20011440 ++
  unpack 128 0x300842008042880001144007840030400424400108a4a290820b488039aca3a338962a586814220704034e440f0800012440005b217c820a0508802788a6a176814220082328c834a288a95a0608801d4885a0f6818220180a2009ea2022321128ac220a82d202c880588854a1e686aa05080ca201a8a3e892ba2ae818206e88017a880044642250d9441505a40591108021004 ++
  unpack 128 0xa72200a72203040210840100451000c101823001e1000e1038200a72207840038400b642f904140a11000491001c1003a910b41ed03044013d44013d440708002688040108401004510182300195100081118027a8800ca88004088c03be440062446010a22010a220032a2001022 ++
  unpack 57 0x13040038400304002144003840070400384021344070800e08000fe43c109841691038200005510002b485f218481422

private def key16 : Key := (9,34,[34,24,20,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof16 : Closed key16 :=
  certify_block key16 [] data16 nil_closed (by decide +kernel)

private def data17 : List Nat :=
  unpack 128 0x43400848800e080772919a0f48372204912882a21ad2eb4b2d2a893a366b4a26008372a4ea9323d6886220490b240c8fb23ca21ad2cb4aa0f48d9ad2898020dca93aa4c8f5a21888ee168c43d91eb4400434123a880086814951cc4d1d524459d03040651014951cc48c9524459d03040651292a5149192a488b3a06080ca20349a298926a76e91820dc81ba20349a298a90276e91820dc81ba22008021300289429106f448105a407910084d10000002000000d08 ++
  unpack 128 0xfd40c1100055100c051000851000e1004b510b4119030440e081264c98b260a22325eb4ba776830a2568d9a7748ef20dca93aa4c8f5a21888029e919a11683722034da2010a220010a2001c2038460024b992d548992c5a6969954a569854a10d143f544047cd0304edd23041b903744092b64a99295a655295a6152841190fd51011f340c13b748c106e40dd1494324ec93324ac922a44b492d22c91ad20b47aa5082321faa2023e6818276e91820dc81ba2 ++
  unpack 128 0x9ea2078400009220000451002f51000278906a1768142200822688834a28881822005b241a820a05088008680049100004e880012d442d04640c110072d2c143450304401dc4eed06144ad06e44014f48cd08b41b910010d010a220021a070812668e5249c9de22ce8182032880a548c122248b4205080b220009a2010802130001a44003040608c0038401044d110694511 ++
  unpack 128 0x41a820a050880086800491001c1004b510b4119030440027440000aa200a7a466845a0dc8800868085110010d0109227095ea88a8b4205080b2201092270889288a8b4205080b2220084260057e857210e8cea23e824220008a2003c200182002122001820010220704034e440f0800012440005b217c820a050880e10004d1003a910b41ed030440301440 ++
  unpack 128 0x1fc961213082d220021a0e0800015440005b217c820a05088002a8800b0001d4885a0f6818220021a013d44004340c100842130001144003040608c00784003840e08029c881e1000e1002d90be4105028440012440070400ea442d07b40c11004f51004f5103c2001c2038460000491001c1002d9 ++
  unpack 87 0x982001c2001820010a2001c200382001c20109a20384007040007f21e084c20b4881c100002a880015a42f90c240a1100539100539101c2003820000451001091001c100002a8800

private def key17 : Key := (9,33,[33,24,20,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof17 : Closed key17 :=
  certify_block key17 [key15] data17 (add_closed proof15 nil_closed) (by decide +kernel)

private def data18 : List Nat :=
  unpack 128 0x261105416910109a89e02184961a28a8142252c42f90c2435502844009b44034e440420002288004e880042000348801e288000434084d442d10414b0d14540a114a4217c820a1aa814220021a6028800868103ba844a150882a24082d203c887750c142a1105448105a40791010416854a17e86aa2d0814202c8882d0e542fd0d545a1028405910026d1010421004c00a1d0e2450d302475108a44840108 ++
  unpack 128 0x1254b0506f40c1103821c54400021a00424400704012d442d04640c110010d2144400434042485aa332929a2d0814202c88042485aa224929a2d0814202c88849182444925345a102840591009490754459288459d030406510094907547a9288459d03040651100401098015fa27484e233a88fa0908801d2880840182000922001080008a20013a200029d1010c02b52a130b5226a482d226a343c1 ++
  unpack 128 0x49100004e88000b642f904140a110010d13d44004340e101a210a943cd2ea45a10284059100a250c142a1120416901e44001344021004260003488006080c103822001c20009a2038412688002a9440021440038400b642f904140a110382000ea20075221683da06088071488027a88004288007080e1049a200039d20d421d028440 ++
  unpack 128 0x3c8803ba844a1509a4a24082d203c8880210980143a1c4865a6048ea21148800228800f08006080024880060800408800c488004e880038b440f0800012440007f21e084c20b4880e10004d1005690be43090284402a944014e440f08000124400008a20013a20004992c2432d05a44011b495509c40a1100aa925447550304400f14400021a0 ++
  unpack 128 0xa7220021a060804210980008a20018203040ba8800f08007080e1071a200029d103c2001c2007f21e084c20b48800248800e0802b485f218481422004da200a722078400384070838d10000248800e081c10e12200010d00092200382005b217c820a05088008689ea20021a01dd42251584d251204169 ++
  unpack 115 0x260800708006081e1000e1001c100002288002488000e944070800e0800216480515b447d10382000055100051887823c082d220053a20109a203840070400008a200092200382000055100003488004e880004341c100002a88000fe43c1098416910010d

private def key18 : Key := (10,33,[33,20,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof18 : Closed key18 :=
  certify_block key18 [] data18 nil_closed (by decide +kernel)

private def data19 : List Nat :=
  unpack 128 0x824d100013688055c85a21768b4a28a8142201572168820a2d28a2a050882d94db410516940a1100ab50a241a50fd43310304402ad428907b43f50cc40c1107532a083da1fa8182200b0220180a2070400fb4d2160d470d38e43f504c418516740c101944070824d1000d4eca7a87eca7329aca62d34ca5b294ca4ad4c868a1fa86620988b3a06080ca200e5ad4c82321fa86620988182032888021004010859201456d11f44001c484d100071 ++
  unpack 128 0x1000712009220000710008a2003c200182000922003c2000049100002288004e88000a744060809ba9e02338962a28a81422007f21e084c20b4880040880830a97241ea96a1988182200ad217c861205088013688069c880e10004d1002cd10009d1000d4e809a2010840100401a440030406081c1100004288007080e ++
  unpack 128 0x32a20010220c04402108027840000e20388182000922000071f0800012440007f21e084c20b488003880e2015a42f90c240a110007100a722000e2401c407103040e0880001c40851000e1002d90be410502844001c40710075221683da060880038804f5100071200e2c103822000e22a8880040884b510b411903044001c418910a7a466845a0dc88003880851 ++
  unpack 128 0x1008421004011440030406081751001e1000e101c20e34400053a207840038400fe43c109841691000491001c1005690be430902844009b44014e44070800268804010840100451018205d440065440020441808801368800ca880040882d90be41050284403be440062441d4885a0f68182200b022009ea2 ++
  unpack 69 0x982001c2001820784003840070400008a20009220003a5101c200382000859201456d11f440e0800015440014621e08f020b488014e880426880c

private def key19 : Key := (10,34,[34,20,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof19 : Closed key19 :=
  certify_block key19 [] data19 nil_closed (by decide +kernel)

private def data20 : List Nat :=
  unpack 128 0x420002288004e8800043508000d220078a200010d043400868108000aa20208401098021006081c1100084000551014c1101080384126880042000948812a28802c08808401c20934400021a8403821c54400021a0868010d0210004a44042004010042600026880802108 ++
  unpack 128 0x8d5103c2001c203841c68800012440070400154402c644009b440f08007080e1071a200010d01244007040e087091000086821a004340e10254d0a943cd2ea654902840591008021098038404200c1000491000840382035422021000114400274400210001544053044009b440 ++
  unpack 128 0xc1000e1000c103c2001c200382001c202252203840070400008a2000922003820000551001c1008d510029d101c2003820000451000491000086f040000aa200006910009d1000086821a004340c1008421300011440030406081751001e1000e10382 ++
  unpack 1 0x2

private def key20 : Key := (10,33,[33,24,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof20 : Closed key20 :=
  certify_block key20 [] data20 nil_closed (by decide +kernel)

private def data21 : List Nat :=
  unpack 128 0x20000c5420002288004e880042000348801e2880003140136880062a077508942a11a7460505a407910eea182854234e8c0a0b480f2202082d0a942fd0e646c902840591105a1ca85fa1cc8d9205080b22004da20207750c143651a7460505a40791224210e545590e646c9028405910b02200eea3e486ca34e8c0a0b480f2202084200820c00a1d0e25349272475108a448420080018a87c952a9a0a092548880c5 ++
  unpack 128 0x1c100049348643543950fd0a441bd41340c190c40dd103821c544001c52200b0220010a2001c200b0a17c854202c8800448212200382001120022408900112021242d5199494d1b240a101644021242d5112494d1b240a1016444248c12224929a364814202c8804a483aa22c94425d681820328804a483aa3d494425d68182032888020084c00afd13a42712fd447d0484400e94400000080000034200c100049 ++
  unpack 128 0x9d1000e10004d1002cd1003c51000552880136881e100002488000e743c10874079100089012440001120448112002240e101a210a943cd2ea46c90284059100a250c142a1181416901e44001344021004260003488006080c103822001c2079a1d90e4e3d68644e909c49cd0284a2101944070824d100055288004288007080e1049a2 ++
  unpack 128 0x1c20e34400053a2078400384070838d10000248800e081c10e12200026d10026d103c2001c20011200224089022403ba844a2b09a4a30282d203c8803ba844a1509a4a30282d203c8880210980143a1c4865a4e48ea21148800228800f08006080024880060800408800c488004e880038b440f08000124400008a2 ++
  unpack 128 0xc488ac510080200840124400018a00e9440031582001c2001820784003840070400008a20009220003a5101c2003820000451000491001c100002a880001a4400274400053a20053a203840001120448112044818201084260002288006080c102ea2003c2001c2 ++
  unpack 128 0xba8800ca880040883011000890032a20010220c044021004278400008a2003c2001820009220000c5708002688016688004e880001344021004010803488006080c1038220000c5e08003a880e1049a20000751001011008020080210069101820704400314551100081113b2200eba2 ++
  unpack 113 0x206a440010842118200182010042108c1018201a440210840114400018ac1000e1000c103c2001c200008902240c1008420084011440030406081751001e1000e100089001120708002688040108021004510182

private def key21 : Key := (11,18,[18,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof21 : Closed key21 :=
  certify_block key21 [key14] data21 (add_closed proof14 nil_closed) (by decide +kernel)

private def data22 : List Nat :=
  unpack 128 0x1a72203840418428906945110cc40c11002d90be410502844001344021004010803488006080c1180070802089a220d28a221fa81822000aa20180a20195a11e868a3068662060880656847a08c8c1a1988182212d535d046460d030440329413106144bd0da41b9100ca504c422d12f436906e44401004010851887823c082d220109a20109a2000000400000180000400000182022021f254a9d9a82495222 ++
  unpack 128 0x100401084608077e880c1000e1000c1000851000e1001c1000e10084d1018201084010802288006080c11800f08007081c100539100ab90b442ed16945150284402ae42d104145a514540a11100420084216480515b447d1000451001e1000c1001091000c10008110382 ++
  unpack 128 0x82d94db41051e140a1100ab50a441bd25843310304402ad429107b49610cc40c111004010042297a4029a9a23e8801d288077e8800000100000060000100000060d4880021084230400304020084211820304601084200d2200182001c2001820010a20018201080210802288006080c1180070802369a2a138962ad4481422 ++
  unpack 128 0x10790e2432d4494d4905a44041e4389098512535241691100420084448507144747511000451001e1000c1000491000c10008110018910009d1000716880e10137513a42712c545150284400fe43c1098416910004d1008401004200d220018203040e088007080026880e1049a2000aa5100ab90ae421d1e145150284402ae42b9041478514540a1 ++
  unpack 128 0x210802288006080c102ea2001c20009a2010040108401144060817510019510008110602201004213c200010110182001c2001820784003840070400008a20009220003a51018201084010802288006080c102ea2003c2001c203841c688000a7440 ++
  unpack 60 0x81a9100042108460800608040108423040608069100842100451000c1000e1000c103c20018201080

private def key22 : Key := (11,20,[20,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof22 : Closed key22 :=
  certify_block key22 [key17,key16,key18,key19] data22 (add_closed proof17 (add_closed proof16 (add_closed proof18 (add_closed proof19 nil_closed)))) (by decide +kernel)

private def data23 : List Nat :=
  unpack 128 0x10220c04402108027840000e203880e206080024880001c5820010220031220013a200007101c4002a88003880cb5100071200e20388182070440000e2e10004d101c2093440000e203880129100071012322000e2401c58207044001c4551100081113b22000e20c488ac5100071020a22000e24012440000e203880071000000400000180ea2 ++
  unpack 128 0x402354400a744060804210802008a20018203040ba8800f08007081c1008d5103c2001c203841c68800012440070400154402c644009b44070800268804010840100451018205d4400654400204418088058c8800ca88004088301100ef91001891355220354a200b0220032a2 ++
  unpack 128 0x2008401a440030406081c11000e10046d345427122f4675028440015440530440e08003a880e1049a20000751004956ab41bd1594481030440200802008470808948801d2880c1000e1000c103c2001c200382001c202252203840070400008a2000922003820000551001c ++
  unpack 128 0x201084010802288006080c102ea2003c2001c20704023544070800268804010802100451018205d4400654400204418088058c8800ca88004088301100840109e10000228800f0800608002488006080040881c101aa1101c20009a20059a20013a200004d10084 ++
  unpack 128 0x100042108460800608040108423040608069100842100451000c1000e1000c103c20018201080210802288006080c102ea2001c201462a628f032aacaa20b488040100421182011422030400384003040f080070800e08007080894880c ++
  unpack 2 0x81a9

private def key23 : Key := (11,24,[24,17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof23 : Closed key23 :=
  certify_block key23 [key20] data23 (add_closed proof20 nil_closed) (by decide +kernel)

private def data24 : List Nat :=
  unpack 128 0x84c01c2021006080024880020a68840004510009d1000086a10001a4400f14400021b40021a0420002a8808200a20213004200c103822000829a210070824d1000086a100e087151000086d00086810800252202100200051010980009a202008420041482800001000000644e8814 ++
  unpack 128 0x8007080024f493d051c2003820000451000491000086f040000aa200006910009d1000086d00086818201084260002288006080c102ea2003c2001c20127a024f414f08007080e1071a200010d01244007040e087091000086d0008681c20483a3949272412c83206080ca201004 ++
  unpack 128 0x3040ba880020a7c2001c2000c20018406103840013440200842008022880c102ea2010520ca88004088301100061018400ca88004088301100842009e100003880e20388182000922000071a00e2401c407103040e0880001c68038900716081c1100071a00e24012440000e34000e2060800708006081e ++
  unpack 128 0x104a220010803841f688002864144200e107da200010d043410d02100200842600c1010842000d488002108423040030402008421182030403488042108022880020a68c1000e1000c103c200082970800018406101840c100842100401144003040 ++
  unpack 128 0x1c200093105007101c40c101c2000071708000184061018400389007101c40c104a22000071f08007080030800610184003890071608251100071065440020442c688003080c2001c48e100003880e2038810803040708004200022881c100050c82884000451038200010d043410d02084213004200c ++
  unpack 112 0x904210844200401084221826080421080d48800421080316806283522000842108c1000c10080210846080c1008a201084230400126249881820384001262421093124c40c104a220009312108498b041288804989084

private def key24 : Key := (12,12,[12,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof24 : Closed key24 :=
  certify_block key24 [key13] data24 (add_closed proof13 nil_closed) (by decide +kernel)

private def data25 : List Nat :=
  unpack 128 0x1080008a2070400210001a4400154400074a20074a202100011440e0800043410d04340821084c0108030412888004200e107da20003a51010803841f688004201c113ba200029d10029d1010803841f68800043410d04340840080210980304042108000000400000180000400000180000400000193ca2 ++
  unpack 128 0x3820000451038200007101c4003488002a880001c401d28800389007101c40c104a22000071f08007080e107da200007101c41c113ba20000710053a2000e2401c58209444001c419510008110b1a2000e20c489ab1100071004da2000e247080001c407101c408401820384002100011440e0800040440 ++
  unpack 128 0x9a2010802008401a440030406089211000e10004d101c22284400109a20704001d4407088a1100003a8800808804010040108034880c11242200aa2200102224744014e4401544400204448e8803ae8800c488ac91008020084e080004044004044001c4071030407080001c5c2 ++
  unpack 128 0x8420084011440030406082511001e1000e101c20fb4400074a203840013440200840108022880c104a220032a20010221634400a7440065440020442c6880420084708000114400784003040e080060800408800c488002a88003bf440708002688016688002a8800 ++
  unpack 128 0x30402288042108c1000c1000e1000c101c20018201080210802288006080c104a22001c20009a2010040108401144060825110019510008110b1a201004211c200007510182001c2001820384003840070400008a20704000202203040 ++
  unpack 25 0x40d488002108423040030402008421182

private def key25 : Key := (12,17,[17,10,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof25 : Closed key25 :=
  certify_block key25 [key21,key22,key23] data25 (add_closed proof21 (add_closed proof22 (add_closed proof23 nil_closed))) (by decide +kernel)

private def data26 : List Nat :=
  unpack 128 0x1822152845a54c86d203288d2d1b5422d11a406510112b68fa2606b46a3bc81ba295a513530349650374400eb4406b24402fe44040f1216a83d21cc852a05080b221e245a907a43990a540a1016440422620ea87b2234866a06080ca244c48d90f644690cd40c101944010644040f122d48bf21cc852a05080b2244aca46c8f9a234866a06080ca20f4401e88103c48b532b0873214a814202c8904200840600d628cf28968da223e8242240108 ++
  unpack 128 0xb480f221ce45ad0d9469d0ec416901e44d66854a2ac873214a814202c89acd30645590e642950284059107a200f44039c844b2b88d3a1d882d203c8884210180227227ca69260a8ea21148908030400bd440021000154402c744042000228805808800420009488020c8802c088081f542250464b990cc405911daa21a82321cc80b22020c110a9422d2a64369019446968daa11688d203288020c8808 ++
  unpack 128 0xfaa54e83da5cc866202c88bfd10d41ed0e640591001d9100bfd14d4a2d0a540591007d52a741ed2e64331016445fe886a0f6873202c880d6889da6a0866a0328806089c3a59095321b480ca26b446d52c844690194401174401604404424401ce4225158469d0ec416901e4401ce4225046469d0ec416901e4439c8b5a08c8d3a1d882d203c8803c4854a1e6873214a814202c8803c4854a116873214a814202c88789306422d0e6429502840591001d910073908943651a743b1 ++
  unpack 90 0x80451001e1000c1001091001e10000248800e0800be881e100002488000114400bd44000092200009d100002a8800ec88013688076c928a69a876203c88033e9c4a082a6b228a80f223b64485041469d01e4402ff453528b4295016440

private def key26 : Key := (9,34,[34,33,24,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof26 : Closed key26 :=
  certify_block key26 [] data26 nil_closed (by decide +kernel)

private def data27 : List Nat :=
  unpack 128 0x35ca886b5c251c85220de8aca240901a26081ba200a7a36a845a03288051a8800848800e08029e8daa11680ca2000aa20354b2becaf32bab5ba1ca85fa2ac8b42092a282218880a64a26a60681ba2029a22035922010a220299a16a8cca42a852a05080b220299a16a83d242a852a05080b2253345a907a48550a540a10164406b641d5116471d0cd40c10194406b641d50f6471d0cd40c1019444010042600d6a8cf21848da223e82422002ba2 ++
  unpack 128 0x200b022009ea20384096342a50f344ad0a540a101644096245ad04643b105a407910004d1008401098000d220018203046001c2011ab2c2a94b2c09e0a27484e245e8cea38e866a03288002a88030888004288007080e11800e08058cb5ca886b5c251c85220de8aca240901a26081ba20025220146a200b0220010a2001c20096a21a823202c881c100b19 ++
  unpack 114 0x1008a2003c2001820021220018200102207040354440f08000124400008a2005ea2001c20009a2000aa200c222004da2078400009220002d9121410501e44070800268801d4886a0f680b2200c22200092200009d10001d4886a0f680b220704001d44044f46d52c84065100a35

private def key27 : Key := (9,40,[40,33,24,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof27 : Closed key27 :=
  certify_block key27 [] data27 nil_closed (by decide +kernel)

private def data28 : List Nat :=
  unpack 128 0x25999654f0d15644894d8454d11c54dd53651411eb44311002751003ad101051101af50e4449d53843690194406bd439107a54e10da406511dcb2c883d2a7080ca2022921d089aa5928ef206e8808a487421ec964a3bc81ba23b85af10f64b250374400eb44045243a11354b251de40dd1011490e843d92c9477903744770b5e21ec964a06e880d768d423aca9baa6c88622035da3509e12a6ea9b22188880200802008d74890aa6a80f22002fa20053a2 ++
  unpack 128 0x4b510d411901644001d4406c0454d11c4ee91de40dd10053d1b5422d01944010644001d4406c0454d11c4ee91de40dd10053d1b5422d01944004044021004010045000c101823000e1025b96bf65b596c514d0a241a5159448d2c9477903744004a440106440e0801f6955b2d68e1a82c82620c2964a260837206e880e1180096a4aad6be4a3d1c350e528e423d123413106144c106e40dd1025a5968659d ++
  unpack 128 0x84b553a411918340591005b104c418512f436901944016c413108b44bd0da406510a7aa72845a25e80ca2008ba200b62098830a25e86d20328802d88262116897a1b480ca2200840100428c477d1e0412110006910000428800608017a8800608004088002a88058e880e10004d1002cd100b01100002688016688009488020c88048c881c100f1104c418512b4369019440 ++
  unpack 128 0x5120d28a2219880b22005b2242820a03c8800268807888f622509a7a1b480ca20075221a83da02c8800ec8800268804210040100691000c1018230000428800708002a8800ec880e103c836b61271e9c72144834a25e866a06080ca20384600004d10004960c5b054dc50691ec44a130744c106e40dd10012910045d1009191008dd08f43451834331016440237423d046460d0cc4059 ++
  unpack 62 0x80451001e1000c1001091001e10000248800e0800be880c1000811001891002f510000408800c488002a8800ec88065a880e100c21

private def key28 : Key := (9,36,[36,34,24,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof28 : Closed key28 :=
  certify_block key28 [] data28 nil_closed (by decide +kernel)

private def data29 : List Nat :=
  unpack 128 0x608017a880001f407d000aa20163a2000fa04288000424400096a21a823202c880e10004d10053d1b5422d01944010644001f407d00a7a36a845a03288003e80fa0532513530340dd1003ad10007d010a22000fa3c485aa0f486aa14a814202c8878916a41e90d54295028405910007d44c41d50f6455d0cd40c10194489891b21ec8aba19a818203288020c88003e93006b1467922f46d111f4121100fa001f400000100000068 ++
  unpack 128 0x1d91004f114d42ed02844010444ed06940c11003a910d41ed01644010444ed06940c110083920c44a106e44044f46d52c8406510045d1009191004f5100739089456110543b105a4079100739089411910543b105a407910e722d6823220a87620b480f2200f12152879a1aa852a05080b2200f12152845a1aa852a05080b221e24c1908b43550a540a10164400764401ce42250d944150ec416901e44421004c0113913e450d305475108a4403e80fa0 ++
  unpack 128 0xb480f2200e7211282324ac87620b480f2220084260089c89f2130982a3a8845220000004000001808a2003c200182002122003c20000491001c10017d100845251484105a4401cd453519c40a110094113b483d0304400bd44000e6a29a8ce20508804a089da41e81822000aa2003b220196a2078400009220002d9121410501e4400124400013a20003a910d41ed016440 ++
  unpack 128 0x1084260002288006080c11800f08007081c10017d103c2001c2038460000491001c1000551001d910026d103c2001c2005b2242820a03c8800248800e0801d4886a0f680b22003b22000922003820075221a83da02c88004e880001544044f46d52c8406510045d1005811004f5100739089456125643b1 ++
  unpack 128 0xe1000c1000851000e1001c1000e10015d101c2003820000451001091001c100002a8800e0800be88014e880e1001c10001fc8efa1308242207040000aa2000569121430901e44005f440e080001544000ad2242861203c88002a8800b0008a2886a4b480b22003b22004da200a72203040 ++
  unpack 4 0x13040

private def key29 : Key := (10,33,[33,24,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof29 : Closed key29 :=
  certify_block key29 [key26,key27] data29 (add_closed proof26 (add_closed proof27 nil_closed)) (by decide +kernel)

private def data30 : List Nat :=
  unpack 128 0x10026d1000851000e1002d9121410501e440e08003a8801d4886a0f680b22003922002122003820075221a83da02c88002a88009e88089e8daa59080ca200a82200b022009ea200e7211e868a30687620b480f2200e7211e823230687620b480f221ce45ad046460d0ec416901e4401e2413106144bd0a540a10164401e2413108b44bd0a540a101644401004260089c9e2a3c0982a3a884522001c22 ++
  unpack 128 0xad2242861203c8800a0880024880002744000ad2242861203c881c10007510114510d496901644007244009b44014e44070812ee85120d28a221d882d203c880d6a89720828da223e824220009a2010802130001a440030406081c11000e10004d101c20934400028220010a2001c203841268800e08003a881c10e2a20001c9 ++
  unpack 86 0x40228800f08006080024880060800408800c488004e880009d440f08000124400008a20013a2001c20009a20059a20078a200014110029d103c200004910001fc8efa1308242203840013440

private def key30 : Key := (10,40,[40,33,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof30 : Closed key30 :=
  certify_block key30 [] data30 nil_closed (by decide +kernel)

private def data31 : List Nat :=
  unpack 128 0x363a148837a8348f1a202a9fa260837206e881c120aa200036d100e291008dd0c142a15404331016440237430504655010cc40591096aa748232a8080b2200b621ca85fa61486d20328802d8872a11698521b480ca214f54e508b4c290194400db44016c43950bf4c290da40651005b10e5422d30a43690194429ea9ca1169852032880d8c8ae242ea9fa3bc81ba2036322b8981aa7e8ef206e88802008020092f28efb2f0824220014a20074a2 ++
  unpack 128 0x38201842148837a288866202c88016c890a08280f22000ea201e223c6880a69e86d20328801d4886a0f680b220061a2000ea201e223c6880a69e86d20328801d4886a0f680b220020220108020080228006080c120ba2001c20009a2038471888000c3440e0801f69a42d848e1a71c85220de985219a8182032880e11c6220000751025f597c65ed25b65e92ab5b116c149d16085b21 ++
  unpack 128 0x7851454079105b2d92820a3c280f2200a8a148837a4b0866202c8802a285220f692c219880b220ea65f907b49610164400ce440151429106f49610cc40591005450a441ed2584331016444010802008a5ea2aa6a684522000d220000851000c10009d1000c1000811001891003c510002fa880e10004d1002cd1003c5100002688016688083288071a88000c34402a9440 ++
  unpack 128 0x2007f23be84c2090880026880610985a3aaa96a19880b2200ad2242861203c8800788800268804210040100691000c101820704400010a2001c20384126880003c4407081e687660938f5a1913a427125842950284059101c20934400009a200093302cc029b8a1fa6168eab2fe866a06080ca2070438a88000ce4402a944018542b9087478514540791006150ae4105 ++
  unpack 75 0x1008a2003c200182000922003c2000049100002288004e880002944060800408800c488004e88000204400624403904400f1440001e2201c5a20384035544e909c4b151454079

private def key31 : Key := (10,36,[36,34,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof31 : Closed key31 :=
  certify_block key31 [] data31 nil_closed (by decide +kernel)

private def data32 : List Nat :=
  unpack 128 0x3046001c2029db2e4cb8ad869e0a27484e245e8cea25e86d203288002a88030888004288007080e11800e0812e0b5fb2dea2a251c85220de8aca240983a3bc81ba20025220146a200b022011ba11e868a306866202c88046e847a08c8c1a19880b2212d54e9046460d01644016c413106144bd0da40651005b104c422d12f43690194440100420085188efa3c082422002ba20000004000001909a2000000400000183ea2 ++
  unpack 128 0x2a8800ec88013688030a85a21768b4a28a80f2200c2a168820a2d28a2a03c888021080210b28aa8ada1148800228800f0800608008488006080040881c100d51103c2000049100002288017a8800708002688002a880308880136880e100c210a241a514443310164400b64485041407910004d1008401080200d2200182 ++
  unpack 128 0x20080211c2002ba20074a203040038400304002144003840070400384005744070800e080001144004244007040000aa200382002fa20053a203040210840100451000c101823001e1000e10382002fa20784003840708c000092200382 ++
  unpack 128 0x3b220032a20010223008401080428800011440078400304004244003040020440e0806a8880e10004d1002cd1002f510000268804200802100691000c101823000e10004d10005510061110382000ea2038460000751025d16be65cd25b5b112ab5159274581d0a44565120478d10144c106e40dd10080 ++
  unpack 128 0x840108401144003040608c003840013440200802108c10012910182001c2001820010a2001c200382001c2002ba203040210802100451000c101823001e1000e10382002fa203840013440200840108022880c11800ca88004088c0 ++
  unpack 55 0x40d4880021084230400304020084211820304601084200d2200182001c2001820010a200182

private def key32 : Key := (11,24,[24,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof32 : Closed key32 :=
  certify_block key32 [key29,key28] data32 (add_closed proof29 (add_closed proof28 nil_closed)) (by decide +kernel)

private def data33 : List Nat :=
  unpack 128 0x86c54f010c24b0d145407912962242861230080f22001e22021b153c043092c3451501e44a58890a1848c0203c880897654b925a54ad0cc405914baa21a92d229680b22006722004da201a722020c250b4410522e46d111f41211184a25c820a45c8da223e8242202115d0a241ed18043b105a4079122ba3ec83da30087620b480f22001e22020c2512e44b122e46d111f4121107a21e8810421080c014f51b65a0553c50f11b044842008 ++
  unpack 128 0x2c88019c88003e8053910007d30942d104147911b4447d0484461289720828f2236888fa09088003ea2ba14483da24687620b480f2245747d907b448d0ec416901e44003c44001f498029ea36c9652a78a1e23608807d01f40840182000922001080008a20013a20000a5101080008a20013a200108000d220078a20000f110029d1010a7cb52a130b5226a4824226a3477d09848b9048440 ++
  unpack 128 0x3c88004e8800015440451443525a405910033910026d100539100c250b442ed16946d111f4121100c250b4410516946d111f4121110042130053d46d915b54f143c46c110000002000000c07d01f40c100049100003e80fa00114400274400014a2000fbe100002488000fe477d0984121100049100004e880015a44850c240791000f110007d01f402b4890a18480f22000fa03e8114510d4969 ++
  unpack 128 0x16001ae912154d501e44003c4400a744021344060804210980008a20018203040ba8800f08007080e1071a20000a5103c2001c203841c6880001244007040e08709100007888014e881e1000e1003f91df42610484400124400704015a44850c240791000f11000491001c1005691214309 ++
  unpack 118 0x130400384003040f080070800e0800011440012440001c2203840070400008a200092200382000055100003488004e88000294400e944070800e0800216515515b42291038200005510005188efa3c0824220014a207040000aa2000a311df4781048440015440

private def key33 : Key := (11,33,[33,18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof33 : Closed key33 :=
  certify_block key33 [key30] data33 (add_closed proof30 nil_closed) (by decide +kernel)

private def data34 : List Nat :=
  unpack 128 0x5000c101824174400384001344004a4400c6440a00aa20027a20384718880004f440993664999166412ab663d3c6429106f550d181457121741b903744009d4400ff44004f440056440e09055100131ccc6b318cc5b3149e32d9ab6621828c0a1ca85fa2b8837206e881312cc4330ecc3330aaa12d96aa0a1ca8d922b890bad948f5a21888040100401004e0800ac88140074a2 ++
  unpack 128 0x200aa2200102227644007e440a0aa220010222764401d74400624456288027e8803ae8800c488ac51008401004012440000d220000851000c10009d1000c1000811000551005891029c1000751001011003c5100003a88008088009488018c88003a8800808801d288071a88000404402100401004 ++
  unpack 128 0x182000922003c20000491001c1001591028e10004d1002cd10009d100002688016688002a88009a8800268804210040100691000c101820704400010a2001c2000aa20026a205382000ea20384126880001d44004044004a44007e44001d440040440200840100401a4406081c1 ++
  unpack 128 0x610184003081c20009a20059a20013a200004d1008401080200d220018203040e08800708002688002a88036e88004288007080e1049a200382000ea2000c20018400308382000ea20384126880001d44027766513485b39274467944b46d11e344050194402008021004708009e8800228800f0800 ++
  unpack 128 0x7081c100159103c2001c2000c20018406103840013440200842008022880c102ea20032a20010220c044004d4400654400204418088003080c2006544002044180880421004f0800011440078400304001244003040020440e080352881e1000024880001144002744003840 ++
  unpack 62 0x130400384003040f080070800e0800708009e880e100003080c2030818201084200802288006080c102ea2003c2

private def key34 : Key := (11,34,[34,24,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof34 : Closed key34 :=
  certify_block key34 [] data34 nil_closed (by decide +kernel)

private def data35 : List Nat :=
  unpack 128 0x2000141102802a88009e880e10d4a200013d100159103821624400039220027a2002b2207042c4880005644004d44020080200802280c1197220280040889e51001c91028a0010222794405001891113a200a82202800c48889d10140390444f088040100401005510000708814002022 ++
  unpack 128 0x33910075d100189115922010802009c10000348800021440030400154400304002044006244004a440004ea205382000ea20020220025220000751001011003a510027510000a088003a8800808801d288013a880004044021004010045000c1018232e440038400134407086a5 ++
  unpack 128 0x2020ca20025220000a510004d1008420080200d220018203044908800021440038407088a110000528814e08003a880e111422000075100101103823bf440001e22000ea20020220100420080200d2203044908802a88800408891d1000f110282a88800408891d10075d100189115922 ++
  unpack 128 0x8020084010069101822484401544400204448e8800be8802a88800408891d10075d100189115922000c20018402a88800408891d10075d100189115922010042009c10000fa8800228800f08006081c1001e10000248800011440015440001c22051c20009a20059a2000aa200004d1002cd ++
  unpack 128 0x1001891000551000094881e10000248800011440015440038400184061000c20708002688016688002a880001344021004200803488006080c112422001c20009a203844508800057440021440038407088a11001c100075100061000c2001841c100075101c2228440000ea2002022 ++
  unpack 128 0x1008421004011440030406082511001e1000e101c20fb440001c2207840038400184003080c20708002688040108401004510182094440065440020442c68800528800ca8800408858d100061018400ca8800408858d100842008e10000228800f08006081c1000c100081 ++
  unpack 43 0x1304003840030407080070800e0800011440e080007d44070800018406101840c

private def key35 : Key := (12,34,[34,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof35 : Closed key35 :=
  certify_block key35 [] data35 nil_closed (by decide +kernel)

private def data36 : List Nat :=
  unpack 128 0x30406081c11000e10004d101c20934400028220010a2001c203841268800e08003a881c10e2a20001c910026d1006150ae421d1e1451501e44018542b904147851454079105b2d92820a3c280f2200a8a148837a4b0866202c8802a285220f692c219880b22200802100452f515535342291000e110000002000000cefd10000002000000c00002000000dac19575abd6ae5ab5135832acb57ad5cb56a2 ++
  unpack 128 0x8014e8804708712196a24a6a482422011c21c484c28929a9209088802108022243306a23a3608800228800f08006080024880060800408800c488004e880009d440f08000124400008a20013a2001c20009a20059a20078a200014110029d101c201aaa27484e258a8a2a03c8801fc8efa130824220009a2010802100401a440 ++
  unpack 128 0x6081e1000e1001c1000022880024880003844070800e080001144001244007040000aa200006910009d10000528801d2880c1008421004011440030406081751001e1000e101c20e34400014a2078400384070838d10000248800e081c10e1220000f1 ++
  unpack 128 0x59a20013a200004d1008401004200d220018203040e088007080026880e1049a200014110382000ea20384126880001d440040440200802008401a4406081c1100551100081113b2200392200aa220010222764401d7440062445628804010042009220000e110010110182001c2 ++
  unpack 128 0x70880c1008420084011440030406081751001e1000e101c20e34400014a203840013440200840108022880c102ea20032a20010220c044003c44006544002044180880420084f0800011440078400304001244003040020440062440027440004ea203840013440 ++
  unpack 128 0x210846080c100d22010842008a200182001c2001820784003040210042100451000c1018205d44003840013440200802108022880c102ea20032a20010220c04402008427840003ea2030400384003040f080070800e0800011440012440 ++
  unpack 18 0x81a910004210846080060804

private def key36 : Key := (12,18,[18,17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof36 : Closed key36 :=
  certify_block key36 [key32,key33,key31] data36 (add_closed proof32 (add_closed proof33 (add_closed proof31 nil_closed))) (by decide +kernel)

private def data37 : List Nat :=
  unpack 128 0x9cb672954c461915d4a4102d67250d65b619c8671d03467191ad4bb19c542a909041cd05341ad06044390684379026406d14e2205ace1a154aa5a3eece121ee839a0a6835a0c0ce0a8b8ce020d086f204c80da254a447a0855a8b2cdfa068948a2baaa4a59caa2adaeb6b205a98621ee86b28b8cdf2a90827215484820e6829a0d6830221c83421bc81320368908418c6318c631e7a1b892ea79c846205a9492a88cdeb378b6aa6b09abb376aa3a6b09aba8b69e6a8b482725d88552120839a0a6835a0c088720d086f204c80da2 ++
  unpack 128 0x318c6318842108421084218c6318c6318c6318c63cf437125d4f3908c40b52924f410ab49750f75b653584d5d54d4f353c740d1291457529047dd5474d61357516d3cd516904e4bb10aa4241073414d06b418110e41a10de409901b4479e86e24ba9e72118816a5249e8215692ea1eeb6ca6b09abaa9a9e6a78e81a25228aea5208fbaa8e9ac26aea2da79aa2d209c976215484820e6829a0d6830221c83421bc81320368a943cf437125d4f3908c40b529267399cd6731 ++
  unpack 128 0x13ceb6b21ac9cfa2bacf323eecf2adbc88ea74297633c8cf1b3c48552120839a0a6835a0c088720d086f204c80da254a44a9489b759e1497525c67810344a4515d4a4102d5b4504e414d06b418110e41a10de409901b44db6cefb3bcceeadb092e33b88fba1eeaa6230c9e8adb8cedb3b4ceca3eea2e249481a2db6cec2daecebb3acceab3a8816a61887baa9886e259cce9b3a4ce8b3a087ba8b8aa4209caa7339e8552120839a0a6835a0c088720d086f204c80da2a51b69136d223c94f21068437901b446318c6318c6 ++
  unpack 75 0x118c6318c6318c6318c6336fa26df454a148a2ba94823eecfb22289e8215692ea1eecfaa78e87e2154829a0d6830221c83421bc81320368a7d19f367c90ab49751f767c53ce423102d4a4929367c19ef67b99ed67b12ce67ad15d55250d648699ea67a54595b7911d67a1

private def key37 : Key := (1,25,[25,96,80,72,68,66,48,40,36,34,24,20,18,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof37 : Closed key37 :=
  certify_block key37 [] data37 nil_closed (by decide +kernel)

private def data38 : List Nat :=
  unpack 128 0xa6835a0c083421bc813223ca440208082472888e5100820209e4a79083421bc80da201040414200410105002080828010404101066ad9aa66a502d4c319a8423102d4a49544669d9a644519a566919a340b530c43dd9a2551125c66853c743f1c148a2ba948205ab68b340855212096620e6829a0d6830221c83421bc813203688a4515d4a410905b412cc41cd99f414d06b418199e437902644020808333a81a333884823ee839b336ccd3332ccc20c088720d086f332e816b32c81320368804101048e510082020808332a88041 ++
  unpack 128 0x1810de409901b447948804101048e5111ca201040413c94f21068437901b447929e420d0cd8a1bc80da2010404142004101050801040414200410105002080824200820209080208082420082020900410104840104041200820209004101040412935b4d9b043596d24a4d21943593cb42a90904b31073414d06b41810684379026406d12a2a05a98621ee86b2da4aa2a05a98621ee86b2796cd7a1548482598839a0d688720d086f204c80da201040419ae51619ad4a4515d66b10aa42412cc41cd ++
  unpack 66 0x2010404129446196d442ad5464a510dc42ad0b942a90904b31073414d06b41810de409901b4536a86b3368855aa8ccd9a05a98621eecd921b8855a172855212096620e6829a0d6830221c83421bc8132036880410104a511865b510ab551929443710ab42e50aa42412cc41cd05341ad

private def key38 : Key := (1,11,[11,96,80,72,68,66,48,40,36,34,24,20,18,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof38 : Closed key38 :=
  certify_block key38 [] data38 nil_closed (by decide +kernel)

private def data39 : List Nat :=
  unpack 128 0x2a11ca294a4020808252690ca1ac9ab252886e215685ca120839a0a6835a0c083421bc813203688f2914a52900820209e4a79083421bc80da294a52010404144a5201065294804101049294804194a4020ca5294804101066d90dc516529348650d64f2d09041cd05341ad06041a10de409901b45294804194a4020ca52900832900cbd23a4a5530d4540000080000036cf4402008020080202022 ++
  unpack 128 0x5aa2da8b48272154829a0d6830221c83421bc8132036880410104c631813f4b70230c9c9b3f291d33f094aa798966a61acfba2268800002000000cc6318c6318c6318c694a52010404129348650d64d5929443710ab42e509041cd05341ad06041a10de409901b452948041318c6318c6318d2948041918c6318c6318c694a4020c8c6318c09ba461939366e52954f312cd4c359b866dd229444d ++
  unpack 128 0x318c630082020949a43286b26ac94a21b8855a17284820e6829a0d683020d086f204c80da26dc40d1a064575a0548650d64d59a0440d1a035161a0243710ab42e56e1553da01424107341ad06044390684379026406d10082020949a43286b26ac94a21b8855a17284820e6829a0d683020d086f204c80da201040412394402098c6318c6318c601040412008202098c6318c6318c601040413d042ad25d43dd6dd68019ff67f925c55353c740d1291457529047dd9fd43599fc67ed ++
  unpack 128 0x12a8aaa0966a61a889a2421084210842106318c634a4020c8c631a46318d2300c6318c6318c6318c694a52010404129348650d64d5929443710ab42e509041cd05341ad06041a10de409901b452948041318c6318c6318d2948041918c6318c6318c694a4020c8c605286318c6318c6 ++
  unpack 128 0x5294a518c6318c6318c63cf4371459681d21943593cb4241073414d06b41810684379026406d110842294a5294a528c06e244a5294a5294a518c63494a5280a5294a5294a5294a5294a5294a5294a318c6318c6318d29480419294a5294a529460528472888e5 ++
  unpack 128 0x4210842108421084210842114a5294a5294a318c692814a294a5294a52946318c020a94a0294a5294a5294a5294a5294a5294a528c6318c6318c6300820209004101054a5294a528c05294a5294a5294a5294a5294a ++
  unpack 107 0x484018230008400129100419102884005f5101080061a20075a202100a0b6829a094be563d58f130e45f91a04b3d06e40dd10114b5816b580dc48ad6b5814a11ca223944aa2aa8259a986a226895455504b35a084c351134484210842108421084208421084

private def key39 : Key := (7,48,[48,40,36,34,24,20,18,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof39 : Closed key39 :=
  certify_block key39 [key38,key37] data39 (add_closed proof38 (add_closed proof37 nil_closed)) (by decide +kernel)

private def data40 : List Nat :=
  unpack 128 0x3b220538200ee2688830a2ac8d0203288013a88003a8806b29dda23894b24bc81ba2002822008ba20506a690d06251e8e1a872847a1a2891a34081820328806b29dda23894b24bc81ba20100420080200ea202100608017a8800420002a88058e8814420013a880840014110041910108002822020840100401000002000000d0040100403ea2 ++
  unpack 128 0xee2688830a2ac8d0203288013a88046ab722aa4b71a386857210e8cea0c28d02201aca77688e252c92f206e880401004200803a8800ae8800228800f080060800848800f08000124400704005f440a384001344004a4400134400b344005744007644001344021080200803488006080c1180002144003840015440 ++
  unpack 128 0x1234059100802108027040011440078400304004244003040020440e0806a8881e10000248800015440708003080c2001840e10004d10012910004d1008401080200d220018203046001c20009a2000aa200c2220010a2001c20025220704001d440018400308006107040 ++
  unpack 128 0x4200842008a20018203046001c20009a201004010846080094881460800708006080042880070800e080070800ae880e100003080c2030818201084200802288006080c11800f08007081c10017d103c2001c2000c200184061038401044d150694565 ++
  unpack 56 0x81a9100042108460800608040108423040608c02108401a44003040038400304002144003040

private def key40 : Key := (11,24,[24,20,18,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof40 : Closed key40 :=
  certify_block key40 [key39] data40 (add_closed proof39 nil_closed) (by decide +kernel)

private def data41 : List Nat :=
  unpack 128 0x8021080238404200c100049100084038200d4a202100011440027440021000154400f4401e88108000aa20208401080221006081c1100084000551006dd101080384126880042000948801e8803d10210004a4404200401004200802688080210040ca22 ++
  unpack 128 0x708006081e1000e1001c1000e10013d101c2003820000451000491001c100002a8800e0801e8803d103040210840100451000c1018205d4400784003840e0800ac881e1000e101c20e344000092200382000aa2007a200f440e10046d531427122f467501e440 ++
  unpack 128 0x20018203040ba8800f08007081c100159101c20009a201004200840114406081751001951000811060220026a20032a20010220c04402100427840000fa03e818200092200007d01f41c1006a510007d21007d01f40c10382200007d01f4002a88036e88003e908e10007d000fa060800 ++
  unpack 128 0x2108460800608040108423040608069100842100451000c1000e1000c103c20018201080210802288006080c102ea2001c20009a20100401084608002a880c1000e1000c103c2001c200382001c20027a20304021080210045 ++
  unpack 6 0x81a910004

private def key41 : Key := (12,24,[24,18,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof41 : Closed key41 :=
  certify_block key41 [] data41 nil_closed (by decide +kernel)

private def data42 : List Nat :=
  unpack 128 0x40100551001005001d28808401820384004288400045103820020840006910005510008402c004a440040140053a206108030412888008510803841f6880082100e089dd100084000551307a200200a0026d1030c1010846010a000004000001bf72205210 ++
  unpack 128 0xa704001d44004044004a4400400751001011003a510027510000808804200802008a00182030465c880085005510013d101c21a944004013d10015910382162440002b220026a2010040100401140608cb910214500081113ca2041400624444e880a01c82227844020080 ++
  unpack 128 0x8921100004288007080e11142200076105382000ea20384450880001d4400404400254004a800751001011008021004010069101822484401544400204448e8803b08282a88800408891d10075d1001891159220012a01d74400624456488042008027040000d220000851000c10005510010 ++
  unpack 128 0x800308006101840e10004d10080210802008a203041288810065440020442c688003080c20065440020442c6880421004708008008a2003c200182070400784000092200004510005510003b0828e10004d1002cd100055100002688004a812a001344021080200803488006080c ++
  unpack 128 0x208401c20fb440007a21e8810801004210046080842008800000400000182022003522000842108c1000c10080210846080c1008a201084230400428c1000e1000c101c20020e100003080c2030818201084200802288006080c104a220021e1000e ++
  unpack 128 0x182010042108c101820114402108460800800fa03e818203840000fa04a812a001f48401f407d0304128880001f407d0012a00254003e90803eb0412888003e810221634400254003e908e100003e80fa04200c101c200208400045103820003d10f4408210840110803041288800 ++
  unpack 47 0x2410842110801004210886098201084203522001084221406a4400108421182

private def key42 : Key := (13,9,[9,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof42 : Closed key42 :=
  certify_block key42 [key1,key12] data42 (add_closed proof1 (add_closed proof12 nil_closed)) (by decide +kernel)

private def data43 : List Nat :=
  unpack 128 0x187a8ba80ca201004010802009a2001c220210060800248800420002288004e8800029440a2100015440420009e88007888082108020088401820704400210070824d100007888144200094880840015d1003391010801004200802009a20210040100000100000074000ea2 ++
  unpack 128 0x491000c10008110018910009d100013a881e10000248800e080e1000610184003081c20009a2000aa20009a2010802100401a440030406081c11000e10004d101c20934400028220010a2001c2000aa20704001d4400184003080061070401254d1506f45653104059100129100075100aa16ab4405 ++
  unpack 128 0x7d440a30400384003040f080070800e0800011440012440001c2203840000c203080c2060804210802008a20018203040ba8800f08007080e1071a20000a5103c2001c2000c2001840610384011b54c509c48bd19d40791008021080238400114400784003040 ++
  unpack 128 0x80210802304042100400000400000183522000842108c1000c10080210846080c100d22010842008a200182001c2001820784003040210042100451000c1018205d44003840013440200802108022880c102ea20032a20010220c04402008427840 ++
  unpack 128 0x1f407d0304128880001f407d03841f6880003844001f48401f58209444001f408110b1a20014a2000fa423840000fa03e810803040708004200022881c10000fa8808400045103820003d10f44082108401108030412888004200e107da20000e11010803841f688000f443d102100 ++
  unpack 128 0x2010042108c10182011440210846080060800708006080e1000c1008401084011440030406082511000e10004d10080200842008a203041288800ca8800408858d100802108e100032888003e80fa06080e100003e80fa0011440e080007d44001f484 ++
  unpack 15 0x103522000842108c1000c

private def key43 : Key := (13,18,[18,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof43 : Closed key43 :=
  certify_block key43 [key40,key41] data43 (add_closed proof40 (add_closed proof41 nil_closed)) (by decide +kernel)

private def data44 : List Nat :=
  unpack 128 0xd220078a200108002522010c22050013688084000551010420084c010803040e08800420002a88036e88144200e1049a200108002522010c2202100e0871510008400275100b2d10280160440420009488084008020084c0004d1010042100194440a00000400000199722 ++
  unpack 128 0x1c1001591029e1000e101c20e344000092200382000aa20026a20009220038207043848800027440000aa2002522003f220500136880e1026110a241a514443f505a40791008021098038404200c100049100084038200d4a2051080008a20013a200108000aa200dba202100 ++
  unpack 128 0x40015440a000004000001b0400384003040f080070800e0800708009e881470800e080001144001244007040000aa200382002b2207040000aa200006910009d100002a8800b00002a88009a88140053a20304021084c000451000c1018205d4400784003840 ++
  unpack 128 0x13ba200108000aa260f440001e22050014e880840080210980304042108003522000842108c1000c10080210846080c100d22010842008a200182001c2001820784003040210042100451000c1018205d44003840013440200802108c ++
  unpack 128 0x803040708004200022881c10000fa88144200022881c100084000691000551000070880840006910005510008402c004a4400014a205001d2880821084c0108030412888004200e107da20000e110288401c20fb44002100e089dd1000052880840382 ++
  unpack 120 0x40d488002108423040030402008421182030402288042108c1000c1000e1000c101c20018201080210802288006080c104a22001c20009a2010040108401144060825110019510008110b1a201004211c200065110280000100000068

private def key44 : Key := (13,17,[17,5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof44 : Closed key44 :=
  certify_block key44 [key36,key34,key35] data44 (add_closed proof36 (add_closed proof34 (add_closed proof35 nil_closed))) (by decide +kernel)

private def data45 : List Nat :=
  unpack 128 0x1201440510144051900a20035416184a5290082020e155114a5290082020e1179a0e406d14a5290082020e11294a40208083894a520104041c125294804101071294a40208083894a4020ca5290082020e155114a5290082020e25294804101071294804194a520104041c4a5201065290083200080200800ea4f49016448 ++
  unpack 128 0x90082020e25294804101071294804194a520104041c4a5201065290083294a520104041c4a5201065290083294a4020c8006ad0db434d0cb430d0ba15ad0b342ad0a3426d093422d08341e889a23d34402880a202880a202880a2028ca5290082020e005101440510144051014405194a402080a202880a202880a202880a3294804101440510144051900a202880a202880a202880a3294804101440510144051 ++
  unpack 128 0x3f11754b416f0688da22558928255855605bbd3d64f553d44d6955f4c496ee4a091755bb555e40b155d5571311556d2d040ad55a48b504e51a5468519d4666885a20687da1e5bb1a1d687125f55656eb5ba96e95ba16e75195464518d6e655615575189461518145f5b95556555501b45894a529001613d34406a9e9a24210842108421002880a2028ca402080a202880a3201440510146402880a202880a320144051001aa0b082c308425290082020e155114a52 ++
  unpack 128 0x6f768cd5694a0956155816ef4f593d54f5135a557d3125bb928245d56ed557902c557555c4c4555b4b4102b556922d413946951a14675199a325bb1a3140b16f6497d5595bad6ea5ba56e85b9d46551914635b99558555d4625185460517d6e55559555406d16252962529625294a58a305bcd56240b131168bda2e68b56f55bd146a40b1a2c68ada2a68a5a28497d1ad689d6f3558902c5bc96f140ad0a3558d1ad43f1a266895568497d56755993d64f553d44d6931244dd35b55955644d6da244d6955f5585560428d56346b5 ++
  unpack 128 0x189226e81626229682056851a4be8d6aac89adaad092faaceab327ac9eaa7a89ad262489ba6b6ab2a2eaaaf2058aaeaab8988aab69682056aad245a82728d2a3428cea33347490da058b7b24beaaca8caa3228c6aac2df4aaba8c4a30a8c0a2faaacb7caaaa80da2c02c3294a58a3945894a52c231294b1294a586f75be156940b13114b4102b68e126068dda3668d525f46b5a345be156940b16f25bc502b428d56346b50fc559135b55a125f559d5664f593d54f5135a4c491374d6d56545d52d05bc1 ++
  unpack 128 0x431102c308400d59520262489ba058988a5a0815a14692fa35aa34a8d0a33a8cca32a8c8d1fa8c6b7d28c4a30a8c0d1f28beb7ca0368b129001613d34406a9e9a246b68f511344842108421084210842084210842108421084210842108421084201aa0b082c308421201071290083290083294804194a520106400356529628f16f55bd146a68ed ++
  unpack 58 0x908030403001005840d5414bb4849ae2626898206e88a5d56b4d7131340dd1020856c69056fd55a9450443112b62df6b7eaad488622002c20b081052eab5a62681ba2821bf16fb55a9

private def key45 : Key := (6,40,[40,36,34,33,24,20,18,17,12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof45 : Closed key45 :=
  certify_block key45 [] data45 nil_closed (by decide +kernel)

private def data46 : List Nat :=
  unpack 128 0xbc82f2057348d90f6406510017920084002f20bc818230000bc82f2a001c201dca36a83d20328800bc82f203b851350f640dd100179002f202e808dd31455c957143350194402374c5117b55c50cd4065111ba5ec8bdaae280ca200b626be8cb266a898206e8802d89afa4c299aa26081ba216c51b12614cd5037440131400bc8b626be930a66a898206e885b146c498533540dd10017920084010e2ae092d203c8800bc80179 ++
  unpack 128 0x1c7433501944015141d50f6471d0cd406510a8a46c87b238e80ca20098a015141d5116471d0cd406510054507543d91c743350194440108021002a08cf218482422002f20bc8182005ea200017905e40851000084880012d4435046405910017905e4029e8daa11680ca2002f2005e405d0704030841d5116492d0cd4065100d7916a41e901644013c461d0bb46e1100f112344a1143844c103744057348d90f640651004c5 ++
  unpack 128 0x2144003840708c00098a070806c085120d28a221fa8dc22000aa201b02144834a1faaba23708806c085120f687eaae88dc2236047d907b43f557446e1100279004f200214400384012d443504640591001091001c10053d1b5422d01944013141c10290d04c418512b46cd46d4400174002e80ba00174030a85aa33290aa14a80b2200c2a16a83d242a852a02c8861516a41e921540591005450754459 ++
  unpack 128 0x3040020440e0805a29e023388dca203822a5c907aa5a8dc220168a33c861237288013c80279078400009220002d9121410501e4400124400013a20003a910d41ed01644013140e10005d017405d000ba070806aa854a1e6895a14a80b22010e22d6823203c8800268806108fa24ae9dd219a80ca201af260c845a02c8802628004d1008420084000d220018203046 ++
  unpack 32 0x40228800f080060800848800f08000124400008a2005ea20004c5

private def key46 : Key := (9,36,[36,33,20,18,17,12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof46 : Closed key46 :=
  certify_block key46 [] data46 nil_closed (by decide +kernel)

private def data47 : List Nat :=
  unpack 128 0x45100b0110002628108000aa20210056f47d907b46e1100279004f200355033e85aa0f4873214a80b2219f45a907a439901644040faa0ea87b2234866a032887d523643d911a40651004c50207d507543d911a4335019443ea91b21ec88d2032880830448d13c2496513040dd11822e049e124b281ba2004f2009e40819f45a90e64059121a3923644690194440e81042100401001fc8cf2090890802008 ++
  unpack 128 0x7244f908a4404881220608017a8800024408510000848800015440024409102b7a3ec83da37088004880279001aa0488cfa16a83d21cc852a02c8867d16a41e90e640591000911f541d511643350194401f541d50f644690cd406510faa46c87b223480ca20012260891a278492ca26081ba23045c093c249650374400244013c8009119f45a90e64059101224200800fe4679048440488108030400bd44002100 ++
  unpack 128 0x12440070400124400013a2000b4519e43091b944009e4013c800d5238422515843b101e4402384225046469d0ec4079111c22d6823234e80f2200cfa152879a14a80b2200cfa152845a1cc852a02c8867d306422d0e640591004c500cfa152879a14a80b2200cfa152845a1cc852a02c8867d306422d0e640591007d51f4495d0cd40651007d51f44c0d11a4335019443eab81a60688d203288013c80279011c2112876203c888421004 ++
  unpack 128 0x46d44056f47d907b46e1100279004f200214400384012d4435046405910382000ea2000ba00174002e80ba018542d519948550a540591006150b541e921542950164430a8b520f490aa02c8802a283aa22c8e3a19a80ca200a8a0ea87b238e866a03288802008420054119e4309048440705400000100000060228800f080060800848800f08000124400008a2005ea20004c507840 ++
  unpack 128 0x3c20000491001c10049969f432d1b944011b494509c46e1100b4519e43091b944009e4013c83c2000049100016c890a08280f2203840017405d000ba02e81c201aaa152879a256852a02c8804388b5a08c80f220009a2010802108001a44003040608c003840013440708c00098a0021440038400154400e74b0908746e110049525541bd ++
  unpack 128 0x10842000451000c101823001e1000e101c2300026283c2001c207040012440070402d146790c246e5100279004f20f0800708002e8005d017405d011c21128ac24ac876203c880470844a08c92b21d880f222008421000e489f2130845220008a2003c20018200212200182001022003122005ea20004c5 ++
  unpack 75 0x4c1000e1000c1000851000e1001c1000022880084880013140e1001c1000e1038200005510006c29e2a3c0a38a2004f2009e40e100002e80ba02e80ba060804

private def key47 : Key := (10,33,[33,20,18,17,12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof47 : Closed key47 :=
  certify_block key47 [key46] data47 (add_closed proof46 nil_closed) (by decide +kernel)

private def data48 : List Nat :=
  unpack 128 0x5ad1b8440c880191001aa2a28e6268e866a0328802a28e622f697e219a80ca21514bd917b4bf1019440297453124d44c103744029745312614c4d13040dd114ba8d8930a62681ba201aea0297453124d44c103744029745312614c4d13040dd114ba8d8930a62681ba202b62dfeab6a8a088622003220c88019100a8a398866a032885452f64bf101944dfc8a6226081ba20254095037f2298898206e8884200802002d91f640791000004000001a00802010 ++
  unpack 128 0x4910000c8c000c8800d518544e12bd429501644018544e107a4eb90a5405910c2a2d483d275c80b220405451ca49390cd40651005451ca43d92fc4335019442a291b21ec97e20328800c88322018544e10a54059110842008015044b904845001a4400010a200182018000214400021220002d912141051b844035d40c100d5556e51b912b5c0146d44021c45ad04646e1100d5556e51b970051b5100871 ++
  unpack 128 0x304030016105840851000e100c004244007040300089002c202e808dd1cc4d1d7014335019440237473117b5c050cd406511802d88a6249aa37a26081ba200b62298930a8de898206e88c0025402d88a6249aa37a26081ba200b62298930a8de898206e88c0210042008711f641ed01e44005841610008a2003c200182018008784000092200054112e41051b9440 ++
  unpack 128 0x1c201800c883220f08007080604005d0174030a89c257aa38214a80b2200c2a27083d28e0852a02c88c02108400a8225c820a0908810011440078400304030000b082c3e1000024880012d44350464059100049100004481120058405d03840308472924e492d0cd4065100d7916a41e901644001344002540950009a2010840108001a440 ++
  unpack 90 0x103522000842108c1000c100c02108460806210843001005840d56080070800608060020e10000c883220c881c200005d800ba02e8182010842100022880060806043c2

private def key48 : Key := (10,24,[24,20,18,17,12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof48 : Closed key48 :=
  certify_block key48 [key45] data48 (add_closed proof45 nil_closed) (by decide +kernel)

private def data49 : List Nat :=
  unpack 128 0x22d12f42950164404a8009500cfa098830a25e852a02c88033e8262116897a14a80b2220084010800724f151e0422910017905e408401820009220020840004510009d100084000691003c510010004f20035508e685a208291723688242247344b904148b90484408214f90a241ed18043b101e44a7c8fb20f68c0203c88013c84f20410842008005046d91b044842008 ++
  unpack 128 0x80210003488006080c1038220000851000e101c20934400098a07080026880e1049a2000f5d01eba0e08715100013c802790010a2001c2005b2242820a03c8800848800e080044800890704001d4400174002e80ba001740470847a1a28c1a1d880f22011c211e8232306876203c888e116b4119183407910067d04c418512f429501644019f4131 ++
  unpack 128 0x4010842001411b6456d1b04408008a2003c200182000922003c2000049100002288004e880013140c10008110018910009d10007ae9eba7ae878a2000279004f20f0800012440007f23be84c20908800248800022408903840017405d0174002e81c20522a144834a288876203c8802a08972082824220009a20012a04a8004d10084 ++
  unpack 128 0x40041c2003820000451000491001c100002a880001a440027440040013c81c200005d800ba02e818201084210002288006080c102ea20021e1000e101c20e344000092200382070438488008002790784003840017410017405d0239a16885da2d28da20908808e685a20828b4a36882422 ++
  unpack 13 0x260800708006081e

private def key49 : Key := (11,33,[33,18,17,12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof49 : Closed key49 :=
  certify_block key49 [] data49 nil_closed (by decide +kernel)

private def data50 : List Nat :=
  unpack 128 0x200c10004910000b082c2840004510009d100084000691003c510000868016107f408400055101080027a20103a041084010804200c103822000161058508038412688004201c10e2a200010d002c20fe810800252202100057440207408400802100420004d10108021000584161 ++
  unpack 128 0x21080708004881220608002488000247c20000491001c100191064400488122001144002744000122024880006441fd07f400fe800910244002a8800489084001220488182070440001220428800708002a8800c88322002440910384126880002441091001c100191003fa0fe801fd001220488012910009121080013440024408 ++
  unpack 128 0x800e080001144001244007040000aa200006910009d10000868019107f40c1008421080011440030406081751001e1000e101c20e34400098a0f080070800c88019106441e1000e101c20e34400009220038207043848800043400c883fa070806c085120d28a221fa80f2201004 ++
  unpack 128 0x421004011440608175100195100081106022003220064419510008110602201084013c200007101c40c100049100003882c20389007101c40c1038220000710584071200e2c103822000e20b080e24012440000e200584111030400384003040f080070800e08000114400124400098a070800064419106440e ++
  unpack 106 0x103522000842108c1000c10080210846080c100d22010842008a2000161058582001c2001820784003840003220c88019160804210802008a20018203040ba8800f080070800c88019100322e10004d10080

private def key50 : Key := (12,20,[20,17,12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof50 : Closed key50 :=
  certify_block key50 [] data50 nil_closed (by decide +kernel)

private def data51 : List Nat :=
  unpack 128 0x6e906041a10c443e501b44b088e828eeb8a2342ac1ab048552a96b89b4aeb8ab4ac9ee20e6829a0d68dd20c083434aa8a9218887ca036896111d051dd714468558356090aa4241a544f71073414d06b5c4d1ba4181068694da5269450c443e501b448ea8a941a4f6939a4d6931152431101b448ea891d5118c6318c6318c6712468571147412d244c902d4a6521a46850b951d905341ad1ba418106843110f9406d100bb496839a0c08622221a4685a4a69257105c3da4841cd06b46e906041a10c4406d123aa2 ++
  unpack 128 0xc6318c6318c6300ba02e80ba02e80ba02e80ba02e80ba02e80ba6318c6318c6318c63196152d244c902d4a6571648691a142e509041cd05341ad1ba418106843110f9406d138ba5a4899205a94cae2c90d234285ca120839a0a6835a37483020d086221f280da2a5e4b4913240b529948691a142e509041cd05341ad1ba418106843110f9406d152eae20d2e230caa4a154aa5b4b6839a0a6d2d20d68dd20c08622221a468558356093dc423147869651f7696170f42a909041cd05341ad ++
  unpack 128 0x35a37483020d08a9218887ca0368a9b1a6b461929047dda6a42a9073414d06b46e90604311100bab0e8e825a4899205a94ca4348d0a172829a0d68dd20c0834218887ca03688f2913892342b88a3a09692264816a532d34a3a0a3ba34285ca8eca3c20a6835a37483020d086221f280da201769a1a6744c902d4a6521a69991d051dd1a142e554e51d9478414d06b46e906041a1152431101b454ca8a9915864f75a6369894795c651a169851ba418106845490c443e501b4402ed3028f2b8ca3428302e308a934be86221f280da2318c6 ++
  unpack 57 0x8c6318c6318c6318c6319c69100bab0e8e825a4899205a94ca4348d0a172829a0d68dd20c0834218887ca03689611a6e5621a6d4f791d04b4913240b529948691a142e554f51d94784241073414d

private def key51 : Key := (1,7,[7,96,80,72,68,66,48,40,36,33,24,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof51 : Closed key51 :=
  certify_block key51 [] data51 nil_closed (by decide +kernel)

private def data52 : List Nat :=
  unpack 128 0x344d3c2e3ab8e2e36ac5a6c8ac521eed3ba43aac4a1b892e25a69b1a15685ca15484820e6829a0d683020d08a9218887ca03689c5d21e44c902d468936548750dc4b4d0ab42e509041cd05341ad06041a115243110f9406d12c2a43c899205a8d134ec9eea6c8ac521ee90eab1286e24b8969a6c6855a17284820e6829a0d683020d08a9218887ca0368a14ea8e8243c899205a8d134e8b8eae38b8da6c8d39ab14d3934e287ba43aac4a1b892e25a69b1a15685ca15484820e6829a0d683020d08a9218887ca03688c6318d4e0839a0c086222 ++
  unpack 128 0x18106845490c443e501b450842a155886a11a83474121e44c902d4689721562d3645c8171f43dd3665c7921d43712d34d8d0ab42e5073414d06b418106845490c443e501b4402ed4135028462b1890f3500899205ad3fa344d3f243a86e25a69ef34fa9b1a15685caa9c8552120839a0a6835a0c083422a486221f280da2a7c69eda7a69e50f74d9921d43710ab42e50aa4241073414d06b418106845490c4406d118c6318c6318c6017405d0176002e98c6318c6318c6585487913240b5 ++
  unpack 115 0x2318c6318c6318c6319c69100bb534d4cb530d4bb52c9ee2118b91ab189ef23a090f2264816a344b90ab169b22e40b8fa1ee9b32e3c90ea1b8969a6c6855a1728552120839a0a6835a0c083422a486221f280da2a956a513dc423172356315884f791d0487913240b51a26a4da924f750f748750dc49712d342ad0b96a45a906a3d58d6a39a8d5619a8c4f750f76a2da8a56394796a25a8845757154929a8743dd58e6a1958d56197225b8554f42a909041cd05341ad

private def key52 : Key := (1,15,[15,96,80,72,68,66,48,40,36,33,24,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof52 : Closed key52 :=
  certify_block key52 [] data52 nil_closed (by decide +kernel)

private def data53 : List Nat :=
  unpack 128 0xa6835a0c083422a486221f280da258f51f547e44c902d4689aac6aad0b94241073414d06b418106843110f9406d15553552d5428fad53a34490d354c85cb54a829a0d683020d086221f280da25294a5294a5294a5294a302a9118651f1aa347596d06a89aa143dd2954b35aa051ed3df51e91134553e8c328f8d4f23ac980353a87ba52a966ae48a3db5389efa8f4889a2a9b446318c6318c631800002000000c05da6f48e92954f7d14000002000000c06040002e8005d ++
  unpack 128 0x7ca0368964914005d5294a5294a5294a528c0ab04f8142c6abdaae48e9aad4c012954508414a5294a5294a5294a5294a5294a52946318c6318c631963d47d51f913240b51a25c9959143dd36648750dc42ad0b942a909041cd05341ad06041a115243110f9406d12c3a3a090f2264816a344ac8217284820e6829a0d683020d086221f280da258f51f547e44c902d468972543710ab42e509041cd ++
  unpack 128 0x1ee9b3243a86e215685ca15484820e6829a0d683020d08a9218887ca0368805dab46acd02d468972543710ab42e50aa4241073414d06b4181068454901b45001754a5294a5294a529460294a5294a5294a5294a5294a5294a528c6318c6318c6355927ba9b22156b8c21ee92e2b1ca3cb562b93a7968552120839a0a6835a0c083422a486221f280da2727487913240b51a256410b94241073414d06b41810684311 ++
  unpack 128 0xc6318c6318c631805d017405d017610800ba02e80ba02e98c6318c6318c6318ca5294a5294a518c6355ba43ca3f2264816a344d5b2b2287ba6cc90ea1b8855a1728552120839a0a6835a0c083422a486221f280da25294a5014a5294a5294a5294a5294a5294a52946318c6318c631aad53de474121e44c902d46897265645 ++
  unpack 128 0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b594a5294a300f2915ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad65294a528c00176b1dac646197294c012956b15ac451f147b6b0d3df51e9113455848c328f8d60b580d5fb57cd5eb578d5db574ac9b57287bae48d5c2e52b942a82874226a8f9a4748eb260094aa59aa3da7bea3d222688c6 ++
  unpack 117 0x4a001c20181001544023c51fd59556513c343a113547cd25e4f6d3164431100c023c51fd59556512f96b216b744890e844d525e4f6d3164431100c6318c6318c6300bb6b5ad6b5ac0b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b594a5294a30210842d6b5ad6b5ad6000bb6

private def key53 : Key := (6,66,[66,48,40,36,33,24,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof53 : Closed key53 :=
  certify_block key53 [key51,key52] data53 (add_closed proof51 (add_closed proof52 nil_closed)) (by decide +kernel)

private def data54 : List Nat :=
  unpack 128 0x4804a3d1c34a39123413106146814744795037440ada6b65ad85ca9ad76b59ad56b51ad36b49ad16b41acf6b39acd6b31acb51fd5956b295944f0d6c85b1d04c4185156448915344712964979ac94f6d3164431100c08003ad10000002000000dc3931455c970d43e101944070e4c5134a5c350f840651181070c4d7d19651d11e540dd101c3135f55f147447950374460385aaf68d627b698b2218880e16abdaaf49eda62c88622300802008401312aeeac0a03c8810002fa2 ++
  unpack 128 0x1a515944a130f4400574408004191000851000084880072c4a6d0d940591021c10007510165d29a45b501944001d4400176000174002e838202cb20ea88b23e687c203288090298722fc80b22040075102b712344a113004795037440adb4d8923b4065100101100840100420140030403021c1003fd3675cad480514d04c4185156468147447950374403003fd3675cad ++
  unpack 128 0x100c002241c100b2d3675cbd4804a3904c4185156448972e479503744030005d0174002e80f8d0b5466572d441d0164403e342d517e5cb5107405911804c683aa22c9f121f080ca20131a0ea91da7c487c203288c0025404c683aa22c9f121f080ca20131a0ea91da7c487c203288c02100420045d57d4f8504844001a4400010a200182018008384001344004a4400134402355661ade6b753c14289 ++
  unpack 128 0x248800022408903840017405d0174002e81c202412152879a2ac883a02c8804c48f921b280f220009a20012a04a8004d1008420084000d22001820180042880070806003b22038402184f91ae06b7d3c1428906945651234f890f84065100c00134402cb4d9d72f520128e47b11284c3d1225cb91e540dd100c0117440106440021440038403001091001c ++
  unpack 67 0x40228800f080060806003c20000491001c10017d10182001022000aa20010220031220027a2003b220163a207840000922000f952d444b101e440

private def key54 : Key := (9,36,[36,33,24,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof54 : Closed key54 :=
  certify_block key54 [key53] data54 (add_closed proof53 nil_closed) (by decide +kernel)

private def data55 : List Nat :=
  unpack 128 0x4021451fdae76b9972845712174a59ae54c35316443110005d000ba00174002e80f8d0e4449d59b441d0164403e3439117e566d107405911f1a61c8bf2b3680b220131a1d089aa59e87c20328804c68742476967a1f080ca22634d8923b4b3d0194400db44026343a11354b3d0f8406510098d0e848ed2cf43e1019444c69b12476967a032880e6a8d423aca4423ca81ba2039aa350abf29108f2a06e888020080210022ed7235c6824220014a2002ba2 ++
  unpack 128 0x802100a0018203046001c20009a20384600030d1038200a727c8d7428a8a29a148837a2b2988259e87c203288009488003a88027a9b3ae6eb9b27868f1a202987a8baa4423ca81ba2002ba2006da20146a2028007080e5894da1b280b220704001d4405974a6916d406510036d1000551004f53675cdd7364f0d0e542fd156517548847950374405974a6916d406510013d ++
  unpack 128 0x5510004d1002cd10013d10030d100611100085100008488003e54b5112c4079101c20009a20244a53690fa02c880186881c10007510122529b487d01644001d440017405d000ba001741c10120904c4185156441d01644026247c90d94079100075101659153447129643e10194404814a6116d405910030d100075101659153447129643e10194404814a6116d405910010110084 ++
  unpack 128 0xde8aca24092f21f080ca2000ba0017405d000ba0188423d0d14da5124407910062108f4365369449101e443108f921b29b4a03c8802bc82620c28d0220e80b2200af20988b6a340883a02c8857929845b51a0405910033910057904c41851a0441d01644015e413116d468110740591100420084003b290ab9c21148800348800021440030400bd440030400204400624402c044000bea203840013440 ++
  unpack 128 0x43e80f22001e220009a2010840108001a44003040608c00010a2001c2038460000f1101c2011aadc8d752d869e0a27484e245e8cea340883a02c88002a88002688058c9f22e72a2a251c985a3aad74a24092f21f080ca20027a200672200c2220010a2001c201f2a5a8896203c8800848800e08091294da43e80b22006722070402c64f91739515128e4291 ++
  unpack 128 0x80451001e1000c1001091001e100002488000114400bd4400014a203040020440e0800408800c488003a8800788806a8881e100002488003da52291434121100049100004e88005784b513e140791000f1101c2000ba02e80ba001740e1016710a241a5159449101e4401174da112c412110004d1012091ec44a130f441d016440262521d

private def key55 : Key := (10,36,[36,33,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof55 : Closed key55 :=
  certify_block key55 [] data55 nil_closed (by decide +kernel)

private def data56 : List Nat :=
  unpack 128 0xb0110000788808400055101080027a20067220163a2001aa80eb423d0d9460112440791075a3e486ca30080f220207e104c45b514b441d016443f094c22da8a5a02c88019c88081f8413116d452d107405910fc25308b6a29680b220212191534c5d17f43e10194490cac0262e8bfa032880b3488020c88080eb47c91804079122b85298452d0164440e8104210040100b32a42a114890802008 ++
  unpack 128 0xeb51b04404881220608017a880002440851000084880001544002440910027a200122007644003540910eb423d0d9460112440791075a3e486ca30080f22001223f082620c2883a02c8803f082622da8a5a20e80b221f84a6116d452d01644002452191534c5d17f43e10194490cac0262e8bfa0328800488045d1000910eb47c9180407910122420080599521508a440488108030400bd44002100011440 ++
  unpack 128 0x1c100049100004e880001d44003c44005f44003544190b442ed29c41211004190b444b122e4a710484420c9b4225891720908801d685120d2892203c8801d6851243e8c0224880f220eb521d21f460101e44003c4400eb4289069449101e4400eb428921f460112440791075a90e90fa30080f2200fc23d8894220e80b2200fc23d8b9a2296883a02c887e1ae25cd114b40591003391001d91004190b44a710484442108020017d ++
  unpack 128 0x3922003b220010a2001c201f2a5a8896203c881c10007510005d000ba0017405d00c4211e868a6d2892203c880310847a1b29b4a24880f2218847c90d94da501e44015e41310614681107405910057904c45b51a0441d0164440100421000eca42ae7084522001c220000004000001808a2003c200182002122003c2000049100002288017a8800029440f0800012440 ++
  unpack 128 0x17a880009d440f080001244007040708002688003a8800a08800be881e100002488003da52291434121101c2000ba02e8005d01740e1016710a241a5159449101e4401174da112c412110004d1008401084000d220018203046001c20009a2038460001411000851000e10005510382000ea20027a2 ++
  unpack 128 0xba060804210840008a20018203046003c2001c2038460000a5103c2001c2070400124400704001d44003c44005f440f0800708002e8005d017405d0083216885da3c894e209088020c85a22588f22538824222008421000be9d6a5948d8220008a2003c20018200212200182001022003122 ++
  unpack 69 0x13040038400304002144003840070400008a20021220000e1101c200382001c207040000aa200004d1000a510015d101c200005d017405d

private def key56 : Key := (11,33,[33,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof56 : Closed key56 :=
  certify_block key56 [key55] data56 (add_closed proof55 nil_closed) (by decide +kernel)

private def data57 : List Nat :=
  unpack 128 0x110840100401ed2afa824224200c100c004108004ea2021000504408006211000d540e7a6289a5223487c20328873d3d84d2911a4065102083d94d7d57c49651e540dd11ecaaf2abe24b281ba2021c2557b55e97084c5910c44e12d232af4b842218881000af2202073d3d844690194504383aaf292ca06e8904200802008057855dd01e4480200802010 ++
  unpack 128 0x18910015d10045d1015fd1000d515e42d5199441d01644015e42d517e4399107405910af261c8bf21cc80b2200e7a0ea88b21f080ca200e7a0ea91da23487c20328873d36248ed11a406510045d10073d07544590f8406510073d07548ed11a43e10194439e9b1247688d20328807b291a25088f2a06e8807b291a2afc92ca3ca81ba23d9691d57e496503744026244018844015e42d5107405910af261c873202c89c2907543e10194404a812a070a41d50f84065 ++
  unpack 128 0x6a8c421128ac224880f2200c4211286ca34e892203c886211f243651a7407910202bc854a1e6883a02c8802bc854a2da873220e80b2215e4a6116d43990164401cf47d125743e10194401cf47d131744690f8406510e7ab0098ba23480ca2040022e880310844a24880f222108401000ec95f21148a003488000214400304030000428800042440000aa2003b220304002044004a440020440 ++
  unpack 128 0x1740c1008421080011440030403021e1000e100c00124400704030200076440f08007080604005d01740310844a2b0882a24880f2200c4211286ca20a892203c88c021084003b257c8a1a1148810000008000003011440078400304030010f0800012440000aa200092200009d100009e8810003b22 ++
  unpack 128 0x9a2000aa20009a2010802008401a440030403021c100075100c053b5ccd55252111c342b9087467506f4c41101cc94835cc525b5cc145649d106f4565120440530f5175100c02008021004d10200057440035582001c20018201800838400704007040e0800015440000ea204000be880e100002ec005d ++
  unpack 118 0x206a440010842118200182018042108c100c4210860020c1000e1000c100c0038400012a04a8182010840108022880060806078400384030009503840013440300840108e1000451001e1000c100c0041c2

private def key57 : Key := (11,24,[24,20,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof57 : Closed key57 :=
  certify_block key57 [key54] data57 (add_closed proof54 nil_closed) (by decide +kernel)

private def data58 : List Nat :=
  unpack 128 0x7c203288802008021000ecd7635d68452204000708808401820009220020840004510009d100084000691003c5100100014a2001aa8184438914349c959d422910c2257c8a1a4e484522041051a89d27c297ea5388242228d55f53e14bf5048440429a2616ac0a302892203c894d1577560518140791020003c44041084200800574a952a444842008 ++
  unpack 128 0x4382000ea20384718880001d440040440e09055100100039220280070807ca96a225880f2204005510013d10122529b487d01644004f440056440017410000ba001740310860a150acfa24880f2200c4218286cab3e892203c886211f2436559f407910202bc872a17eacf220e80b2200af21ca8b6ab3c883a02c8857929845b559e405910073d15c485d73a43e10194401cf45713175ce9 ++
  unpack 128 0x40041c20009a20059a20078a200004d1002cd101065100e35100100028220010a200010910007b4a4522868242204382000ea202bc25a89f0a03c88003a88002ec0002e8005d0704059c429106f4565124407910045d36844b1048440800ea2024123c6880a61e883a02c8804c4a43a43e80f220020220108020084028006080c120ba2 ++
  unpack 128 0x20000f11001411000851000e100f6948a450d04844004244007040022400448382000ea2000ba0017405d000ba010642b9087568129c41211004190ae44b15a04a710484420c9b42258ad020908801d685220de988224880f220075a14890fa620892203c880950012a00eb429106f4c4112440791003ad0a4487d310449101e4440108021000bed7735da8d822000d220000851000c10009d ++
  unpack 128 0x100e411003c5100005288013a881e100002488005996bbd2ca4229100049100004481120708002e80ba02e8005d0384057f44e909c48bd29c41211001d92be450d08a44001344002540950009a2010840108001a440030406081c1100004288007080e1049a20000a5101c20009a2038412688000134400b3440e08715 ++
  unpack 128 0x2ea20021e1000e101c20e344000092200382070438488008000a5103c2001c2000ba0800ba02e806110e2432d302567508a44018443891434c0959d422911004210800574a953b34a9110200228800f080060800248800f08000124400008a20013a20000e1101820010220031220013a2000081100189 ++
  unpack 79 0x260800708006081e1001070800e080001144001244007040000aa200006910009d10010001c2203840000bb0017405d03040210842000451000c10182

private def key58 : Key := (12,33,[33,18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof58 : Closed key58 :=
  certify_block key58 [] data58 nil_closed (by decide +kernel)

private def data59 : List Nat :=
  unpack 128 0x8210009d44042000a08810003fa007f408400275102084001411010420080210084018230010420013a8808400141102000ff4404200e118008210017d44042001868810003fa007f4084005f51020840030d1010801004010042001011010040108 ++
  unpack 128 0x4a44004341c1000751002751000751001011001411001fd003fa007f41c102bc504c4185156468101644009d44001d44073b454d11c4a5925e40651000950012a02356bc173c5b8d1c342b90874bf50614681101ced15344712964979019440200840108001d4404200c1002f5100104200094880840015d102000c644042000228805808800 ++
  unpack 128 0x400013a200005510010d0384001344004a4400134400b344005744007f400fe801fd0384001344004a44001344002540950009a2010840108001a44003040608c00010a2001c2000aa20026a20384001344004a4400134400b344005744007e4400c644002144003840708c000212200382 ++
  unpack 128 0x1c20384600200248800e08009488004e88000154400574408001fd003fa070806c085120d28aca24680f220100421080e081001144007840030400424400784000092200382002b220304002044001544002044006244004f44004d440162440f08000124400008a2005ea2000049 ++
  unpack 128 0x60800428800838400704007040e0800015440000ea204000ac880e1001c1000022880084880087040000aa20000551000551001600013d1020007f400fe818201084210002288006080c1180087840038400154400124400704004f440800135103c2 ++
  unpack 8 0x1304003840

private def key59 : Key := (11,33,[33,24,20,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof59 : Closed key59 :=
  certify_block key59 [] data59 nil_closed (by decide +kernel)

private def data60 : List Nat :=
  unpack 128 0x800ae8800fc88018c881c100075101c2300003a88008088004a80095000ea2013ba4b69a428ac93a2148aa1a3028f1a20280ca20100420080270400444111030400bd4400401110444009488008882220057440800319100111202220888182300100444111004ea20022208880141102000ff4400444803a8810002220044400000100000070 ++
  unpack 128 0x10040214400400451001e1000c1001091001e10000248800e0800ac880c10008110005510008110018910013d100135100589101c20009a20059a2005ea200004d100095025400268804210040100691000c1018230000428800708002a88009a880e10004d10012910004d1002cd ++
  unpack 128 0x851001070800e0800e081c100002a880001d4408001591018201084200802288006080c1180087840038400154400124400704004f440800135101c20009a20100421004011440608c08032a2001022300ef910018911810003f220032a200102230084 ++
  unpack 128 0xe10004d1008021004238400114400784003040042440041c20009a2000aa20009a2010802008401a44003040608c004382000ea2002522029db5eeaa92e7a8e1a27c84c260a86135ec880e649f32e62d7aae60d7a24e886128968da24b4d79b5e4880401004010802688100027a2030400384003040 ++
  unpack 92 0x103522000842108c1000c10080210846080c1180421080348800830400384003040021440038400012a04a818201084010802288006080c11800f0800708004a80095

private def key60 : Key := (12,24,[24,20,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof60 : Closed key60 :=
  certify_block key60 [key59] data60 (add_closed proof59 nil_closed) (by decide +kernel)

private def data61 : List Nat :=
  unpack 128 0xfe8108000aa20210004f4402074082108021008401820704400210070824d10000528808400055101080027a2001e2200dba20210070824d10008403821c54400021a042000948800fe83fa007f40840012910108002ba20103a042004010802100026880840108 ++
  unpack 128 0x1000551000910244009e8800488013510009102440e1049a20000910424400704004a44007f41fd003fa00244091002522001224210002688004881080304001244002100011440027440001c2202100e08084000751000a51006a5101080008a20013a200108000d220078a200010d0210001544007f41fd ++
  unpack 128 0xe12200010d00092200382000aa2003fa0fe801fd0384057644e909c48bd19d412110080210840384002440910304001244000123e10000248800e0800488122001d440024400ac88004881220011440027440001220248800027440000aa2003fa0fe801fd001220488005510009121080024409103040e0880002440851000e ++
  unpack 128 0x451000491001c100002a880001a4400274400021a0e08000154400704007f41fd003fa060804210840008a20018203040ba8800f08007080e1071a20000e1103c2001c2070400124400704001d440029440056440f08007080e1071a20000491001c10382 ++
  unpack 68 0x982001c2001820784003840070400008a20009220001f5101c200382001c207040000aa200004d1000e110013d101c200382

private def key61 : Key := (12,33,[33,20,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof61 : Closed key61 :=
  certify_block key61 [] data61 nil_closed (by decide +kernel)

private def data62 : List Nat :=
  unpack 128 0x81c1100071154440020444ec880038831222b144001c400fc8800389004910000388011104440c100049100008882220011440027440001c2200222088838200222088800751000a51006a51001112022208881820704400022208881c20934400014a200222088800551001110444009e88007888036e88008891c2002220888011100000040000018000040000018ca22 ++
  unpack 128 0x22880c102ea20032a20010220c04400294400654400204418088077c8800c489aa91000f110013510019510008110602201084013c200007101c40c1000491000038f84000092200382000e203880075100071002b22000e2401c407103040e0880001c40851000e10005510007101c4009e88003880135100071200e2c ++
  unpack 128 0x784003840070400008a20009220001f5101c200382001c207040000aa200004d1000e110013d1018201084200802288006080c102ea2003c2001c203841c68800038440f08007081c1000491001c1000751000a5100159101c20009a20100421004 ++
  unpack 128 0x210042304001144007840030400124400304002044006244002744000252203840013440e0800268804200802100691000c101820704400384001344070824d10000ae881c10007510005510007510010110080200802100811001f510005510182001c200182 ++
  unpack 128 0x1018205d44003840013440200802108022880c102ea20032a20010220c0440200842784000ca22030400384003040f080070800e0800011440012440003ea203040210802100451000c1018205d440078400384070838d1000070880e10004d10080 ++
  unpack 68 0x103522000842108c1000c10080210846080c100d22010842008a200182001c2001820784003040210042100451000c

private def key62 : Key := (13,20,[20,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof62 : Closed key62 :=
  certify_block key62 [key60,key61] data62 (add_closed proof60 (add_closed proof61 nil_closed)) (by decide +kernel)

private def data63 : List Nat :=
  unpack 128 0x13440200840108c1000451001e1000c1001091000c1000811001891002f5100013a880e10004d103820009a2010802008401a44003040608c003840013440708c00028220704001d44001544001d440040440200802008402044003844004a440035400002000000c00002000000c1f51000d5 ++
  unpack 128 0x40108401144003040608c003840013440200802108022880c11800ca88004088c0200842010a20001f510182001c2001820010a2001c2003820000451001091000070880c100842008401144003040608c00784003840708c00014a203840 ++
  unpack 128 0x4382000ea20384126880001d440040440200802008401a4406081c110202a8880040889d910075d1001891158a201004010802488008001f51000d5000008000003803522000842108c1000c10080210846080c118042108034880060800708006080042880060804 ++
  unpack 128 0x8420084011440030406081751001e1000e1000950012a070800268804010802100451018205d4400654400204418088004a8019510008110602201080213c20000451001e1000c10004910010708002688016688004e880001344021004010803488006080c103822 ++
  unpack 65 0x40d4880021084230400304020084211820304034880421080228800830400384003040f080070800025409503040

private def key63 : Key := (13,18,[18,17,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof63 : Closed key63 :=
  certify_block key63 [key57,key56,key58] data63 (add_closed proof57 (add_closed proof56 (add_closed proof58 nil_closed))) (by decide +kernel)

private def data64 : List Nat :=
  unpack 128 0x17a8800131401868712196a38a202bb227484e258aa392372881c10030d0e251c5110802008401a44003040608c000932402865a37288023687821388dc22038460004c5018aa15c843a3c28dca2018aa15c820a3c2a39237288c5512e41051e151c91b944031542b91e15c191b94462a89723c2b8328e48dca2200802105f55754d4da4444005e400bc800d50000080000030000080000030584006a8013d100161 ++
  unpack 128 0x2100851000e0a8182001c2001820010a2001c2003820000451001091000262818201084010802288006080c11800f08007080e1180013140e1015d913a42712c55a891b9440200840108c1000451001e1000c1001091000560a0e255ea38a201562402913237288064c87825ce8dc22 ++
  unpack 128 0x200bc9080bcb040e0881005e48401244004000bc800d5000008000003803522000842108c1000c10080210846080c118042108034880060800708006080042880060804200842008a20018203046001c20009a20100401084011440608c006544002044601004 ++
  unpack 128 0x20c1000e1000c103c2001c200009502540c1008420084011440030406081751001e1000e1000950012a070800268804010802100451018205d4400654400204418088004a8019510008110602201080213c200017905e40c1000491001005e48405e417903040e08800 ++
  unpack 128 0x2084000451038200027909e4084000451038200200fe83fa04108421008401820944400410803841f6880009e4279021007083ed1001007f41fd02100200842100c101084201000000800000306a440010842118200182010042108c1018201a44021084011440 ++
  unpack 128 0xbc818203840002f20bc9080bc82f2060825110000bc82f24202f2c104a22002f20bc908e10000bc82f200444111030407080080222088800451038200027909e400889011104440c104a220020088822207083ed100013c84f2004448088b041288810044408110b1a2004f213c80111238400401110444084018203840 ++
  unpack 77 0x904210844200401084221826080421080d4880042108802c206a83522000842108c1000c10080210846080c1008a20108423040040179

private def key64 : Key := (14,12,[12,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof64 : Closed key64 :=
  certify_block key64 [key48,key47,key49,key50] data64 (add_closed proof48 (add_closed proof47 (add_closed proof49 (add_closed proof50 nil_closed)))) (by decide +kernel)

private def data65 : List Nat :=
  unpack 128 0x4210042008a20018203040ba8800f08007080044800890384011b4d1509c48bd19d40a11008021004238404200c1000491000062a10001544041080200844200c1038220000c542000948808400802008021004d10100401080314003a880062800004000001800004000001818a00000080000037ed5fb17eb454 ++
  unpack 128 0x3040708004200022881c10000868104210042210060825110008401c20fb4400021a0420040108021182021004201a9100042108460800608040108423040608069100842100451000062b0400384003040f080070800022408903040 ++
  unpack 128 0x10842a9a205000002000000c00002000000e882108422100200842110c130402108406a440021084018a0d488002108423040030402008421182030402288042108c100003880e206080e1000038908401c40710304128880001c484200e2c104a22000e24211c200007102100 ++
  unpack 113 0x2410842110801004210886098201084203522001084201a9100042108460800608040108423040608045100842118200108030407080041080210884018209444002100200802108c10100

private def key65 : Key := (14,5,[5,3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof65 : Closed key65 :=
  certify_block key65 [key42,key24,key25,key44,key43] data65 (add_closed proof42 (add_closed proof24 (add_closed proof25 (add_closed proof44 (add_closed proof43 nil_closed))))) (by decide +kernel)

private def data66 : List Nat :=
  unpack 128 0x31a47e50ba426508045ad6b5ad6ac2d5a543710ab46f1b0a4c7114042450b048250aa414d10e4c6d31a47e50ba426508044b248a94b0948f948d42ad1bc6c21b076c19b05457522042450b05d1120942a9053443931b4c691f9426508045608ba1a638d81b604d80b600d7fa122829b5fc88735fad7e263698d23f285d2132840220255d0913a1222114a5294a5294a5294a5294a5294a528fa1118ca3f285d213284022a1f422d1f422 ++
  unpack 128 0x163e9b5a47cd8f2b4a86e291a855a378ba4ae90ba3ab509e8a7d2ad3ab4c9b5a30c8a022ba91021228582154829a21c98da6348fca17484ca100896a51bc5d257485d1d5a84f453e9569d5a64dad186450115d488109142c120942a9053443931b4c691f942e90994201158eb638d8db63494eb632ad2ae8cba2a1b8a46a1568de3630d8bb62cd8ab6289f4ab4c9b5b6268c326388a02440848a160ba2241285520a6887263698d23f285d213284022b126c4529d5d19b1043717456c3d16e52350ab46f10964a7531c4dad14042c1b0e48250aa6c35b0c414d10e4c6d ++
  unpack 46 0x1294a5294a5294a5294a5294a5294a5294a5294a2d6445ac8a94b236c89b216c8174a4b393d14fa5

private def key66 : Key := (1,38,[38,96,80,72,68,66,48,40,36,34,17,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof66 : Closed key66 :=
  certify_block key66 [] data66 nil_closed (by decide +kernel)

private def data67 : List Nat :=
  unpack 128 0x53e94f291eac8237896ba2f89b6a758d963656d95215694fb65294f2e98a47a12ca4725ae8be27d691f2e9a9493650d93b64c9b6364aad5253cba6291e84b291c9f525ae8be26388a02e96848a160d92241285520a688723f285d213284022c630a5294a5294a5294a529580000004000001d169112d122318568d0af4da92d5454a4210d6b5a5a244630d7dab46857a6d496aa2a4168910080200802009a040140026a2 ++
  unpack 128 0x147d08814a42105294a5294a5294a5294a5294a5294a52b05ac8b14c59f2156d9eb678d9da7d4d9d2502ba5259cd9caa909f5a47cba6a2dc9f4b670d9bb66cba7a43294fa2ba9102b528de28b08e4ab58d9aae9ca47ae8694fa2ba9102b528de28b08e4a6dad9a2758d99ab509e8a6d68c322bad992440ad5b662b69a3928a02b4eba5a1228583660904a154829a21c8fca17484ca1008b18d6318b2f46f1b2e48810d648b5b2d5d392204359 ++
  unpack 128 0x7d691f2524da22440da1a7d4a48253aba92ea29b62b5494f26dc98e2280848a160ba8241285520a688723f285d21328402275646f1b425d591bc44757554881b415d552205c8909142c1209414d10e47e50ba4265080443128c4b6809b621568de367e916aea8ad5a6d8855a37896ba53aa48a53e94f26dc9b6a75884b291c86b2ea696ba92094ea92294fa53c9b727d691f252484b291c9f525aea48253aba92ea29b62b5494f26dc98e21228582ea0904a154829a21c8fca17484ca10089649110845294a5294a5294a ++
  unpack 128 0xa52945ac88b591108422940a52108435ad6b5ad294a5294a5294a5294ac16b22c63185294a5280a5294a5294a5294a5294a5294a5294a516b222d6454a4210b4c4a7d58d5d3db4b6d29b496d2150856b55ac6d1d7546d195ab4db10ab46f12d74a754914a7d29e4db936d4eb1b4546f17534b5d4904a754914a7d29e4db9 ++
  unpack 128 0x16b5ad65029484210b5ad6b5ad6b5ad6b5ad6502d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad65294a528fa1102945a444b488ad45b504b39b4f6d3923e6d351d64f315a342bd36a4b551026a22108421084210842108421084210842294a5294a5294a ++
  unpack 128 0x182010842009a8008a20035e10000248800d00761051c206804d100095025400268804210040134034880002144002d72085382000ea201b7a0800ea200202200c4a004044021004010045001a8500551035004f440d02b220521086b5ad6b5ab5ad6b5ad6 ++
  unpack 14 0x1304006a0e1001a0184061

private def key67 : Key := (10,34,[34,17,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof67 : Closed key67 :=
  certify_block key67 [key66] data67 (add_closed proof66 nil_closed) (by decide +kernel)

private def data68 : List Nat :=
  unpack 128 0x160dbdb6f493322ec8b2a0768c622108d32230877a31687721da8c5215e85d2132840223f04fbd5b745bd0a042dd10f47ed1fa4635141421509142c13ee450508542454944dcd24942f1372499d0b7452116e4999176459503b4631108469911843bd18b43b90ed46290af42e909942011019b480f3a540dbca290bb32eca887a3f68fd231aadb210a848a1609f827de99d2ec8adbaeccbb2a21e8fda3f48c6ab6c842a122858383ee56d94944dcd24942f1372499d7644999176459503b4631108469911843bd18b43b90ed46290af42e9099420115bc22 ++
  unpack 128 0xc6a282842a12285824ce85ba2908b724cc8bb22ca81da318884234c88c21de8c5a1dc876a314857a13284022033694b8145bd0b758c976b42e909942011019b700bb5b6fe85d21328402276a45bd0a042dd10f5da518d450508542450b0499d0b7452116e4999176459503b4631108469911843bd18b43b90ed46290af42e9099420113b522de850216e887aed28c6a282842a12285824ce85ba2908b724cc8bb22ca81da318884234c88c21de8c5a1dc876a314857a17484ca1008a901e74a817685d9db7e45bd0a042dd10f44d9b7d6df10854245 ++
  unpack 128 0x47e09f7a63a8a422dc8b7a14085ba21e8fda3f48c6a282842a122858370c9b9370a8c6234c88c21de8c5a1dc876a314857a17484ca1008a848108b72adc22de850216e887ab768a0b708842a1228582b76bb6231aadd2282842b7069b92b72adc22de850216e8a437048c621de8c5a1dc876a314857a1328402221083ce950263a8a422dc8b7a14085ba21e8fda3f48c6a282842a12285827e28b2a0768c622108d32230877a31687721da8c5215e85d213284022033694842101e74a8176845bd76742810b7443d1fb47e9 ++
  unpack 128 0xfc9124aa1dadc3a15e840221e74a8131d452116e45bd0a042dd10f47ed1fa4635141421509142c13f1459503b4631108469911843bd18b43b90ed46290af42e909942011019b4a421083b6a8d48a422dc8b7a14085ba21e8fda3f48c6a282842a12285827e28b2a0768c622108d32230877a31687721da8c5215e85d2132840220336943f244066a4aa1da857a1008879d2a04c7514845b916f42810b7443d1fb47e918d450508542450b0499d0b7452116e4999176459503b4631108469911843bd18b43b90ed46290af42e90994201 ++
  unpack 128 0xb04fb91414215091525137349250bc4dc926742dd14845b926645d916540ed18c469911843bd18b43b90ed46290af42e90994201152908420b72adc22de850216e887ab76bb6231a8a0a10a848a1609f72282842a122a4a26e6924a1789b924ce85ba2908b724cc8bb22ca81da3188d321de8c5a1dc876a314857a132840223ee6e4918d56e91414215091499db9145bd0a042dd1484dcdb9042ddb8f6e390864901b8d4925b8c5dbd3a84595b8b56d1b8a5db92bc6e25b8844211a644610ef462d0ee43b518a42bd0ba4265080454a1f922 ++
  unpack 128 0xfda3f48c6a282842a12285827e28b2a0768c622108d32230877a31687721da8c5215e85d2132840220336948421076d51a914845b916f42810b7443d1fb47e918d450508542450b04fc516540ed18c44211a644610ef462d0ee43b518a42bd0ba426508044066d287e4880cd49543b50af42011019a3ce950263a8a422dc8b7a14085ba21e8fda3f48c6a282842a12285824ce85ba2908b724cc8bb22ca81da318884234c88c21de8c5a1dc876a314857a17484ca10088fc13ef4c7514845b916f42810b7443d1fb47e918d45050854245 ++
  unpack 10 0x879d2a04c7514845b916f42810b7443d

private def key68 : Key := (1,49,[49,96,72,68,66,40,36,34,24,20,18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof68 : Closed key68 :=
  certify_block key68 [] data68 nil_closed (by decide +kernel)

private def data69 : List Nat :=
  unpack 128 0x336948421294a4020808237a880cd94a5201040411e74a81b6a45217615d815b34fb514042450b06da5b686d9db666d957615d81b64469109f450108542450b04bb110844610ef43b90ed42bd0ba426508045294a4020808237a8a5290083294a40208082494a4020ca5201065294a4020808237a8a5290083294804194a52010640033686e289d7d1197a15e9b525aa8a9075f44021004 ++
  unpack 128 0x9480410104eadb725d89b71524d0ba426508045294a4020808237a880cd94a52010404176356d1b704595b6f4af11084461b6e43b9b6d42bd762524d0ba426508045294a4020808204aca5201065294804101046f51019b294a402080836d8db5a16eb10a92684ca1008a5294804101061294a52010652050dc5100a202880a202880a2028ca52010405101440510146402880a202880a32014405101440510146402880a20 ++
  unpack 128 0x421294a4020808237a886f514a5290082020dbbb6ec850216ead9ab6a8a0b6ea842a12285821de87721da857a1328402294a5201040411bd45294804194a5201040411bd45294804194a4020ca5294804101046f514a520106529008329025294804101046f51019b294a40208082ec6ada2b6adba213edb9a21088c21dc876a15ea49a17484ca100880cd94a5201040411bd4437a8a52 ++
  unpack 128 0x25294804194a529008320019b4a1b8a2033400002000000c051014405101440510146529008202880a202880a3201440510144051900a202880a202880a320144002880a202880a202880a202880a3294a402080823ce8d2a4ca850216ead9a34884fa280842a122858221088c21de877215e85d2132840220144051014405101440510146529008202880a202880a202880a2028ca52010405101440510146402880a202880a202880a2028ca520104051014405105290 ++
  unpack 128 0x4a4020808373c8a02b748a0a10a848b73a932a16e8a426e6bb7b73891f2b6a8a0a10adcda492dcd37328842230877a1dc876a15e85d21328402294a52010404184a5294804194a5290083294814a1b8a237145730bb8372edcb372a91f3728926b7269342adaa4b26d496aa20404442108421084210842108421084210840336948421094a4020808237a8a52900832948041 ++
  unpack 128 0x125d26542dd10f4fb514042450b044210ef43b50af42011019b4824ba4ca85ba21e9f6a280848a16088421de876a15e840221e7469526542810b7443d1a4427d140421509142c110844610ef43b90af42e9099420111f827de99d2b6e850216e887a34884fa280842a122858221088c21de87721da857a17484ca10088006680a202880a202880a2028ca5201040510144051014414a421084a5201040411bd45294804194a4020ca5204a52900820208dea2033652 ++
  unpack 128 0xcda421003369437144066a4ba4ca85ba21e9f6a280848a16088421de876a15e840220336948421049749950b7443d3ed450109142c110843bd0ed42bd08044066d287e4880cd49543b50af420110f3a34a932a14085ba21e8d2213e8a0210a848a1608842230877a1dc857a17484ca1008879d1a549950a042dd10f469109f450108542450b0442111843bd0ee42bd0ba426508045480f3a34a932a14085ba21e8d2213e8a0210a848a1608842230877a1dc857a17484ca100888421084 ++
  unpack 4 0x201d440

private def key69 : Key := (4,68,[68,66,40,36,34,24,20,18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof69 : Closed key69 :=
  certify_block key69 [key68] data69 (add_closed proof68 nil_closed) (by decide +kernel)

private def data70 : List Nat :=
  unpack 128 0x6e89f9a4b6adf251eadea1ae872aee6836a0968152249944023c440ba144031e44e12bd46c506d40b9023440498472924e45990dd412d02a44027844031e44e111246c506d40b9023457408e527788b321ba825a05489dc9100c7918244491b141b502e408d100c7913841e91b141b502e408d100c203080c2031e44e117e46c506d40b902344421080c0036d5bc6e7d23d42691134a15c896228e863a134889a512e44b1147431d09a444d29b422588a3a18e84d2203b8a2 ++
  unpack 128 0x400113a2078400009220009e11001f9103c200004910001ce86fa10e888205c88002488000274400092a284837a1ae825a2009fa2007fa205d624aadd5a046881754dd4a150bba214c811a2ba8437d0a842991b1408d101dd525451b902a440ba755b90bf5dcd06d40a915d3228485fa0da8b3205488027e880eea92a28dc8152205d2a7cca4da934ae027e8adfa220860aee8853205c811a2ba44d31ba34255102e89 ++
  unpack 128 0x72d34c43451e64401dc5dd90615259100ca13f547a90dd4255100c7d1001091000ef29ba27e692daef0ae2aeee86ba304836a096815226835dd91275259102ed13755711bb36ec92f96ec50c84ec90dd43e9095457608814024922024c23989a3ab8486ea0968152205d7a298926ab828f321f484aa202e1a2024c23989192b8486ea09681522bae4531bad57051e643e909544401004260044e8804d2857210e8a3a18e84d220500451001e ++
  unpack 128 0xc1429902e408d10e5a698868a3cc880efa9ba27e692dab7c947ab7a86ba1ca836a0968152231f440a008f1100c791384af544541b502e408d1012611ca49395c2437504b40a91009e1100c79138444944541b502e408d110802130001a4400304077c44013c49510bb437510041134c41a51e64405c34401fc440a010a2002edd5c74dd55c46ed95c66ed577b5de944142ed0c84ef10dd57051e643e90954402e9450911241b502a440 ++
  unpack 128 0x7e8adfa220860a14c81720468809d1000efa9ba27e692dab7c947ab7a86ba1ca836a09681522499440a008f1101c20009a20100421300279440011440078400113a20108a4aa90820da88039a92a233886ea2013c22016ca2053c200004910002c286fa150853204688027892a217686ea200822698834a3cc8803888a1217e836a0548803f8880024880077e4f9949b52695c04fd15bf4441 ++
  unpack 128 0xa6408d1001f910382002ef57835e097816ef17806eed1fd42b9147411d0324402a8800bba4f9949b5269bb95211bb844410a4429902e408d109fa205001fe880c1008421300011440030405c8440f08007080efe8800fc8814f080012648350cb41b51005850df42a10a6408d10004910001ce960a10e86ea200e2228485fa0da81522009fa2000922001df93e6526d49a5701 ++
  unpack 53 0x2608007080027944070800e080022744004d440a3840070400073a31c843a28e8192207040000aa20004950df41bd

private def key70 : Key := (9,33,[33,20,18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof70 : Closed key70 :=
  certify_block key70 [] data70 nil_closed (by decide +kernel)

private def data71 : List Nat :=
  unpack 128 0x4910004c88004910016bac00478880eba960aeb88152201f636b888936b6836a05488991041d6d75a5d650954402645d61b5a5d5d2d8440264600492440b594405b156c1b584ef50dd412d02a440b576d59b556d511e643e90954402644105b156c117b4ef50dd412d02a4403080c2030816c55b04d293bd437504b40a911084203001d14dc1b53451d0324501a345ad0d9429904740c910d1a3e486ca14c823a0648816a48810 ++
  unpack 128 0x4206318c6318c6318c631b047e8b14c11fa2c608fd16306318c6318c631b047e8b18c18c6318c6318c6c11fa2c6306318c60019b45b2446ca88cbd0af4da92d545481b2a20000cd802804924407080026880601084c000cd04280228800f0800264410f0800 ++
  unpack 128 0x6318c6c18c63180066d286318c6318c6318c631b047e8b047e8b10c608fd16306318c6318c631b047e8b18c18c6318c6318c6c180066813a2365440348a9484206ca8bc2a1b2a2318c6318c631b047e8b18c18c631b06318c6c180066d290 ++
  unpack 128 0x2d6b5ad6b5ac60019b4a2d922033409d15ad6b5ad6b5ad6b5ad6b5ad6b5b0001a454a4210b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5b0ebc8b18c630001a4545b244066d29084206318c6318c63608fd16318 ++
  unpack 128 0x66d2108019b4a5ad6b5ad6b5ad6b180066813a203340691529084216b5ad6b5ad6b5ad6b5ad8000d22a52d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5b0ebc8b18c6300b636d89b614b5515b036bedaf25aa8809d1019b4a421085ad6b5ad6b5ad6 ++
  unpack 128 0x2010842008066c00451000066f8400019a3b0828e1000cd01344002540950009a2010840100403340691000066c29c1000cd80000040000019004033600a003fd10182001c20009910428e10004c8c3820009910154400132300500478880c10084213000114400019b0a78400019b0012440 ++
  unpack 28 0x40d48800210842019b0a30400019b070800018406101840c

private def key71 : Key := (9,24,[24,20,18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof71 : Closed key71 :=
  certify_block key71 [key69] data71 (add_closed proof69 nil_closed) (by decide +kernel)

private def data72 : List Nat :=
  unpack 128 0x8091689da6a08152205ed270e880a944836a054897f9142440506d455d02a4408004fd102f65100b690894561105429904740c9100fe50a943cd0d541b502e408d10013510205b4844a08c882a14c823a0648af610a944ad0d541b502e408d103f22016d2182823220a853208e819222da45ad04644150a6411d0324402da42250d944150a6411d03244421080c0030dbd75e194a14519140dd913e450d23d46ed146446ec95f228691ea3768a32202e622 ++
  unpack 128 0xa91012a0025407f285aa0f490320da817204689e21075492d334437504b40a91100420098002b2201bb21c484c247a8dda28c88dd913e426123d46ed14644001144007840002b22043c2000049100009a8800248800027440003f2204000fc880918928a69a8192205ee2712843af0e8a3a0648980118e421d147441503244081f3a29a945a0468817b6953a0dea51a14c811a25ff437d06f42990d5408d ++
  unpack 128 0x1fe88027e8803f8880042880012648350cb41b51005850df42a10a6408d10010910001ce960a10e86ea200e2228485fa0da81522009fa200e5a276868a0968803b890620c287d2200e2228485fa0da8152200ee2418830a1f48806b2b42a238a522203c4a7ea90ba1ba84aa2024ca2018fa2011e2201fca16a8cca40c836a05c811a205eea0ea88b266886ea0968152200632201fca16a889240c836a05c811a278841d53bc4cd10dd412d ++
  unpack 128 0x8d10041113b41a504b44020e483112843e9100aa1142440506d40a91004fd1007f11003fd100b690894561256429904740c9100fe50a943cd20641b502e408d100135100b6908942a1256429904740c91012a04a80b690894119256429904740c9110840130001a44003040162440021440038400c644007e44013c45350bb40b910041113b41a504b4400c644010444ed069412d10083920c44a10fa440 ++
  unpack 128 0x7080026880401084c0013d10200228800f0800056440f08000124400026a20026a20108a4a2908208e88039a8a6a338817220026a200e6a29a8ce205c8804a089da41e825a2003f22003f22016ca20784000092200039d18e421d14740c9100049100004e8800125437d06f429902344007e44013c45350bb40b910041113b41a504b440125437d06f4299 ++
  unpack 128 0x2000aa2002c0015521be8eaa14c811a204000fc88018c880c1008421300011440030401a944087840038401b7440012440070402184408001f9103c20008592c2456d0a64400e74639087451d0324408009220003f9255426106d440125437d06f4299023440027440005b24a8820a1ba8805508a12202836a0548810009fa2007fa2 ++
  unpack 69 0x2608007080004f4408384007040002b2207040000aa20001351020004d44070800e08001264fe10cb48f509a44087040000aa200046d18e427114740c9

private def key72 : Key := (10,33,[33,18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof72 : Closed key72 :=
  certify_block key72 [] data72 nil_closed (by decide +kernel)

private def data73 : List Nat :=
  unpack 128 0x22e53792de4378ede3378ade22b92871247a863a13488069100004288002784406080040880ee4880b428814e08093883aa22c9de21ba84aa20174a28488920da81522000ea205e1a46894237848f325b08806509faa3d486ea12a88178288003a880ef29ba27e692daef0ae2aeee86ba304836a096815220404402100401004bc05e0d7825e05bbf5cf5bbe47f513a451d04740c9103f22050018c8800000100000060000100000074 ++
  unpack 128 0x199494d06d40a910127d0b5444925341b502a445d2ae5a224929a0da81522024f20ea88b251086ea12a88093c83aa3d494421ba84aa2200802100411b463909c451d03244004d440011440078400113a2078400009220009e11001f91028e1012750a943cd2ea41b502a440161437d0a8429902344001344049c47d125753650dd425510071114242fd06d40a91004fd10004d1008420080 ++
  unpack 128 0x2e440708003080c2001840e1012750a943cd2ea41b502a440161437d0a842990234400134402100420080348800211453521041b5101df1101c205e9ab8e9baab88de92b8cde8b7a0de7a27685daf08a0b2144834a19094421ba8f321f484aa202e1a200fe220010a2000fddbce4fd9bcd435d06d442c2ae5a15086ba4a6825a054881c102f31bcb5e11bca423d0bf432128843751e643e90954403080061000c2049f42d5 ++
  unpack 128 0x80e100003080c2030818201084200802288002b049452af4299101721103c200049914d432d06d44077f44007e440f0800bd66f557856f511104299100c200184061025021128ac26928532046880940844a1509a4a14c811a220084200824c9fc219691ea1348800228800f080022744060800408804f08805b2881e100002488000e7437d0874441 ++
  unpack 99 0x40d4880021084230400304020084210cb910182001c20009e51018201080210802288006080b90880e10004d1008020084213ca2002b2205182001c20009e5101c20038200089d100135

private def key73 : Key := (10,20,[20,18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof73 : Closed key73 :=
  certify_block key73 [key71,key70] data73 (add_closed proof71 (add_closed proof70 nil_closed)) (by decide +kernel)

private def data74 : List Nat :=
  unpack 128 0x3751007f1100075102f8978c58254446f85be05e2d0d16f7d04c41854d8454d11c4c9d1e652594a44b61100c7d1020031f44049f43911274ca906d40a910127d0e4444932a41b502a445d2ae5a22499520da815220412790e844d52e8437509544049e43a11ea4ba10dd4255119437bc8f525d086ea12a880f148d423ac993a3cc96c2203c52350b01a64e8f325b0888020080200864c8c725ce8a3a06488100026a200b1220000004000001c000002000000d6bd ++
  unpack 128 0x1b502a4403ec41310bf49d506d40a91100420080215627f0913247a84d22000d22000085100009a881070800268800fc88002688016688027e881000fe220704049d41310614ba906d40a91005850df42a10a6408d102003a8809388a9a238a6ca1ba84aa200e2228485fa0da8152200202201080200802280021143d521041b5100b651021c1004f113942ed ++
  unpack 128 0x73a31c843a28e819220009a20012a04a8004d1008420080200d22000ac11874abd0a6440162440021440009321ea865a0da88018c8800fc880e1004990f5432d06d4400c64400134400e744e508743751003fd1004fd1007f110128108f434532c42990234404a0423d0a84cb10a6408d10b0b7c6854265885320468807d882620c293aa0da8152201f6209885fa4ea836a054880950012a03ec413106149d5 ++
  unpack 128 0x28e8803528810f0800216461d15b42991006dd10004910001fc87aa130836a2010c2204000fc880f1a85a2176a0ea28e8192203c6a168843a83a8a3a064888021080215837ca957a9428a3220400451001e10000ac881e1000024880004d44004d440608004088009a8800408800c48800fc8800fc8805b2880e102f910a241a560e4299023440 ++
  unpack 128 0x451001e10000ac8810708002688009a8800268804200802100691000c1005891021c100075100319100075100101100802008021015910200056440608007080004f4408384007040002b2207040000aa20001351020004d44060804210802008a20011213fa511d ++
  unpack 91 0x40d48800210842304003040200842100551020c1000e100009e880e100004a812a060804210042008a20018200d4a207840038400254004a81c20009a2010042008404f440

private def key74 : Key := (11,18,[18,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof74 : Closed key74 :=
  certify_block key74 [key73,key72] data74 (add_closed proof73 (add_closed proof72 nil_closed)) (by decide +kernel)

private def data75 : List Nat :=
  unpack 128 0x404110f541a502344020e44e512840a91001c910083913944a102a44051d4ddd51c42551005411020013f4401fc4404a5423d0d1448d0a6411d0324407914131061448906d40b90234400504408252a11e8232246853208e81922790413112b448906d40b902344030800610184094a847a1b2891a14c823a06489e4104c455912241b502e408d1100421018001c22041e3d1b64b294a14b712db44f1e9d6a594a50a5b896da203c722 ++
  unpack 128 0x468800788804a087aa41e811a2028fa272a8f205488019c8810003f22016ca202e6a16885da3c88a3a18e84d220252a144834a246853208e819220014a20417350b441051e4451d0c74269100c203080c205cd42d112c4791147431d09a44421080c000691000c1002751020042880070800a08800848800e0800e48810003f22009e230e85da06488020887aa0d2811a2002822 ++
  unpack 128 0x1820025220429e1000e10015d10200248800e0800be88004e88000154400764408028007e4407080026880401084c001f51021401144007840001c22043c200004910000528800248800027440001e22040009a8804229fd242084d2200e6a30e8ce206488005288101cd461d19c40c91009410f5483d ++
  unpack 67 0x982001c20001f51021470800e080003844087040000aa20000a5100055100160000f110200a00135101820108426000228800

private def key75 : Key := (11,33,[33,9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof75 : Closed key75 :=
  certify_block key75 [] data75 nil_closed (by decide +kernel)

private def data76 : List Nat :=
  unpack 128 0x29e9faa11681721f4880696bcc211681722ae8152202e52205faa20135216a8cca1aa81720468806f083aa22c8aba0968152200632201bc20ea88b22ae825a054880f2691a2508bc921f484aa2007fa2009fa20135216a83d21aa8172046883253f741d524b455d04b40a91064a192803250135216a8bf21aa817204688fdd07547cd157412d02a4440108401000ac8800e4dfa2f0c96e228c88c8113e450d1bb45191190257c8a1a3768a3220110a2 ++
  unpack 128 0x40021440038400c644007e44002144000932584865a08e88016c86fa082863a05c88008488000e7495508740b91003a914241ed047412d1004fd100b2d101e7114d456102344043a44ed0f340a9100319101e6d08941194a3411d02344f34854a256a51205c815220ff4403b552a9046411d0d5408d1010e913b43cd02a440799483125742551004b51424119047412d102fe10a9422d4a240b902a457ee8fa2774dfb209684aa2 ++
  unpack 128 0xf9d14d4a2d02344048b44ed35040a91002d90df41050c740b9101e6d2a741ed4a3411d02344f349c3a69ea51205c815220ea450907b411d04b4402ff52a907b411d0d5408d100b2d102fe5100de50894561105411d03244026a42a50f3435502e408d1001351009a90a943cd0d540b902344037847d1257455d04b40a91001f91001f9100de50894119105411d03244192864a19280de50894365105411d032444210802000691000c100589 ++
  unpack 128 0x2e5220704005940751001011008020084200165002b22002ca0228800f0800056440f08000124400026a20026a2078400009220003f918e42611bb411d100049100004e880015a437d0c2431d02e44007e44021844048c494534d40c9100f9d14d4a2d02344004d440bfb4e250415e1d0c740c915fd254e8a22946823a046881f9100ed93fd41050c74415032440 ++
  unpack 128 0x1ce92aa10e817220092a4a8837a0968801d48a120f6823a0968801d4a5520f6823a046880596880596880e10004d1003250009a2010802108001a440002cae10004d100165006322002ca0428800708018c8801ce906a10e817220092a582837a0968801fe88025aa55208c823a046880084880005945852c142a104b4401c45d690bf43e910016500a7af30845a05c81522002ca0 ++
  unpack 128 0x2ca015a4ff50c2431d03244005940430880c100842108005940451001e10000ac880c100081100135100589103c200004910001fc8c721308dda08e880e10004d1005690df43090c740b9100319100861103c2000049100009a88024c9612196823a2008da4aa84e205c8800fc88016c9fea082863a0648800248800027440005b21be820a18e81722 ++
  unpack 61 0x98200016570800e0800059400ac8800b2b84007040002b2207040000aa20001351003f95d042611bb42691038200016501544005800

private def key76 : Key := (10,33,[33,20,10,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof76 : Closed key76 :=
  certify_block key76 [] data76 nil_closed (by decide +kernel)

private def data77 : List Nat :=
  unpack 128 0x32501622098845a25e817205488840100401140002ca27887aa1768172200822272834a0968800b2807f11001652c4439112744bd02e40a9100d450e844d5307412d0954401fc4402c4439107a44bd02e40a915ffa1d0925a60e825a12a88c7d100ee5bfe41e912f40b902a44035143a11354c1d04b425510016535143a10f64c1d04b425515fea350a1c37f887d25b088802008020080b280a315d047811bb426910016500dba2 ++
  unpack 128 0x80004d440211461d210411d1007350f5467102e44007e4402d9440708093a85120d28a2208e825a2005b21be820a18e81722009e21ea85da05c8809388f622509a7a05c87d220075228483da08e825a200fe220064a0446423d0d1460d047408d100b1104c418512f40b902a44007e440446423d046460d047408d1600a098895a25e8172054884fd1004b5c004119183411d0234402c4413106144bd02e40a9100d451534471307412d095440 ++
  unpack 128 0xc9401fe8801928174508f43450fd411d023440c06413106146cd02e40a910031910174508f41190fd411d0234580a82622568d9a05c815222008021004056440216701115b4b71146440011440002cbe100002488000594009a8800b2b84001344004d440c0342890694511047408d1030091ec44a147040b902a44007e4400b64ff5041431d0324400134402108020080b280d22000085 ++
  unpack 128 0xac8805609fd255e863a20156230e913208e88009a8802c4881e100002488000c94024c8c3a196823a20064a18c88019281e750b442ed169431d0324405d1428906943f5047408d100135101e750b44105169431d032444200840100691000c100589100499187432d04744011b43d509c40b9100319100319100085100024c9612196823a20064a00e743d508740b910049513941bd04b440 ++
  unpack 104 0x4c1000e100009e880e1001c10000ac8800ac880e1000192864a192818201084200802288006080352881e1000e1006dd100135103c20003250124400064a192803250384001344020084200809e8800228800f0800

private def key77 : Key := (10,34,[34,20,10,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof77 : Closed key77 :=
  certify_block key77 [] data77 nil_closed (by decide +kernel)

private def data78 : List Nat :=
  unpack 128 0x9ca150825a200e226ee85fa1f48801b68803889bba17e87d2203c4b81490ba94888004480089011e2200112019b439112746cd02e408d100c890e844d537a412d02a4400c344032243a11354de904b40a91030251a847597a043e90954400db4400ff44019b439107a46cd02e408d1255a1d0925a6f4825a0548836d1012ad0e8492d37a412d02a44ba48d42f42bd021f484aa220080200840014a2002b22017d236c8ada5b896da2 ++
  unpack 128 0x2389bd20968152200672200632200cd211e82321fa823a064889b104c44ad1b340b90234419c8804d882622568d9a05c811a221004010805000c1005f5101c20009a20061a20063220073a1ea843a05c88024a89ca0de825a20061a20092a272837a0968805509bba20287d22006da2007fa2007fa20280070801868801ce906a10e817220092a582837a0968801b688004480585 ++
  unpack 128 0x788802c488024c8c3a196823a2008da1ea84e205c88007888023687aa13881722015522728eaa09688019c88018c88018c8800428800042440001e2200932584865a08e88023692aa138817220067220011200e743d508740b910049513941bd04b4400ce44012544e506f412d100089022401fe8800448066908f43450fd411d03244019b413106146cd02e408d1000f110066d04c41851b340b9023440322454d ++
  unpack 128 0x3191000851000e1001411001091001c1000890011200e743d508740b910049513941bd04b44007244002243fd10008900cd211e868a1fa823a06488033682620c28d9a05c811a200282200cda098830a36681720468806448a9a2389bd209681522003922003f2200cd211e82321fa823a064889b104c44ad1b340b902344401080210007088003488000214400014a203040020440 ++
  unpack 128 0x2008da1ea84e205c8800788800448632200112020842d10bb45a50c742691006690a241a50fd411d03244002944019a428906943f504740c910066d1ec44a11b340b902344003c44004d44020842d104145a50c74269110840108001a4400304009d4400214400384005044004d440126461d0cb411d10046d0f5427102e44005044011b43d509c40b9100aa9139475504b44007244007e440 ++
  unpack 84 0x40228800f0800038440f08000124400014a2002b22015827f4957a18e8805588c3a44c823a20014a20156230e913208e88064c87aa5ce81722001e220026a200b122078400009220000a5100049100004481120126461d0cb411d

private def key78 : Key := (10,36,[36,33,10,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof78 : Closed key78 :=
  certify_block key78 [] data78 nil_closed (by decide +kernel)

private def data79 : List Nat :=
  unpack 128 0x31400fc8800628cd211e868a246823a06488033682620c2891205c811a200282200cda098830a24481720468806448a9a23891d209681522003922003f2200cd211e8232246823a064889b104c44ad12240b9023440e48804d88262256891205c811a2c07454d79e48e904b40a910a822009fa200cd22d68232246823a064880334847a1b2891a08e8192226c4131156448902e408d1100421004001c220018a5f48db259496e25b6880c50135a2 ++
  unpack 128 0x7910c742691006690a241a5123411d03244002944019a4289069448d04740c910066d1ec44a112240b902344003c44004d44020842d104147910c7426913cfa1448a22246823a064880f1101e7d0a24511123411d032458108f628e0891205c811a20ce44007e44020844b904147910c742691008210b444b11e4431d09a444210802000691000c1002751000c50214400384005044004244007040072440 ++
  unpack 128 0x401b744002144003840050440e08003a8800e48804308800fc880042880070800a088004482122003820011200224089001120e08003a8800a088003a880080880401004210007088009e8800000100000060228800f08000384400317c200004910000528800248800027440001e220018a004d44003148210b442ed ++
  unpack 128 0x890224089038400134402008421000fa8800228800f08000384406080040880052880352881e10000248800029440708002688007888036e88009a881e1000024880002944002240491000044811204480089038400134400294400134402100421000348800608013a880e10004d100141 ++
  unpack 128 0x182001c20001f5101c2003820000e110013d101c2003820000e11038200005510000528800ac8800ac880e100004481120448112060804210840008a2001820025220784003840057440056440f080070800ae8800248800e0800be88009a88009a881e1000e100089 ++
  unpack 1 0x2

private def key79 : Key := (11,33,[33,10,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof79 : Closed key79 :=
  certify_block key79 [key78] data79 (add_closed proof78 nil_closed) (by decide +kernel)

private def data80 : List Nat :=
  unpack 128 0x20018a042880070801868800848800e0800c8800c503ca2003149a90b546650d540b902344037841d5116455d04b40a910030d100de10754459157412d02a44079348d12845e490fa425510036d10093d0135216a83d21aa817204688fdd075492d157412d02a4403080061018404d485aa2fc86aa05c811a23f741d51f3455d04b40a911004210040014a20018a64089f22868dda28c880c50110a20018b4031754 ++
  unpack 128 0x4001d440040440200802108002944020a414011440078400014a20018be1000024880003c4400124400032206281e510018a6f2844a2b0882a08e8192201352152879a1aa81720468800788804d4854a1e686aa05c811a201bc23e892ba2ae825a05488019c88049e80de50894119105411d0324403080c203080de50894365105411d032444210802000691000c1005f5 ++
  unpack 128 0x53c2001c2001120022408902240e10004d1008021084001c220008a2003c20000a5100829a78400009220000f110008901244000112044d0004481c20009a2001e220009a2010802108001a4400304017d44020a6804288007080186880044821220038200112002268002241c10007510030d ++
  unpack 87 0x40d48800210842304003040200842101f51000c5a018ac1000e1000070880e100049e927a0a384000112044811204481820108421000228800608013a881e1000e10093d0127a0

private def key80 : Key := (11,12,[12,10,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof80 : Closed key80 :=
  certify_block key80 [] data80 nil_closed (by decide +kernel)

private def data81 : List Nat :=
  unpack 128 0x68d6537744710954401d1430501e45a011e22024ca2018fa200cda1c8893a2448172046881a32243a113548e904b40a910036d0ae412116801fe88033687220f4891205c811a2d255a1d0925a474825a054897491a85e8507343e909545a000c200184033687222fc891205c811a2d255a1d08f9a474825a054897491a8424107343e90954440100420080d00159100be91b64b292dc4b6d117d275a96525b896da20135a2 ++
  unpack 128 0x334847a08c891a08e8192226c413112b448902e408d1064a026c413112b448902e408d100c20308006100cd211e86ca246823a064889b104c455912240b902344312809b104c455912240b9023444200840100a00341868712196845220061a1c484522d003191014006836d0ae421d0484400db42b904845a007fa2009fa200e5a1ea868a046881a1dc44e506140a910036d0ae412116801fe8803b889ca0c281522 ++
  unpack 128 0x5a289d213882422004da2006322003f22009e230e85da06488020887aa0d2811a20053a2008221ea834a04688041c89ca25081522004da2006322008221ea834a04688041c89ca25081522004da2010722728942054880a3a9bbaa3884aa200b022007fa2009fa200fe2200cd211e868a246823a06488033682620c2891205c811a20053a200cda098830a24481720468806448a9a23891d209681522004da2006322 ++
  unpack 128 0x9a88039a8c3a338819220689410f5483d02344051f44e551e40a91034007e44007e4402d944020842d10bb47910c74269103433485120d2891a08e8192200cda3d889422448172046881a0026a201042168820a3c8863a1348b403080c2020842d112c47910c742691108420080d00d2200008510001d2880c100d855d4489908a4400a744016244002144000212200029d101c2 ++
  unpack 128 0x4522d008611001091001a15044b9041412110054112e412116805968814009fa207040d1ff381ae063816bd1227c84c260a8452098830a0468800e489f21148880200842034004f440a008a20035e10000248800d00159103c200340248800027440068009a88009a8804229fd242084d22068735187467103244025043d520f408d10340 ++
  unpack 128 0x4044060802faabaa6a68d8220074a200d4a2053c200004910001d2880e100d853c5478108a4400a74401b74400124400013a200029d103820168a33c86120908801368804308814003f2203840013440189400268804200842000691001a05046d915b46c11001411b646c1168036e88140214400681c913e426108a44007244f9 ++
  unpack 78 0x260800d384007040068009e881470800d7040000aa200340056440e0800d00aa2002c0068009a88140026a2030402108420340228800f0800

private def key81 : Key := (11,33,[33,24,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof81 : Closed key81 :=
  certify_block key81 [] data81 nil_closed (by decide +kernel)

private def data82 : List Nat :=
  unpack 128 0x1030752337071095440d005411004fd1003fd100a250c142a1120411d032440d29521ca85fa2d081720468818368ae242e8b3a0968152206800e4880512860a08c890208e81922d3d321ca895a2d0817204689e9515c5e79167412d02a45a000c2001840512860a1b2890208e81922d3d321ca8ab22d0817204689e9515c4ef5167412d02a4440100420080d000e11010f9c1a4ecd7a45e8d121f254a9d9af48bd1a2025622 ++
  unpack 128 0xafd0ae410519d431d09a447688522288890208e819220c9407688522288890208e819220184061000c202bf42b912c46750c7426911da21488aca240823a0648862501da21488aca240823a06488840108020140069c20009a206800a0880a0035c1000751034007244007e4400e743c108740c9103424a85f20de811a201542216880a054881a0039220092a17c837a046881a2a8442d10140a9 ++
  unpack 128 0x1c20009a2001e220028220026a200932402865a1348802368782138819220014a2008da1e084e206488055485f23aa811a2001e22002822008da1e084e206488055485f23aa811a2001e220155217c8eaa04688183e885b83c81522006722003922003f22006322015fa15c843a33a863a13488051285220de890208e819220014a20144a148837a240823a064880a548f1a2028b4205c811a2001e22002822 ++
  unpack 128 0x2e740c9103400294402ac48052264269103464c87825ce819220610a17ce102046881a001e220026a200b1220143a1c4865a6048dda28c881a2bf44e909c46750c74269100a2530b4755120411d032440d000a5100a1d0e2426130246ed14645a01840610143a1c48a1a6048dda28c88842100406806910000428800038440608004088005288013a88004288000424400014a2 ++
  unpack 128 0x34e10004d10340057440a010a20035c1000751034005f44004244006805510013d10340076440a001f91038206807510010110080200842034007d440a008a20035e10000248800d000e1103c20034024880002744006800528800ac880560a0e255e8a322068ab1201489909a44032643c1 ++
  unpack 128 0x1001a01544005800d000a51028005644060804210840680451001e10000fa880c1000811000e11001291029e1000024880003844070800268800528800ae88002488000274400014a20704001d44003c44005f440a00135101c20009a200c4a00134402100421000348800 ++
  unpack 39 0x4c1001a70800e0800d001f51028e1001ae08000154400680070881c

private def key82 : Key := (12,33,[33,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof82 : Closed key82 :=
  certify_block key82 [] data82 nil_closed (by decide +kernel)

private def data83 : List Nat :=
  unpack 128 0xef4906a176df4a1b0895a05cdf42096918a1f484aa20254a00424400254a062812a10018a7f68e6268e8b320968152203cba298926a46287d212a8807f881e5d14c493523143e9095440be75bfd56d5a2d4a44b61100ff10253a03fb473117b459904b40a91064af2c8a621a4918a1f484aa20c943250064a03fb473134a459904b40a913cb2298df3246287d212a888021080201e550018a5ba8972258863a134880c50253220018a005940062e800002000000c0c5 ++
  unpack 128 0x400c940026880420084200c85321400b2808a2003c2000ff10018be100002488004a94002488004a940c5025420031573d1384af51b140b90234403fb472924e459904b40a9100ff101fda39492722cc825a0548817e4a53a05cf44e107a46c502e408d1064a192864a05cf44e117e46c502e408d110842008001a440030403fc40062810a2002fc5bf06fbdbee57195ce6fb5bec6fadbea5ded ++
  unpack 128 0x84202cac1000e1000192818201080210802288000595c20009a201004010840594009e8800b2800004000001800004000001835220008421080b2818a0b2818ac10000b2b8400253a94e80165708000224089022408903040210842001650114400190a642f84002542642a5420f0800bf34089012440001120448112002240e10004d ++
  unpack 128 0x60804210042008a20018200252207840038400224004481c20009a2010042008407d44001144007840001c220018ae10004d1000a510004d1008401004200d2200182004ea20018bc10007510014110007510010110080200802100e11000c50027a20018a0000100000060628352200084 ++
  unpack 45 0x81a9100042108460800608040108420ca220018ac1000e10000fa880e100004481120

private def key83 : Key := (12,10,[10,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof83 : Closed key83 :=
  certify_block key83 [key80,key76,key77,key79] data83 (add_closed proof80 (add_closed proof76 (add_closed proof77 (add_closed proof79 nil_closed)))) (by decide +kernel)

private def data84 : List Nat :=
  unpack 128 0x1a851c200350e0800d00aa2002c00681005000fc8818d4280228800d43c20034024880002744006810003f22024624a29a6a064881a81f3a29a945a046881a48b44ed35040a9101d0520c5d01095440d020013f4405a1440c6a0e7e89f2286b9f247a8dda28c89cfd2be450d73e48f51bb45191030086b5a05210 ++
  unpack 128 0x840100403844001a4400010a20000a510214e08003a880078881001d4400404400ce44004044021004010045000c1005f51021401544004f4400c34408027a2002b22006da2002b220026a201004010040100a510200a0015910000002000000e1400000800000306a4400108421350a000004000001b040 ++
  unpack 128 0x1e1000e100061000c203081c20009a2010042100407d4408008a2003c20000e1103c200004910000528803b0828e10004d1000a510004d100095025400268804210040100691000c1002751000851000e10014110076105382000ea2002822000ea20020220012a00254003a8800808804 ++
  unpack 68 0x103522000842108c1000c100802108419444085182001c20001f51020e100003080c20308182010842008022880060800948810

private def key84 : Key := (12,9,[9,5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof84 : Closed key84 :=
  certify_block key84 [key67,key74,key75] data84 (add_closed proof67 (add_closed proof74 (add_closed proof75 nil_closed))) (by decide +kernel)

private def data85 : List Nat :=
  unpack 128 0x19c8800b082c201d14305032442c2872a0468833910202c2872a0468871115c40a912cd2200e222b88152221004010040280a00bea204016103554050030d1020a02801b68800b082c2026d4609023445d29d920548836d10205d29d9205488ca17a7425510e8a201942f4e84aa2c2370892d844401004010040014a204000b0800d5002ba2040161d68161 ++
  unpack 128 0x256a2b890ba0548800e48806ba809b50e542fd0234404ad457121740a91001c91012b515c485d02a440c255b29c244255100191003220064403a2860a064885850e5408d10392200b0a1ca811a21c4457102a4404a8009500b0a1ca811a21c4457102a44401080200800384405000a0000a510200b081aa3a2860a150819220136a1ca85fa046880078881026d43950bf408d1012b515c485d02a440 ++
  unpack 128 0x6ba807450a441bd03244026d478d101408d1000f11009b51e3440502344006441910032200db42b909a441ce8522064880f110039d0a440c91012a04a8039d0a440c9110840100402800608013a880a001c200282201aea070800268800a08805a289d21388242203d426168eaa03c8800e48800c880191001aa3a2860a150819220136a1ca85fa0468800a08804da872a17e811a2 ++
  unpack 128 0x6f40c910015d10203a285220de819220136a3c6880a0468800be8800c8832200db42b909a441ce85220648880210802001f510200348800021440001c220010a200010910000528806ba81820010220014a201b0aba8913211488095ce1325ce82422001e220032200644006a86da15c843a1348803a285220de819220014a200e8a148837a0648804da8f1a202811a2001e22 ++
  unpack 128 0x3ea2002c20b0800451001e10000fa8810f0800012440001c22000922000191800191001aa18687121968a322006da27484e213488007088100db44e909c426910074530b475503244002944006441910061a1c48a3222108401000348800608009488100214400384005744004244007040064410003220035436d0ae421d09a4401d14291 ++
  unpack 128 0x8008a2003c20001f51001610587c2000049100007088002488000224089002c202e81c20009a2001c220009a20012a04a8004d1008420084000d2200182002522002c20b0810a2001c2002ba200212200382001120022400b080ba0e08003a8800ae88003a88008088004a80095000ea20020220100420084 ++
  unpack 119 0x103522000842108c1000c1008021084553440802c206ab0400384000ca22041c2000191064419103840000bb0017405d03040210842000451000c1000551021e1000e100191003220c883c2001c2000ba0800ba02e81c20009a20100421080194440

private def key85 : Key := (13,12,[12,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof85 : Closed key85 :=
  certify_block key85 [] data85 nil_closed (by decide +kernel)

private def data86 : List Nat :=
  unpack 128 0x6322000ea200202200c4a004044021004010045001a0c343890cb422910030d0e24229168018c8814015440d18ab828a1fb826e09215c843a5fa82421ca85fa0548801b685720908b400ff44004f440d608af18bc5b820e07b81c860a1508c0a03c872a17e8ae21f484aa200e8a18280f22200802008026800ac8814002b220000004000001ae9a0d6b54000008000003000008000003afa6be5af8454 ++
  unpack 128 0x182ebd1227c84c260a8452148837a0468800e489f21148880200840134004f44001144006bc20000491001a002b22051c206804d1002cd1034004d440013440210802009a01a4400010a20003a51018201b0aba8913211488014e8802c48814e08003a88014e88003a880b42e0b2836b67382a89d2138a25a0908f1a20281522004da2 ++
  unpack 128 0x70800d00c20308182010842009a011440078400020220304017d55d535346c11003a51006a5103c2000049100019281c2000c20308006103840013440189400268804200840100691001a05046d915b46c11001411b646c1168036e8800428800d039227c84c21148800e489f21148b40018400308382068ff9c197061 ++
  unpack 128 0x206800a08814015440d027a2002b2206800e488009e881a05644004d4402008020080268007088140027a2000000400000183522000842109a608007080018940c100840108401144006815d2a54ecd2a44400574a952a44440100421340015440a3040069c2003820034004f440 ++
  unpack 128 0x40108026800fa8800228800d784000092200340038440a3840d009a20059a2068005288002688042100401340348800021440001c220304002044002944009d440a704001d44002944001d44004044003c44005044001d440040440189400808804200802008a0034e10004d ++
  unpack 128 0xd001f5101c2003403080c2060804210802680451001e10000fa880c1000811000e1100129103c2000049100019281c2000c20308006103840013440189400268804200840100691001a7080026881a002ba20010a20035c1000751034001840030838206807510010110080 ++
  unpack 66 0x81a91000421084d30400384000c4a060804200842008a20034e10004d10080200842680328881460800d384007040

private def key86 : Key := (13,5,[5,3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof86 : Closed key86 :=
  certify_block key86 [key84,key83,key81,key82] data86 (add_closed proof84 (add_closed proof83 (add_closed proof81 (add_closed proof82 nil_closed)))) (by decide +kernel)

private def data87 : List Nat :=
  unpack 128 0x7e83e20e2817a18a84b206c8462074816a19e84ba11c846a104841a08a81f207a8816da502e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d440b685c207e83e20e2817a18ae1db874846205a867a12e847211a8412106822a07c81ea2d6b5a0b840fd07c41c502f431509640d908c40e902d433d097423908d4209083411503e40f5102db40b841c502f4315c394259c38422103a40b50cf425d08e4235082420d04540f903d44962892c1118ca106822a07c81ea2a25822d25822 ++
  unpack 128 0x8c40e902d47a10b840fd07c41c502f4725097423908d4209083411503e40f5100d22a50259036423103a40b51e842e103f41f107140bd1c9425d08e4235082420d04540f903d44034882e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d440348b5ad6b5ad04b206c8462074816a3d085c207e83e20e2817a39284ba11c846a104841a08a81f207a88069152812c81b2f588f4211081d211c846a3ee841387aaed2106822a07c81ea201a4504b14587881f207a882e1 ++
  unpack 128 0x7c41c502f431509640d908c40e902d433d097423908d4209083411503e40f5102da17081fa0f8838a05e862a12c81b211881d205a867a12e847211a8412106822a07c81ea205b75ad6b5ad682e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d440b6d2817081fa0f8838a05e862a12c81b211881d205a867a12e847211a8412106822a07c81ea205b710d102da9628816da53109082710507c710102f5eb55da420d04540f903d440b6e1fb87c817af5aaed207c81ea209640d9 ++
  unpack 27 0x417081fa0f8838a05e862a12c81b211881d205a867a12e847211a8412106822a07c81ea205b6940b840fd

private def key87 : Key := (1,70,[70,80,72,68,66,48,40,36,34,17,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof87 : Closed key87 :=
  certify_block key87 [] data87 nil_closed (by decide +kernel)

private def data88 : List Nat :=
  unpack 128 0x106822a07c81ea201a454a421009640d908c40e902d47a10b840fd07c41c502f4725097423908d4209083411503e40f5100d22d69ebd07140bd0c5564d40071191e85eb93ff425d08e4235082420d03e40f51200a08a81f207a882e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d440b6d2017081fa0f8838a05e862a12c81b211881d205a867a12e847211a8412106822a07c81ea20b840fd07c41c502f431509640d908c40e902d433d097423908d4209083411503e40f5125822 ++
  unpack 128 0x41a08a81f207a8816da52108402e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d440b6d2817081fa0f8838a05e862a12c81b211881d205a867a12e847211a8412106822a07c81ea205b5c1d105c207e83e20e2817a18a84b206c8462074816a19e84ba11c846a104841a08a81f207a8816da5210805c207e83e20e2817a18a84b206c8462074816a19e84ba11c846a104841a08a81f207a8816da623a209640d908c40e902d47a10b840fd07c41c502f4725097423908d4209 ++
  unpack 17 0x20b840fd07c41c502f431509640d908c40e902d433d097423908d4209

private def key88 : Key := (1,78,[78,80,72,68,66,48,40,36,34,17,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof88 : Closed key88 :=
  certify_block key88 [] data88 nil_closed (by decide +kernel)

private def data89 : List Nat :=
  unpack 128 0x62abb284b206c8462074816a19e84ba11c846a104841a08a81f207a8b14c05c207e83e218aaeca12c81b211881d205a867a12e847211a8412106822a07c81ea2c6358c602e103f41f10c5576509640d908c40e902d433d097423908d4209083411503e40f5163185294a5294a5294a5294ac0016da2ec225d64463084121c0aeba95e8a948421ad6b4bac88c61c3742090e0575d4af45482eb220401400e7a2 ++
  unpack 128 0x20d04540f903d458c6318888b18c6300000008000003a2ec225294a5614005b69484210d6b5ad6b4a5294a5294a5294a529580b840fd07c41c502f431509640d908c40e902d433d097423908d4209083411503e40f516318c294a5294005b6948420a5294a5294a5294a5294a5294a5294a5602e103f41f1 ++
  unpack 128 0x2c6b1ac6b180b840fd07c41c502f431509640d908c40e902d433d097423908d4209083411503e40f51629809640d908c40e902d47a10b840fd07c41c502f4725097423908d4209083411503e40f516309628b18c04b206c8462074816a3d085c207e83e20e2817a39284ba11c846a104841a08a81f207a8b14c04b206c8462074816a3d085c207e83e20e2817a39284ba11c846a104841a08a81f207a8b18d63187af41c502f43155935001c4540e902d47a17ae4ffd097423908d4209 ++
  unpack 128 0x63180b840fd07c41c502f431509640d908c40e902d433d097423908d4209083411503e40f516318c04b206c8462074816a3d085c207e83e20e2817a39284ba11c846a104841a08a81f207a8b18c6300000008000003a52108602e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d458a602e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d45809640d908c40e902d47a10b840fd07c41c502f4725097423908d4209083411503e40f5 ++
  unpack 128 0x11c846a104841a08a81f207a8816da402e103f41f107140bd0c54259036423103a40b50cf425d08e4235082420d04540f903d449648f429668e4a12e847211a8412106822a07c81ea27b0420d04540f903d44966862a964867a12e847211a8412106822a07c81ea2052908421ad6b5ad6b580b840fd07c41c502f431509640d908c40e902d433d097423908d4209083411503e40f516298863017081fa0f8838a05e862a12c81b211881d205a867a12e847211a8412106822a07c81ea2 ++
  unpack 128 0x11081d205a867a12e847211a8412106822a07c81ea2c5310c6358c6176d7b241c502f4315c485ec508840e902d433d08e4235082411503e40f5163185294a5294a5294a5294ac18ca106822a07c81ea2c6318002da966862a964867a12e847211a8412106822a07c81ea2c6318c012cd0c552c90cf425d08e4235082420d04540f903d440b6d2908435ad682e103f41f107140bd0c54259036423103a40b50cf425d ++
  unpack 99 0x40b6ea00b6e816d05b69484210d6b5ad6b5a5294a50016da52108414a5294a5294a5294a52b0a002db4a2ec2205b54a5294a5294a5294a5294a5294a5294a5294a5631297b241c502f4315c495ec5

private def key89 : Key := (5,66,[66,48,40,36,34,17,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof89 : Closed key89 :=
  certify_block key89 [key87,key88] data89 (add_closed proof87 (add_closed proof88 nil_closed)) (by decide +kernel)

private def data90 : List Nat :=
  unpack 128 0x1c0822a07c81ea203371e910a4a23284fa05a850237e88538f29112320884a37c89a22e28802222870208a81f207a880cda63c224210840a4a5c488ca13e816a5c2850237e88523e2a03210a8c822128df22688b922e28802222870208a81f207a880cda63bb8ecbd638eae3a21408dfa214b3eb8e68c82212976a34a86b210a87bb8e48c625da8d2a1ace38b8e0e37a73484fa05ae3738da8b2237ce3622688b922e288022228702974822a07c81ea2c6b71a91bf442924371a519044251be44d117244010e0411503e40f51202a2 ++
  unpack 128 0x50237e885234884fa444842a320884a37c89a2200888a1c0822a07c81ea2033694149446509f40b510a5efd1a4427d222421519044251be44d110044450e0411503e40f51019b9028702444e4038fee3f237ee3ea07c81ea240544802a5d208a81f207a8a9440544802e3e2974822a07c81ea28202a240171ed4ba411503e40f510a4a5c488ca13e816a5c2850237e88523e2a03210a8c822128df22688b922e28802222870208a81f207a880cda50525119427d02d42811bf44291a4427d222421519044251be44d11004445 ++
  unpack 128 0x69109f4889085464110946f91344401111438104540f903d44066e42280c842a3208852f808d2213e911210a8c822128df22688b8a200888a1c0822a07c81ea203350842108421084210840a4a5c488ca13e816a5c2850237e88523e2a03210a8c822128df22688b922e28802222870208a81f207a880cda50525119427d02d42811bf44291a4427d222421519044251be44d110044450e0411503e40f51019b906850237e88539048d2213e911210a8c822128b92200870208a81f207a880cd149446509f40b5 ++
  unpack 107 0x21494b89119427d02d4b850a046fd10a47c5406421519044251be44d117245c510044450e0411503e40f51019b4a0a4a23284fa05a850237e885234884fa444842a320884a37c89a2200888a1c0822a07c81ea20334525119427d02d42811bf44291a4427d222421519044251be44d110044450e0411503e40f51019a29288ca13e816a1408dfa2148d2213e911210a8c822128df22688802222870208a81f207a880cda50525119427d02d42811bf4429

private def key90 : Key := (1,70,[70,96,80,65,40,36,34,24,20,18,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof90 : Closed key90 :=
  certify_block key90 [] data90 nil_closed (by decide +kernel)

private def data91 : List Nat :=
  unpack 128 0xc6318c6318c631b05c08b14c17022c60b8116306318c6318c631b18ce88ca13e816a4dee3338caa5ca2f88852bb6bdf38c893738c6bdf29708f7a2128b922e28802222870208a81f207a8b18c18c6318c6318c6c20238c60c6318c003368f7a8900d1197a1c0aeba95e8a90403440033410a20151863138c2e302f788772bb888151062fa2002a28 ++
  unpack 128 0x21289a22e48b8a200888a1c0822a07c81ea20529084100d1000004000001d100d1294a528ca0019b4a42108294a5294a5294a5294a518c631b0a5294a0019b4a3dea20335b3dc685ef14af4484210842108420c6318c6318c6360b8116318318c6360c6318d83000cda5210818c6 ++
  unpack 128 0x42517245c510044450e0411503e40f51019b4149446509f40b510a5efd2435025408722124346950d650d910944d117245c510044450e0411503e40f51202a2401411503e40f510a4a5c488ca13e816a5c2937a80e8be2214a1ba140af3abccaf2a4dca5da3de884a2688b922e28802222870208a81f207a880cda40525119427d02d49bd5e4446509f40b50a052e517c442924346950d649b95e346950d642154b847bd10945c91714401111438104540f903d4481494b89119427d02d4b8526f501d17c4429c877219c8546950d649b94bb47bd ++
  unpack 128 0x4066d2829288ca13e816a4de921b91692e2812a0422f888524868d2a1ac9372486a04a8108f7a21289a22e48b8a200888a1c0822a07c81ea20337229c8944297c0490d1a5435926e490d40950211ef442513445c91714401111438104540f903d44842108421084205252e2446509f40b52e149bd40745f110a50dd0a0579d5e6579526e52ed1ef442513445c91714401111438104540f903d44066d290840525119427d02d49bd5e4446509f40b50a052e517c442924346950d649b95e346950d642154b847bd ++
  unpack 128 0x18c6318c6318c631b191a937abb6a04a8108be22688b922e28802222e4621c0822a07c81ea2c6306318c6318c631b05c08b18c18c631b0040344292971223284fa05a970a4dea03a2f8885286e8502bceaf32bca93729768f7a21289a22e48b8a200888a1c0822a07c81ea203369484210149446509f40b526f5791119427d02d42814b945f110a490d1a5435926e578d1a5435908552e11ef442517245c510044450e0411503e40f5 ++
  unpack 128 0x10842106318d83000cda5210840c6318c6318c6361011c6306318c63000cda50c6318c6318c6318c6360b81161011c4318404718318c6318c6318d8318c6360c00334c6318c6318c6318c631b05c08b14c4310c17022c530808e0c6 ++
  unpack 84 0x4805461405450066d2908420a529400336945294a5294a5294a3280066a94a5294a5294a5294a5294a518c631b0a5294a5180066a1084210842108

private def key91 : Key := (5,40,[40,36,34,24,20,18,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof91 : Closed key91 :=
  certify_block key91 [key90] data91 (add_closed proof90 nil_closed) (by decide +kernel)

private def data92 : List Nat :=
  unpack 128 0x12f540b4b7d0ca42b110b9a1c883d21628642158885cd18241e90b143210ac442e68b520f4858a19085622020522006821a0868200d0441910281a086821a0803410eb4400d043410d0401a08fc2205003f08807fc8801a08682040c4f6137c4c8d13344396abcb9389bea5428834101222760a8ca2668afa1c2881437e4407c452f14b542c50e1444889d822f6899a2be870a22444a2917b44cd15f4385112225ec8bda2668afa1c2880bd28803d2810ed ++
  unpack 128 0x338991a26688044288058e88140504400724401cb437d0d143290ac44013c4a690bb4c8d1334401044ded0694df52a14401dc450906142c50e1440106440072440ca257897cd5f31ca14fd17b64c8d08f43290c842b110e5a6f6868a6fa950a206502906e4fb93ce4ea51eaef26fa82621628afa1c2883ad102800eb4400504400724402214404ae4c393f657a90b1442789b12f96991a266892991005cd0e4449d0b143210ac440a03922 ++
  unpack 19 0x209d44005044026b4402114a6d21057a90b14401cd4a69

private def key92 : Key := (8,40,[40,20,18,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof92 : Closed key92 :=
  certify_block key92 [] data92 nil_closed (by decide +kernel)

private def data93 : List Nat :=
  unpack 128 0x464899a2be870a22444ec123244cd15f43851122251491922668afa1c28819289ec296abe2a1c289f114bc52d50b1438514091128a45ed133457d0e14448897b22f6899a2be870a202f4a2002a300544151054400a8875a20501513154407c344003340f86881926ae3a7c8e493922e4825bee47a266be1254293423a4897a17c15f092a149a11d2440a02a20a8af42f829ae254293423a4897a17ab4d712a149a11d2440a8832391001510000080000034010044014 ++
  unpack 128 0xce44003356691000cd802800eb44003c4400ce440033410a06722025ea81696fa1948562280b9a30483d21628642158885cd16a41e90b143210ac44040a44003361417d4400336018688006686da20019b00075a203aea534bae2f8a870a20019b075b4ded75972611d24400335d61c975d5dc9657711000cd8007e110325510030d10036d1000cd04036d101f257c856617c75f194bc4b7d37d42c5 ++
  unpack 128 0x2e68722224858a19085622173460911242c50c842b110015105445cd0e441e90b143210ac442e68c120f4858a19085622054408148800a881220a88122f9480151054400488122005440048803ad1001510244091025322001226fc880f92be42b30be3af8ca5e25be9bea16291922668afa1c2889113b048c9133457d0e1444889452464899a2be870a2001220a8812248894522f6899a2be870a205440bd28800a8812200545004014a20019b0a01e220019b0 ++
  unpack 128 0xd043410039220068200d0402e6872224e858a190856220501c91012f540b4b7d0ca42b110b9a1c883d21628642158885cd18241e90b143210ac442e68b520f4858a1908562202052200f4a0000008000003a02a20a882a2005441d9100141100151054400e48800a880151008ba2008322002a20a08800e48804428800e48802a088094c8802e6872224e858a1908562200392203c8b936b99b934e4ca8169be26468652224858a19085622 ++
  unpack 128 0x3299ca55e017ba57a90b4463d0d7436110672206522bc4be6af98e51a908bdca646851219486421588845d1028010644002944003c44026b44003c4400ce4402214401a3423d0d143290d7436110280788808189b826f88c7a1b08868d08f41190ca435d0d844346860a08c86521ae86c221a345ad04643290d743611012f91003410d04341006820ec88140d043410d0401a088ba2006821a0868200d04989102800eb440050440 ++
  unpack 58 0x101c220014a20256220014a2001e220135a2002fa20500a51000f11004f118e42ed18f43611000f11003391004110df41a50ca42b11001d91000f1101249ca8729d

private def key93 : Key := (9,20,[20,18,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof93 : Closed key93 :=
  certify_block key93 [key91,key92] data93 (add_closed proof91 (add_closed proof92 nil_closed)) (by decide +kernel)

private def data94 : List Nat :=
  unpack 128 0x18444001f407d0146a200b9a1c8893a162864215888003e910a2025ea81696fa19485622173439107a42c50c842b110b9a30483d21628642158885cd16a41e90b143210ac44040a4401e94003e80fa0402a30402a20a88108002a208001d910015142000be881042000ec880346847a15086521ae86c221a343050a843290d7436110100a8c068d0c141190ca435d0d8440a8812f91001514210044000002000000d6bd ++
  unpack 128 0x35d0d844001f417d1010313704df118f436110d1a11e823219486ba1b08868d0c141190ca435d0d8443468b5a08c86521ae86c22025f22000fa03e80d5110007d01f403088800ec88003e935a20061a6e0bc2b958865221cb437d0d143290ac4402214400db57ad7cf5f390b1443b88a120c2858a1c288022e88003e86dabd6be7af9c858a21dc450906142c50e144001f4745cab72a9ca944cd11aca7ea88e22668e922013122000fa00eb44001f407d ++
  unpack 128 0x1a343050a843290d7436110017d1010313704df118f436114068d0c141190ca435d0d8443468b5a08c86521ae86c22025f2200f4a0800fa03e8015d10007d01f400be8800be88003e82ba2002fa2009e231c85da31e86c22002fa2003b22008221be834a19485622003b22000fa03e804110df41a50ca42b110007d01f4041c8a12250858a1c288022e88003e8041910007d01f400be88003e80fa00764401a3423d0d14329 ++
  unpack 128 0x809588810057440216463915b50350ca44026b44005f4400fe437d0984a890b14402214408001d910015d1001415bc72c57d0463d109e231c85da31e86c2204017d1001c9cb072bd40d4329108221be834a19485622003b2200a8395ce56a544858a220e450912842c50e144080045d10041910015d10085918e456d40d43291009ad10200be8801fc86fa1309512162880442880346847a15086521ae86c22 ++
  unpack 128 0x10017d1020005f4400384400294402114fe121052fd1704408014a2001e2200e6a31c8ce231e86c22001e22006722012821be907a1948562204000ec88058e8800708800528800ae881002944003c44005f44026942d1087463d11045c11134a15c843a31e88822e088005288095cade27eca5fa2e08a04d285720828c7a2208b82226944b9041463d11045c1101f451001291011213f8511d7d0463d ++
  unpack 24 0x103ea2001c220025220400e11000a510015d1000a51000f1

private def key94 : Key := (10,18,[18,9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof94 : Closed key94 :=
  certify_block key94 [key93] data94 (add_closed proof93 nil_closed) (by decide +kernel)

private def data95 : List Nat :=
  unpack 128 0x404b44c515724905133457d0e144085312d3d852d52424385125a26288bda482899a2be870a2825a25148bda482899a2be870a24b44bd917b4905133457d0e1440c0016dd428000010000006a06a14c3670d5c3449051d245a83d52f569ae2baa950a4d08e9227aa55ad35c57552a149a11d2440c0340802807a9408d4288d411a4201a04014008ba2063484230086b5a05210 ++
  unpack 128 0x1690090e441e924242c50c842b11201230483d2484858a1908562240245a907a49090b143210ac440c034f1c880b988800ec8810a34f25348cca484870a2034026f688b24828e922008ba204314d4835ee17b771495c55ed97b542d5242457d0e144f68af0abc0aefaf6697cabbcaeea0ea920a4d08e9222624407b457855e0577d7b34be55de5775075490526847491628b8a0e27aa2ae2727c0e26b89891a2baa8772bb88920510200a00579101731101dc5 ++
  unpack 128 0x300d412b110344d6880442881a003b22051e7129b45612de42b1103487494d21e692121c2880f329bda4ae920a3a4881a008ba2062f2bc4e2eb8b8e2da7e8bdd38b4844a5bc86421588b58b2a41af70bdbb8b0947af72bdaa15292122be870a2c5757855e0577dc565111c5557751f44905268474916804c4881400c4220135a20688851010090b5449d24242c50c842b1120121c8893a484858a1908562205315130e4b7d2de42b1 ++
  unpack 128 0x27bb44b904152dd18f4441170440c0350a0252206a00ae881a05f440076440d020007644048c4b5134d52dd0d8440d40f9d29b4a2d2de42b1103491694d26a092121c2880e829bdae80920a3a4881a040022e880afe8800ae881a802fa20692d908f42a12de43290d74361125b218285425bc86521ae86c2203d423e49be296e86c22d412d90c141192de43290d74361125b22d682325bc86521ae86c22 ++
  unpack 128 0x659220210004a44085108002ba204108002fa2021000764408028007644042000ae8810a210005f4408134a15c820a31e88822e0889a512e410518f44411704407d14401e940842110a00000400000183ea206a14038440d400a5103407888019c881a04014003b22001c2206a14029440d41eed0ae41054b7463d11045c1 ++
  unpack 64 0x908003ea2042884000e1102084000a510108001e2204014002fa202100038440851080014a2040dd90e242614bf47f52a2446ec89f2130a5fa3fa95122

private def key95 : Key := (11,9,[9,5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof95 : Closed key95 :=
  certify_block key95 [key89,key94] data95 (add_closed proof89 (add_closed proof94 nil_closed)) (by decide +kernel)

private def data96 : List Nat :=
  unpack 128 0x62a60218282321ae86c2203140bd88800b2818a0b2a10062801650018ba4200070880062d00c5420005288084000f110082905108001e220018a5ba857208288822e0880c501bf220210009d44003168062a10005044042000e488041482884001c91000c54c04305046435d0d844062817b11007a5021084018b40317540018a0000008000003c3370c9c31454 ++
  unpack 128 0x8da1be84e222086422003b2200c222002fa2006da6e09fb23fa86ba20e7437d08744410c84400e757ad7cb44410c84451a880980860a15086ba1b088003880e2007644001c53010c141190d74361100e205ec44001c416501c416501c72d9002cabdaaf6a0b2817b5002ca03880e20cb540038e5a230483d21908562201c419668800b280071002ca8401c22002ca06282ca062814a2002ca078880642990a005940f1100339101e55 ++
  unpack 128 0x65a3fa8b8220014a2002ca07888019c8800b28046d3fd4271110436110016500c222001c22002ca0528800788800b28017d10016502944003c44005f4400db72dd3f647f5170445ba857208288822e088b7512e410511045c1100df910016501c4071002ba2000e20ae8800be88024c8c721968fea1ae88003880e2011b437d09c44410c844001c4030888003882ba2002fa2002fa20093231c865a3fa86ba2 ++
  unpack 128 0xc501ff220210004a440031508002ba20210005f440031400be880062a10005744042000be8800be880840017d10108003b22003b22016ea15c843a2208b8220210005f4400314b750ae410511045c11018a037e4401e9408421006283ea2002ca0708800528800b28015d10016503844002944005744002944003c44005f4401265741 ++
  unpack 128 0x20210005644040e02380828840013510103808e0201c0405ba857208288822e088b7512e410511045c1100df91007014010842e9a0d6b5442000fa880062a10003844042000528800628015d1000c5420007088084000a510015d101080014a20210003c44005f44032043890cb47f52a2440420005288006299021c484c23fa95122 ++
  unpack 128 0x10351032e1103484210328881a07d440038440d0012910280fa881a038440029440d0015d1000e11034052880078881a002fa205000be8800fa881a038440029440d0015d1028070881a02944003c440d0017d100c810e242611fd4a891190227c84c23fa9512201ff2206903808e03440e0238080701420038080701a001d9 ++
  unpack 68 0x91a4201a003ea20511a4201a001c220234840340029440a0015d1011a4201a001c220511a4201a0014a2017d39728adab92a06a22fa46d915b5725

private def key96 : Key := (12,5,[5,3,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof96 : Closed key96 :=
  certify_block key96 [key95] data96 (add_closed proof95 nil_closed) (by decide +kernel)

private def data97 : List Nat :=
  unpack 128 0xbe68a0820850a074851a800e7220e2a61a7fe8c9a4488c920b8828b9c6840a16482aa0a48b3890814155052443fe842206c815a0e29002142816207e843248083ba0b883620a2840a0aa829221d3428502c40fd08640e9191421103640ad09241dd05c41b105142050b24155052440b6d08010a140b103f421903a47fd08440d902b4249077417106c4145081415505244400850a05881fa10c81d23fe842206c815a12483ba0b883620a2840a0aa82922200428502c40fd08640e91ff421103640ad09241dd05c41b1051420505541491263a2 ++
  unpack 128 0x28502c40fd08640e91ff421103640ad09241dd05c41b10514205055414911002142816207e84320748ffa10881b205684920ee82e20d8828a10282aa0a48816da508010a140b103f421903a47fd08440d902b4249077417106c41450814155052440b6b7e22200428502c40fd08640e91ff421103640ad09241dd05c41b105142050554149102db445e44322842206c815a0e28e9a142816207e843248083ba0b883620a2840a16482aa0a4897cd15283fe842206c815a0e29002142816207e843248083ba0b883620a2840a0aa82922 ++
  unpack 107 0x10e9a142816207e84320748c8a10881b205684920ee82e20d8828a10285920aa8292205b694200428502c40fd08640e91ff421103640ad09241dd05c41b105142050554149102da400850a05881fa10c81d23fe842206c815a12483ba0b883620a2840a0aa8292205b48010a140b103f421903a47fd08440d902b4249077417106c41450814155052440b6d28400850a05881fa10c81d23fe842206c815a12483ba0b883620a2840a0aa8292205b4801

private def key97 : Key := (1,86,[86,72,68,66,48,40,36,34,17,9,5,3,64,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof97 : Closed key97 :=
  certify_block key97 [] data97 nil_closed (by decide +kernel)

private def data98 : List Nat :=
  unpack 128 0x4920ee82e20d8828a16482aa0a48b14c13829889c0a05881fa10c81d244690da98ca62a06c815a12483ba0b883620a282aa0a48b187d9458c6064508440d902b41c51d3428502c40fd0864901077417106c414508142c905541491629833373394c6531503640ad07149c14c44e0502c40fd086490122441dd05c41b105142c90554149163012c81b2fb09c0a074851a800afa206c815a0e2a61a7fe8c9a4488c920b883620a2840a16482aa0a48b18c2f9a2c63187d7458c6318 ++
  unpack 127 0x2c0e9a142816207e84320748c8a10881b205684920ee82e20d8828a10285920aa82922c5304e0a622702816207e8432074911a436a63298a81b205684920ee82e20d8828a0aa82922c2fa206c815a0e2a61b9a084b206cbec270281d2146a1b2326912232482e20d8828a10285920aa82922c2f7a142816207e8432074a07a10881b205684920ee82e20d8828a10282aa0a48b14c13829889c0a05881fa10c81d244690da98ca62a06c815a12483ba0b883620a282aa0a48b18ccf428502c40fd08640e97da421103640ad

private def key98 : Key := (1,71,[71,72,68,66,48,40,36,34,17,9,5,3,64,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof98 : Closed key98 :=
  certify_block key98 [] data98 nil_closed (by decide +kernel)

private def data99 : List Nat :=
  unpack 128 0x1084210842108421083a6850a05881fa10c81d2322842206c815a12483ba0b883620a2840a16482aa0a48816da52108435ad6b5ad1382700850a05881fa10c81d24469302436842206c815a12483ba0b883620a282aa0a48816da521081382700e6a214281639a6911a4c0e692108815a12483ba0b883620a282aa0a48816da22f224c744632840a16482aa0a48a948421ad6b498e88c65cd142050b241550524548263a2 ++
  unpack 110 0x874d0a140b103f421903a464508440d902b4249077417106c414508142c90554149102db4a421086b5ad6b5ad1382700850a05881fa10c81d24469302436842206c815a12483ba0b883620a282aa0a48816da52108409c1380428502c40fd08640e9223498121b421103640ad09241dd05c41b10514155052440b6d288bc8816dcd541b1051414910ff24210842108421084

private def key99 : Key := (1,80,[80,72,68,66,48,40,36,34,17,9,5,3,64,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof99 : Closed key99 :=
  certify_block key99 [] data99 nil_closed (by decide +kernel)

private def data100 : List Nat :=
  unpack 128 0x77417106c41450b241550524587d9458c138a5c8816207e8432074bed210881b20568492326912232483ba0b883620a285920aa82922c02db886300b6e318191421103640ad07149c52e440b103f4219240464d2244649077417106c414508142c9055414916088d260421102b41c521b40d92714b9102c57c9193489119241dd05c41b105142c9055414916218c670a5c8851a800afa206c815a0e2a61a7fe8c9a4488c920ee82e20d8828a10285920aa82922c63187d7458c6318 ++
  unpack 93 0x582714b9102c40fd08640e9191421103640ad092464d2244649077417106c414508142c9055414916088d260421102b41c521b40d92714b9102c57c9193489119241dd05c41b105142c90554149162188609c52e440b103f421903a503d08440d902b4249193489119241dd05c41b105142050b24155052458223498121b421103640ad07149c52e440b103f4219240464d2244649

private def key100 : Key := (1,83,[83,72,68,66,48,40,36,34,17,9,5,3,64,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof100 : Closed key100 :=
  certify_block key100 [] data100 nil_closed (by decide +kernel)

private def data101 : List Nat :=
  unpack 128 0x8142c90554149102db4a4210410428502c40fd08640e94ca421103640ad09241dd05c41b105142050b24155052440b6d10410a140b103f421903a532908440d902b4249077417106c414508142c9055414912082142816207e8432074a65210881b205684920ee82e20d8828a10285920aa8292205b690410428502c40fd08640e94ca421103640ad09241dd05c41b105142050b2415505244990838a99292023268c920b8828a10285920aa829227b042050b241550524499281d299084923268c920b8828a10285920aa82922 ++
  unpack 9 0x24c940e94c84249193464905c4145

private def key101 : Key := (1,94,[94,72,68,66,48,40,36,34,17,9,5,3,64,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof101 : Closed key101 :=
  certify_block key101 [] data101 nil_closed (by decide +kernel)

private def data102 : List Nat :=
  unpack 128 0x1b105142050b24155052458a609c138073050a140b15ee488d260730108440ad09241dd05c41b10514155052458c2f7a1428162074af7281e842206c815a12483ba0b883620a2840a0aa82922c630fa48b18c294a5294a5294a5294a56000b6d11ad120722318414537f4c912e3454a421040e44630e5fa0a29bfa648971a2a2072240e44630e5f20a29bfa648971a2a41039100802009a04014 ++
  unpack 128 0x7d2458c614a5294a5294a52b0005b5f515f044a9cc65f4dcc573114c1730dcc2414537f4c912e344a5294a5294a5294a529581d3428502c40fd08640e9191421103640ad09241dd05c41b105142050b24155052458c630a5294a50016da52108294a5294a5294a5294a5294a5294a529581d3428502c40e95ee464508440d902b42490774171 ++
  unpack 128 0xa52b03a6850a05881fa10c81d2322842206c815a12483ba0b883620a2840a16482aa0a48b18c614a5294005b6945294a5294a5294a5294a5294a5294a52b04e281fa10c81d2be28c8a10881b205684923268c920b883620a2840a16482aa0a48b1990e63a43681b24e2af8a058af923268c920b8828a10285920aa82922c431827140fd08640e95f1503d08440d902b4249193464905c41b10514205055414916318 ++
  unpack 128 0x3185ef428502c40fd08640e940f421103640ad09241dd05c41b105142050554149163186d5428502c40fd08640e9407421103640ad09241dd05c41b105142c9055414916318c0c8a10881b2056838a3a6850a05881fa10c92020ee82e20d8828a10285920aa82922c6318c01c1115290840800001000000799abb72face66215ae65afaaa612982e65399299225c68a88d6894a5294ac2800b6d2908420a5294a5294a5294a ++
  unpack 128 0x1b205684920ee82e20d8828a0aa82922c633990a140b103f421903a739508440d902b4249077417106c41450814155052458c6016dc6318191421103640ad071474d0a140b103f421924041dd05c41b105142050b24155052458c6300000008000003a5000002000000df51ce0737d7707379cdd73715f044a97db736d7d553094c173690514dfd3244b8d166cabe0beb39b0e6bafb6be9b9aca6120a29bfa648971a2000008000003c0e9a142816207e84320748c8a10881b205684920ee82e20d8828a10285920aa82922c5310 ++
  unpack 128 0x17106c414508142c9055414916318c294a52958002daa5294a50016da52108414a5294a5294a5294a52b0a002db4a235a205b739d4c253052e3443fce132503a5321092464d192417105142050b24155052458c63180000004000001d290842181d3428502c40fd08640e9191421103640ad09241dd05c41b105142050b24155052458a609c1380428502c40fd08640e9223498121b4211 ++
  unpack 128 0x21c141a1c14038283401d84141fe743fc812a04a807f9210802009a1c140382816b904283fc8ff26de8203fc8ff2312807f9210040100405b750a0ff3a80ff3a05b694842105294a50016da514a5294a5294a52b0a002daa5294a5294a5294a5294a529581d3428502c40fd08640e9191421103640ad09241dd

private def key102 : Key := (7,36,[36,34,17,9,5,3,64,32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof102 : Closed key102 :=
  certify_block key102 [key98,key99,key100,key97,key101] data102 (add_closed proof98 (add_closed proof99 (add_closed proof100 (add_closed proof97 (add_closed proof101 nil_closed))))) (by decide +kernel)

private def data103 : List Nat :=
  unpack 128 0x8001c910054112e4269105b23ec8192236f4100b647d9032441d49e9204688625007527a4811a221004010040281a8281a50140d0200072440035540d4140d280a0681000a822010e22d681922d404b5306408d16853d70340a91299384e84aa22008020080203408000e11000d50025220435ad000004000001c2006a80000400000183ea2 ++
  unpack 128 0x1034438ab824b48192201af3856e152046881a001e220028220039227c8a322d07f233c84d220254095007f233c84d222108020080d28005000070881070800268800528800268801668800788810002822001aa2a0897208284d22010e23ec83da064880052881021c47d907b40c9100d793d24b2102344003c44035e4f492c8408d1015cdc2970a102a4400ce440 ++
  unpack 128 0x49100004e8800d020003844003541411b6456d2db440d401c93c54781146440d0a8385ca9aa134880438e16b85881922068100014a20028236c96da2210840101a800d22003404288000424400680070880c10340408800c4881a0014a2004ea2001aa0e489f21308a32206854119e430909a44021c55c125a40c91034002944015046790c24269 ++
  unpack 128 0xc2f4003a88002ec0002e8005d0704001d44036f41001d440040440189400808804200802100a00350e081a01d440040440d020005f4405001a800aa206813d1001591034080005d000ba0015440d4013d10340ac88009a88040100401080d020007d44001144006a1e1001a ++
  unpack 128 0x20035e10000248800d001f5101820680811001891034003844004a440f0800d0092200008902240e103402e80ba001740e103402688004a812a0013440210802101a01a4400010a20001f51020e10004d1000e110004d1002cd1000a5102000574400214400021220030c104382000ea2 ++
  unpack 128 0x69c200009502540c1008420084d008a2003c2000dbd041c20009a200c4a00134402100401080348800d43820680751001011008020080213408006511000d560800d41c20035c100002a8800d020007d44070800d4005d01740c1008421080d40045 ++
  unpack 14 0x81a91000421084d4182

private def key103 : Key := (14,3,[3,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof103 : Closed key103 :=
  certify_block key103 [key86,key85] data103 (add_closed proof86 (add_closed proof85 nil_closed)) (by decide +kernel)

private def data104 : List Nat :=
  unpack 128 0x2000294400354013a881a4210886b5a4200328881005840d542000fa881042000708800b082c204200070881042000528808b000f1102000584006a80141101048ac01610355048ac1048a922a00584161020915820915245408b0091504000b0800d50039220122a042108802c3ad02c208400d5000008000003038440 ++
  unpack 128 0x84d42838283501c141a018406100ff242108026a0000010000006f52811a8511a82348b034080280cbd418d2108c021ad68148401978e5db9748a800294400690842110d6b548400d5a23504690806810003ea2001aa8d411a4201a04000708808d411a4581a ++
  unpack 128 0x420f4a01c140382817d903ee2420084206821a0bee21a090042107a5021da0a02a20a882a200544a1502faa00184061018400a89015102441510245f290674a04880c204880061002a240544091002a28020705010842100cd8517d50019b05f54003080c2030833a1202a300544151054400a88ec20a02a24054500a8c280a89015140100401100500b5e8070501084 ++
  unpack 128 0x10842110704900421083d281084200c5a018baa000c50208421088382480210841e940842110a0e0a02108420e0a0382480210841e941001f407d02fb2001f40950254003e90803e9c12bec8007d38240950012a001f4841e94003e80fa0402a30402a20a8803d10f4400a89015142100440705010842103410d0484 ++
  unpack 128 0x4122a4210848a810842200b0eb40b0821003550421084d21084675202108426903808e0242107014010842e9a0d6b54410842110704900421083d281084200c51c140421084059407101c4019280071210803882ca038908405940038801654207050108421016503141654200c5002ca0031748 ++
  unpack 71 0x91a8500d546a1446a08d22c0d0200a000d5001c220208421084d21084435ad521003568821084269084221ad690421084

private def key104 : Key := (14,32,[32,16,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof104 : Closed key104 :=
  certify_block key104 [key96,key102] data104 (add_closed proof96 (add_closed proof102 nil_closed)) (by decide +kernel)

private def data105 : List Nat :=
  unpack 128 0xa5294a5294a5294a318c6318c6318cbf0a66b9e885ca68c9c32822a66270aa65a708880d5a2fc299ae79a1729a3270ca66270aa65a708897e14cd73c90b94e194115331385532d38444a5294a5294a5294a52946001ab4cf140edcf073bdcee4a8dced73b12e5446318c6318c6318c6517f4e0d2a34b95101ab48270a706951a5ca880401004010009a8808 ++
  unpack 128 0x294a5294a5294a318c6318c6318d9f09a328229c2a708880d5a433dd4114e15384440318c6318c6318c6318c42108421084210c6318c6318c6318c65294a5294a528c631b3d94cd73d50b957e53464e194115331385532d38444a5294a001ab4a42105294a5294a5294a ++
  unpack 128 0x5ad6b5ad6b58006ad296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b594a5294a3000d5cf9456b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b294a5294a5294a5294a ++
  unpack 128 0x5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b594a5294a3000d5a3f0a280848afc090ca1acbefaa2eafcafbc9c339f6951afba972a25294a5294a5294a5294a5294a5294a518c6318c6318c631945fd3834a8d2e54406ad33e917f4a8d2e5449c29c1a546972a201808318c6318c6318c06ad29084216 ++
  unpack 128 0xa5294a5294a5294a518c6318c6318c6318d6b5ad6b5ad6b5ad6b58006ad296b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5aca5294a518006abf0a280848afc090ca1acbefb9f88bfaa2eafcafbc9c32fba972a2b5ad6b5ad6b5ad6b5ad6 ++
  unpack 78 0x9080304030010a01aa8400d8510214420095c8810420081888082100401004021403021403550a01810a2140302085294a5294a5294a

private def key105 : Key := (8,40,[40,36,34,33,24,20,18,17,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof105 : Closed key105 :=
  certify_block key105 [] data105 nil_closed (by decide +kernel)

private def data106 : List Nat :=
  unpack 128 0x1002f510008400045100b01100044a82806aa10009d44042000a088050a8288400141101080039220103a0410840100402100608c002100708c00112a0a01aa84005f5101080061a20142a0a21000c344042001b688040e810801004200802001011010802008 ++
  unpack 128 0x109100002a8800488122004f4400244064a800d50244091004ea20012203a8800808800a088004880c2048800610012204880141100091210040012204881823000048a8007080094880048812200574400244064a800d5024409100bea20012209e8800ac880186880048812200184004880061001220488030d100091210040020220012204200c ++
  unpack 128 0x608c00010a2001c2038460008950010a2001c2000aa2002122003820027a20112a03254006af04001d44009d44001d4400404400504402854003a880080880030800610184046ae98ae78a422386857210e97ea0dee98220697a6e8e9724b6e96a8ac93a20deaa1a302880ba58e95a20100421004000ea2001220488182005ea2000091021440 ++
  unpack 128 0xea2004ea2000ea20020220100401084000ea2021da0a008a2003c200182002122003c2000049100002288017a880022541e10000248800e0800248800027440000ea20112a03254006ab84001344004a4400134400b34400574402854002688003080c20308004d1008421004000d2200182 ++
  unpack 128 0x4203820008a2003c20018200212200182001022003122005ea2000895053c2000049100002a880e10005d0174002e80ba070800268800948800268804200842000691000c101823000e10004d101c2300044a82804288007080094881c10007510005d000ba0017405d07040 ++
  unpack 102 0x260800708006080042880070800e08000114400424400112a0a3840000ba02e80ba02e818201084210002288006080c11800f08007080e11800225414f0800708002e8005d017405d0384001344020084

private def key106 : Key := (12,33,[33,20,18,17,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof106 : Closed key106 :=
  certify_block key106 [] data106 nil_closed (by decide +kernel)

private def data107 : List Nat :=
  unpack 128 0x9aafc6a6723508eb2bf4afda20180478ad6afcc9f0278c874226aa6723acafda20688ba20ad63a1ee873a1a9b6a7d4e863a16e85247cbf2a59cbf2230caa12d96e84a2fe8d423acafd2706e842798bf1254688060012a0d077419d057411d03740972a4dd55ad5f99d014f813c65b310e4449d14b43a113553391a847595fb440d004fad23e5f95cff73f92ce5f916e0461954273f554144d57e345fd1d657e93834f317e24a8d100c02100401000ac88000001000000680200804014 ++
  unpack 128 0xe08003a8802fa88003a8800808801868803b082803a8801feae73a48e91a8a682620c2bf4a238bf4220061a20020220012a04a801011008420080201400304030140038403017dd0500d501544004f44030013d100159100c01d84140ff5739d224be5d2143911275f9d135748110347dd1e7475d1c746dd1a4dd5d197461d17745936d7455d14744d3e04f196cd744914b43a1 ++
  unpack 128 0x4210802000691000c100c08010a2001c201800848800e0806040064a800d5e08003a8806040075100101100c00184061010c3a54e94a51e8e1a11e868a300830afce881a509baba4ee933a4aa2224e8830afd28a5a238bf4299c880601084010009e881001a4400010a200182018000214400021220000551017dd0500d5 ++
  unpack 128 0x1c20018201800851c200005d800ba02e81820108421000228800608060429e1000e100c0800ba02e81c20009a201804210800154408500451001e1000c100c0043c2000049100002a88002488000646003254006ab84001344009d4408009a2000c203080c20013440 ++
  unpack 128 0x8c02108401a44003040038400304002144003040210042100451000c101823000e10004d10080200842008a2030460032a20010223008021080428800d32414035400002000000c1a910004210846080060806010842304031084218008500d560800 ++
  unpack 27 0x103522000842108c1000c10080210846080c

private def key107 : Key := (13,20,[20,18,17,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof107 : Closed key107 :=
  certify_block key107 [key105,key106] data107 (add_closed proof105 (add_closed proof106 nil_closed)) (by decide +kernel)

private def data108 : List Nat :=
  unpack 128 0xe100104200022881c1000840006910005510010003ea202100011440e0800803fa0fe81042108402100608251100104200e107da20010807044ee88008000e11010803841f68800803fa0fe810801004210806080842100800000400000180000400000180aa20000004000001c2006a8000040000018ca22 ++
  unpack 128 0x10040109c1001000ca220022208881820384004011104440022881c10000888222001a44001544004000fa8800889011104440c104a220020088822207083ed100008882220e089dd10010001c22002224044582094440802220408858d10011106244d5888100014a20022247080080222088810803040 ++
  unpack 128 0x408858d1000950032a200102216344021004238400008a2003c20018207040041c20009a20059a2000aa200004d1008401004200d2200182030449088008704001d4407088a1100003a8800808804010040108034880c1124220405511000811123a200eba20031222b2440 ++
  unpack 128 0x1004220055344003541a910004210846080060804010842304060804510084211820020c1000e1000c101c2001c200009502540c1008420084011440030406082511001e1000e1000950012a0708002688040108021004510182094440065440 ++
  unpack 128 0x60800708006081e1000e100004a812a060804210042008a20018203040ba8800f0800708004a8009503840013440200840108e101080304001244004108000aa20208401004221006081c11001042000948808400802008021004d10100 ++
  unpack 128 0x12242100916082511000912108e1000048810803040708004200022881c100040e8104210042210060825110008401c20fb4400103a0420040108021182021004201a91000421084608006080401084230406080691008421004510010 ++
  unpack 94 0x904210844200401084221826080421080d4880042108803522000842108c1000c10080210846080c1008a201084230400012204881820384000122421009102440c104a22

private def key108 : Key := (15,3,[3,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof108 : Closed key108 :=
  certify_block key108 [key65,key64,key63,key62] data108 (add_closed proof65 (add_closed proof64 (add_closed proof63 (add_closed proof62 nil_closed)))) (by decide +kernel)

private def data109 : List Nat :=
  unpack 128 0x20020840004510009d100084000691003c5100100267a0035508000aa2041080027a2007a21e88104210802010803040e088008210070824d10008403821c5440040099e800d54200094881042000ae8801e887a204200401084010002688084200804000002000000c0d500ca22 ++
  unpack 128 0x9d100044a8007df080001244007040012440001120448007d017405d01f4002e8007d01f4002a88003e812a04a8007d210003e80fa06081c1100003e80fa070824d100044a8007d0214400384001544004244007040022400448007d01f4002e8005d01f4002e8007d01f4009488003e80fa00254004a8007d210002688003e80fa04200c100049 ++
  unpack 128 0x382000055100003488004e880080133d03840000bb0017405d03040210842000451000c1018205d440043c2001c203841c6880001244007040e08709100100267a0f0800708002e82002e80ba07080026880401084201c204007d01f40c100049100003e80fa0011440 ++
  unpack 128 0x254004a81c20009a201004200840114406081751001951000811060220012a006544002044180880420084f080005e41790304001244004017921017905e40c10382200200bc9080bcb040e0881005e4840124400401a66800d560800708006081e1001070800e0800011440012440 ++
  unpack 128 0x4004288401c20fb4400401fd07f4084008021084030404210804280d4880021084230400304020084211820304034880421080228800830400384003040f080070800025409503040210802100451000c1018205d4400784003840 ++
  unpack 128 0x80210846080c1008a201084230400428088822206080e10010044406101840610022240444111030412888008022208880061000c20308011120222c104a22040111020442c688003080c2004448e100100444111021006080e10010a2100011440e0800803fa0fe81042108402100608251 ++
  unpack 16 0x206a440010842118200182

private def key109 : Key := (15,17,[17,8,4,2,1])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof109 : Closed key109 :=
  certify_block key109 [key107] data109 (add_closed proof107 nil_closed) (by decide +kernel)

private def data110 : List Nat :=
  unpack 128 0x200802034a001400675a08500d501544004f4405ae410a027a2002b2201b7a0802b220026a200c4a004d44021004010040281a8500d550350a281a8281a502c020080200802034080280035400fa8800000100000070d6b5aa42006ad000002000000c14842006ad000002000000c14001aa07ea440 ++
  unpack 128 0x426a1403558200350a384006a002e80ba0608042108406a1401144006a1e1001a0124400032300192a00355c206a0026881a01840610009a20108420080d400691001a021440002122003405f7414035782068075100101103401d841401d440d020220012a04a8010110084 ++
  unpack 66 0x222350a01aa446a1422350223482108421108010042108860982010842035220010842110a01aa0000100000060d4880021084

private def key110 : Key := (20,1,[])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem proof110 : Closed key110 :=
  certify_block key110 [key108,key103,key104,key109] data110 (add_closed proof108 (add_closed proof103 (add_closed proof104 (add_closed proof109 nil_closed)))) (by decide +kernel)

theorem result : Closed (20,1,[]) := proof110

end PairSearch

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1.H1 := by
  intro F A tri free pos _ apart cap _ _ hall total one pairs
  exact PairSearch.impossible PairSearch.result F A
    ⟨tri,free,apart,hall,pos,one,pairs,cap,total⟩
