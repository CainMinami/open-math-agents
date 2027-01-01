import OMAReductions.R_srs_aaa_babb_R2_H2_R1

-- Reduction srs-aaa-babb.R2.H2.R1.H2.R1 of step srs-aaa-babb.R2.H2.R1.H2
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425720 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424825 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371158 (marked lineage)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353618 (gap residues)

/-!
# Simultaneous discharge of two circular words

Write R for true, L for false. Cut the choice word between consecutive
R moves. Compile each side into two brackets and three signal letters.
The opening bracket pushes a zero and the closing bracket pops one.
Code C starts with one pop on the left and two on the right. When the
choice agrees with the side, an increment and three pushes follow.

D reads the upper and lower strings of any finite sequence of tiles.
Read it backwards and interchange 0 and 2 for the left side. Each move
on a circular word is one of the following.

* Rotate the word.
* At the front, replace an opening bracket, a string of signals and a
  closing bracket by the output of one row on that string.
* If only signals remain, apply one row to the entire word.

The lemmas through `circle` adapt the single-climb digit calculation.
`bracket` eliminates one matched pair, and `remove` descends by push
count even if a row makes the remaining word longer. `reduction` gives
the exact return criterion for any choice list.

There is a necessary ordered-product test. Start at gap zero, move
two gaps right on R and one left on L. On each R multiply on the right
by the label one gap to the left of the departure point. The product
must be the identity for every labeling satisfying the two laws below.
`signature` proves this by keeping the ordered product of the left
stack. No commutativity assumption is needed. For a repeated word,
`return_order` shows how the order of its product restricts the period.

`joint` synchronizes periods and recovers primitive roots. This removes
both initial stacks, both exponential repetition bounds and the primitive
word assumption. `criterion` proves equivalence. The two cases, with
and without an isolated R, remain open.
-/

namespace OMA.R_srs_aaa_babb_R2_H2_R1_H2_R1

open Relation OMA.R_srs_aaa_babb_R2_H2_R1

/-- When both LRL and a cyclic RR occur, at least one side fails to discharge. -/
def H1 : Prop :=
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  let row (s : Bool) (u v : List (Fin 3)) :=
    if s then D (v.map (2 - ·)) (u.map (2 - ·)) else D u v
  let C (s b : Bool) : List (Bool ⊕ Fin 3) :=
    List.replicate (if s then 1 else 2) (.inl false) ++
      if b = s then [.inr 0, .inl true, .inl true, .inl true] else []
  let R (s : Bool) (x y : List (Bool ⊕ Fin 3)) := (∃ i j, x = i ++ j ∧ y = j ++ i) ∨
    ∃ u v, row s u v ∧
      ((x = u.map Sum.inr ∧ y = v.map Sum.inr) ∨
       ∃ t, x = .inl true :: (u.map Sum.inr ++ .inl false :: t) ∧
         y = v.map Sum.inr ++ t)
  let neutral (w : List Bool) :=
    ∀ (G : Type) [Group G] (g : ℤ → G), (∀ i, g i ^ 3 = 1) →
      (∀ i, g (i-1) * g (i+2) = g i) →
      (w.foldl (fun p : ℤ × G => fun (b : Bool) =>
        if b then (p.1+2, p.2 * g (p.1-1)) else (p.1-1, p.2)) (0, 1)).2 = 1
  ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
    w.count false = 2 * w.count true → List.IsInfix [false,true,false] w → neutral w →
    ∃ s, ¬ReflTransGen (R s) (w.flatMap (C s)) []

/-- If every R run has length at least two, simultaneous discharge forces
a repetition of a single climb. The cut may be inside its R run. -/
def H2 : Prop :=
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  let row (s : Bool) (u v : List (Fin 3)) :=
    if s then D (v.map (2 - ·)) (u.map (2 - ·)) else D u v
  let C (s b : Bool) : List (Bool ⊕ Fin 3) :=
    List.replicate (if s then 1 else 2) (.inl false) ++
      if b = s then [.inr 0, .inl true, .inl true, .inl true] else []
  let R (s : Bool) (x y : List (Bool ⊕ Fin 3)) := (∃ i j, x = i ++ j ∧ y = j ++ i) ∨
    ∃ u v, row s u v ∧
      ((x = u.map Sum.inr ∧ y = v.map Sum.inr) ∨
       ∃ t, x = .inl true :: (u.map Sum.inr ++ .inl false :: t) ∧
         y = v.map Sum.inr ++ t)
  let neutral (w : List Bool) :=
    ∀ (G : Type) [Group G] (g : ℤ → G), (∀ i, g i ^ 3 = 1) →
      (∀ i, g (i-1) * g (i+2) = g i) →
      (w.foldl (fun p : ℤ × G => fun (b : Bool) =>
        if b then (p.1+2, p.2 * g (p.1-1)) else (p.1-1, p.2)) (0, 1)).2 = 1
  ∀ w : List Bool, w.head? = some true → w.getLast? = some true →
    w.count false = 2 * w.count true → ¬List.IsInfix [false,true,false] w → neutral w →
    (∀ s, ReflTransGen (R s) (w.flatMap (C s)) []) →
    ∃ i j k n, w = (List.replicate n
      (List.replicate i true ++ List.replicate j false ++ List.replicate k true)).flatten

section Tape

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {J : Bool → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  {S : Bool → List (Fin 3) → List (Fin 3) → List (Fin 3) → Prop}
  {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v)
  (edge : ∀ s b x y, J s b x y ↔
    ∃ d v, (b = 0 ∧ x = d :: v ∧ y = (d+1) :: v) ∨
      (b = 1 ∧ x = (if s then 1 else 0) :: d :: v ∧ y = 0 :: (d+1) :: v) ∨
      (b = 2 ∧ x = (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
        y = 0 :: 0 :: (d+1) :: v))
  (empty : ∀ s x y, S s [] x y ↔ ReflTransGen (I s) x y)
  (next : ∀ s b w x y, S s (b::w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ J s b z t ∧ S s w t y)
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

include inner in
lemma deep {s : Bool} {x y : List (Fin 3)} (d : Fin 3) (h : I s x y) :
    I s (d::x) (d::y) := by
  obtain ⟨u, a, b, v, rfl, rfl⟩ := (inner ..).mp h
  exact (inner ..).mpr ⟨d::u, a, b, v, rfl, rfl⟩

include inner in
lemma under {s : Bool} {x y : List (Fin 3)} (d : Fin 3)
    (h : ReflTransGen (I s) x y) : ReflTransGen (I s) (d::x) (d::y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (deep inner d e)

include inner in
lemma below {s : Bool} {x y : List (Fin 3)} (w : List (Fin 3))
    (h : ReflTransGen (I s) x y) : ReflTransGen (I s) (w ++ x) (w ++ y) := by
  induction w with
  | nil => exact h
  | cons d _ ih => exact under inner d ih

include inner edge in
lemma contact {s : Bool} {d : Fin 3} {x y : List (Fin 3)} (h : I s (d::x) y) :
    (∃ z, I s x z ∧ y = d::z) ∨ (∃ z, J s 2 x z ∧ y = (d+1)::z) := by
  obtain ⟨_ | ⟨c, u⟩, a, b, v, e, rfl⟩ := (inner ..).mp h
  · rw [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr ⟨_, (edge ..).mpr ⟨b, v, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
  · rw [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inl ⟨_, (inner ..).mpr ⟨u, a, b, v, rfl, rfl⟩, rfl⟩

include inner edge in
lemma touch {s : Bool} {x y : List (Fin 3)} (d : Fin 3) (h : J s 2 x y) :
    I s (d::x) ((d+1)::y) := by
  obtain ⟨a, v, h⟩ := (edge ..).mp h
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact (inner ..).mpr ⟨[], d, a, v, rfl, rfl⟩

include empty next in
lemma before {s : Bool} {x y z w : List (Fin 3)}
    (p : ReflTransGen (I s) x y) (q : S s w y z) : S s w x z := by
  cases w with
  | nil => exact (empty ..).mpr (p.trans ((empty ..).mp q))
  | cons _ _ =>
    obtain ⟨a, b, e, h, t⟩ := (next ..).mp q
    exact (next ..).mpr ⟨a, b, p.trans e, h, t⟩

include empty next in
lemma append_trace {s : Bool} {u v x y : List (Fin 3)} :
    S s (u ++ v) x y ↔ ∃ z, S s u x z ∧ S s v z y := by
  induction u generalizing x with
  | nil =>
    constructor
    · intro p
      exact ⟨x, (empty ..).mpr .refl, p⟩
    · rintro ⟨z, l, r⟩
      exact before empty next ((empty ..).mp l) r
  | cons b u ih =>
    rw [List.cons_append, next]
    constructor
    · rintro ⟨i, j, p, e, q⟩
      obtain ⟨z, l, r⟩ := ih.mp q
      exact ⟨z, (next ..).mpr ⟨i, j, p, e, l⟩, r⟩
    · rintro ⟨z, l, r⟩
      obtain ⟨i, j, p, e, q⟩ := (next ..).mp l
      exact ⟨i, j, p, e, ih.mpr ⟨z, q, r⟩⟩

-- Delete a digit by recording every event that crosses its far edge.
-- The two increment moves are asymmetric: one reads a 0 and the
-- other writes a 2. The tests reset the digit to 0.
include inner edge empty next cross in
lemma rebuild {s : Bool} {a b : Fin 3} {u v : List (Fin 3)} (p : T s a b u v) :
    ∀ x y, S s v x y → S s u (a::x) (b::y) := by
  apply (cross ..).mp p (fun d i j => ∀ x y, S s j x y → S s i (d::x) (b::y))
  · intro x y h
    exact (empty ..).mpr (under inner b ((empty ..).mp h))
  · intro d i j ih
    constructor
    · intro x y h
      exact (next ..).mpr ⟨_, _, .refl, (edge ..).mpr
        ⟨d, x, Or.inl ⟨rfl, rfl, rfl⟩⟩, ih x y h⟩
    · intro x y h
      obtain ⟨z, t, pre, step, q⟩ := (next ..).mp h
      exact before empty next ((under inner d pre).tail (touch inner edge d step)) (ih t y q)
  · intro i j ih
    constructor
    · intro x y h
      obtain ⟨z, t, pre, step, q⟩ := (next ..).mp h
      obtain ⟨d, w, f⟩ := (edge ..).mp step
      simp at f
      obtain ⟨rfl, rfl⟩ := f
      exact (next ..).mpr ⟨_, _, under inner _ pre, (edge ..).mpr
        ⟨d, w, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, ih _ y q⟩
    · intro x y h
      obtain ⟨z, t, pre, step, q⟩ := (next ..).mp h
      obtain ⟨d, w, f⟩ := (edge ..).mp step
      simp at f
      obtain ⟨rfl, rfl⟩ := f
      exact (next ..).mpr ⟨_, _, under inner _ pre, (edge ..).mpr
        ⟨d, w, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, ih _ y q⟩

include inner edge empty next cross in
lemma retreat {s : Bool} {a b : Fin 3} {x z u y : List (Fin 3)}
    (pre : ReflTransGen (I s) (a::x) z)
    (endpt : ∀ d t, z = d::t → ∃ v, T s d b u v ∧ S s v t y) :
    ∃ v, T s a b u v ∧ S s v x y := by
  generalize eq : a::x = w at pre
  induction pre using ReflTransGen.head_induction_on generalizing a x with
  | refl => exact endpt a x eq.symm
  | head step _ ih =>
    rw [← eq] at step
    rcases contact inner edge step with ⟨t, h, rfl⟩ | ⟨t, h, rfl⟩
    · obtain ⟨v, q, r⟩ := ih rfl
      exact ⟨v, q, before empty next (.single h) r⟩
    · obtain ⟨v, q, r⟩ := ih rfl
      refine ⟨2::v, (cross ..).mpr ?_, (next ..).mpr ⟨_, _, .refl, h, r⟩⟩
      intro R base inc test
      exact (inc a u v ((cross ..).mp q R base inc test)).2

include inner edge empty next cross in
lemma strip {s : Bool} {a b : Fin 3} {u x y : List (Fin 3)} :
    S s u (a::x) (b::y) ↔ ∃ v, T s a b u v ∧ S s v x y := by
  refine ⟨?_, fun ⟨_, p, q⟩ => rebuild inner edge empty next cross p x y q⟩
  induction u generalizing x a with
  | nil =>
    intro p
    apply retreat inner edge empty next cross ((empty ..).mp p)
    intro d t e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨[], (cross ..).mpr (fun _ base _ _ => base), (empty ..).mpr .refl⟩
  | cons c u ih =>
    intro p
    obtain ⟨z, t, pre, h, q⟩ := (next ..).mp p
    apply retreat inner edge empty next cross pre
    rintro d w rfl
    obtain ⟨e, r, ⟨rfl, eq, rfl⟩ | ⟨rfl, eq, rfl⟩ | ⟨rfl, eq, rfl⟩⟩ := (edge ..).mp h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨v, g, l⟩ := ih q
      refine ⟨v, (cross ..).mpr ?_, l⟩
      intro R base inc test
      exact (inc _ _ _ ((cross ..).mp g R base inc test)).1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨v, g, l⟩ := ih q
      refine ⟨0::v, (cross ..).mpr ?_, (next ..).mpr ⟨_, _, .refl, (edge ..).mpr
        ⟨e, r, Or.inl ⟨rfl, rfl, rfl⟩⟩, l⟩⟩
      intro R base inc test
      exact (test _ _ ((cross ..).mp g R base inc test)).1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨v, g, l⟩ := ih q
      refine ⟨1::v, (cross ..).mpr ?_, (next ..).mpr ⟨_, _, .refl, (edge ..).mpr
        ⟨e, r, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, l⟩⟩
      intro R base inc test
      exact (test _ _ ((cross ..).mp g R base inc test)).2

include inner in
lemma no_internal {s : Bool} {v : List (Fin 3)}
    (p : ReflTransGen (I s) [] v) : v = [] := by
  rcases p.cases_head with e | ⟨x, h, _⟩
  · exact e.symm
  · obtain ⟨u, a, d, w, eq, _⟩ := (inner ..).mp h
    simp at eq

include inner edge next in
lemma no_signal {s : Bool} {u y : List (Fin 3)} (p : S s u [] y) : u = [] := by
  cases u with
  | nil => rfl
  | cons a u =>
    obtain ⟨z, _, pre, h, _⟩ := (next ..).mp p
    rw [no_internal inner pre] at h
    obtain ⟨d, v, f⟩ := (edge ..).mp h
    simp at f

-- Reaching the empty word by successive closed digit traversals is
-- exactly realizability on a finite stack that returns to itself.
include inner edge empty next cross in
lemma discharge (s : Bool) (u : List (Fin 3)) :
    (∃ x, S s u x x) ↔ ReflTransGen (fun p q => ∃ d, T s d d p q) u [] := by
  constructor
  · rintro ⟨x, run⟩
    induction x generalizing u with
    | nil =>
      rw [no_signal inner edge next run]
    | cons d x ih =>
      obtain ⟨v, t, p⟩ := (strip inner edge empty next cross).mp run
      exact .head ⟨d, t⟩ (ih v p)
  · intro path
    induction path using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], (empty ..).mpr .refl⟩
    | head e _ ih =>
      obtain ⟨x, p⟩ := ih
      obtain ⟨d, t⟩ := e
      exact ⟨d::x, rebuild inner edge empty next cross t x x p⟩

end Tape

section Transducer

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

include cross in
lemma merge_tape {s : Bool} {a b c : Fin 3} {u v w z : List (Fin 3)}
    (h : T s a b u v) (k : T s b c w z) : T s a c (u ++ w) (v ++ z) := by
  refine (cross ..).mpr ?_
  intro R root up test
  refine (cross ..).mp h (fun d i j => R d (i ++ w) (j ++ z))
    ((cross ..).mp k R root up test) ?_ ?_
  · exact fun d i j r => up d _ _ r
  · exact fun i j r => test _ _ r

-- Swap 0 with 2. The reverse of the same transduction handles
-- the other orientation, with the same endpoint digits.
include cross in
lemma flip_tape {s : Bool} {a b : Fin 3} {u v : List (Fin 3)} (h : T s a b u v) :
    T (!s) a b (v.map (2 - ·)) (u.map (2 - ·)) := by
  refine (cross ..).mpr ?_
  intro R root up test
  refine (cross ..).mp h (fun d i j => R d (j.map (2 - ·)) (i.map (2 - ·))) root ?_ ?_
  · intro d i j r
    exact And.symm (up d _ _ r)
  · intro i j r
    cases s <;> exact And.symm (test _ _ r)

lemma flip_back (w : List (Fin 3)) : (w.map (2 - ·)).map (2 - ·) = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have e : ∀ a : Fin 3, 2 - (2 - a) = a := by decide
    rw [List.map_cons, List.map_cons, e, ih]

include cross in
lemma mirror {s : Bool} {a b : Fin 3} {u v : List (Fin 3)} :
    T s a b u v ↔ T (!s) a b (v.map (2 - ·)) (u.map (2 - ·)) := by
  refine ⟨flip_tape cross, fun h => ?_⟩
  simpa only [Bool.not_not, flip_back] using flip_tape cross h

-- A nonempty closed walk visits digit zero. Cutting it there
-- rotates both tapes and makes a zero-to-zero walk.
include cross in
lemma pivot {s : Bool} {d : Fin 3} {u v : List (Fin 3)} (h : T s d d u v) :
    (u = [] ∧ v = []) ∨
    ∃ i j x y, u = i ++ x ∧ v = j ++ y ∧ T s 0 0 (x ++ i) (y ++ j) := by
  let cut (a : Fin 3) (p q : List (Fin 3)) :=
    ∃ i j x y, p = i ++ x ∧ q = j ++ y ∧ T s a 0 i j ∧ T s 0 d x y
  let R (a : Fin 3) (p q : List (Fin 3)) :=
    T s a d p q ∧ ((a.val ≤ d.val ∧ (a = d → p = [] ∧ q = [])) ∨ cut a p q)
  have at_zero (a : Fin 3) (i j x y) (t : T s a 0 i j) (r : T s 0 d x y) :
      R a (i ++ x) (j ++ y) :=
    ⟨merge_tape cross t r, Or.inr ⟨i, j, x, y, rfl, rfl, t, r⟩⟩
  have step (a : Fin 3) (i j p q) (t : T s a (a+1) i j) (r : R (a+1) p q) :
      R a (i ++ p) (j ++ q) := by
    by_cases e : a+1 = 0
    · rw [e] at t r
      exact at_zero _ _ _ _ _ t r.1
    obtain ⟨g, ⟨b, _⟩ | ⟨l, m, x, y, rfl, rfl, jn, f⟩⟩ := r
    · have lt : a.val < (a+1).val := by
        have all : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
        rcases all a with rfl | rfl | rfl
        · decide
        · decide
        · exact (e rfl).elim
      exact ⟨merge_tape cross t g, Or.inl ⟨by omega, by intro eq; subst d; omega⟩⟩
    · rw [← List.append_assoc, ← List.append_assoc]
      exact at_zero _ _ _ _ _ (merge_tape cross t jn) f
  have res : R d u v := by
    refine (cross ..).mp h R ?_ ?_ ?_
    · exact ⟨(cross ..).mpr (fun _ r _ _ => r), Or.inl ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
    · intro a p q r
      exact ⟨step a [0] [] p q ((cross ..).mpr (fun _ g f _ => (f a [] [] g).1)) r,
        step a [] [2] p q ((cross ..).mpr (fun _ g f _ => (f a [] [] g).2)) r⟩
    · intro p q r
      exact ⟨at_zero _ [1] [0] p q ((cross ..).mpr (fun _ g _ f => (f [] [] g).1)) r.1,
        at_zero _ [2] [1] p q ((cross ..).mpr (fun _ g _ f => (f [] [] g).2)) r.1⟩
  rcases res.2 with ⟨_, e⟩ | ⟨i, j, x, y, rfl, rfl, t, r⟩
  · exact Or.inl (e rfl)
  · exact Or.inr ⟨i, j, x, y, rfl, rfl, merge_tape cross r t⟩

variable {D : List (Fin 3) → List (Fin 3) → Prop}
  (tiles : ∀ x y, D x y ↔
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd)

include tiles in
lemma lay {u v : List (Fin 3)} (t : List (Fin 3) × List (Fin 3))
    (ht : t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) (h : D u v) :
    D (t.1 ++ u) (t.2 ++ v) := by
  obtain ⟨ts, good, rfl, rfl⟩ := (tiles ..).mp h
  refine (tiles ..).mpr ⟨t :: ts, ?_, rfl, rfl⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | f
  · exact ht
  · exact good w f

-- The unfinished portion of a tile contains one increment in
-- state 1 and two in state 2. They may be on either tape.
include cross tiles in
lemma to_tiles {u v : List (Fin 3)} (h : T false 0 0 u v) : D u v := by
  let R (a : Fin 3) (p q : List (Fin 3)) :=
    if a = 0 then D p q
    else if a = 1 then D (0::p) q ∧ D p (2::q)
    else D (0::0::p) q ∧ D (0::p) (2::q) ∧ D p (2::2::q)
  have hh : R 0 u v := by
    refine (cross ..).mp h R ?_ ?_ ?_
    · exact (tiles [] []).mpr ⟨[], by simp, rfl, rfl⟩
    · intro d p q r
      have all : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases all d with rfl | rfl | rfl
      · exact r
      · exact ⟨⟨r.1, r.2.1⟩, r.2⟩
      · have p₀ := lay tiles ([0,0,0], []) (by simp) (show D p q from r)
        have p₁ := lay tiles ([0,0], [2]) (by simp) (show D p q from r)
        have p₂ := lay tiles ([0], [2,2]) (by simp) (show D p q from r)
        have p₃ := lay tiles ([], [2,2,2]) (by simp) (show D p q from r)
        exact ⟨⟨p₀, p₁, p₂⟩, p₁, p₂, p₃⟩
    · intro p q r
      exact ⟨lay tiles ([1], [0]) (by simp) (show D p q from r),
        lay tiles ([0,2], [1]) (by simp) (show D p q from r),
        lay tiles ([2], [2,1]) (by simp) (show D p q from r)⟩
  exact hh

include cross tiles in
lemma tiling {u v : List (Fin 3)} : T false 0 0 u v ↔ D u v := by
  refine ⟨to_tiles cross tiles, fun h => ?_⟩
  obtain ⟨ts, good, rfl, rfl⟩ := (tiles ..).mp h
  clear h
  refine (cross ..).mpr ?_
  intro R root inc test
  induction ts with
  | nil => exact root
  | cons t ts ih =>
    have r := ih (fun w hw => good w (by simp [hw]))
    have r₂ := inc 2 _ _ r
    have r₁ := inc 1 _ _ r₂.1
    have r₀ := inc 1 _ _ r₂.2
    have y := inc 0 _ _ (test _ _ r).2
    have ok := good t (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
    rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (inc 0 _ _ r₁.1).1
    · exact (inc 0 _ _ r₁.1).2
    · exact (inc 0 _ _ r₀.2).1
    · exact (inc 0 _ _ r₀.2).2
    · exact (test _ _ r).1
    · exact y.1
    · exact y.2

end Transducer

section Circular

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {J : Bool → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  {S : Bool → List (Fin 3) → List (Fin 3) → List (Fin 3) → Prop}
  {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v)
  (edge : ∀ s b x y, J s b x y ↔
    ∃ d v, (b = 0 ∧ x = d :: v ∧ y = (d+1) :: v) ∨
      (b = 1 ∧ x = (if s then 1 else 0) :: d :: v ∧ y = 0 :: (d+1) :: v) ∨
      (b = 2 ∧ x = (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
        y = 0 :: 0 :: (d+1) :: v))
  (empty : ∀ s x y, S s [] x y ↔ ReflTransGen (I s) x y)
  (next : ∀ s b w x y, S s (b::w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ J s b z t ∧ S s w t y)
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

include inner edge empty next cross in
lemma circle (s : Bool) (w : List (Fin 3)) :
    ReflTransGen (fun u v => ∃ d, T s d d u v) w [] ↔
    ReflTransGen (fun u v => T s 0 0 u v ∨ ∃ i j, u = i ++ j ∧ v = j ++ i) w [] := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e _ ih =>
      obtain ⟨d, t⟩ := e
      rcases pivot cross t with ⟨rfl, rfl⟩ | ⟨i, j, x, y, rfl, rfl, z⟩
      · exact .refl
      · exact .head (Or.inr ⟨i, x, rfl, rfl⟩)
          (.head (Or.inl z) (.head (Or.inr ⟨y, j, rfl, rfl⟩) ih))
  · rw [← discharge inner edge empty next cross]
    intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], (empty ..).mpr .refl⟩
    | head e _ ih =>
      obtain ⟨t, r⟩ := ih
      rcases e with g | ⟨i, j, rfl, rfl⟩
      · exact ⟨_, rebuild inner edge empty next cross g t t r⟩
      · obtain ⟨x, p, q⟩ := (append_trace empty next).mp r
        exact ⟨x, (append_trace empty next).mpr ⟨t, q, p⟩⟩

end Circular

section Commands

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {J : Bool → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  {U : Bool → List (Bool ⊕ Fin 3) → List (Fin 3) → List (Fin 3) → Prop}
  (inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v)
  (halt : ∀ s x y, U s [] x y ↔ ReflTransGen (I s) x y)
  (push : ∀ s w x y, U s (.inl true :: w) x y ↔ U s w (0 :: x) y)
  (pop : ∀ s w x y, U s (.inl false :: w) x y ↔
    ∃ z, ReflTransGen (I s) x (0 :: z) ∧ U s w z y)
  (send : ∀ s b w x y, U s (.inr b :: w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ J s b z t ∧ U s w t y)

-- An edit before a push can be made after it, one digit deeper.
include inner halt push pop send in
lemma wait_cmd {s : Bool} {x y z : List (Fin 3)} {u : List (Bool ⊕ Fin 3)}
    (e : ReflTransGen (I s) x y) (p : U s u y z) : U s u x z := by
  induction u generalizing x y with
  | nil => exact (halt ..).mpr (e.trans ((halt ..).mp p))
  | cons c u ih =>
    rcases c with (_ | _) | b
    · obtain ⟨t, a, r⟩ := (pop ..).mp p
      exact (pop ..).mpr ⟨t, e.trans a, r⟩
    · exact (push ..).mpr (ih (under inner 0 e) ((push ..).mp p))
    · obtain ⟨t, v, a, b, r⟩ := (send ..).mp p
      exact (send ..).mpr ⟨t, v, e.trans a, b, r⟩

include inner halt push pop send in
lemma splice {s : Bool} {u v : List (Bool ⊕ Fin 3)} {x y : List (Fin 3)} :
    U s (u ++ v) x y ↔ ∃ z, U s u x z ∧ U s v z y := by
  induction u generalizing x with
  | nil =>
    exact ⟨fun h => ⟨x, (halt ..).mpr .refl, h⟩,
      fun ⟨_, e, p⟩ => wait_cmd inner halt push pop send ((halt ..).mp e) p⟩
  | cons c u ih =>
    rw [List.cons_append]
    rcases c with (_ | _) | b
    · constructor
      · intro h
        obtain ⟨t, e, p⟩ := (pop ..).mp h
        obtain ⟨z, a, r⟩ := ih.mp p
        exact ⟨z, (pop ..).mpr ⟨t, e, a⟩, r⟩
      · rintro ⟨z, a, r⟩
        obtain ⟨t, e, p⟩ := (pop ..).mp a
        exact (pop ..).mpr ⟨t, e, ih.mpr ⟨z, p, r⟩⟩
    · simp only [push, ih]
    · constructor
      · intro h
        obtain ⟨i, j, e, f, p⟩ := (send ..).mp h
        obtain ⟨z, a, r⟩ := ih.mp p
        exact ⟨z, (send ..).mpr ⟨i, j, e, f, a⟩, r⟩
      · rintro ⟨z, a, r⟩
        obtain ⟨i, j, e, f, p⟩ := (send ..).mp a
        exact (send ..).mpr ⟨i, j, e, f, ih.mpr ⟨z, p, r⟩⟩

include inner halt push pop send in
lemma change_cut {s : Bool} {u v : List (Bool ⊕ Fin 3)} :
    (∃ x, U s (u ++ v) x x) → ∃ y, U s (v ++ u) y y := by
  rintro ⟨x, p⟩
  obtain ⟨y, a, b⟩ := (splice inner halt push pop send).mp p
  exact ⟨y, (splice inner halt push pop send).mpr ⟨x, b, a⟩⟩

include inner halt push pop send in
lemma drain (s : Bool) (q : ℕ) (w : List (Bool ⊕ Fin 3)) (x y : List (Fin 3)) :
    U s (List.replicate q (.inl false) ++ w) x y ↔
      ∃ z, ReflTransGen (I s) x (List.replicate q 0 ++ z) ∧ U s w z y := by
  induction q generalizing x with
  | zero =>
    exact ⟨fun h => ⟨x, .refl, h⟩, fun ⟨_, e, p⟩ => wait_cmd inner halt push pop send e p⟩
  | succ q ih =>
    rw [List.replicate_succ, List.cons_append, pop, List.replicate_succ]
    constructor
    · rintro ⟨t, e, r⟩
      obtain ⟨z, f, p⟩ := (ih t).mp r
      exact ⟨z, e.trans (under inner 0 f), p⟩
    · rintro ⟨z, e, p⟩
      exact ⟨_, e, (ih _).mpr ⟨z, .refl, p⟩⟩

variable
  {A : Bool → Bool → List (Fin 3) → List (Fin 3) → Prop}
  {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  (nil : ∀ s x y, P s [] x y ↔ ReflTransGen (I s) x y)
  (cons : ∀ s b w x y, P s (b :: w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y)
  (act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v)
  (edge : ∀ s b x y, J s b x y ↔
    ∃ d v, (b = 0 ∧ x = d :: v ∧ y = (d+1) :: v) ∨
      (b = 1 ∧ x = (if s then 1 else 0) :: d :: v ∧ y = 0 :: (d+1) :: v) ∨
      (b = 2 ∧ x = (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
        y = 0 :: 0 :: (d+1) :: v))
  {C : Bool → Bool → List (Bool ⊕ Fin 3)}
  (code : ∀ s b, C s b = List.replicate (if s then 1 else 2) (.inl false) ++
    if b = s then [.inr 0, .inl true, .inl true, .inl true] else [])

include inner halt push pop send nil cons act edge code in
lemma compile (s : Bool) (w : List Bool) {x y : List (Fin 3)}
    (p : P s w x y) : U s (w.flatMap (C s)) x y := by
  induction w generalizing x with
  | nil => exact (halt ..).mpr ((nil ..).mp p)
  | cons b w ih =>
    obtain ⟨z, t, e, a, r⟩ := (cons ..).mp p
    obtain ⟨d, v, rfl, rfl⟩ := (act ..).mp a
    rw [List.flatMap_cons, code, List.append_assoc, drain inner halt push pop send]
    refine ⟨d :: v, e, ?_⟩
    by_cases h : b = s
    · rw [if_pos h] at r ⊢
      exact (send ..).mpr ⟨_, _, .refl, (edge ..).mpr ⟨d, v, Or.inl ⟨rfl, rfl, rfl⟩⟩,
        (push ..).mpr ((push ..).mpr ((push ..).mpr (ih r)))⟩
    · rw [if_neg h] at r ⊢
      exact ih r

include inner in
lemma extend {s : Bool} {x y : List (Fin 3)} (e : ReflTransGen (I s) x y) :
    ReflTransGen (I s) (x ++ [0]) (y ++ [0]) := by
  induction e with
  | refl => exact .refl
  | tail _ a ih =>
    obtain ⟨u, d, b, v, rfl, rfl⟩ := (inner ..).mp a
    apply ih.tail
    simp only [List.append_assoc, List.cons_append]
    exact (inner ..).mpr ⟨u, d, b, v ++ [0], rfl, rfl⟩

-- A bare pop can empty the stack. Append one untouched digit to
-- every intermediate state, so even this pop exposes a digit.
include inner halt push pop send nil cons act edge code in
lemma execute (s : Bool) (w : List Bool) {x y : List (Fin 3)}
    (p : U s (w.flatMap (C s)) x y) : P s w (x ++ [0]) (y ++ [0]) := by
  induction w generalizing x with
  | nil => exact (nil ..).mpr (extend inner ((halt ..).mp p))
  | cons b w ih =>
    rw [List.flatMap_cons, code, List.append_assoc, drain inner halt push pop send] at p
    obtain ⟨z, e, r⟩ := p
    by_cases h : b = s
    · rw [if_pos h] at r
      obtain ⟨i, j, f, a, m⟩ := (send ..).mp r
      obtain ⟨d, v, g⟩ := (edge ..).mp a
      rcases g with ⟨_, rfl, rfl⟩ | ⟨ne, _⟩ | ⟨ne, _⟩
      · have all := extend inner (e.trans (below inner _ f))
        simp only [List.append_assoc, List.cons_append] at all
        refine (cons ..).mpr ⟨_, 0 :: 0 :: 0 :: (d+1) :: (v ++ [0]), all,
          (act ..).mpr ⟨d, v ++ [0], rfl, ?_⟩, ?_⟩
        · rw [if_pos h]
        · exact ih ((push ..).mp ((push ..).mp ((push ..).mp m)))
      · contradiction
      · contradiction
    · rw [if_neg h, List.nil_append] at r
      have a := extend inner e
      rw [List.append_assoc] at a
      refine (cons ..).mpr ⟨_, _, a, ?_, ih r⟩
      obtain ⟨d, v, eq⟩ : ∃ d v, z ++ [0] = d :: v := by
        cases z with
        | nil => exact ⟨0, [], rfl⟩
        | cons d v => exact ⟨d, v ++ [0], rfl⟩
      exact (act ..).mpr ⟨d, v, by rw [eq], by rw [if_neg h, eq]⟩

include inner halt push pop send nil cons act edge code in
lemma command_loop (s : Bool) (w : List Bool) :
    (∃ x, P s w x x) ↔ ∃ x, U s (w.flatMap (C s)) x x :=
  ⟨fun ⟨_, h⟩ => ⟨_, compile inner halt push pop send nil cons act edge code s w h⟩,
   fun ⟨_, h⟩ => ⟨_, execute inner halt push pop send nil cons act edge code s w h⟩⟩

variable
  {S : Bool → List (Fin 3) → List (Fin 3) → List (Fin 3) → Prop}
  {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (empty : ∀ s x y, S s [] x y ↔ ReflTransGen (I s) x y)
  (next : ∀ s b w x y, S s (b::w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ J s b z t ∧ S s w t y)
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)

include halt send empty next in
lemma plain (s : Bool) (u : List (Fin 3)) (x y : List (Fin 3)) :
    U s (u.map Sum.inr) x y ↔ S s u x y := by
  induction u generalizing x with
  | nil => rw [List.map_nil, halt, empty]
  | cons b u ih => simp only [List.map_cons, send, next, ih]

-- The digit pushed by the opening bracket has to be zero again
-- when it is popped. Record all its interactions with the next digit.
include inner halt push pop send edge empty next cross in
lemma bracket (s : Bool) (u : List (Fin 3)) (w : List (Bool ⊕ Fin 3))
    (x y : List (Fin 3)) :
    U s (.inl true :: (u.map Sum.inr ++ .inl false :: w)) x y ↔
      ∃ v, T s 0 0 u v ∧ U s (v.map Sum.inr ++ w) x y := by
  rw [push, splice inner halt push pop send]
  constructor
  · rintro ⟨t, a, b⟩
    obtain ⟨z, e, p⟩ := (pop ..).mp b
    have r : S s u (0 :: x) (0 :: z) := by
      rw [← List.append_nil u, append_trace empty next]
      exact ⟨_, (plain halt send empty next ..).mp a, (empty ..).mpr e⟩
    obtain ⟨v, f, g⟩ := (strip inner edge empty next cross).mp r
    exact ⟨v, f, (splice inner halt push pop send).mpr
      ⟨z, (plain halt send empty next ..).mpr g, p⟩⟩
  · rintro ⟨v, f, b⟩
    obtain ⟨z, g, p⟩ := (splice inner halt push pop send).mp b
    exact ⟨0 :: z, (plain halt send empty next ..).mpr
      ((strip inner edge empty next cross).mpr ⟨v, f, (plain halt send empty next ..).mp g⟩),
      (pop ..).mpr ⟨z, .refl, p⟩⟩

include inner in
lemma keep_size {s : Bool} {x y : List (Fin 3)} (p : ReflTransGen (I s) x y) :
    x.length = y.length := by
  induction p with
  | refl => rfl
  | tail _ e ih =>
    rw [ih]
    obtain ⟨_, _, _, _, rfl, rfl⟩ := (inner ..).mp e
    simp

lemma compare_brackets (a b : Bool) :
    (Sum.inl a == (Sum.inl b : Bool ⊕ Fin 3)) = (a == b) := rfl

lemma compare_signal (d : Fin 3) (b : Bool) :
    (Sum.inr d == (Sum.inl b : Bool ⊕ Fin 3)) = false := rfl

lemma present {b : Bool} {w : List (Bool ⊕ Fin 3)} (h : 0 < w.count (.inl b)) :
    Sum.inl b ∈ w := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    rcases c with a | d
    · by_cases e : a = b
      · exact List.mem_cons.mpr (Or.inl (by rw [e]))
      · simp [List.count_cons, compare_brackets, e] at h
        exact List.mem_cons.mpr (Or.inr (ih h))
    · simp [List.count_cons, compare_signal] at h
      exact List.mem_cons.mpr (Or.inr (ih h))

include inner halt push pop send edge in
lemma height {s : Bool} {w : List (Bool ⊕ Fin 3)} {x y : List (Fin 3)} (h : U s w x y) :
    y.length + w.count (.inl false) = x.length + w.count (.inl true) := by
  induction w generalizing x with
  | nil => simp [keep_size inner ((halt ..).mp h)]
  | cons c w ih =>
    rcases c with (_ | _) | b
    · obtain ⟨z, e, r⟩ := (pop ..).mp h
      have f := keep_size inner e
      have g := ih r
      simp [List.count_cons, compare_brackets] at f ⊢
      omega
    · have f := ih ((push ..).mp h)
      simp [List.count_cons, compare_brackets] at f ⊢
      omega
    · obtain ⟨z, t, e, a, r⟩ := (send ..).mp h
      have f := keep_size inner e
      have g := ih r
      have q : t.length = z.length := by
        obtain ⟨d, v, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ := (edge ..).mp a <;> simp
      simp [List.count_cons, compare_signal]
      omega

lemma erase_count (b : Bool) (u : List (Fin 3)) :
    (u.map (Sum.inr (α := Bool))).count (.inl b) = 0 := by
  induction u with
  | nil => rfl
  | cons d u ih => simp [List.count_cons, compare_signal, ih]

lemma only_signals (w : List (Bool ⊕ Fin 3)) (a : w.count (.inl true) = 0)
    (b : w.count (.inl false) = 0) : ∃ u : List (Fin 3), w = u.map Sum.inr := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c w ih =>
    rcases c with (_ | _) | d
    · simp [List.count_cons, compare_brackets] at b
    · simp [List.count_cons, compare_brackets] at a
    · simp [List.count_cons, compare_signal] at a b
      obtain ⟨u, rfl⟩ := ih a b
      exact ⟨d :: u, rfl⟩

-- Scan up to the first pop, retaining the last push passed.
lemma match_pair (w : List (Bool ⊕ Fin 3)) (h : Sum.inl false ∈ w) (u : List (Fin 3)) :
    ∃ a v t, .inl true :: (u.map Sum.inr ++ w) =
      a ++ (Sum.inl true :: (List.map Sum.inr (v : List (Fin 3)) ++ Sum.inl false :: t)) := by
  induction w generalizing u with
  | nil => contradiction
  | cons c w ih =>
    rcases c with (_ | _) | d
    · exact ⟨[], u, w, rfl⟩
    · simp at h
      obtain ⟨a, v, t, e⟩ := ih h []
      refine ⟨.inl true :: (u.map Sum.inr ++ a), v, t, ?_⟩
      simp only [List.map_nil, List.nil_append] at e
      rw [e, List.cons_append, List.append_assoc]
    · simp at h
      obtain ⟨a, v, t, e⟩ := ih h (u ++ [d])
      exact ⟨a, v, t, by simpa using e⟩

variable {R : Bool → List (Bool ⊕ Fin 3) → List (Bool ⊕ Fin 3) → Prop}
  (steps : ∀ s x y, R s x y ↔ (∃ i j, x = i ++ j ∧ y = j ++ i) ∨
    ∃ u v, T s 0 0 u v ∧
      ((x = u.map Sum.inr ∧ y = v.map Sum.inr) ∨
       ∃ t, x = .inl true :: (u.map Sum.inr ++ .inl false :: t) ∧
         y = v.map Sum.inr ++ t))

include inner halt push pop send edge empty next cross steps in
lemma rebuild_loop (s : Bool) {w : List (Bool ⊕ Fin 3)}
    (h : ReflTransGen (R s) w []) : ∃ x, U s w x x := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], (halt ..).mpr .refl⟩
  | head e _ ih =>
    rcases (steps ..).mp e with ⟨i, j, rfl, rfl⟩ | ⟨u, v, g, a⟩
    · exact change_cut inner halt push pop send ih
    obtain ⟨x, p⟩ := ih
    rcases a with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · exact ⟨0 :: x, (plain halt send empty next ..).mpr
        ((strip inner edge empty next cross).mpr
          ⟨v, g, (plain halt send empty next ..).mp p⟩)⟩
    · exact ⟨x, (bracket inner halt push pop send edge empty next cross ..).mpr
        ⟨v, g, p⟩⟩

include inner halt send edge empty next cross steps in
lemma pure_path (s : Bool) (u : List (Fin 3))
    (h : ∃ x, U s (u.map Sum.inr) x x) :
    ReflTransGen (R s) (u.map Sum.inr) [] := by
  obtain ⟨x, a⟩ := h
  have run := (plain halt send empty next ..).mp a
  have p := (discharge inner edge empty next cross s u).mp ⟨x, run⟩
  have q := (circle inner edge empty next cross s u).mp p
  clear a run p
  induction q using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b e _ ih =>
    apply ReflTransGen.head _ ih
    apply (steps ..).mpr
    rcases e with r | ⟨i, j, rfl, rfl⟩
    · exact Or.inr ⟨a, b, r, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨i.map Sum.inr, j.map Sum.inr, List.map_append, List.map_append⟩

-- A row may make the word longer. The number of pushes, however,
-- decreases with every bracket elimination, independently of row size.
include inner halt push pop send edge empty next cross steps in
lemma remove (s : Bool) (w : List (Bool ⊕ Fin 3))
    (h : ∃ x, U s w x x) (n : ℕ) (bound : w.count (.inl true) < n) :
    ReflTransGen (R s) w [] := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    obtain ⟨x, run⟩ := h
    have eq := height inner halt push pop send edge run
    by_cases zero : w.count (.inl true) = 0
    · obtain ⟨u, rfl⟩ := only_signals w zero (by omega)
      exact pure_path inner halt send edge empty next cross steps s u ⟨x, run⟩
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (present (Nat.pos_of_ne_zero zero))
    have rot := change_cut inner halt push pop send (s := s)
      (u := a) (v := .inl true :: b) ⟨x, run⟩
    rw [List.cons_append] at rot
    have c : Sum.inl false ∈ b ++ a := by
      apply present
      simp only [List.count_append] at eq zero ⊢
      simp [List.count_cons, compare_brackets] at eq zero
      omega
    obtain ⟨p, u, t, f⟩ := match_pair (b ++ a) c []
    simp only [List.map_nil, List.nil_append] at f
    rw [f] at rot
    obtain ⟨y, q⟩ := change_cut inner halt push pop send rot
    rw [List.cons_append, List.append_assoc, List.cons_append] at q
    obtain ⟨v, g, r⟩ := (bracket inner halt push pop send edge empty next cross ..).mp q
    have smaller : (v.map Sum.inr ++ (t ++ p)).count (Sum.inl true) < n := by
      have k := congrArg (List.count (Sum.inl true)) f
      simp [List.count_cons, compare_brackets, List.count_append, erase_count] at k bound ⊢
      omega
    refine .head ((steps ..).mpr (Or.inl ⟨a, .inl true :: b, rfl, rfl⟩)) ?_
    rw [List.cons_append, f]
    refine .head ((steps ..).mpr (Or.inl ⟨p, _, rfl, rfl⟩)) ?_
    rw [List.cons_append, List.append_assoc, List.cons_append]
    exact .head ((steps ..).mpr (Or.inr ⟨u, v, g, Or.inr ⟨t ++ p, rfl, rfl⟩⟩))
      (ih _ ⟨y, r⟩ smaller)

include inner halt push pop send nil cons act edge code empty next cross steps in
lemma reduction (s : Bool) (w : List Bool) :
    (∃ x, P s w x x) ↔ ReflTransGen (R s) (w.flatMap (C s)) [] := by
  rw [command_loop inner halt push pop send nil cons act edge code]
  exact ⟨fun h => remove inner halt push pop send edge empty next cross steps
    s _ h _ (Nat.lt_succ_self _), rebuild_loop inner halt push pop send edge empty next cross steps s⟩

end Commands

section Signature

variable {G : Type} [Group G] {g : ℤ → G}
  (cube : ∀ i, g i ^ 3 = 1) (fork : ∀ i, g (i-1) * g (i+2) = g i)
  {V : ℤ → List (Fin 3) → G}
  (letter : ∀ i d v, V i (d :: v) = V (i-1) v * g i ^ d.val)
  {F : (ℤ × G) → Bool → ℤ × G}
  (move : ∀ p b, F p b =
    if b then (p.1+2, p.2 * g (p.1-1)) else (p.1-1, p.2))

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {A : Bool → Bool → List (Fin 3) → List (Fin 3) → Prop}
  {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  (nil : ∀ s x y, P s [] x y ↔ ReflTransGen (I s) x y)
  (cons : ∀ s b w x y, P s (b :: w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y)
  (inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v)
  (act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v)

include cube in
lemma wrap (i : ℤ) (d : Fin 3) :
    g i ^ (d+1).val = g i ^ d.val * g i := by
  have h : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by omega
  rw [← pow_succ, Fin.val_add]
  change g i ^ ((d.val + 1) % 3) = g i ^ (d.val + 1)
  rcases h with r | r | r
  · rw [r]
  · rw [r]
  · rw [r]
    exact (pow_zero (g i)).trans (cube i).symm

-- Read the left stack from the bottom, at absolute gap coordinates.
-- A split replaces one factor by two adjacent factors in this product.
include inner cube fork letter in
lemma preserve (i : ℤ) {x y : List (Fin 3)} (h : I true x y) :
    V i x = V i y := by
  obtain ⟨u, a, d, v, rfl, rfl⟩ := (inner ..).mp h
  clear h
  induction u generalizing i with
  | nil =>
    have e : g (i-1-1-1) * g i = g (i-1-1) := by
      simpa only [show i-1-1+2 = i by omega] using fork (i-1-1)
    simp only [List.nil_append, if_true, letter, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, wrap cube]
    rw [← e, ← pow_succ (g i) a.val, pow_succ' (g i) a.val]
    simp only [mul_assoc]
  | cons a u ih =>
    rw [List.cons_append, List.cons_append, letter, letter, ih]

include act cube letter move in
lemma marked (i : ℤ) {b : Bool} {x y : List (Fin 3)} (h : A true b x y) :
    V (F (i, V i x) b).1 y = (F (i, V i x) b).2 := by
  obtain ⟨d, v, rfl, rfl⟩ := (act ..).mp h
  cases b
  · simp [move, letter]
  · simp only [move, if_true, List.replicate_succ, List.replicate_zero,
      List.cons_append, List.nil_append, letter, Fin.val_zero, pow_zero, mul_one,
      show i+2-1-1 = i by omega, wrap cube, mul_assoc]

include cube fork letter move nil cons inner act in
lemma track_left (w : List Bool) (i : ℤ) {x y : List (Fin 3)}
    (h : P true w x y) :
    V (w.foldl F (i, V i x)).1 y = (w.foldl F (i, V i x)).2 := by
  have fixed (j : ℤ) {a b} (e : ReflTransGen (I true) a b) : V j a = V j b := by
    induction e with
    | refl => rfl
    | tail _ f ih => exact ih.trans (preserve cube fork letter inner j f)
  induction w generalizing i x with
  | nil => exact (fixed i ((nil ..).mp h)).symm
  | cons b w ih =>
    obtain ⟨z, t, e, a, r⟩ := (cons ..).mp h
    rw [fixed i e, List.foldl_cons]
    let p := F (i, V i z) b
    have k : (p.1, V p.1 t) = p := Prod.ext rfl (marked cube letter move act i a)
    have f := ih p.1 r
    rw [k] at f
    exact f

include move in
lemma position (w : List Bool) (i : ℤ) (a : G) :
    (w.foldl F (i, a)).1 = i + 2 * (w.count true : ℤ) - (w.count false : ℤ) := by
  induction w generalizing i a with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [move, ih] <;> omega

include move in
lemma accumulate (w : List Bool) (i : ℤ) (a b : G) :
    w.foldl F (i, a * b) = ((w.foldl F (i, b)).1, a * (w.foldl F (i, b)).2) := by
  induction w generalizing i b with
  | nil => rfl
  | cons c w ih =>
    cases c
    · simp only [List.foldl_cons, move, Bool.false_eq_true, if_false]
      exact ih _ _
    · simp only [List.foldl_cons, move, if_true, mul_assoc]
      exact ih _ _

include cube fork letter move nil cons inner act in
lemma closed_product {w : List Bool} (bal : w.count false = 2 * w.count true)
    {x} (run : P true w x x) : (w.foldl F (0, 1)).2 = 1 := by
  have pos : (w.foldl F (0, 1)).1 = 0 := by
    rw [position move, bal]
    simp
  have e := accumulate move w 0 (V 0 x) 1
  rw [mul_one, pos] at e
  have h := track_left cube fork letter move nil cons inner act w 0 run
  rw [e] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

-- Apply the test to the base word before looking for its shortest
-- return. Its product must have order dividing the return period.
include cube fork letter move nil cons inner act in
lemma return_order {w : List Bool} (bal : w.count false = 2 * w.count true)
    {n : ℕ} {x} (run : P true (List.replicate n w).flatten x x) :
    (w.foldl F (0, 1)).2 ^ n = 1 := by
  have pos : (w.foldl F (0, 1)).1 = 0 := by
    rw [position move, bal]
    simp
  have p (k : ℕ) :
      (List.replicate k w).flatten.foldl F (0, 1) = (0, (w.foldl F (0, 1)).2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.foldl_append, ih, pow_succ]
      have e := accumulate move w 0 ((w.foldl F (0, 1)).2 ^ k) 1
      rw [mul_one, pos] at e
      exact e
  have b : (List.replicate n w).flatten.count false =
      2 * (List.replicate n w).flatten.count true := by
    rw [(power_stats w n false).2, (power_stats w n true).2, bal, Nat.mul_left_comm n 2]
  have q := closed_product cube fork letter move nil cons inner act b run
  rw [p n] at q
  exact q

include cube fork nil cons inner act in
lemma signature {w : List Bool} (bal : w.count false = 2 * w.count true)
    {x} (run : P true w x x) :
    (w.foldl (fun p : ℤ × G => fun (b : Bool) =>
      if b then (p.1+2, p.2 * g (p.1-1)) else (p.1-1, p.2)) (0, 1)).2 = 1 := by
  let V (i : ℤ) (v : List (Fin 3)) :=
    v.foldr (fun d (f : ℤ → G) (j : ℤ) => f (j-1) * g j ^ d.val) (fun _ => 1) i
  exact closed_product (V := V) cube fork (fun _ _ _ => rfl) (fun _ _ => rfl)
    nil cons inner act bal run

end Signature

section Roots

lemma commuting (x y : List Bool) (h : x ++ y = y ++ x)
    (n : ℕ) (size : x.length + y.length < n) :
    ∃ (v : List Bool) (i j : ℕ),
      x = (List.replicate i v).flatten ∧ y = (List.replicate j v).flatten := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases a : x = []
    · exact ⟨y, 0, 1, by simp [a]⟩
    by_cases b : y = []
    · exact ⟨x, 1, 0, by simp [b]⟩
    have hx := List.length_pos_iff.mpr a
    have hy := List.length_pos_iff.mpr b
    rcases List.append_eq_append_iff.mp h with ⟨t, e, f⟩ | ⟨t, e, f⟩
    · rw [e, List.length_append] at size
      obtain ⟨v, i, j, p, q⟩ := ih x t (e.symm.trans f) (by omega)
      exact ⟨v, i, i+j, p, by rw [e, power_add, ← p, ← q]⟩
    · rw [e, List.length_append] at size
      obtain ⟨v, i, j, p, q⟩ := ih y t (e.symm.trans f) (by omega)
      exact ⟨v, i+j, i, by rw [e, power_add, ← p, ← q], p⟩

lemma two_copies {x w : List Bool} {n : ℕ} (hn : 0 < n)
    (e : w = (List.replicate n x).flatten) :
    (∃ t, w = x ++ t) ∧ w ++ x = x ++ w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  constructor
  · rw [e, List.replicate_succ, List.flatten_cons]
    exact ⟨_, rfl⟩
  · have p := power_add x 1 (m+1)
    rw [Nat.add_comm 1, power_add] at p
    simpa [e] using p

-- A primitive root is a prefix of every nonempty root. Comparing
-- prefixes of w ++ w avoids any assumption on the order of the lengths.
lemma first_root {x y w : List Bool} {n m : ℕ} (hx : x ≠ []) (hy : y ≠ [])
    (prim : ∀ v k, 2 ≤ k → x ≠ (List.replicate k v).flatten)
    (hn : 0 < n) (hm : 0 < m) (p : w = (List.replicate n x).flatten)
    (q : w = (List.replicate m y).flatten) : List.IsPrefix x y := by
  obtain ⟨⟨a, u⟩, i⟩ := two_copies hn p
  obtain ⟨⟨b, v⟩, j⟩ := two_copies hm q
  have one : w ++ w = (x ++ y) ++ (b ++ a) := by
    calc
      w ++ w = w ++ (x ++ a) := congrArg (w ++ ·) u
      _ = (x ++ w) ++ a := by rw [← List.append_assoc, i]
      _ = (x ++ y) ++ (b ++ a) := by simp only [v, List.append_assoc]
  have two : w ++ w = (y ++ x) ++ (a ++ b) := by
    calc
      w ++ w = w ++ (y ++ b) := congrArg (w ++ ·) v
      _ = (y ++ w) ++ b := by rw [← List.append_assoc, j]
      _ = (y ++ x) ++ (a ++ b) := by simp only [u, List.append_assoc]
  have h := List.append_inj_left (one.symm.trans two) (by simp [Nat.add_comm])
  obtain ⟨r, k, l, ek, el⟩ := commuting x y h _ (Nat.lt_succ_self _)
  have mx : k < 2 := Nat.lt_of_not_ge (fun hk => prim r k hk ek)
  have a₀ : k ≠ 0 := by intro e; apply hx; simpa [e] using ek
  have b₀ : l ≠ 0 := by intro e; apply hy; simpa [e] using el
  have ex : x = r := by simpa [show k = 1 by omega] using ek
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b₀
  rw [ex, el, List.replicate_succ, List.flatten_cons]
  exact List.prefix_append ..

lemma shape {x : List Bool} {n : ℕ} (hx : x ≠ [])
    (prim : ∀ v k, 2 ≤ k → x ≠ (List.replicate k v).flatten)
    (multi : ∀ i j k, x ≠ List.replicate i true ++ List.replicate j false ++
      List.replicate k true) (hn : 0 < n) (i j k m : ℕ) :
    (List.replicate n x).flatten ≠ (List.replicate m
      (List.replicate i true ++ List.replicate j false ++ List.replicate k true)).flatten := by
  intro h
  let y := List.replicate i true ++ List.replicate j false ++ List.replicate k true
  have len : n * x.length = m * y.length := by
    rw [← (power_stats x n true).1, ← (power_stats y m true).1, h]
  have pos : 0 < m * y.length := len ▸ Nat.mul_pos hn (List.length_pos_iff.mpr hx)
  have hy : y ≠ [] := List.length_pos_iff.mp (Nat.pos_of_mul_pos_left pos)
  have p := first_root hx hy prim hn (Nat.pos_of_mul_pos_right pos) rfl h
  have e := List.prefix_iff_eq_take.mp p
  simp only [y, List.take_append, List.take_replicate, List.length_append,
    List.length_replicate] at e
  exact multi _ _ _ e

end Roots

-- A copy boundary between two true letters cannot cut the pattern LRL.
lemma isolation_cut {u v : List Bool}
    (h : List.IsInfix [false,true,false] (u ++ v)) :
    List.IsInfix [false,true,false] u ∨ List.IsInfix [false,true,false] v ∨
      (List.IsSuffix [false] u ∧ List.IsPrefix [true,false] v) ∨
      (List.IsSuffix [false,true] u ∧ List.IsPrefix [false] v) := by
  rcases List.infix_append_iff_ne_nil.mp h with a | a | ⟨x, y, hx, hy, e, s, p⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  right
  right
  cases x with
  | nil => contradiction
  | cons a x =>
    cases x with
    | nil =>
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inl ⟨s, p⟩
    | cons b x =>
      cases x with
      | nil =>
        simp at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact Or.inr ⟨s, p⟩
      | cons c x =>
        have len := congrArg List.length e
        have pos := List.length_pos_iff.mpr hy
        simp only [List.length_append, List.length_cons, List.length_nil] at len
        omega

lemma no_isolated (i j k : ℕ) :
    ¬List.IsInfix [false,true,false]
      (List.replicate i true ++ List.replicate j false ++ List.replicate k true) := by
  intro e
  rcases isolation_cut e with a | a | ⟨_, a⟩ | ⟨_, a⟩
  · rcases isolation_cut a with b | b | ⟨b, _⟩ | ⟨b, _⟩
    · exact (by decide : [false,true,false] ≠ List.replicate 3 true)
        (List.infix_replicate_iff.mp b).2
    · exact (by decide : [false,true,false] ≠ List.replicate 3 false)
        (List.infix_replicate_iff.mp b).2
    · exact (by decide : [false] ≠ List.replicate 1 true)
        (List.suffix_replicate_iff.mp b).2
    · exact (by decide : [false,true] ≠ List.replicate 2 true)
        (List.suffix_replicate_iff.mp b).2
  · exact (by decide : [false,true,false] ≠ List.replicate 3 true)
      (List.infix_replicate_iff.mp a).2
  · exact (by decide : [true,false] ≠ List.replicate 2 true)
      (List.prefix_replicate_iff.mp a).2
  · exact (by decide : [false] ≠ List.replicate 1 true)
      (List.prefix_replicate_iff.mp a).2

lemma repeated {x : List Bool} (a : x.head? = some true) (b : x.getLast? = some true)
    (h : ¬List.IsInfix [false,true,false] x) (n : ℕ) :
    ¬List.IsInfix [false,true,false] (List.replicate n x).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    intro e
    rcases isolation_cut e with f | f | ⟨⟨t, g⟩, _⟩ | ⟨_, ⟨t, g⟩⟩
    · exact h f
    · exact ih f
    · rw [← g, List.getLast?_append] at b
      simp at b
    · cases n with
      | zero => simp at g
      | succ n =>
        have hx : x ≠ [] := by intro r; rw [r] at a; contradiction
        have k := (power_ends hx (Nat.succ_pos n)).1.trans a
        rw [← g] at k
        simp at k

section Joint

variable {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  (stay : ∀ s x, P s [] x x)
  (cat : ∀ s u v x y, P s (u ++ v) x y ↔ ∃ z, P s u x z ∧ P s v z y)
  (size : ∀ s w x y, P s w x y →
    if s then y.length + w.count false = x.length + 2 * w.count true
    else y.length + 2 * w.count true = x.length + w.count false)
  {Q : Bool → List Bool → Prop}
  (readout : ∀ s w, (∃ x, P s w x x) ↔ Q s w)
  {N : List Bool → Prop}
  (test : ∀ w, w.count false = 2 * w.count true → Q true w → N w)

-- A common multiple of two positive periods is one simultaneous
-- return word. In the other direction take a primitive root.
include stay cat size readout test in
lemma joint :
    (∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      w.count false = 2 * w.count true →
      (∀ (v : List Bool) (n : ℕ), 2 ≤ n → w ≠ (List.replicate n v).flatten) →
      (∀ i j k, w ≠ List.replicate i true ++ List.replicate j false ++ List.replicate k true) →
      ∃ s, ¬∃ x y : List (Fin 3), P s (List.replicate (3 ^ x.length) w).flatten x y) ↔
    (∀ w : List Bool, w.head? = some true → w.getLast? = some true →
      w.count false = 2 * w.count true → N w → (∀ s, Q s w) →
      ∃ i j k n, w = (List.replicate n
        (List.replicate i true ++ List.replicate j false ++ List.replicate k true)).flatten) := by
  constructor
  · intro h w first last bal _ both
    have ne : w ≠ [] := by intro e; rw [e] at first; contradiction
    obtain ⟨u, n, hn, hu, rfl, prim⟩ := root_word w ne
    obtain ⟨a, b⟩ := power_ends hu hn
    rw [a] at first
    rw [b] at last
    rw [(power_stats u n false).2, (power_stats u n true).2, Nat.mul_left_comm 2] at bal
    by_contra! no
    have multi (i j k : ℕ) :
        u ≠ List.replicate i true ++ List.replicate j false ++ List.replicate k true := by
      intro e
      exact no i j k n (by rw [e])
    obtain ⟨s, fail⟩ := h u first last (Nat.eq_of_mul_eq_mul_left hn bal) prim multi
    obtain ⟨x, p⟩ := (readout ..).mpr (both s)
    exact fail (survive stay cat hn p)
  · intro h w first last bal prim multi
    by_contra! live
    obtain ⟨x, n, hn, p⟩ := pump stay cat size bal (live true)
    obtain ⟨y, m, hm, q⟩ := pump stay cat size bal (live false)
    have left := laps stay cat p m
    have right := laps stay cat q n
    rw [← power_mul, Nat.mul_comm m n] at left
    rw [← power_mul] at right
    have ne : w ≠ [] := by intro e; rw [e] at first; contradiction
    have pos := Nat.mul_pos hn hm
    have ends := power_ends ne pos
    let c := (List.replicate (n*m) w).flatten
    have b : c.count false = 2 * c.count true := by
      dsimp only [c]
      rw [(power_stats w (n*m) false).2, (power_stats w (n*m) true).2, bal,
        Nat.mul_left_comm (n*m) 2]
    have both (s) : Q s c := by
      apply (readout ..).mp
      cases s
      · exact ⟨y, right⟩
      · exact ⟨x, left⟩
    obtain ⟨i, j, k, l, e⟩ := h c (ends.1.trans first) (ends.2.trans last)
      b (test c b (both true)) both
    exact shape ne prim multi pos i j k l e

end Joint

lemma criterion : OMA.R_srs_aaa_babb_R2_H2_R1.H2 ↔ H1 ∧ H2 := by
  let I (s : Bool) (x y : List (Fin 3)) :=
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v
  let A (s b : Bool) (x y : List (Fin 3)) :=
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v
  let P (s : Bool) (w : List Bool) :=
    w.foldr (fun b (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ p t y) (ReflTransGen (I s))
  have inner : ∀ s x y, I s x y ↔
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v := by
    intro s x y
    rfl
  have act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v := by
    intro s b x y
    rfl
  have nil (s x y) : P s [] x y ↔ ReflTransGen (I s) x y := Iff.rfl
  have cons (s b w x y) : P s (b :: w) x y ↔
      ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y := Iff.rfl
  have stay : ∀ s x, P s [] x x := fun s x => (nil s x x).mpr .refl
  have cat := split nil cons
  have keep (s x y) (p : I s x y) : y.length = x.length := by
    obtain ⟨u, a, d, v, rfl, rfl⟩ := p
    simp
  have jump (s b x y) (p : A s b x y) :
      y.length + (if s then 1 else 2) = x.length + (if b = s then 3 else 0) := by
    obtain ⟨d, v, rfl, rfl⟩ := p
    cases s <;> cases b <;> simp
  have size := depth nil cons keep jump
  let J (s : Bool) (b : Fin 3) (x y : List (Fin 3)) :=
    ∃ d v, (b = 0 ∧ x = d :: v ∧ y = (d+1) :: v) ∨
      (b = 1 ∧ x = (if s then 1 else 0) :: d :: v ∧ y = 0 :: (d+1) :: v) ∨
      (b = 2 ∧ x = (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
        y = 0 :: 0 :: (d+1) :: v)
  let S (s : Bool) (w : List (Fin 3)) :=
    w.foldr (fun b (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      ∃ z t, ReflTransGen (I s) x z ∧ J s b z t ∧ p t y) (ReflTransGen (I s))
  let T (s : Bool) (a b : Fin 3) (u v : List (Fin 3)) :=
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v
  let U (s : Bool) (w : List (Bool ⊕ Fin 3)) :=
    w.foldr (fun c (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      match c with
      | .inl true => p (0 :: x) y
      | .inl false => ∃ z, ReflTransGen (I s) x (0 :: z) ∧ p z y
      | .inr b => ∃ z t, ReflTransGen (I s) x z ∧ J s b z t ∧ p t y) (ReflTransGen (I s))
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  let row (s : Bool) (u v : List (Fin 3)) :=
    if s then D (v.map (2 - ·)) (u.map (2 - ·)) else D u v
  let C (s b : Bool) : List (Bool ⊕ Fin 3) :=
    List.replicate (if s then 1 else 2) (.inl false) ++
      if b = s then [.inr 0, .inl true, .inl true, .inl true] else []
  let R (s : Bool) (x y : List (Bool ⊕ Fin 3)) := (∃ i j, x = i ++ j ∧ y = j ++ i) ∨
    ∃ u v, row s u v ∧
      ((x = u.map Sum.inr ∧ y = v.map Sum.inr) ∨
       ∃ t, x = .inl true :: (u.map Sum.inr ++ .inl false :: t) ∧
         y = v.map Sum.inr ++ t)
  let neutral (w : List Bool) :=
    ∀ (G : Type) [Group G] (g : ℤ → G), (∀ i, g i ^ 3 = 1) →
      (∀ i, g (i-1) * g (i+2) = g i) →
      (w.foldl (fun p : ℤ × G => fun (b : Bool) =>
        if b then (p.1+2, p.2 * g (p.1-1)) else (p.1-1, p.2)) (0, 1)).2 = 1
  have equal (s : Bool) : T s 0 0 = row s := by
    funext u v
    have right (x y) : T false 0 0 x y ↔ D x y :=
      tiling (T := T) (D := D) (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    apply propext
    cases s
    · exact right _ _
    · exact (mirror (T := T) (s := true) (fun _ _ _ _ _ => Iff.rfl)).trans (right _ _)
  have steps : ∀ s x y, R s x y ↔ (∃ i j, x = i ++ j ∧ y = j ++ i) ∨
    ∃ u v, T s 0 0 u v ∧
      ((x = u.map Sum.inr ∧ y = v.map Sum.inr) ∨
       ∃ t, x = .inl true :: (u.map Sum.inr ++ .inl false :: t) ∧
         y = v.map Sum.inr ++ t) := by
    intro s x y
    rw [equal s]
  let Q (s : Bool) (w : List Bool) := ReflTransGen (R s) (w.flatMap (C s)) []
  have readout (s w) : (∃ x, P s w x x) ↔ Q s w :=
    reduction (J := J) (U := U) (S := S) (C := C) (T := T) inner
      (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ _ => Iff.rfl) nil cons act (fun _ _ _ _ => Iff.rfl)
      (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ _ => Iff.rfl) steps s w
  have test (w : List Bool) (b : w.count false = 2 * w.count true) (q : Q true w) :
      neutral w := by
    obtain ⟨x, run⟩ := (readout ..).mpr q
    intro G _ g cube fork
    exact signature cube fork nil cons inner act b run
  refine (joint stay cat size readout test).trans ?_
  constructor
  · intro classify
    constructor
    · intro w h t b isolated ok
      by_contra! both
      obtain ⟨i, j, k, n, e⟩ := classify w h t b ok both
      let x := List.replicate i true ++ List.replicate j false ++ List.replicate k true
      have hn : 0 < n := by
        by_contra! z
        rw [show n = 0 by omega] at e
        rw [e] at h
        contradiction
      have hx : x ≠ [] := by
        intro z
        change w = (List.replicate n x).flatten at e
        rw [z] at e
        simp [e] at h
      obtain ⟨a, c⟩ := power_ends hx hn
      rw [e] at h t isolated
      exact repeated (a.symm.trans h) (c.symm.trans t) (no_isolated i j k) n isolated
    · intro w h t b _ ok
      exact classify w h t b ok
  · rintro ⟨single, runs⟩ w h t b ok both
    by_cases e : List.IsInfix [false,true,false] w
    · obtain ⟨s, fail⟩ := single w h t b e ok
      exact (fail (both s)).elim
    · exact runs w h t b e ok both

theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R2_H2_R1.H2 :=
  fun a b => criterion.mpr ⟨a, b⟩

end OMA.R_srs_aaa_babb_R2_H2_R1_H2_R1
