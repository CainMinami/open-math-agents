import OMAReductions.R_srs_aaa_babb_R2_H2_R1

-- Reduction srs-aaa-babb.R2.H2.R1.H1.R1 of step srs-aaa-babb.R2.H2.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424825 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371158 (marked lineage)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353618 (gap residues)

/-!
# One climb as a path of ternary words

A tile pairs an input string with an output string. D puts any finite
sequence of tiles side by side. Concatenate the two rows separately,
keeping their order. E allows a whole row of tiles or a cyclic rotation.

Start A with any number of triples of 2s. At each stage apply D and
prepend a fresh string of such triples followed by 1. Start B with
triples of 0s. Apply D backwards twice per stage, then prepend a
string of triples of 0s followed by 2. At height k, the right side
uses 2k stages of A and the left side uses k stages of B.

The proof has four parts.

* `strip` records a stack digit's history as a transduction T. Its
  input and output are the signals crossing its two boundaries.
* `gate` moves the pops to the end of a block and cuts the loop at
  zero. This eliminates the stack and the exponential repetition bound.
* `period` uses the orbit of the three letter counts modulo three.
  Unless 13 divides k, a closed walk needs a multiple of three blocks.
  At height two, `left_lap` realizes this minimum on the left.
* `pivot`, `tiling` and `reflected` express both directions using the
  same seven tiles. In particular the path must go through the empty
  word. Merely connecting the two languages would drop this condition.

`criterion` proves the equivalence. The two exclusions below remain open.
-/

namespace OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1

open Relation OMA.R_srs_aaa_babb_R2_H2_R1

/-- Height two. On the right, no nonempty sequence of four-stage
words can reach the empty word by complete rows of tiles and rotations. -/
def H1 : Prop :=
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  let E (x y : List (Fin 3)) := D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
  let A := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
    (fun _ P w => ∃ a u v, D [] a ∧ P u ∧ D u v ∧ w = a ++ 1 :: v)
  ¬∃ ws : List (List (Fin 3)), ws ≠ [] ∧ 3 ∣ ws.length ∧
    (∀ w ∈ ws, A 4 w) ∧ ReflTransGen E ws.flatten []

/-- Higher climbs. The two languages are read in opposite directions
in the same graph. They cannot both connect through the empty word. -/
def H2 : Prop :=
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  let E (x y : List (Fin 3)) := D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
  let A := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
    (fun _ P w => ∃ a u v, D [] a ∧ P u ∧ D u v ∧ w = a ++ 1 :: v)
  let B := Nat.rec (motive := fun _ => List (Fin 3) → Prop) (fun a => D a [])
    (fun _ P w => ∃ a u v z, D a [] ∧ P u ∧ D v u ∧ D z v ∧ w = a ++ 2 :: z)
  ∀ k : ℕ, 3 ≤ k →
    ¬((∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (13 ∣ k ∨ 3 ∣ ws.length) ∧
        (∀ w ∈ ws, A (2*k) w) ∧ ReflTransGen E ws.flatten []) ∧
      (∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (13 ∣ k ∨ 3 ∣ ws.length) ∧
        (∀ w ∈ ws, B k w) ∧ ReflTransGen E [] ws.flatten))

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

include empty next in
lemma cycles (s : Bool) (L : List (Fin 3) → Prop) {x y : List (Fin 3)} :
    TransGen (fun p q => ∃ u, L u ∧ S s u p q) x y ↔
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (∀ w ∈ ws, L w) ∧ S s ws.flatten x y := by
  constructor
  · intro h
    induction h with
    | single h =>
      obtain ⟨w, hw, e⟩ := h
      exact ⟨[w], by simp, by simpa, by simpa using e⟩
    | tail _ h ih =>
      obtain ⟨ws, _, ok, t⟩ := ih
      obtain ⟨w, hw, e⟩ := h
      refine ⟨ws ++ [w], by simp, ?_, ?_⟩
      · intro v hv
        rcases List.mem_append.mp hv with g | g
        · exact ok v g
        · rw [List.mem_singleton.mp g]
          exact hw
      · rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        exact (append_trace empty next).mpr ⟨_, t, e⟩
  · rintro ⟨ws, ne, ok, run⟩
    induction ws generalizing x with
    | nil => contradiction
    | cons u us ih =>
      have h := ok u (by simp)
      by_cases last : us = []
      · subst us
        exact .single ⟨u, h, by simpa using run⟩
      rw [List.flatten_cons] at run
      obtain ⟨z, p, q⟩ := (append_trace empty next).mp run
      exact .head ⟨u, h, p⟩ (ih last (fun w hw => ok w (by simp [hw])) q)

include inner edge empty next cross in
lemma cycle_language (s : Bool) (L : List (Fin 3) → Prop) :
    (∃ x, TransGen (fun p q => ∃ u, L u ∧ S s u p q) x x) ↔
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (∀ w ∈ ws, L w) ∧
      ReflTransGen (fun p q => ∃ d, T s d d p q) ws.flatten [] := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨ws, ne, ok, run⟩ := (cycles empty next s L).mp h
    exact ⟨ws, ne, ok, (discharge inner edge empty next cross s _).mp ⟨x, run⟩⟩
  · rintro ⟨ws, ne, ok, t⟩
    obtain ⟨x, run⟩ := (discharge inner edge empty next cross s _).mpr t
    exact ⟨x, (cycles empty next s L).mpr ⟨ws, ne, ok, run⟩⟩

end Tape

section Excursions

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

-- The last digit is passive except for one increment per block.
include nil cons inner act in
lemma left_lap (d : Fin 3) :
    P true [true,true,false,false,false,false] [0,0,1,0,1,0,d] [0,0,1,0,1,0,d+1] := by
  have e (a : Fin 3) (u v : List (Fin 3)) (b : Fin 3) :
      I true (u ++ a::0::1::b::v) (u ++ (a+1)::0::0::(b+1)::v) :=
    (inner ..).mpr ⟨u, a, b, v, rfl, rfl⟩
  have h : ReflTransGen (I true) [0,0,1,0,1,0,d] [0,0,2,1,0,0,d+1] :=
    (ReflTransGen.single (e 1 [0,0] [d] 0)).tail (e 0 [0,0,2] [] d)
  have g : ReflTransGen (I true) [0,0,0,1,2,1,0,0,d+1] [0,2,0,0,1,0,1,0,d+1] :=
    ((ReflTransGen.single (e 0 [0] [1,0,0,d+1] 2)).tail
      (e 0 [0,1,0] [0,d+1] 0)).tail (e 1 [0] [0,1,0,d+1] 0)
  refine (cons ..).mpr ⟨_, _, h, (act ..).mpr ⟨0, [2,1,0,0,d+1], rfl, rfl⟩, ?_⟩
  refine (cons ..).mpr ⟨_, _, g, (act ..).mpr ⟨2, [0,0,1,0,1,0,d+1], rfl, rfl⟩, ?_⟩
  refine (cons ..).mpr ⟨_, _, .refl, (act ..).mpr
    ⟨0, [0,0,0,0,1,0,1,0,d+1], rfl, rfl⟩, ?_⟩
  refine (cons ..).mpr ⟨_, _, .refl, (act ..).mpr
    ⟨0, [0,0,0,1,0,1,0,d+1], rfl, rfl⟩, ?_⟩
  refine (cons ..).mpr ⟨_, _, .refl, (act ..).mpr
    ⟨0, [0,0,1,0,1,0,d+1], rfl, rfl⟩, ?_⟩
  exact (cons ..).mpr ⟨_, _, .refl, (act ..).mpr
    ⟨0, [0,1,0,1,0,d+1], rfl, rfl⟩, (nil ..).mpr .refl⟩

include nil cons inner act in
lemma left_live :
    ∃ x y : List (Fin 3), P true
      (List.replicate (3 ^ x.length) (List.replicate 2 true ++ List.replicate 4 false)).flatten
      x y := by
  let c := [true,true,false,false,false,false]
  have path (n : ℕ) (d : Fin 3) :
      ∃ y, P true (List.replicate n c).flatten [0,0,1,0,1,0,d] y := by
    induction n generalizing d with
    | zero => exact ⟨_, (nil ..).mpr .refl⟩
    | succ n ih =>
      obtain ⟨y, t⟩ := ih (d+1)
      refine ⟨y, ?_⟩
      rw [List.replicate_succ, List.flatten_cons, split nil cons]
      exact ⟨_, left_lap nil cons inner act d, t⟩
  let x : List (Fin 3) := [0,0,1,0,1,0,0]
  exact ⟨x, path (3 ^ x.length) 0⟩

include nil cons in
lemma positive (s : Bool) (w : List Bool) {x y : List (Fin 3)} :
    TransGen (P s w) x y ↔ ∃ n, 0 < n ∧ P s (List.replicate n w).flatten x y := by
  constructor
  · intro h
    induction h with
    | single e => exact ⟨1, by decide, by simpa using e⟩
    | tail _ e ih =>
      obtain ⟨n, _, t⟩ := ih
      refine ⟨n+1, Nat.succ_pos _, ?_⟩
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, split nil cons]
      exact ⟨_, t, e⟩
  · rintro ⟨n, hn, p⟩
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      by_cases zero : n = 0
      · subst n
        exact .single (by simpa using p)
      rw [List.replicate_succ, List.flatten_cons, split nil cons] at p
      obtain ⟨z, q, r⟩ := p
      exact .head q (ih (by omega) r)

-- Put the pushes first, rotating the right-side loop when necessary.
include nil cons inner act in
lemma starts (s : Bool) (k : ℕ) :
    (∃ x y : List (Fin 3), P s
      (List.replicate (3 ^ x.length) (List.replicate k true ++ List.replicate (2*k) false)).flatten
      x y) ↔
    ∃ x, TransGen (P s (List.replicate (if s then k else 2*k) s ++
      List.replicate (if s then 2*k else k) (!s))) x x := by
  have stay : ∀ s x, P s [] x x := fun _ _ => (nil ..).mpr .refl
  have keep : ∀ s x y, I s x y → y.length = x.length := by
    intro a u v h
    obtain ⟨_, _, _, _, rfl, rfl⟩ := (inner ..).mp h
    simp
  have jump : ∀ s b x y, A s b x y →
      y.length + (if s then 1 else 2) = x.length + (if b = s then 3 else 0) := by
    intro a b u v h
    obtain ⟨d, z, rfl, rfl⟩ := (act ..).mp h
    cases a <;> cases b <;> simp
  have cat := split nil cons
  constructor
  · intro h
    obtain ⟨x, n, pos, run⟩ := pump stay cat (depth nil cons keep jump)
      (by simp [List.count_replicate]) h
    cases s
    · obtain ⟨y, q⟩ := rotate cat pos run
      exact ⟨y, (positive nil cons _ _).mpr ⟨n, pos, q⟩⟩
    · exact ⟨x, (positive nil cons _ _).mpr ⟨n, pos, run⟩⟩
  · rintro ⟨x, p⟩
    obtain ⟨n, pos, q⟩ := (positive nil cons _ _).mp p
    cases s
    · obtain ⟨y, h⟩ := rotate cat pos q
      exact survive stay cat pos h
    · exact survive stay cat pos q

include nil cons in
lemma lead {s : Bool} {w : List Bool} {x y z : List (Fin 3)}
    (h : ReflTransGen (I s) x y) (p : P s w y z) : P s w x z :=
  (split nil cons s [] w x z).mpr ⟨y, (nil ..).mpr h, p⟩

include nil cons in
lemma follow {s : Bool} {w : List Bool} {x y z : List (Fin 3)}
    (p : P s w x y) (h : ReflTransGen (I s) y z) : P s w x z := by
  rw [← List.append_nil w, split nil cons]
  exact ⟨y, p, (nil ..).mpr h⟩

include inner in
lemma keep_size {s : Bool} {x y : List (Fin 3)} (p : ReflTransGen (I s) x y) :
    x.length = y.length := by
  induction p with
  | refl => rfl
  | tail _ e ih =>
    rw [ih]
    obtain ⟨_, _, _, _, rfl, rfl⟩ := (inner ..).mp e
    simp

-- A pure pop phase can be delayed to the end. An internal rewrite after
-- a pop also works behind the prefix that was popped.
include nil cons inner act in
lemma pops (s : Bool) (n : ℕ) {x y : List (Fin 3)} :
    P s (List.replicate n (!s)) x y ↔ (0 < n → y ≠ []) ∧
      ReflTransGen (I s) x (List.replicate ((if s then 1 else 2)*n) 0 ++ y) := by
  induction n generalizing x with
  | zero => simp [nil]
  | succ n ih =>
    let w : List (Fin 3) := List.replicate (if s then 1 else 2) 0
    rw [List.replicate_succ, cons, Nat.mul_succ, Nat.add_comm (_ * n),
      List.replicate_add,
      List.append_assoc]
    constructor
    · rintro ⟨z, t, pre, a, q⟩
      obtain ⟨d, v, rfl, f⟩ := (act ..).mp a
      have e : t = d :: v := by cases s <;> simpa using f
      clear f
      subst t
      obtain ⟨pos, tail⟩ := ih.mp q
      refine ⟨fun _ => ?_, pre.trans (below inner w tail)⟩
      by_cases h : n = 0
      · subst n
        have len := keep_size inner tail
        intro hy
        simp [hy] at len
      · exact pos (by omega)
    · rintro ⟨pos, pre⟩
      have ne := pos (by omega)
      let t := List.replicate ((if s then 1 else 2)*n) (0 : Fin 3) ++ y
      have pop : A s (!s) (w ++ t) t := by
        have nz : t ≠ [] := by simp [t, ne]
        cases eq : t with
        | nil => exact (nz eq).elim
        | cons d v =>
          exact (act ..).mpr ⟨d, v, rfl, by cases s <;> simp⟩
      exact ⟨_, _, pre, pop, ih.mpr ⟨fun _ => ne, .refl⟩⟩

lemma exchange {α : Type} (r t : α → α → Prop) :
    (∃ x, TransGen (fun p q => ∃ z, r p z ∧ t z q) x x) →
    ∃ x, TransGen (fun p q => ∃ z, t p z ∧ r z q) x x := by
  let U := fun p q => ∃ z, t p z ∧ r z q
  have cut {x y : α} (p : TransGen (fun a b => ∃ z, r a z ∧ t z b) x y) :
      ∃ a b, r x a ∧ ReflTransGen U a b ∧ t b y := by
    induction p with
    | single h =>
      obtain ⟨a, i, j⟩ := h
      exact ⟨a, a, i, .refl, j⟩
    | @tail z _ _ h ih =>
      obtain ⟨a, b, i, q, j⟩ := ih
      obtain ⟨c, l, m⟩ := h
      exact ⟨a, c, i, q.tail ⟨z, j, l⟩, m⟩
  have attach {a b c} (h : U a b) (p : ReflTransGen U b c) : TransGen U a c := by
    induction p with
    | refl => exact .single h
    | tail _ e ih => exact ih.tail e
  rintro ⟨x, loop⟩
  obtain ⟨a, b, i, p, j⟩ := cut loop
  exact ⟨b, attach ⟨x, j, i⟩ p⟩

-- Arrange for the top digit to be zero at every block boundary.
-- The first push in each block supplies such a place to cut.
include nil cons inner act in
lemma align (s : Bool) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (len : (if s then 1 else 2) * m = (if s then 2 else 1) * n) :
    (∃ x, TransGen (P s (List.replicate n s ++ List.replicate m (!s))) x x) ↔
    ∃ x, TransGen (fun p q => P s (List.replicate n s) (0::p)
      (List.replicate ((if s then 2 else 1)*n) 0 ++ 0::q)) x x := by
  let w := List.replicate ((if s then 2 else 1)*n) (0 : Fin 3)
  let r := fun x t => ReflTransGen (I s) x (0::t)
  let v := fun t y => P s (List.replicate n s) (0::t) (w ++ y) ∧ y ≠ []
  have original : P s (List.replicate n s ++ List.replicate m (!s)) =
      fun p q => ∃ t, r p t ∧ v t q := by
    funext x y
    apply propext
    rw [split nil cons]
    constructor
    · rintro ⟨z, p, q⟩
      obtain ⟨ne, tail⟩ := (pops nil cons inner act s m).mp q
      rw [len] at tail
      have run : P s (List.replicate n s) x (w ++ y) := follow nil cons p tail
      obtain ⟨j, en⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [en, List.replicate_succ, cons] at run
      obtain ⟨u, t, pre, a, h⟩ := run
      have front : ∃ l, u = 0::l := by
        obtain ⟨d, l, eq, _⟩ := (act ..).mp a
        cases s
        · exact ⟨0::d::l, eq⟩
        · exact ⟨d::l, eq⟩
      obtain ⟨l, rfl⟩ := front
      refine ⟨l, pre, ?_, ne hm⟩
      rw [en, List.replicate_succ, cons]
      exact ⟨_, _, .refl, a, h⟩
    · rintro ⟨t, e, p, ne⟩
      refine ⟨w ++ y, lead nil cons e p, ?_⟩
      rw [pops nil cons inner act s m, len]
      exact ⟨fun _ => ne, .refl⟩
  have shifted : (fun p q => P s (List.replicate n s) (0::p) (w ++ 0::q)) =
      fun p q => ∃ t, v p t ∧ r t q := by
    funext x y
    apply propext
    constructor
    · intro p
      exact ⟨0::y, ⟨p, by simp⟩, .refl⟩
    · rintro ⟨t, ⟨p, _⟩, e⟩
      exact follow nil cons p (below inner w e)
  rw [original, shifted]
  exact ⟨exchange r v, exchange v r⟩

end Excursions

section Launch

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {A : Bool → Bool → List (Fin 3) → List (Fin 3) → Prop}
  {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  {J : Bool → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  {S : Bool → List (Fin 3) → List (Fin 3) → List (Fin 3) → Prop}
  {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (nil : ∀ s x y, P s [] x y ↔ ReflTransGen (I s) x y)
  (cons : ∀ s b w x y, P s (b :: w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y)
  (act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v)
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
  {G : Bool → ℕ → List (Fin 3) → Prop}
  (base : ∀ s w, G s 0 w ↔ T s 0 0 [] w)
  (grow : ∀ s n w, G s (n+1) w ↔
    ∃ a u v z, T s 0 0 [] a ∧ G s n u ∧ T s 0 0 u v ∧
      (if s then T s 0 0 v z else v = z) ∧ w = a ++ (if s then 0 else 1) :: z)

include act edge in
lemma pulse {s : Bool} {x y : List (Fin 3)} :
    A s s x y ↔ ∃ a b, x = 0::a ∧
      y = 0 :: (List.replicate (if s then 2 else 1) 0 ++ b) ∧
      J s (if s then 0 else 1) a b := by
  rw [act]
  cases s
  · constructor
    · rintro ⟨d, v, rfl, rfl⟩
      exact ⟨0::d::v, 0::(d+1)::v, rfl, rfl, (edge ..).mpr
        ⟨d, v, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
    · rintro ⟨a, b, rfl, rfl, e⟩
      obtain ⟨d, v, eq⟩ := (edge ..).mp e
      simp at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨d, v, rfl, rfl⟩
  · constructor
    · rintro ⟨d, v, rfl, rfl⟩
      exact ⟨d::v, (d+1)::v, rfl, rfl, (edge ..).mpr
        ⟨d, v, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
    · rintro ⟨a, b, rfl, rfl, e⟩
      obtain ⟨d, v, eq⟩ := (edge ..).mp e
      simp at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨d, v, rfl, rfl⟩

include inner edge empty next cross in
lemma padding (s : Bool) (u x y : List (Fin 3)) :
    S s u (List.replicate (if s then 2 else 1) 0 ++ x)
      (List.replicate (if s then 2 else 1) 0 ++ y) ↔
    ∃ v w, T s 0 0 u v ∧ (if s then T s 0 0 v w else v = w) ∧ S s w x y := by
  cases s
  · change S false u (0::x) (0::y) ↔ _
    rw [strip inner edge empty next cross]
    simp
  · change S true u (0::0::x) (0::0::y) ↔ _
    rw [strip inner edge empty next cross]
    constructor
    · rintro ⟨v, a, p⟩
      obtain ⟨w, b, q⟩ := (strip inner edge empty next cross).mp p
      exact ⟨v, w, a, b, q⟩
    · rintro ⟨v, w, a, b, q⟩
      exact ⟨v, a, (strip inner edge empty next cross).mpr ⟨w, b, q⟩⟩

-- G records exactly the histories of successive pushes. After removing
-- the first digit, a push contributes one signal and one or two padded
-- digits depending on the orientation.
include nil cons act inner edge empty next cross base grow in
lemma encode_push (s : Bool) (n : ℕ) (x y : List (Fin 3)) :
    P s (List.replicate n s) (0::x)
      (List.replicate ((if s then 2 else 1)*n) 0 ++ 0::y) ↔
    ∃ w, G s n w ∧ S s w x y := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append, nil, base]
    rw [← empty, strip inner edge empty next cross]
  | succ n ih =>
    let r := List.replicate (if s then 2 else 1) (0 : Fin 3)
    rw [List.replicate_succ, cons, Nat.mul_succ, List.replicate_add, List.append_assoc,
      show r ++ 0::y = 0::(r ++ y) by cases s <;> rfl]
    constructor
    · rintro ⟨i, j, pre, h, run⟩
      obtain ⟨p, q, rfl, rfl, e⟩ := (pulse act edge).mp h
      obtain ⟨a, ta, sa⟩ := (strip inner edge empty next cross).mp ((empty ..).mpr pre)
      obtain ⟨u, g, su⟩ := (ih (r ++ q) (r ++ y)).mp run
      obtain ⟨v, z, tv, tz, sz⟩ := (padding inner edge empty next cross s u q y).mp su
      refine ⟨_, (grow ..).mpr ⟨a, u, v, z, ta, g, tv, tz, rfl⟩, ?_⟩
      exact (append_trace empty next).mpr ⟨p, sa, (next ..).mpr ⟨_, _, .refl, e, sz⟩⟩
    · rintro ⟨w, gen, run⟩
      obtain ⟨a, u, v, z, ta, g, tv, tz, rfl⟩ := (grow ..).mp gen
      obtain ⟨p, sa, h⟩ := (append_trace empty next).mp run
      obtain ⟨p', q, pre, e, sz⟩ := (next ..).mp h
      have early := ((empty ..).mp (rebuild inner edge empty next cross ta _ _ sa)).trans
        (under inner 0 pre)
      have su := (padding inner edge empty next cross s u q y).mpr ⟨v, z, tv, tz, sz⟩
      exact ⟨_, _, early, (pulse act edge).mpr ⟨p', q, rfl, rfl, e⟩,
        (ih (r ++ q) (r ++ y)).mpr ⟨u, g, su⟩⟩

include nil cons act inner edge empty next cross base grow in
lemma gate (s : Bool) {k : ℕ} (hk : 0 < k) :
    (∃ x y : List (Fin 3), P s
      (List.replicate (3 ^ x.length) (List.replicate k true ++ List.replicate (2*k) false)).flatten
      x y) ↔
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧
      (∀ w ∈ ws, G s (if s then k else 2*k) w) ∧
      ReflTransGen (fun p q => ∃ d, T s d d p q) ws.flatten [] := by
  let n := if s then k else 2*k
  let m := if s then 2*k else k
  have hn : 0 < n := by unfold n; split <;> omega
  have hm : 0 < m := by unfold m; split <;> omega
  have len : (if s then 1 else 2) * m = (if s then 2 else 1) * n := by
    cases s <;> simp [m, n]
  have eq : (fun p q => P s (List.replicate n s) (0::p)
      (List.replicate ((if s then 2 else 1)*n) 0 ++ 0::q)) =
      fun p q => ∃ w, G s n w ∧ S s w p q := by
    funext p q
    exact propext (encode_push nil cons act inner edge empty next cross base grow s n p q)
  rw [starts nil cons inner act, align nil cons inner act s hn hm len, eq]
  exact cycle_language inner edge empty next cross s (G s n)

end Launch

section Counts

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)
  {G : Bool → ℕ → List (Fin 3) → Prop}
  (base : ∀ s w, G s 0 w ↔ T s 0 0 [] w)
  (grow : ∀ s n w, G s (n+1) w ↔
    ∃ a u v z, T s 0 0 [] a ∧ G s n u ∧ T s 0 0 u v ∧
      (if s then T s 0 0 v z else v = z) ∧ w = a ++ (if s then 0 else 1) :: z)
  {C : List (Fin 3) → ℕ × ℕ × ℕ}
  (counts : ∀ w, C w = (w.count 0 % 3, w.count 1 % 3, w.count 2 % 3))
  {F E : Bool → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ}
  (move : ∀ s p, F s p = (p.2.1, p.2.2, ((if s then p.2.1 else p.2.2) + 3 - p.1) % 3))
  (emit : ∀ s p, E s p = if s then ((p.1+1)%3, p.2.1, p.2.2)
    else (p.1, (p.2.1+1)%3, p.2.2))

-- The move on multiplicities is invertible modulo three.
include cross in
lemma conservation {s : Bool} {d : Fin 3} {u v : List (Fin 3)} (h : T s d d u v) :
    v.count 0 = u.count 1 ∧ v.count 1 = u.count 2 ∧
    (u.count 0 + v.count 2) % 3 = (if s then u.count 1 else u.count 2) % 3 := by
  let L := fun (a : Fin 3) (p q : List (Fin 3)) =>
    q.count 0 = p.count 1 ∧ q.count 1 = p.count 2 ∧
    (a.val + p.count 0 + q.count 2) % 3 = (d.val + (if s then p.count 1 else p.count 2)) % 3
  have same : L d u v := by
    apply (cross ..).mp h
    · simp [L]
    · intro a p q g
      have add : (a+1).val = (a.val+1)%3 := rfl
      simp only [L, add] at g
      simp [L]
      omega
    · intro p q g
      cases s <;> simp [L] at g ⊢ <;> omega
  unfold L at same
  omega

include counts move cross in
lemma next_counts {s : Bool} {d : Fin 3} {u v : List (Fin 3)} (h : T s d d u v) :
    C v = F s (C u) := by
  obtain ⟨a, b, c⟩ := conservation cross h
  rw [move, counts, counts, a, b]
  have solve (x y z : ℕ) (eq : (x+y)%3 = z%3) : y%3 = (z%3+3-x%3)%3 := by
    rw [← eq, Nat.add_mod]
    have e : ∀ a b : Fin 3, b.val = ((a.val+b.val)%3 + 3 - a.val)%3 := by decide
    exact e ⟨x%3, by omega⟩ ⟨y%3, by omega⟩
  cases s <;> exact congrArg (fun t => (u.count 1 % 3, u.count 2 % 3, t)) (solve _ _ _ c)

include counts cross in
lemma zero_counts {s : Bool} {w : List (Fin 3)}
    (h : ReflTransGen (fun u v => ∃ d, T s d d u v) w []) :
    C w = (0,0,0) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => simp [counts]
  | head e _ ih =>
    obtain ⟨d, t⟩ := e
    obtain ⟨a, b, eq⟩ := conservation cross t
    simp only [counts, Prod.mk.injEq] at ih ⊢
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at eq <;> omega

include counts emit in
lemma first_count (s : Bool) {a : List (Fin 3)} (zero : C a = (0,0,0))
    (z : List (Fin 3)) : C (a ++ (if s then 0 else 1) :: z) = E s (C z) := by
  simp only [counts, Prod.mk.injEq] at zero
  cases s <;> simp [emit, counts] <;> omega

include cross base grow counts move emit in
lemma generated (s : Bool) (n : ℕ) {w : List (Fin 3)} (g : G s n w) :
    C w = (fun p => E s (if s then F s (F s p) else F s p))^[n] (0,0,0) := by
  induction n generalizing w with
  | zero =>
    have h := next_counts cross counts move ((base ..).mp g)
    rw [h, move, counts]
    cases s <;> rfl
  | succ n ih =>
    obtain ⟨a, u, v, z, pad, prev, e, f, rfl⟩ := (grow ..).mp g
    have zero : C a = (0,0,0) := by
      rw [next_counts cross counts move pad, move, counts]
      cases s <;> rfl
    have step := next_counts cross counts move e
    rw [first_count counts emit s zero, Function.iterate_succ_apply', ← ih prev]
    cases s
    · change v = z at f
      rw [← f, step]
      rfl
    · change T true 0 0 v z at f
      rw [next_counts cross counts move f, step]
      rfl

-- A climb of one unit gives one left push and two right pushes.
-- Both resulting orbits return to zero for the first time after 13 units.
include move emit in
lemma orbit (s : Bool) (k : ℕ) :
    (fun p => E s (if s then F s (F s p) else F s p))^[if s then k else 2*k] (0,0,0)
      = (0,0,0) ↔ 13 ∣ k := by
  let f (s : Bool) (p : ℕ × ℕ × ℕ) :=
    (p.2.1, p.2.2, ((if s then p.2.1 else p.2.2) + 3 - p.1) % 3)
  let e (s : Bool) (p : ℕ × ℕ × ℕ) :=
    if s then ((p.1+1)%3, p.2.1, p.2.2) else (p.1, (p.2.1+1)%3, p.2.2)
  have hf : F = f := funext fun a => funext (move a)
  have he : E = e := funext fun a => funext (emit a)
  rw [hf, he]
  let table : List (ℕ × ℕ × ℕ) := if s then
      [(0,0,0),(1,0,0),(1,2,0),(1,1,1),(2,0,0),(1,1,0),(1,0,2),
       (0,2,2),(0,2,0),(1,2,1),(2,1,2),(0,2,1),(2,2,2)]
    else
      [(0,0,0),(1,1,0),(1,0,1),(2,1,0),(1,2,0),(1,0,0),(1,0,2),
       (0,2,1),(2,2,2),(0,1,1),(2,2,0),(1,2,2),(0,2,2)]
  let t (i : ℕ) := table[i%13]?.getD (0,0,0)
  let a (p : ℕ × ℕ × ℕ) := e s (if s then f s (f s p) else f s p)
  let b := a^[if s then 1 else 2]
  have step : ∀ i : Fin 13, t (i.val+1) = b (t i.val) := by
    dsimp only [t, table, b, a, e, f]
    cases s <;> decide
  have zero : ∀ i : Fin 13, t i.val = (0,0,0) ↔ i.val = 0 := by
    dsimp only [t, table]
    cases s <;> decide
  have mod_t (i) : t (i%13) = t i := by simp [t]
  have curve (n : ℕ) : b^[n] (0,0,0) = t n := by
    induction n with
    | zero => cases s <;> rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ← mod_t n, ← step ⟨n%13, by omega⟩]
      simp [t, Nat.mod_add_mod]
  rw [show (if s then k else 2*k) = (if s then 1 else 2)*k by cases s <;> simp,
    Function.iterate_mul, curve, ← mod_t k, Nat.dvd_iff_mod_eq_zero]
  exact zero ⟨k%13, by omega⟩

lemma sum_counts (ws : List (List (Fin 3))) (d : Fin 3) (a : ℕ)
    (same : ∀ w ∈ ws, w.count d % 3 = a) :
    ws.flatten.count d % 3 = (ws.length * a)%3 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have e := same w (by simp)
    have f := ih (fun v hv => same v (by simp [hv]))
    rw [List.flatten_cons, List.count_append, Nat.add_mod, e, f, List.length_cons,
      Nat.succ_mul, Nat.add_comm (ws.length * a), Nat.add_mod a (ws.length*a)]
    rw [← e, Nat.mod_mod]

lemma length_multiple (a n : ℕ) (h : 0 < a) (bound : a < 3)
    (zero : n * a % 3 = 0) : 3 ∣ n := by
  rcases show a = 1 ∨ a = 2 by omega with rfl | rfl <;> omega

include cross base grow counts move emit in
lemma period (s : Bool) (k : ℕ) {ws : List (List (Fin 3))}
    (ne : ws ≠ []) (gen : ∀ w ∈ ws, G s (if s then k else 2*k) w)
    (endpt : ReflTransGen (fun p q => ∃ d, T s d d p q) ws.flatten []) :
    13 ∣ k ∨ 3 ∣ ws.length := by
  let v := (fun p => E s (if s then F s (F s p) else F s p))^[if s then k else 2*k] (0,0,0)
  have same (w) (hw : w ∈ ws) : C w = v :=
    generated cross base grow counts move emit s _ (gen w hw)
  have z := zero_counts cross counts endpt
  by_cases eq : v = (0,0,0)
  · exact Or.inl ((orbit move emit s k).mp eq)
  right
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ ne
  have rep := same w hw
  rw [← rep] at eq
  simp only [counts, Prod.mk.injEq] at z eq
  have aux (t) (ht : t ∈ ws) := (same t ht).trans rep.symm
  simp only [counts, Prod.mk.injEq] at aux
  by_cases a : w.count 0 % 3 = 0
  · by_cases b : w.count 1 % 3 = 0
    · have h := sum_counts ws 2 (w.count 2 % 3) (fun t ht => (aux t ht).2.2)
      exact length_multiple (w.count 2 % 3) _ (by omega) (by omega) (h.symm.trans z.2.2)
    · have h := sum_counts ws 1 (w.count 1 % 3) (fun t ht => (aux t ht).2.1)
      exact length_multiple (w.count 1 % 3) _ (by omega) (by omega) (h.symm.trans z.2.1)
  · have h := sum_counts ws 0 (w.count 0 % 3) (fun t ht => (aux t ht).1)
    exact length_multiple (w.count 0 % 3) _ (by omega) (by omega) (h.symm.trans z.1)

end Counts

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

include cross in
lemma reflect_path {s : Bool} {u v : List (Fin 3)}
    (h : ReflTransGen (fun a b => T s 0 0 a b ∨ ∃ i j, a = i ++ j ∧ b = j ++ i) u v) :
    ReflTransGen (fun a b => T (!s) 0 0 a b ∨ ∃ i j, a = i ++ j ∧ b = j ++ i)
      (v.map (2 - ·)) (u.map (2 - ·)) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    refine .head ?_ ih
    rcases e with t | ⟨i, j, rfl, rfl⟩
    · exact Or.inl (flip_tape cross t)
    · exact Or.inr ⟨_, _, List.map_append, List.map_append⟩

include cross in
lemma reflected (w : List (Fin 3)) :
    ReflTransGen (fun a b => T true 0 0 a b ∨ ∃ i j, a = i ++ j ∧ b = j ++ i) w [] ↔
    ReflTransGen (fun a b => T false 0 0 a b ∨ ∃ i j, a = i ++ j ∧ b = j ++ i)
      [] (w.map (2 - ·)) := by
  refine ⟨fun h => reflect_path cross h, fun h => ?_⟩
  have e := reflect_path cross h
  rw [flip_back] at e
  exact e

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

section Languages

variable {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (cross : ∀ s a b u v, T s a b u v ↔
    ∀ R : Fin 3 → List (Fin 3) → List (Fin 3) → Prop, R b [] [] →
      (∀ d p q, R (d+1) p q → R d (0::p) q ∧ R d p (2::q)) →
      (∀ p q, R 0 p q → R (if s then 1 else 0) (1::p) (0::q) ∧
        R (if s then 0 else 1) (2::p) (1::q)) → R a u v)
  {G : Bool → ℕ → List (Fin 3) → Prop}
  (base : ∀ s w, G s 0 w ↔ T s 0 0 [] w)
  (grow : ∀ s n w, G s (n+1) w ↔
    ∃ a u v z, T s 0 0 [] a ∧ G s n u ∧ T s 0 0 u v ∧
      (if s then T s 0 0 v z else v = z) ∧ w = a ++ (if s then 0 else 1) :: z)
  {A B : ℕ → List (Fin 3) → Prop}
  (a_start : ∀ w, A 0 w ↔ T false 0 0 [] w)
  (a_step : ∀ n w, A (n+1) w ↔
    ∃ a u v, T false 0 0 [] a ∧ A n u ∧ T false 0 0 u v ∧ w = a ++ 1 :: v)
  (b_start : ∀ w, B 0 w ↔ T false 0 0 w [])
  (b_step : ∀ n w, B (n+1) w ↔
    ∃ a u v z, T false 0 0 a [] ∧ B n u ∧ T false 0 0 v u ∧ T false 0 0 z v ∧
      w = a ++ 2 :: z)

include base grow a_start a_step in
lemma forward_language (n : ℕ) : G false n = A n := by
  induction n with
  | zero =>
    funext w
    exact propext ((base ..).trans (a_start w).symm)
  | succ n ih =>
    funext w
    apply propext
    rw [grow, a_step, ih]
    constructor
    · rintro ⟨a, u, v, z, t, g, p, eq, rfl⟩
      change v = z at eq
      exact ⟨a, u, v, t, g, p, by rw [eq]; rfl⟩
    · rintro ⟨a, u, v, t, g, p, rfl⟩
      exact ⟨a, u, v, v, t, g, p, rfl, rfl⟩

include cross base grow b_start b_step in
lemma reverse_language (n : ℕ) (w : List (Fin 3)) :
    G true n w ↔ B n (w.map (2 - ·)) := by
  induction n generalizing w with
  | zero =>
    rw [base, b_start]
    exact mirror cross
  | succ n ih =>
    rw [grow, b_step]
    constructor
    · rintro ⟨a, u, v, z, t, g, p, q, rfl⟩
      change T true 0 0 v z at q
      refine ⟨_, _, _, _, flip_tape cross t, (ih _).mp g, flip_tape cross p,
        flip_tape cross q, ?_⟩
      rw [List.map_append]
      rfl
    · rintro ⟨a, u, v, z, t, g, p, q, e⟩
      have j := (ih (u.map (2 - ·))).mpr (by rw [flip_back]; exact g)
      refine ⟨_, _, _, _, flip_tape cross t, j, flip_tape cross p, flip_tape cross q, ?_⟩
      have f := congrArg (List.map (fun x : Fin 3 => 2 - x)) e
      rw [flip_back, List.map_append] at f
      exact f

lemma relabel {P Q F H : List (Fin 3) → Prop}
    (letter : ∀ w, P w ↔ Q (w.map (2 - ·))) (path : ∀ w, F w ↔ H (w.map (2 - ·)))
    (bound : ℕ → Prop) :
    (∃ ws : List (List (Fin 3)), ws ≠ [] ∧ bound ws.length ∧ (∀ w ∈ ws, P w) ∧ F ws.flatten) ↔
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ bound ws.length ∧ (∀ w ∈ ws, Q w) ∧ H ws.flatten := by
  let f := List.map (fun x : Fin 3 => 2 - x)
  have flat (ws : List (List (Fin 3))) : (ws.map f).flatten = f ws.flatten := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih]
      exact List.map_append.symm
  constructor
  · rintro ⟨ws, ne, b, all, h⟩
    refine ⟨ws.map f, by simpa, by simpa, ?_, ?_⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact (letter v).mp (all v hv)
    · rw [flat]
      exact (path _).mp h
  · rintro ⟨ws, ne, b, all, h⟩
    refine ⟨ws.map f, by simpa, by simpa, ?_, ?_⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      rw [letter, show (f v).map (2 - ·) = v from flip_back v]
      exact all v hv
    · rw [flat, path, show (f ws.flatten).map (2 - ·) = _ from flip_back ws.flatten]
      exact h

end Languages

section Readout

variable {I : Bool → List (Fin 3) → List (Fin 3) → Prop}
  {A : Bool → Bool → List (Fin 3) → List (Fin 3) → Prop}
  {P : Bool → List Bool → List (Fin 3) → List (Fin 3) → Prop}
  {J : Bool → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  {S : Bool → List (Fin 3) → List (Fin 3) → List (Fin 3) → Prop}
  {T : Bool → Fin 3 → Fin 3 → List (Fin 3) → List (Fin 3) → Prop}
  (nil : ∀ s x y, P s [] x y ↔ ReflTransGen (I s) x y)
  (cons : ∀ s b w x y, P s (b :: w) x y ↔
    ∃ z t, ReflTransGen (I s) x z ∧ A s b z t ∧ P s w t y)
  (act : ∀ s b x y, A s b x y ↔
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v)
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
  {G : Bool → ℕ → List (Fin 3) → Prop}
  (base : ∀ s w, G s 0 w ↔ T s 0 0 [] w)
  (grow : ∀ s n w, G s (n+1) w ↔
    ∃ a u v z, T s 0 0 [] a ∧ G s n u ∧ T s 0 0 u v ∧
      (if s then T s 0 0 v z else v = z) ∧ w = a ++ (if s then 0 else 1) :: z)
  {C : List (Fin 3) → ℕ × ℕ × ℕ}
  (counts : ∀ w, C w = (w.count 0 % 3, w.count 1 % 3, w.count 2 % 3))
  {F E : Bool → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ}
  (move : ∀ s p, F s p = (p.2.1, p.2.2, ((if s then p.2.1 else p.2.2) + 3 - p.1) % 3))
  (emit : ∀ s p, E s p = if s then ((p.1+1)%3, p.2.1, p.2.2)
    else (p.1, (p.2.1+1)%3, p.2.2))

include nil cons act inner edge empty next cross base grow counts move emit in
lemma readout (s : Bool) {k : ℕ} (hk : 0 < k) :
    (∃ x y : List (Fin 3), P s
      (List.replicate (3 ^ x.length) (List.replicate k true ++ List.replicate (2*k) false)).flatten
      x y) ↔
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (13 ∣ k ∨ 3 ∣ ws.length) ∧
      (∀ w ∈ ws, G s (if s then k else 2*k) w) ∧
      ReflTransGen (fun u v => T s 0 0 u v ∨ ∃ i j, u = i ++ j ∧ v = j ++ i) ws.flatten [] := by
  rw [gate nil cons act inner edge empty next cross base grow s hk]
  constructor
  · rintro ⟨ws, ne, gen, path⟩
    exact ⟨ws, ne, period cross base grow counts move emit s k ne gen path,
      gen, (circle inner edge empty next cross s _).mp path⟩
  · rintro ⟨ws, ne, _, gen, path⟩
    exact ⟨ws, ne, gen, (circle inner edge empty next cross s _).mpr path⟩

end Readout

lemma criterion : OMA.R_srs_aaa_babb_R2_H2_R1.H1 ↔ H1 ∧ H2 := by
  let I (s : Bool) (x y : List (Fin 3)) :=
    ∃ u : List (Fin 3), ∃ a d v,
      x = u ++ a :: (if s then 0 else 1) :: (if s then 1 else 0) :: d :: v ∧
      y = u ++ (a+1) :: 0 :: 0 :: (d+1) :: v
  let Act (s b : Bool) (x y : List (Fin 3)) :=
    ∃ d v, x = List.replicate (if s then 1 else 2) 0 ++ d :: v ∧
      y = if b = s then 0 :: 0 :: 0 :: (d+1) :: v else d :: v
  let P (s : Bool) (w : List Bool) :=
    w.foldr (fun b (p : List (Fin 3) → List (Fin 3) → Prop) x y =>
      ∃ z t, ReflTransGen (I s) x z ∧ Act s b z t ∧ p t y) (ReflTransGen (I s))
  let live (k : ℕ) (s : Bool) :=
    ∃ x y : List (Fin 3), P s
      (List.replicate (3 ^ x.length) (List.replicate k true ++ List.replicate (2*k) false)).flatten
      x y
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
  let G (s : Bool) :=
    Nat.rec (motive := fun _ => List (Fin 3) → Prop)
    (T s 0 0 []) (fun _ U w =>
      ∃ a u v z, T s 0 0 [] a ∧ U u ∧ T s 0 0 u v ∧
        (if s then T s 0 0 v z else v = z) ∧ w = a ++ (if s then 0 else 1) :: z)
  let C (w : List (Fin 3)) := (w.count 0 % 3, w.count 1 % 3, w.count 2 % 3)
  let f (s : Bool) (p : ℕ × ℕ × ℕ) :=
    (p.2.1, p.2.2, ((if s then p.2.1 else p.2.2) + 3 - p.1) % 3)
  let e (s : Bool) (p : ℕ × ℕ × ℕ) :=
    if s then ((p.1+1)%3, p.2.1, p.2.2) else (p.1, (p.2.1+1)%3, p.2.2)
  let E (D : List (Fin 3) → List (Fin 3) → Prop) (x y : List (Fin 3)) :=
    D x y ∨ ∃ i j, x = i ++ j ∧ y = j ++ i
  let A (D : List (Fin 3) → List (Fin 3) → Prop) :=
    Nat.rec (motive := fun _ => List (Fin 3) → Prop) (D [])
      (fun _ P w => ∃ a u v, D [] a ∧ P u ∧ D u v ∧ w = a ++ 1 :: v)
  let B (D : List (Fin 3) → List (Fin 3) → Prop) :=
    Nat.rec (motive := fun _ => List (Fin 3) → Prop) (fun a => D a [])
      (fun _ P w => ∃ a u v z, D a [] ∧ P u ∧ D v u ∧ D z v ∧ w = a ++ 2 :: z)
  let fromRight (D : List (Fin 3) → List (Fin 3) → Prop) (k : ℕ) :=
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (13 ∣ k ∨ 3 ∣ ws.length) ∧
      (∀ w ∈ ws, A D (2*k) w) ∧ ReflTransGen (E D) ws.flatten []
  let toLeft (D : List (Fin 3) → List (Fin 3) → Prop) (k : ℕ) :=
    ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ (13 ∣ k ∨ 3 ∣ ws.length) ∧
      (∀ w ∈ ws, B D k w) ∧ ReflTransGen (E D) [] ws.flatten
  let D (x y : List (Fin 3)) :=
    ∃ ts : List (List (Fin 3) × List (Fin 3)),
      (∀ t ∈ ts, t ∈ [([0,0,0], []), ([0,0], [2]), ([0], [2,2]), ([], [2,2,2]),
       ([1], [0]), ([0,2], [1]), ([2], [2,1])]) ∧
      x = ts.flatMap Prod.fst ∧ y = ts.flatMap Prod.snd
  have equal : T false 0 0 = D := by
    funext x y
    exact propext (tiling (T := T) (D := D) (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl))
  have read := readout (I := I) (A := Act) (P := P) (J := J) (S := S)
    (T := T) (G := G) (C := C) (F := f) (E := e)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have pos : live 2 true :=
    left_live (I := I) (P := P) (A := Act) (fun _ _ _ => Iff.rfl)
      (fun _ _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
  have r (k : ℕ) (hk : 0 < k) : live k false ↔ fromRight D k := by
    rw [← equal]
    have h := read false hk
    have a := forward_language (T := T) (G := G) (A := A (T false 0 0))
      (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
    rw [a] at h
    exact h
  have l (k : ℕ) (hk : 0 < k) : live k true ↔ toLeft D k := by
    rw [← equal]
    refine (read true hk).trans ?_
    have b := reverse_language (T := T) (G := G) (B := B (T false 0 0))
      (fun _ _ _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
    exact relabel (F := fun w => ReflTransGen (E (T true 0 0)) w [])
      (H := fun w => ReflTransGen (E (T false 0 0)) [] w) (b k)
      (reflected (T := T) (fun _ _ _ _ _ => Iff.rfl)) (fun n => 13 ∣ k ∨ 3 ∣ n)
  have lo : live 2 false ↔
      ∃ ws : List (List (Fin 3)), ws ≠ [] ∧ 3 ∣ ws.length ∧
        (∀ w ∈ ws, A D 4 w) ∧ ReflTransGen (E D) ws.flatten [] := by
    simpa only [fromRight, show ¬13 ∣ (2 : ℕ) by decide, false_or] using r 2 (by decide)
  change (∀ k : ℕ, 2 ≤ k → ∃ s, ¬live k s) ↔ H1 ∧
    (∀ k : ℕ, 3 ≤ k → ¬(fromRight D k ∧ toLeft D k))
  constructor
  · intro h
    constructor
    · obtain ⟨s, ban⟩ := h 2 le_rfl
      cases s
      · exact fun g => ban (lo.mpr g)
      · exact (ban pos).elim
    · rintro k hk ⟨x, y⟩
      obtain ⟨s, ban⟩ := h k (by omega)
      cases s
      · exact ban ((r k (by omega)).mpr x)
      · exact ban ((l k (by omega)).mpr y)
  · rintro ⟨small, large⟩ k hk
    by_cases ht : k = 2
    · subst k
      exact ⟨false, fun h => small (lo.mp h)⟩
    by_cases x : live k false
    · exact ⟨true, fun y => large k (by omega) ⟨(r k (by omega)).mp x, (l k (by omega)).mp y⟩⟩
    · exact ⟨false, x⟩

theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R2_H2_R1.H1 :=
  fun x y => criterion.mpr ⟨x, y⟩

end OMA.R_srs_aaa_babb_R2_H2_R1_H1_R1
