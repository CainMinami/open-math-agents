import OMAStatements.S_oeis_a165373_c2
import Mathlib

/-!
First track *all* edge-respecting two-side markings of a single colour.
A record consists of the exposed diagonal and two bits saying which
sides have been used. The finite table below is checked against extension
of these records. Its interpretation for arbitrary boards follows by induction.

The final finite-difference and power series arguments are adapted from
the proof of oeis-a165373, with a new transition system and certificate.
-/

namespace OMA.S_oeis_a165373_c2

abbrev Record2 := Painting × Bool × Bool

def recordOf (m : List Painting) : Record2 :=
  (m.headD (none, none), m.any (usesSide false), m.any (usesSide true))

def addMark (p : Painting) (r : Record2) : Record2 :=
  (p, usesSide false p || r.2.1, usesSide true p || r.2.2)

def marks : List Mark := [none, some false, some true]

def extend (rs : List Record2) (x : Bool × Bool) : List Record2 :=
  rs.flatMap fun r => (marks.product marks).filterMap fun p =>
    if footprint p = x ∧ intact p r.1 = true then some (addMark p r) else none

theorem allMarks (p : Painting) : p ∈ marks.product marks := by
  have h (x : Mark) : x ∈ marks := by
    rcases x with _ | b
    · simp [marks]
    · cases b <;> simp [marks]
  exact List.mem_product.mpr ⟨h _, h _⟩

theorem mem_extend (rs : List Record2) (x : Bool × Bool) (z : Record2) :
    z ∈ extend rs x ↔ ∃ r ∈ rs, ∃ p, footprint p = x ∧ intact p r.1 = true ∧ addMark p r = z := by
  simp [extend, List.mem_flatMap, List.mem_filterMap, allMarks, and_assoc]

inductive Q where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10
  deriving DecidableEq

open Q

def records : Q → List Record2
  | q0 => [((none, none), false, false)]
  | q1 => [((some false, none), true, false),
      ((some true, none), false, true)]
  | q2 => [((none, some false), true, false),
      ((none, some true), false, true)]
  | q3 => [((some false, some false), true, false),
      ((some false, some true), true, true),
      ((some true, some false), true, true),
      ((some true, some true), false, true)]
  | q4 => [((none, none), true, false),
      ((none, none), false, true)]
  | q5 => [((some false, some false), true, false),
      ((some true, some true), false, true)]
  | q6 => [((none, some false), true, false),
      ((none, some false), true, true),
      ((none, some true), false, true),
      ((none, some true), true, true)]
  | q7 => [((none, none), true, false),
      ((none, none), false, true),
      ((none, none), true, true)]
  | q8 => [((some false, none), true, false),
      ((some false, none), true, true),
      ((some true, none), false, true),
      ((some true, none), true, true)]
  | q9 => [((some false, some false), true, false),
      ((some false, some false), true, true),
      ((some false, some true), true, true),
      ((some true, some false), true, true),
      ((some true, some true), false, true),
      ((some true, some true), true, true)]
  | q10 => [((some false, some false), true, false),
      ((some false, some false), true, true),
      ((some true, some true), false, true),
      ((some true, some true), true, true)]

def delta (q : Q) (x : Bool × Bool) : Q :=
  match q with
  | q0 => if x.1 then (if x.2 then q3 else q1) else (if x.2 then q2 else q0)
  | q1 => if x.1 then (if x.2 then q5 else q1) else (if x.2 then q2 else q4)
  | q2 => if x.1 then (if x.2 then q3 else q1) else (if x.2 then q6 else q4)
  | q3 => if x.1 then (if x.2 then q5 else q1) else (if x.2 then q6 else q7)
  | q4 => if x.1 then (if x.2 then q9 else q8) else (if x.2 then q6 else q4)
  | q5 => if x.1 then (if x.2 then q5 else q1) else (if x.2 then q2 else q4)
  | q6 => if x.1 then (if x.2 then q9 else q8) else (if x.2 then q6 else q7)
  | q7 => if x.1 then (if x.2 then q9 else q8) else (if x.2 then q6 else q7)
  | q8 => if x.1 then (if x.2 then q10 else q8) else (if x.2 then q6 else q7)
  | q9 => if x.1 then (if x.2 then q10 else q8) else (if x.2 then q6 else q7)
  | q10 => if x.1 then (if x.2 then q10 else q8) else (if x.2 then q6 else q7)

theorem delta_spec (q : Q) (x : Bool × Bool) (z : Record2) :
    z ∈ records (delta q x) ↔ z ∈ extend (records q) x := by
  have check (s : Q) (u v : Bool) :
      let a := records (delta s (u,v))
      let b := extend (records s) (u,v)
      (a.all (fun r => b.contains r) && b.all (fun r => a.contains r)) = true := by
    cases s <;> cases u <;> cases v <;> decide +kernel
  have h := check q x.1 x.2
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1 z, h.2 z⟩

def scan (c : ℕ) (xs : Board) : Q :=
  xs.foldr (fun t q => delta q (cells c t)) q0

theorem chain_step (p : Painting) (m : List Painting) :
    (p :: m).IsChain (fun u v => intact u v = true) ↔
    intact p (recordOf m).1 = true ∧ m.IsChain (fun u v => intact u v = true) := by
  cases m with
  | nil => simp [recordOf, intact, compatible]
  | cons q m => exact List.isChain_cons_cons

theorem scan_spec (c : ℕ) (xs : Board) (z : Record2) :
    z ∈ records (scan c xs) ↔ ∃ m : List Painting,
      m.map footprint = xs.map (cells c) ∧
      m.IsChain (fun p q => intact p q = true) ∧ recordOf m = z := by
  induction xs generalizing z with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, by simp, (List.mem_singleton.mp h).symm⟩
    · rintro ⟨m, hm, _, rfl⟩
      have : m = [] := by simpa using hm
      subst m
      exact List.mem_singleton.mpr rfl
  | cons t xs ih =>
    change z ∈ records (delta (scan c xs) (cells c t)) ↔ _
    rw [delta_spec, mem_extend]
    constructor
    · rintro ⟨r, hr, p, hp, he, rfl⟩
      obtain ⟨m, hm, hc, rfl⟩ := (ih r).mp hr
      exact ⟨p :: m, by simp [hp, hm], (chain_step p m).mpr ⟨he, hc⟩, rfl⟩
    · rintro ⟨m, hm, hc, rfl⟩
      cases m with
      | nil => simp at hm
      | cons p m =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at hm
        rw [chain_step] at hc
        exact ⟨recordOf m, (ih _).mpr ⟨m, hm.2, hc.2, rfl⟩, p, hm.1, hc.1, rfl⟩

def cutFound (q : Q) : Bool := (records q).any fun r => r.2.1 && r.2.2

theorem cut_iff (c : ℕ) (b : Board) :
    cutFound (scan c b.reverse) = true ↔ HasCut c b := by
  rw [cutFound, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨m, hm, hc, rfl⟩ := (scan_spec _ _ _).mp hr
    exact ⟨m, hm, hc, Bool.and_eq_true _ _ |>.mp h⟩
  · rintro ⟨m, hm, hc, hf, ht⟩
    exact ⟨recordOf m, (scan_spec _ _ _).mpr ⟨m, hm, hc, rfl⟩, by simp [recordOf, hf, ht]⟩

abbrev State := Q × Q × Q × Q

def initial : State := (q0, q0, q0, q0)

def step (s : State) (t : Layer) : State :=
  (delta s.1 (cells 1 t), delta s.2.1 (cells 2 t),
   delta s.2.2.1 (cells 3 t), delta s.2.2.2 (cells 4 t))

def finalOK (s : State) : Bool :=
  !cutFound s.1 && !cutFound s.2.1 && !cutFound s.2.2.1 && !cutFound s.2.2.2

theorem board_spec (b : Board) :
    finalOK (b.foldl step initial) = true ↔ Connected b := by
  have aux (xs : Board) : xs.foldr (fun t s => step s t) initial =
      (scan 1 xs, scan 2 xs, scan 3 xs, scan 4 xs) := by
    induction xs with
    | nil => rfl
    | cons t ts ih => rw [List.foldr_cons, ih]; rfl
  rw [List.foldl_eq_foldr_reverse, aux]
  simp only [finalOK, Bool.and_eq_true, Bool.not_eq_true', Connected, ← cut_iff,
    Bool.not_eq_true, and_assoc]


/- States q6 through q10 already have a cut which can never disappear.
In particular q3 is *not* pruned: a later diagonal can join its two cells. -/
def live : Q → Bool
  | q0 | q1 | q2 | q3 | q4 | q5 => true
  | _ => false

def keep (s : State) : Bool := live s.1 && live s.2.1 && live s.2.2.1 && live s.2.2.2

theorem keep_prev (s : State) (t : Layer) (h : keep (step s t) = true) : keep s = true := by
  have aux (q : Q) (x : Bool × Bool) : live (delta q x) = true → live q = true := by
    obtain ⟨u,v⟩ := x
    cases q <;> cases u <;> cases v <;> decide
  simp only [keep, step, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨aux _ _ h.1.1.1, aux _ _ h.1.1.2⟩, aux _ _ h.1.2⟩, aux _ _ h.2⟩

theorem keep_final (s : State) (h : finalOK s = true) : keep s = true := by
  have aux (q : Q) : (!cutFound q) = true → live q = true := by cases q <;> decide
  simp only [keep, finalOK, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨aux _ h.1.1.1, aux _ h.1.1.2⟩, aux _ h.1.2⟩, aux _ h.2⟩

def nextLayer (s : State) (p : List Layer) : List State :=
  (p.map (step s)).filter keep

def count (s : State) : List (List Layer) → ℕ
  | [] => if finalOK s then 1 else 0
  | p :: ps => ((nextLayer s p).map fun t => count t ps).sum

theorem dead (s : State) (h : keep s ≠ true) (ps : List (List Layer)) : count s ps = 0 := by
  cases ps with
  | nil => rw [count, if_neg (mt (keep_final s) h)]
  | cons p ps =>
    have e : nextLayer s p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      obtain ⟨ht, hk⟩ := List.mem_filter.mp hu
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
      exact h (keep_prev s t hk)
    simp [count, e]

theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem count_step (s : State) (p : List Layer) (ps : List (List Layer)) :
    count s (p :: ps) = (p.map fun t => count (step s t) ps).sum := by
  rw [count, nextLayer]
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : keep (step s t) = true
    · simp only [List.map_cons, List.filter_cons, h, if_true, List.sum_cons, ih]
    · simp only [List.map_cons, List.filter_cons, if_neg h, List.sum_cons, ih, dead _ h, zero_add]

theorem count_boards (s : State) (ps : List (List Layer)) :
    count s ps =
    ((boards ps).map fun b => if finalOK (b.foldl step s) then 1 else 0).sum := by
  induction ps generalizing s with
  | nil =>
    simp only [count, boards, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, List.foldl_nil]
    rfl
  | cons p ps ih =>
    rw [count_step, boards, sum_flat]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [ih, List.map_map]
    rfl

theorem a_count (n : ℕ) : a n = count initial (diagonals n) := by
  classical
  rw [a, count_boards]
  congr 1
  apply List.map_congr_left
  intro b _
  exact if_congr (board_spec b).symm rfl rfl

def run (s : State) : List (List Layer) → List State
  | [] => [s]
  | p :: ps => (nextLayer s p).flatMap fun t => run t ps

theorem count_append (s : State) (ps qs : List (List Layer)) :
    count s (ps ++ qs) = ((run s ps).map fun t => count t qs).sum := by
  induction ps generalizing s with
  | nil => simp [run]
  | cons p ps ih =>
    rw [List.cons_append, count, run, sum_flat]
    congr 1
    exact List.map_congr_left (fun t _ => ih t)

def starterStates := run initial [[(0,1)], pinned 0, free, pinned 2]

def finish (s : State) := count s [pinned 3, free, pinned 0, [(0,4)]]

def ways : ℕ → State → ℕ
  | 0, s => finish s
  | k+1, s => ((nextLayer s free).map (ways k)).sum

theorem count_middle (k : ℕ) (s : State) :
    count s (List.replicate k free ++ [pinned 3, free, pinned 0, [(0,4)]]) = ways k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, count, ways]
    congr 1
    exact List.map_congr_left (fun t _ => ih t)

open PowerSeries Finset

/- The 48 reachable states, and values at lengths 0 through 10.
Only the closure and recursion checks below are used to justify this data. -/

def Rl : List State := [(q1, q2, q0, q0), (q1, q2, q0, q4), (q1, q2, q4, q0),
    (q1, q4, q0, q2), (q1, q4, q2, q0), (q1, q4, q2, q4),
    (q1, q4, q4, q2), (q2, q1, q0, q0), (q2, q1, q0, q4),
    (q2, q1, q4, q0), (q2, q4, q0, q1), (q2, q4, q1, q0),
    (q2, q4, q1, q4), (q2, q4, q4, q1), (q3, q4, q0, q0),
    (q3, q4, q0, q4), (q3, q4, q4, q0), (q3, q4, q4, q4),
    (q4, q1, q0, q2), (q4, q1, q2, q0), (q4, q1, q2, q4),
    (q4, q1, q4, q2), (q4, q2, q0, q1), (q4, q2, q1, q0),
    (q4, q2, q1, q4), (q4, q2, q4, q1), (q4, q3, q0, q0),
    (q4, q3, q0, q4), (q4, q3, q4, q0), (q4, q3, q4, q4),
    (q4, q4, q0, q3), (q4, q4, q0, q5), (q4, q4, q1, q2),
    (q4, q4, q2, q1), (q4, q4, q3, q0), (q4, q4, q3, q4),
    (q4, q4, q4, q3), (q4, q4, q4, q5), (q4, q4, q5, q0),
    (q4, q4, q5, q4), (q4, q5, q0, q0), (q4, q5, q0, q4),
    (q4, q5, q4, q0), (q4, q5, q4, q4), (q5, q4, q0, q0),
    (q5, q4, q0, q4), (q5, q4, q4, q0), (q5, q4, q4, q4)]

def tbl : List (List (ℕ × ℕ)) := [
  [(288, 25), (292, 0), (312, 0), (362, 2), (372, 3), (376, 0), (386, 0),
    (468, 25), (472, 0), (492, 0), (577, 2), (582, 17), (586, 0), (601, 0),
    (792, 10), (796, 0), (816, 0), (820, 0), (902, 2), (912, 3), (916, 0),
    (926, 0), (937, 2), (942, 17), (946, 0), (961, 0), (972, 10), (976, 0),
    (996, 0), (1000, 0), (1011, 2), (1013, 2), (1016, 2), (1021, 0), (1026, 5),
    (1030, 0), (1035, 0), (1037, 0), (1038, 7), (1042, 0), (1044, 15), (1048, 0),
    (1068, 0), (1072, 0), (1224, 15), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 88), (292, 0), (312, 0), (362, 4), (372, 24), (376, 0), (386, 0),
    (468, 88), (472, 0), (492, 0), (577, 6), (582, 12), (586, 0), (601, 0),
    (792, 20), (796, 0), (816, 0), (820, 0), (902, 4), (912, 24), (916, 0),
    (926, 0), (937, 6), (942, 12), (946, 0), (961, 0), (972, 20), (976, 0),
    (996, 0), (1000, 0), (1011, 2), (1013, 4), (1016, 0), (1021, 2), (1026, 9),
    (1030, 0), (1035, 0), (1037, 0), (1038, 9), (1042, 0), (1044, 48), (1048, 0),
    (1068, 0), (1072, 0), (1224, 48), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 243), (292, 0), (312, 0), (362, 10), (372, 21), (376, 0), (386, 0),
    (468, 243), (472, 0), (492, 0), (577, 10), (582, 35), (586, 0), (601, 0),
    (792, 76), (796, 0), (816, 0), (820, 0), (902, 10), (912, 21), (916, 0),
    (926, 0), (937, 10), (942, 35), (946, 0), (961, 0), (972, 76), (976, 0),
    (996, 0), (1000, 0), (1011, 6), (1013, 6), (1016, 2), (1021, 0), (1026, 9),
    (1030, 0), (1035, 0), (1037, 0), (1038, 11), (1042, 0), (1044, 107), (1048, 0),
    (1068, 0), (1072, 0), (1224, 107), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 550), (292, 0), (312, 0), (362, 16), (372, 46), (376, 0), (386, 0),
    (468, 550), (472, 0), (492, 0), (577, 18), (582, 34), (586, 0), (601, 0),
    (792, 138), (796, 0), (816, 0), (820, 0), (902, 16), (912, 46), (916, 0),
    (926, 0), (937, 18), (942, 34), (946, 0), (961, 0), (972, 138), (976, 0),
    (996, 0), (1000, 0), (1011, 6), (1013, 8), (1016, 0), (1021, 2), (1026, 13),
    (1030, 0), (1035, 0), (1037, 0), (1038, 13), (1042, 0), (1044, 200), (1048, 0),
    (1068, 0), (1072, 0), (1224, 200), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 1085), (292, 0), (312, 0), (362, 26), (372, 47), (376, 0), (386, 0),
    (468, 1085), (472, 0), (492, 0), (577, 26), (582, 61), (586, 0), (601, 0),
    (792, 262), (796, 0), (816, 0), (820, 0), (902, 26), (912, 47), (916, 0),
    (926, 0), (937, 26), (942, 61), (946, 0), (961, 0), (972, 262), (976, 0),
    (996, 0), (1000, 0), (1011, 10), (1013, 10), (1016, 2), (1021, 0), (1026, 13),
    (1030, 0), (1035, 0), (1037, 0), (1038, 15), (1042, 0), (1044, 335), (1048, 0),
    (1068, 0), (1072, 0), (1224, 335), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 1940), (292, 0), (312, 0), (362, 36), (372, 76), (376, 0), (386, 0),
    (468, 1940), (472, 0), (492, 0), (577, 38), (582, 64), (586, 0), (601, 0),
    (792, 408), (796, 0), (816, 0), (820, 0), (902, 36), (912, 76), (916, 0),
    (926, 0), (937, 38), (942, 64), (946, 0), (961, 0), (972, 408), (976, 0),
    (996, 0), (1000, 0), (1011, 10), (1013, 12), (1016, 0), (1021, 2), (1026, 17),
    (1030, 0), (1035, 0), (1037, 0), (1038, 17), (1042, 0), (1044, 520), (1048, 0),
    (1068, 0), (1072, 0), (1224, 520), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 3223), (292, 0), (312, 0), (362, 50), (372, 81), (376, 0), (386, 0),
    (468, 3223), (472, 0), (492, 0), (577, 50), (582, 95), (586, 0), (601, 0),
    (792, 632), (796, 0), (816, 0), (820, 0), (902, 50), (912, 81), (916, 0),
    (926, 0), (937, 50), (942, 95), (946, 0), (961, 0), (972, 632), (976, 0),
    (996, 0), (1000, 0), (1011, 14), (1013, 14), (1016, 2), (1021, 0), (1026, 17),
    (1030, 0), (1035, 0), (1037, 0), (1038, 19), (1042, 0), (1044, 763), (1048, 0),
    (1068, 0), (1072, 0), (1224, 763), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 5058), (292, 0), (312, 0), (362, 64), (372, 114), (376, 0), (386, 0),
    (468, 5058), (472, 0), (492, 0), (577, 66), (582, 102), (586, 0), (601, 0),
    (792, 894), (796, 0), (816, 0), (820, 0), (902, 64), (912, 114), (916, 0),
    (926, 0), (937, 66), (942, 102), (946, 0), (961, 0), (972, 894), (976, 0),
    (996, 0), (1000, 0), (1011, 14), (1013, 16), (1016, 0), (1021, 2), (1026, 21),
    (1030, 0), (1035, 0), (1037, 0), (1038, 21), (1042, 0), (1044, 1072), (1048, 0),
    (1068, 0), (1072, 0), (1224, 1072), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 7585), (292, 0), (312, 0), (362, 82), (372, 123), (376, 0), (386, 0),
    (468, 7585), (472, 0), (492, 0), (577, 82), (582, 137), (586, 0), (601, 0),
    (792, 1250), (796, 0), (816, 0), (820, 0), (902, 82), (912, 123), (916, 0),
    (926, 0), (937, 82), (942, 137), (946, 0), (961, 0), (972, 1250), (976, 0),
    (996, 0), (1000, 0), (1011, 18), (1013, 18), (1016, 2), (1021, 0), (1026, 21),
    (1030, 0), (1035, 0), (1037, 0), (1038, 23), (1042, 0), (1044, 1455), (1048, 0),
    (1068, 0), (1072, 0), (1224, 1455), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 10960), (292, 0), (312, 0), (362, 100), (372, 160), (376, 0), (386, 0),
    (468, 10960), (472, 0), (492, 0), (577, 102), (582, 148), (586, 0), (601, 0),
    (792, 1660), (796, 0), (816, 0), (820, 0), (902, 100), (912, 160), (916, 0),
    (926, 0), (937, 102), (942, 148), (946, 0), (961, 0), (972, 1660), (976, 0),
    (996, 0), (1000, 0), (1011, 18), (1013, 20), (1016, 0), (1021, 2), (1026, 25),
    (1030, 0), (1035, 0), (1037, 0), (1038, 25), (1042, 0), (1044, 1920), (1048, 0),
    (1068, 0), (1072, 0), (1224, 1920), (1228, 0), (1248, 0), (1252, 0)],
  [(288, 15355), (292, 0), (312, 0), (362, 122), (372, 173), (376, 0), (386, 0),
    (468, 15355), (472, 0), (492, 0), (577, 122), (582, 187), (586, 0), (601, 0),
    (792, 2180), (796, 0), (816, 0), (820, 0), (902, 122), (912, 173), (916, 0),
    (926, 0), (937, 122), (942, 187), (946, 0), (961, 0), (972, 2180), (976, 0),
    (996, 0), (1000, 0), (1011, 22), (1013, 22), (1016, 2), (1021, 0), (1026, 25),
    (1030, 0), (1035, 0), (1037, 0), (1038, 27), (1042, 0), (1044, 2475), (1048, 0),
    (1068, 0), (1072, 0), (1224, 2475), (1228, 0), (1248, 0), (1252, 0)]]

def digit : Q → ℕ
  | q0 => 0
  | q1 => 1
  | q2 => 2
  | q3 => 3
  | q4 => 4
  | q5 => 5
  | q6 => 6
  | q7 => 7
  | q8 => 8
  | q9 => 9
  | q10 => 10

def code (s : State) : ℕ :=
  ((digit s.1 * 6 + digit s.2.1) * 6 + digit s.2.2.1) * 6 + digit s.2.2.2

def lk (j : ℕ) (s : State) : ℕ := (((tbl.getD j []).lookup (code s)).getD 0)

def alpha : List ℤ := [-1, 0, 5, 0, -10, 0, 10, 0, -5, 0, 1]

theorem closR : Rl.all (fun s => (nextLayer s free).all (fun t => Rl.contains t)) = true := by
  decide +kernel

theorem startR : starterStates.all (fun s => Rl.contains s) = true := by
  decide +kernel

theorem tbl0 : Rl.all (fun s => lk 0 s == finish s) = true := by
  decide +kernel

theorem tblS : (List.range 10).all (fun j => Rl.all (fun s =>
    lk (j + 1) s == ((nextLayer s free).map (lk j)).sum)) = true := by
  decide +kernel

theorem annT : Rl.all (fun s =>
    ((List.range 11).map (fun i => alpha.getD i 0 * (lk i s : ℤ))).sum == 0) = true := by
  decide +kernel

theorem memR {s : State} (hs : s ∈ Rl) {t : State} (ht : t ∈ nextLayer s free) : t ∈ Rl := by
  have h := List.all_eq_true.1 closR s hs
  have h2 := List.all_eq_true.1 h t ht
  simpa using h2

theorem ways_lk : ∀ j, j ≤ 10 → ∀ s ∈ Rl, ways j s = lk j s := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    have h := List.all_eq_true.1 tbl0 s hs
    simp only [beq_iff_eq] at h
    rw [ways, h]
  | succ j ih =>
    intro hj s hs
    have h := List.all_eq_true.1 (List.all_eq_true.1 tblS j (List.mem_range.2 (by omega))) s hs
    simp only [beq_iff_eq] at h
    rw [ways, h]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ih (by omega) t (memR hs ht)

theorem sum_swap (l : List State) (f : ℕ → State → ℤ) (d : ℕ) :
    (∑ i ∈ range d, (l.map (f i)).sum) = (l.map (fun t => ∑ i ∈ range d, f i t)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

theorem fsum_list (n : ℕ) (f : ℕ → ℤ) : (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem annih : ∀ k, ∀ s ∈ Rl,
    (∑ i ∈ range 11, alpha.getD i 0 * (ways (k + i) s : ℤ)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h := List.all_eq_true.1 annT s hs
    simp only [beq_iff_eq] at h
    rw [fsum_list]
    simp only [zero_add]
    refine Eq.trans ?_ h
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [ways_lk i (by have := List.mem_range.1 hi; omega) s hs]
  | succ k ih =>
    intro s hs
    have e : ∀ i, alpha.getD i 0 * (ways (k + 1 + i) s : ℤ) =
        ((nextLayer s free).map (fun t => alpha.getD i 0 * (ways (k + i) t : ℤ))).sum := by
      intro i
      rw [show k + 1 + i = (k + i) + 1 by omega, ways, Nat.cast_list_sum, List.map_map,
        List.sum_map_mul_left]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => e i), sum_swap]
    rw [List.map_congr_left (fun t ht => ih t (memR hs ht))]
    simp


def wsum (k : ℕ) : ℕ := (starterStates.map (ways k)).sum

theorem a_w (j : ℕ) : a (j + 3) = wsum (2 * j) := by
  rw [a_count, diagonals, List.append_assoc, count_append, wsum]
  congr 1
  exact List.map_congr_left (fun t _ => count_middle _ t)

theorem wsum_lk (k : ℕ) (hk : k ≤ 10) : wsum k = (starterStates.map (lk k)).sum := by
  rw [wsum]; congr 1; apply List.map_congr_left; intro s hs
  exact ways_lk k hk s (by simpa using List.all_eq_true.1 startR s hs)

theorem wrec (k : ℕ) : (∑ i ∈ range 11, alpha.getD i 0 * (wsum (k + i) : ℤ)) = 0 := by
  have e : ∀ i, alpha.getD i 0 * (wsum (k + i) : ℤ) =
      (starterStates.map (fun t => alpha.getD i 0 * (ways (k + i) t : ℤ))).sum := by
    intro i; rw [wsum, Nat.cast_list_sum, List.map_map, List.sum_map_mul_left]; rfl
  rw [Finset.sum_congr rfl (fun i _ => e i), sum_swap]
  rw [List.map_congr_left (fun t ht => annih k t (by simpa using List.all_eq_true.1 startR t ht))]
  simp

theorem arec (mm : ℕ) : (-1:ℤ) * (a (mm + 3) : ℤ) + (5:ℤ) * (a (mm + 4) : ℤ) + (-10:ℤ) * (a (mm + 5) : ℤ) + (10:ℤ) * (a (mm + 6) : ℤ) + (-5:ℤ) * (a (mm + 7) : ℤ) + (1:ℤ) * (a (mm + 8) : ℤ) = 0 := by
  have h := wrec (2 * mm)
  simp only [sum_range_succ, sum_range_zero, alpha, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero] at h
  rw [show mm + 3 = (mm + 0) + 3 by omega, show mm + 4 = (mm + 1) + 3 by omega, show mm + 5 = (mm + 2) + 3 by omega, show mm + 6 = (mm + 3) + 3 by omega, show mm + 7 = (mm + 4) + 3 by omega, show mm + 8 = (mm + 5) + 3 by omega]
  simp only [a_w (mm + 0), show 2 * (mm + 0) = 2 * mm + 0 by ring, a_w (mm + 1), show 2 * (mm + 1) = 2 * mm + 2 by ring, a_w (mm + 2), show 2 * (mm + 2) = 2 * mm + 4 by ring, a_w (mm + 3), show 2 * (mm + 3) = 2 * mm + 6 by ring, a_w (mm + 4), show 2 * (mm + 4) = 2 * mm + 8 by ring, a_w (mm + 5), show 2 * (mm + 5) = 2 * mm + 10 by ring]
  linear_combination h

theorem values : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 37 ∧ a 3 = 305 ∧ a 4 = 1409 ∧ a 5 = 4569 ∧ a 6 = 11449 ∧ a 7 = 24225 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_count]; decide +kernel
  · rw [a_count]; decide +kernel
  · rw [a_count]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel

theorem closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (369:ℚ) + (-1060/3:ℚ)*(n:ℚ)^1 + (716/3:ℚ)*(n:ℚ)^2 + (-320/3:ℚ)*(n:ℚ)^3 + (64/3:ℚ)*(n:ℚ)^4 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := values
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h4 | h4
    · interval_cases n
      · rw [v3]; norm_num
      · rw [v4]; norm_num
      · rw [v5]; norm_num
      · rw [v6]; norm_num
      · rw [v7]; norm_num
    · obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 8 := ⟨n - 8, by omega⟩
      have h := arec mm
      have h' : (a (mm + 8) : ℚ) = (1:ℚ) * (a (mm + 3) : ℚ) + (-5:ℚ) * (a (mm + 4) : ℚ) + (10:ℚ) * (a (mm + 5) : ℚ) + (-10:ℚ) * (a (mm + 6) : ℚ) + (5:ℚ) * (a (mm + 7) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) h; push_cast at this; linear_combination this
      rw [h', ih (mm + 3) (by omega) (by omega), ih (mm + 4) (by omega) (by omega), ih (mm + 5) (by omega) (by omega), ih (mm + 6) (by omega) (by omega), ih (mm + 7) (by omega) (by omega)]
      push_cast; ring

theorem den_rec (mm : ℕ) : (1:ℚ) * a (mm + 8) + (-5:ℚ) * a (mm + 7) + (10:ℚ) * a (mm + 6) + (-10:ℚ) * a (mm + 5) + (5:ℚ) * a (mm + 4) + (-1:ℚ) * a (mm + 3) = 0 := by
  rw [closed (mm + 8) (by omega), closed (mm + 7) (by omega), closed (mm + 6) (by omega), closed (mm + 5) (by omega), closed (mm + 4) (by omega), closed (mm + 3) (by omega)]
  push_cast; ring

theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 5 = PowerSeries.X^2 * (37 + 120*PowerSeries.X + 254*PowerSeries.X^2 + 204*PowerSeries.X^3 - 171*PowerSeries.X^4 + 68*PowerSeries.X^5) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 5 = C (1 : ℚ) * (A * X ^ 0) + C (-5 : ℚ) * (A * X ^ 1) + C (10 : ℚ) * (A * X ^ 2) + C (-10 : ℚ) * (A * X ^ 3) + C (5 : ℚ) * (A * X ^ 4) + C (-1 : ℚ) * (A * X ^ 5) := by
    simp only [map_ofNat, map_neg, map_one]; ring
  have e2 : (X^2 * (37 + 120*X + 254*X^2 + 204*X^3 - 171*X^4 + 68*X^5) : ℚ⟦X⟧) = X ^ 0 * C (0 : ℚ) + X ^ 1 * C (0 : ℚ) + X ^ 2 * C (37 : ℚ) + X ^ 3 * C (120 : ℚ) + X ^ 4 * C (254 : ℚ) + X ^ 5 * C (204 : ℚ) + X ^ 6 * C (-171 : ℚ) + X ^ 7 * C (68 : ℚ) := by
    simp only [map_ofNat, map_neg, map_zero]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (a k : ℚ) := fun k => by rw [hA, coeff_mk]
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp_all <;> norm_num
  · obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 8 := ⟨n - 8, by omega⟩
    have h := den_rec mm
    simp only [show mm + 8 - 0 = mm + 8 by omega, show 0 ≤ mm + 8 by omega, show mm + 8 - 1 = mm + 7 by omega, show 1 ≤ mm + 8 by omega, show mm + 8 - 2 = mm + 6 by omega, show 2 ≤ mm + 8 by omega, show mm + 8 - 3 = mm + 5 by omega, show 3 ≤ mm + 8 by omega, show mm + 8 - 4 = mm + 4 by omega, show 4 ≤ mm + 8 by omega, show mm + 8 - 5 = mm + 3 by omega, show 5 ≤ mm + 8 by omega, show ¬ mm + 8 = 0 by omega, show ¬ mm + 8 = 1 by omega, show ¬ mm + 8 = 2 by omega, show ¬ mm + 8 = 3 by omega, show ¬ mm + 8 = 4 by omega, show ¬ mm + 8 = 5 by omega, show ¬ mm + 8 = 6 by omega, show ¬ mm + 8 = 7 by omega, if_true, if_false]
    linear_combination h

theorem main_proof : type_of% @main := by
  refine ⟨gf, fun n hn => ?_, fun n hn => ?_⟩
  · rw [closed n (by omega)]; ring
  · obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 8 := ⟨n - 8, by omega⟩
    simp only [show mm + 8 - 1 = mm + 7 by omega, show mm + 8 - 2 = mm + 6 by omega, show mm + 8 - 3 = mm + 5 by omega, show mm + 8 - 4 = mm + 4 by omega, show mm + 8 - 5 = mm + 3 by omega]
    linear_combination den_rec mm

end OMA.S_oeis_a165373_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a165373_c2.main :=
  OMA.S_oeis_a165373_c2.main_proof
