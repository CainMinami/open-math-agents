import OMAReductions.R_OeisA2_density_one_R3_H2_R1_H1_R1

/-!
Each digit of the positive-index word is expanded 24 times, with one
phase bit per expansion. The lowest bit controls the initial sign.
Charge 301 times the current sign minus 1, then switch sign on a 2.
A potential on the 2^25 states bounds the charge on every path from
either sign. A final incomplete expansion costs only a constant.

In the last expansion phase the letter is either used once or repeated.
We give a potential on each half of the state space and a bound at the
intermediate point. Thus only the 23 preceding phases need full tables.

For the finite proof, a row is a natural number with one bit per state.
The value attached to a state is read vertically across a list of rows.
Thus operations on natural numbers implement many independent Boolean
operations. The following lemmas prove that interpretation in Lean.

The numeric witnesses are generated with Mathlib's eval% term facility.
Every transition, routing mask and final inequality used in the proof
is certified separately by kernel reduction. The search for a potential
does not enter the correctness argument.
-/

namespace SignBound

def tr : Nat → Nat → Nat → Nat × Int
  | 0, b, s => ((s+b)%2, if s = 0 then 300 else -302)
  | d+1, b, s =>
    let n := 2^(d+1)
    let h := s / n
    let x := tr d h (s % n)
    let y := tr d h x.1
    if b = 0 then ((1-h)*n + x.1, x.2)
    else ((1-h)*n + y.1, x.2 + y.2)

def Feasible (d : Nat) : Prop :=
  ∃ (p : Nat → Int) (C : Nat), (∀ s < 2^(d+1), 0 ≤ p s ∧ p s ≤ (C:Int)) ∧
    ∀ b < 2, ∀ s < 2^(d+1), let z := tr d b s; z.2 + p z.1 ≤ p s

end SignBound

namespace SignBound

abbrev Rows := List Nat

def active (n : Nat) : Nat := (1 <<< n) - 1
def choose (m u v : Nat) := v ^^^ ((u ^^^ v) &&& m)
def move (m a i : Nat) : Nat :=
  if m.testBit i then i+a else if (m <<< a).testBit i then i-a else i

def route : Rows → Nat → Nat → Nat
  | [], _, i => i
  | m::ms, a, i => route ms (2*a) (move m a i)

def pull : Rows → Nat → Nat → Nat
  | [], _, x => x
  | m::ms, a, x =>
    let v := pull ms (2*a) x
    choose m (v >>> a) (choose (m <<< a) (v <<< a) v)

def value : Rows → Nat → Nat
  | [], _ => 0
  | x::xs, i => (x.testBit i).toNat + 2 * value xs i

def bits (m : Rows) (u : Rows) : Rows := u.map (pull m 1)

theorem readActive (n i : Nat) : (active n).testBit i = decide (i < n) := by
  simp only [active, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem readChoose (m u v i : Nat) :
    (choose m u v).testBit i = (if m.testBit i then u else v).testBit i := by
  rw [choose, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases h : m.testBit i <;> simp only [Bool.false_eq_true, if_false, if_true]
    <;> cases u.testBit i <;> cases v.testBit i <;> rfl

theorem readPull (m : Rows) (a x i : Nat) :
    (pull m a x).testBit i = x.testBit (route m a i) := by
  induction m generalizing a i with
  | nil => rfl
  | cons c m ih =>
    rw [pull, route, move, readChoose]
    by_cases h : c.testBit i = true
    · simp only [h, if_true, Nat.testBit_shiftRight, ih]
      try rw [Nat.add_comm i a]
    · rw [if_neg h, if_neg h, readChoose]
      by_cases k : (c <<< a).testBit i = true
      · rw [if_pos k, if_pos k, Nat.testBit_shiftLeft, ih]
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at k
        rw [k.1, Bool.true_and]
      · rw [if_neg k, if_neg k, ih]

theorem readBits (m u : Rows) (i : Nat) :
    value (bits m u) i = value u (route m 1 i) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change value (pull m 1 x :: bits m u) i = _
    rw [value, value, readPull, ih]

def tile (n : Nat) : Rows → Rows → Rows
  | x::xs, y::ys => ((x &&& active n) ||| (y <<< n)) :: tile n xs ys
  | _, _ => []

theorem readTile (n : Nat) (u v : Rows) (e : u.length = v.length) (i : Nat) :
    value (tile n u v) i = if i < n then value u i else value v (i-n) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [tile, value]
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [tile, value, Nat.testBit_or, Nat.testBit_and, readActive, Nat.testBit_shiftLeft, ih v e]
      by_cases h : i < n
      · simp [h, Nat.not_le.mpr h, value]
      · simp [h, Nat.le_of_not_gt h, value]

theorem lenTile (n : Nat) (u v : Rows) (e : u.length = v.length) :
    (tile n u v).length = u.length := by
  induction u generalizing v with
  | nil => rfl
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      simp only [tile, List.length_cons, ih v e]

theorem readLast (u : Rows) (x i : Nat) :
    value (u ++ [x]) i = value u i + 2^u.length * (x.testBit i).toNat := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, Nat.pow_succ', Nat.mul_assoc]
    omega

def basis : Nat → Rows
  | 0 => []
  | k+1 => let u := basis k; tile (2^k) u u ++ [active (2^k) <<< (2^k)]

theorem lenBasis (k : Nat) : (basis k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [basis, List.length_append, lenTile _ _ _ rfl, ih]; rfl

theorem readBasis (k i : Nat) (h : i < 2^k) : value (basis k) i = i := by
  induction k generalizing i with
  | zero => simp [value, basis]; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [basis, readLast, readTile _ _ _ rfl, lenTile _ _ _ rfl, lenBasis, Nat.testBit_shiftLeft, readActive]
    by_cases e : i < 2^k
    · simp [e, Nat.not_le.mpr e, ih i e]
    · have h' : i - 2^k < 2^k := by omega
      simp [e, Nat.le_of_not_gt e, h', ih _ h']
      <;> omega


def plus : Rows → Rows → Nat → Rows
  | [], _, c => [c]
  | _, [], c => [c]
  | x::xs, y::ys, c =>
    (x ^^^ y ^^^ c) :: plus xs ys ((x &&& y) ||| ((x ^^^ y) &&& c))

theorem readPlus (u v : Rows) (e : u.length = v.length) (c i : Nat) :
    value (plus u v c) i = value u i + value v i + (c.testBit i).toNat := by
  induction u generalizing v c with
  | nil => cases v <;> simp_all [plus, value]
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [plus, value, ih v e, value, value]
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem readSum (u v : Rows) (e : u.length = v.length) (i : Nat) :
    value (plus u v 0) i = value u i + value v i := by
  simp [readPlus u v e]

theorem lenSum (u v : Rows) (e : u.length = v.length) (c : Nat) :
    (plus u v c).length = u.length + 1 := by
  induction u generalizing v c with
  | nil => rfl
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      simp only [plus, List.length_cons, ih v e]

def constRows (n v : Nat) : Nat → Rows
  | 0 => []
  | k+1 => constRows n v k ++ [if v.testBit k then active n else 0]

theorem lenConst (n v k : Nat) : (constRows n v k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constRows, ih]

theorem zeros (n k i : Nat) : value (constRows n 0 k) i = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [constRows, readLast, ih]; simp

def bias (k n : Nat) := constRows n 0 k ++ [active n]

theorem readBias (k n i : Nat) (h : i < n) :
    value (bias k n) i = 2^k := by
  rw [bias, readLast, zeros, lenConst, readActive]; simp [h]

theorem lenBias (k n : Nat) : (bias k n).length = k+1 := by simp [bias, lenConst]

def leRows : Rows → Rows → Nat → Nat
 | x::xs,y::ys,j => leRows xs ys (choose (x ^^^ y) y j)
 | _,_,j => j

theorem readLe (u v : Rows) (e : u.length = v.length) (c i : Nat) :
    (leRows u v c).testBit i = true ↔ value u i < value v i ∨
      value u i = value v i ∧ c.testBit i = true := by
  induction u generalizing v c with
  | nil => cases v <;> simp_all [leRows, value]
  | cons x u ih =>
    cases v with
    | nil => simp at e
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [leRows, ih v e, readChoose, Nat.testBit_xor, value, value]
      cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hc : c.testBit i <;>
        simp [hy,hc] <;> omega

theorem valueBound (u : Rows) (i : Nat) : value u i < 2^u.length := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [value, List.length_cons, Nat.pow_succ]
    cases a.testBit i <;> simp <;> omega

abbrev Cell := Rows × Rows

def start (b : Nat) : Cell :=
  ([if b = 0 then 2 else 1], tile 1 (constRows 1 812 10) (constRows 1 210 10))

def flags (d : Nat) (x : Cell) :=
  x.1.zipWith (fun a b => a &&& (b ^^^ active (2^(d+1)))) (basis (d+1))

def once (d : Nat) (u : Cell) : Cell :=
  (u.1, plus u.2 (bias (d+9) (2^(d+1))) 0)

def twice (d : Nat) (u : Cell) : Cell :=
  let m := flags d u
  (bits m u.1, plus u.2 (bits m u.2) 0)

def combine (d : Nat) (u v : Cell) : Cell :=
  let n := 2^(d+1)
  (tile n u.1 v.1 ++ [active n], tile n u.2 v.2)

def accurate (d : Nat) (u : Cell) : Prop :=
  pull (flags d u) 1 (active (2^(d+1))) = active (2^(d+1)) ∧
  bits (flags d u) (basis (d+1)) = u.1

def validCell (d b : Nat) (u : Cell) : Prop :=
  u.1.length = d+1 ∧ u.2.length = d+10 ∧
  ∀ s < 2^(d+1), (tr d b s).1 = value u.1 s ∧
    (tr d b s).2 + (2:Int)^(d+9) = (value u.2 s : Int)


theorem startValid (b : Nat) (hb : b < 2) : validCell 0 b (start b) := by
  refine ⟨rfl, rfl, ?_⟩
  intro s hs
  have ha : s = 0 ∨ s = 1 := by omega
  have hc : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

theorem readRoute {d b : Nat} {u : Cell}
    (hu : validCell d b u) (ha : accurate d u) {i : Nat} (hi : i < 2^(d+1)) :
    route (flags d u) 1 i = (tr d b i).1 ∧ (tr d b i).1 < 2^(d+1) := by
  have hr := congrArg (fun z : Nat => z.testBit i) ha.1
  rw [readPull, readActive, readActive, decide_eq_true hi, decide_eq_true_eq] at hr
  have he := readBits (flags d u) (basis (d+1)) i
  rw [ha.2, readBasis _ _ hr, ← (hu.2.2 i hi).1] at he
  exact ⟨he.symm, he.symm ▸ hr⟩

def goodPiece (d h b : Nat) (x : Cell) : Prop :=
  x.1.length = d+1 ∧ x.2.length = d+11 ∧
  ∀ s < 2^(d+1),
    let f := tr d h s
    let g := tr d h f.1
    (if b = 0 then f.1 else g.1) = value x.1 s ∧
    (if b = 0 then f.2 else f.2+g.2) + (2:Int)^(d+10) = (value x.2 s : Int)

theorem onePiece {d h : Nat} {u : Cell} (hu : validCell d h u) :
    goodPiece d h 0 (once d u) := by
  have he : u.2.length = (bias (d+9) (2^(d+1))).length :=
    hu.2.1.trans (lenBias _ _).symm
  refine ⟨hu.1, ?_, ?_⟩
  · simp only [once, lenSum _ _ he, hu.2.1]
  · intro s hs
    have hh := hu.2.2 s hs
    refine ⟨hh.1, ?_⟩
    simp only [once, if_true, readSum _ _ he, readBias _ _ _ hs, Int.natCast_add,
      Int.natCast_pow, show ((2:Nat):Int) = 2 from rfl]
    rw [show d+10 = (d+9)+1 by omega, Int.pow_succ]
    omega

theorem twoPiece {d h : Nat} {u : Cell} (hu : validCell d h u) (ha : accurate d u) :
    goodPiece d h 1 (twice d u) := by
  have he : u.2.length = (bits (flags d u) u.2).length := by simp [bits]
  refine ⟨?_, ?_, ?_⟩
  · simp [twice, bits, hu.1]
  · simp only [twice, lenSum _ _ he, hu.2.1]
  · intro s hs
    obtain ⟨hr, ht⟩ := readRoute hu ha hs
    have h1 := hu.2.2 s hs
    have h2 := hu.2.2 _ ht
    simp only [twice, readSum _ _ he, readBits, hr, Nat.one_ne_zero, if_false, Int.natCast_add]
    refine ⟨h2.1, ?_⟩
    rw [show d+10 = (d+9)+1 by omega, Int.pow_succ]
    omega


theorem joinPiece {d b : Nat} {u v : Cell} (hu : goodPiece d 0 b u)
    (hv : goodPiece d 1 b v) :
    validCell (d+1) b (combine d u v) := by
  have ea := hu.1.trans hv.1.symm
  have eb := hu.2.1.trans hv.2.1.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [combine, List.length_append, lenTile _ _ _ ea, hu.1]; rfl
  · simp only [combine, lenTile _ _ _ eb, hu.2.1]
  · intro s hs
    rw [Nat.pow_succ] at hs
    simp only [tr, combine, readLast, readTile _ _ _ ea, readTile _ _ _ eb,
      lenTile _ _ _ ea, hu.1, readActive]
    by_cases h : s < 2^(d+1)
    · have hp := hu.2.2 s h
      simp only [if_pos h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.sub_zero,
        decide_eq_true h, Bool.toNat_true, Nat.mul_one, Nat.one_mul]
      split <;> simp_all only [if_true, if_false, Nat.add_comm, and_self]
    · have hlt : s - 2^(d+1) < 2^(d+1) := by omega
      have hd : s / 2^(d+1) = 1 := (Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_gt h) (by omega))
      have hm : s % 2^(d+1) = s-2^(d+1) := by
        rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_one]
      have hp := hv.2.2 _ hlt
      simp only [if_neg h, hd, hm, decide_eq_false h, Bool.toNat_false, Nat.sub_self,
        Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
      split <;> simp_all only [if_true, if_false, and_self]


def ask (d : Nat) (u : Cell) (v : Rows) : Rows :=
  plus u.2 (bits (flags d u) v) 0

def allow (d : Nat) (p : Rows) :=
  plus p (bias (d+9) (2^(d+1))) 0

def verify (d : Nat) (u : Cell) (p v : Rows) : Prop :=
  leRows (ask d u v) (allow d p) (active (2^(d+1))) = active (2^(d+1))

theorem safe {d b : Nat} {u : Cell} {p q : Rows} (hu : validCell d b u)
    (ha : accurate d u) (hp : p.length = d+10) (hq' : q.length = d+10) (he : verify d u p q)
    (i : Nat) (hi : i < 2^(d+1)) :
    (tr d b i).2 + (value q (tr d b i).1 : Int) ≤ (value p i : Int) := by
  have e1 : u.2.length = (bits (flags d u) q).length := by simp [hu.2.1, bits, hq']
  have e2 : p.length = (bias (d+9) (2^(d+1))).length :=
    hp.trans (lenBias _ _).symm
  have e3 : (ask d u q).length = (allow d p).length := by
    rw [ask, allow, lenSum _ _ e1, lenSum _ _ e2, hu.2.1, hp]
  have ht := (hu.2.2 i hi).2
  obtain ⟨hr, _⟩ := readRoute hu ha hi
  have hh : (leRows (ask d u q) (allow d p) (active (2^(d+1)))).testBit i = true := by
    rw [show leRows _ _ _ = _ from he, readActive, decide_eq_true hi]
  have hq := (readLe _ _ e3 _ _).mp hh
  have cmp : (value (ask d u q) i : Int) ≤ (value (allow d p) i : Int) := by omega
  rw [ask, allow, readSum _ _ e1, readSum _ _ e2, readBits, hr,
      readBias _ _ _ hi, Int.natCast_add, Int.natCast_add, Int.natCast_pow] at cmp
  change (value u.2 i : Int) + value q (tr d b i).1 ≤ (value p i : Int) + (2:Int)^(d+9) at cmp
  omega


def below (d : Nat) (p q : Rows) : Prop :=
  leRows p q (active (2^(d+1))) = active (2^(d+1))

theorem belowValue {d : Nat} {p q : Rows} (e : p.length = q.length)
    (h : below d p q) (i : Nat) (hi : i < 2^(d+1)) :
    value p i ≤ value q i := by
  have hh : (leRows p q (active (2^(d+1)))).testBit i = true := by
    rw [show leRows _ _ _ = _ from h, readActive, decide_eq_true hi]
  have hs := (readLe _ _ e _ _).mp hh
  omega

/- Expand the last layer separately. At phase a the encoder emits one
   or two copies of a and switches phase. q pays for both possible
   continuations after the first copy. -/
theorem stepPair {d a : Nat} {u : Cell} {p q r : Rows}
    (hu : validCell d a u) (ha : accurate d u)
    (hp : p.length = d+10) (hq : q.length = d+10) (hr : r.length = d+10)
    (h₁ : verify d u p q) (h₂ : verify d u q r) (h₃ : below d r q)
    (s : Nat) (hs : s < 2^(d+1)) :
    let x := tr d a s
    let y := tr d a x.1
    x.1 < 2^(d+1) ∧ y.1 < 2^(d+1) ∧
      x.2 + (value r x.1 : Int) ≤ value p s ∧
      x.2 + y.2 + (value r y.1 : Int) ≤ value p s := by
  have hx := (readRoute hu ha hs).2
  have hy := (readRoute hu ha hx).2
  have h := safe hu ha hp hq h₁ s hs
  have g := safe hu ha hq hr h₂ _ hx
  have b := belowValue (hr.trans hq.symm) h₃ _ hx
  exact ⟨hx, hy, by omega, by omega⟩

def glued (d : Nat) (p q : Rows) (i : Nat) : Int :=
  if i < 2^(d+1) then value p i else value q (i-2^(d+1))

theorem certificate {d : Nat} {u v : Cell} {p q r w : Rows}
    (hu : validCell d 0 u) (hv : validCell d 1 v)
    (ha : accurate d u) (hb : accurate d v)
    (hp : p.length = d+10) (hq : q.length = d+10)
    (hr : r.length = d+10) (hw : w.length = d+10)
    (h₁ : verify d u p q) (h₂ : verify d u q r) (h₃ : below d r q)
    (g₁ : verify d v r w) (g₂ : verify d v w p) (g₃ : below d p w) :
    Feasible (d+1) := by
  refine ⟨glued d p r, 2^(d+10), fun i _ => ?_, fun b _ s hs => ?_⟩
  · unfold glued
    split
    · have h := valueBound p i
      rw [hp] at h
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt h)⟩
    · have h := valueBound r (i-2^(d+1))
      rw [hr] at h
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt h)⟩
  · rw [Nat.pow_succ] at hs
    by_cases h : s < 2^(d+1)
    · obtain ⟨hx, hy, h₄, h₅⟩ := stepPair hu ha hp hq hr h₁ h₂ h₃ s h
      simp only [tr, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.sub_zero, Nat.one_mul]
      split
      · simp only [glued, if_pos h, if_neg (show ¬ 2^(d+1) + (tr d 0 s).1 < 2^(d+1) by omega),
          Nat.add_sub_cancel_left]
        exact h₄
      · simp only [glued, if_pos h, if_neg (show ¬ 2^(d+1) + (tr d 0 (tr d 0 s).1).1 < 2^(d+1) by omega),
          Nat.add_sub_cancel_left]
        exact h₅
    · have hlt : s - 2^(d+1) < 2^(d+1) := by omega
      have hd : s / 2^(d+1) = 1 := Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_gt h) (by omega)
      have hm : s % 2^(d+1) = s-2^(d+1) := by
        rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_one]
      obtain ⟨hx, hy, h₄, h₅⟩ := stepPair hv hb hr hw hp g₁ g₂ g₃ _ hlt
      simp only [tr, hd, hm, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
      split
      · simp only [glued, if_neg h, if_pos hx]
        exact h₄
      · simp only [glued, if_neg h, if_pos hy]
        exact h₅

/- Compute witnesses for the four inequalities. Each sweep updates both
   phases. These iterations are only used to find the potential. -/
def clip (d : Nat) (u : Rows) : Rows :=
  let c := u[d+9]?.getD 0
  ((u.take (d+9)).map (fun x => x &&& c)) ++ [0]

def mid (d : Nat) (u : Cell) (p : Rows) : Rows :=
  let b := clip d (ask d u p)
  let m := leRows p b 0
  p.zipWith (fun x y => choose m y x) b

def advance (d : Nat) (u : Cell) (p : Rows) : Rows :=
  clip d (ask d u (mid d u p))

def search (d : Nat) (u v : Cell) : Nat → Rows → Rows
  | 0, p => p
  | k+1, p =>
    let q := advance d u (advance d v p)
    if p == q then p else search d u v k q
/- Splitting wide vectors into groups of rows limits the amount of
   intermediate data needed to check any one of the larger equalities. -/
theorem joinRows {x y : Rows} (k : Nat)
    (e : x.take k = y.take k) (f : x.drop k = y.drop k) : x = y := by
  calc
    x = x.take k ++ x.drop k := (List.take_append_drop k x).symm
    _ = y.take k ++ y.drop k := by rw [e, f]
    _ = y := List.take_append_drop k y

theorem joinAt {x y : Rows} (i k : Nat)
    (e : (x.drop i).take k = (y.drop i).take k)
    (f : x.drop (i+k) = y.drop (i+k)) : x.drop i = y.drop i := by
  apply joinRows k e
  simpa only [List.drop_drop] using f

theorem makeDouble {d : Nat} {u w : Cell} {a b : Rows}
    (e : a = bits (flags d u) u.1) (f : b = bits (flags d u) u.2)
    (g : w = (a, plus u.2 b 0)) : w = twice d u := by
  rw [g, e, f]; rfl

theorem makeCheck {d : Nat} {p q a : Rows} {u : Cell}
    (e : a = bits (flags d u) q)
    (g : leRows (plus u.2 a 0) (allow d p) (active (2^(d+1))) = active (2^(d+1))) :
    verify d u p q := by
  rw [e] at g
  exact g

def u0 : Cell := start 0
def v0 : Cell := start 1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u0t : Cell := eval% twice 0 u0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u0tok : u0t = twice 0 u0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u0ok : accurate 0 u0 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v0t : Cell := eval% twice 0 v0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v0tok : v0t = twice 0 v0 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v0ok : accurate 0 v0 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u1 : Cell := eval% combine 0 (once 0 u0) (once 0 v0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u1ck : u1 = combine 0 (once 0 u0) (once 0 v0) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v1 : Cell := eval% combine 0 u0t v0t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v1ck : v1 = combine 0 u0t v0t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u1t : Cell := eval% twice 1 u1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u1tok : u1t = twice 1 u1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u1ok : accurate 1 u1 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v1t : Cell := eval% twice 1 v1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v1tok : v1t = twice 1 v1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v1ok : accurate 1 v1 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u2 : Cell := eval% combine 1 (once 1 u1) (once 1 v1)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u2ck : u2 = combine 1 (once 1 u1) (once 1 v1) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v2 : Cell := eval% combine 1 u1t v1t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v2ck : v2 = combine 1 u1t v1t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u2t : Cell := eval% twice 2 u2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u2tok : u2t = twice 2 u2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u2ok : accurate 2 u2 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v2t : Cell := eval% twice 2 v2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v2tok : v2t = twice 2 v2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v2ok : accurate 2 v2 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u3 : Cell := eval% combine 2 (once 2 u2) (once 2 v2)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u3ck : u3 = combine 2 (once 2 u2) (once 2 v2) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v3 : Cell := eval% combine 2 u2t v2t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v3ck : v3 = combine 2 u2t v2t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u3t : Cell := eval% twice 3 u3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u3tok : u3t = twice 3 u3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u3ok : accurate 3 u3 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v3t : Cell := eval% twice 3 v3
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v3tok : v3t = twice 3 v3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v3ok : accurate 3 v3 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u4 : Cell := eval% combine 3 (once 3 u3) (once 3 v3)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u4ck : u4 = combine 3 (once 3 u3) (once 3 v3) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v4 : Cell := eval% combine 3 u3t v3t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v4ck : v4 = combine 3 u3t v3t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u4t : Cell := eval% twice 4 u4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u4tok : u4t = twice 4 u4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u4ok : accurate 4 u4 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v4t : Cell := eval% twice 4 v4
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v4tok : v4t = twice 4 v4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v4ok : accurate 4 v4 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u5 : Cell := eval% combine 4 (once 4 u4) (once 4 v4)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u5ck : u5 = combine 4 (once 4 u4) (once 4 v4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v5 : Cell := eval% combine 4 u4t v4t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v5ck : v5 = combine 4 u4t v4t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u5t : Cell := eval% twice 5 u5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u5tok : u5t = twice 5 u5 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u5ok : accurate 5 u5 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v5t : Cell := eval% twice 5 v5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v5tok : v5t = twice 5 v5 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v5ok : accurate 5 v5 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u6 : Cell := eval% combine 5 (once 5 u5) (once 5 v5)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u6ck : u6 = combine 5 (once 5 u5) (once 5 v5) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v6 : Cell := eval% combine 5 u5t v5t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v6ck : v6 = combine 5 u5t v5t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u6t : Cell := eval% twice 6 u6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u6tok : u6t = twice 6 u6 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u6ok : accurate 6 u6 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v6t : Cell := eval% twice 6 v6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v6tok : v6t = twice 6 v6 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v6ok : accurate 6 v6 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u7 : Cell := eval% combine 6 (once 6 u6) (once 6 v6)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u7ck : u7 = combine 6 (once 6 u6) (once 6 v6) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v7 : Cell := eval% combine 6 u6t v6t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v7ck : v7 = combine 6 u6t v6t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u7t : Cell := eval% twice 7 u7
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u7tok : u7t = twice 7 u7 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u7ok : accurate 7 u7 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v7t : Cell := eval% twice 7 v7
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v7tok : v7t = twice 7 v7 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v7ok : accurate 7 v7 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u8 : Cell := eval% combine 7 (once 7 u7) (once 7 v7)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u8ck : u8 = combine 7 (once 7 u7) (once 7 v7) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v8 : Cell := eval% combine 7 u7t v7t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v8ck : v8 = combine 7 u7t v7t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u8t : Cell := eval% twice 8 u8
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u8tok : u8t = twice 8 u8 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u8ok : accurate 8 u8 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v8t : Cell := eval% twice 8 v8
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v8tok : v8t = twice 8 v8 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v8ok : accurate 8 v8 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u9 : Cell := eval% combine 8 (once 8 u8) (once 8 v8)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u9ck : u9 = combine 8 (once 8 u8) (once 8 v8) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v9 : Cell := eval% combine 8 u8t v8t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v9ck : v9 = combine 8 u8t v8t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u9t : Cell := eval% twice 9 u9
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u9tok : u9t = twice 9 u9 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u9ok : accurate 9 u9 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v9t : Cell := eval% twice 9 v9
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v9tok : v9t = twice 9 v9 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v9ok : accurate 9 v9 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u10 : Cell := eval% combine 9 (once 9 u9) (once 9 v9)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u10ck : u10 = combine 9 (once 9 u9) (once 9 v9) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v10 : Cell := eval% combine 9 u9t v9t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v10ck : v10 = combine 9 u9t v9t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u10t : Cell := eval% twice 10 u10
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u10tok : u10t = twice 10 u10 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u10ok : accurate 10 u10 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v10t : Cell := eval% twice 10 v10
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v10tok : v10t = twice 10 v10 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v10ok : accurate 10 v10 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u11 : Cell := eval% combine 10 (once 10 u10) (once 10 v10)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u11ck : u11 = combine 10 (once 10 u10) (once 10 v10) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v11 : Cell := eval% combine 10 u10t v10t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v11ck : v11 = combine 10 u10t v10t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u11t : Cell := eval% twice 11 u11
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u11tok : u11t = twice 11 u11 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u11ok : accurate 11 u11 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v11t : Cell := eval% twice 11 v11
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v11tok : v11t = twice 11 v11 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v11ok : accurate 11 v11 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u12 : Cell := eval% combine 11 (once 11 u11) (once 11 v11)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u12ck : u12 = combine 11 (once 11 u11) (once 11 v11) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v12 : Cell := eval% combine 11 u11t v11t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v12ck : v12 = combine 11 u11t v11t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u12t : Cell := eval% twice 12 u12
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u12tok : u12t = twice 12 u12 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u12ok : accurate 12 u12 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v12t : Cell := eval% twice 12 v12
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v12tok : v12t = twice 12 v12 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v12ok : accurate 12 v12 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u13 : Cell := eval% combine 12 (once 12 u12) (once 12 v12)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u13ck : u13 = combine 12 (once 12 u12) (once 12 v12) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v13 : Cell := eval% combine 12 u12t v12t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v13ck : v13 = combine 12 u12t v12t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u13t : Cell := eval% twice 13 u13
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u13tok : u13t = twice 13 u13 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u13ok : accurate 13 u13 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v13t : Cell := eval% twice 13 v13
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v13tok : v13t = twice 13 v13 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v13ok : accurate 13 v13 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u14 : Cell := eval% combine 13 (once 13 u13) (once 13 v13)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u14ck : u14 = combine 13 (once 13 u13) (once 13 v13) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v14 : Cell := eval% combine 13 u13t v13t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v14ck : v14 = combine 13 u13t v13t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u14t : Cell := eval% twice 14 u14
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u14tok : u14t = twice 14 u14 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u14ok : accurate 14 u14 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v14t : Cell := eval% twice 14 v14
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v14tok : v14t = twice 14 v14 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v14ok : accurate 14 v14 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u15 : Cell := eval% combine 14 (once 14 u14) (once 14 v14)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u15ck : u15 = combine 14 (once 14 u14) (once 14 v14) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v15 : Cell := eval% combine 14 u14t v14t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v15ck : v15 = combine 14 u14t v14t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u15t : Cell := eval% twice 15 u15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u15tok : u15t = twice 15 u15 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u15ok : accurate 15 u15 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v15t : Cell := eval% twice 15 v15
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v15tok : v15t = twice 15 v15 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v15ok : accurate 15 v15 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u16 : Cell := eval% combine 15 (once 15 u15) (once 15 v15)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u16ck : u16 = combine 15 (once 15 u15) (once 15 v15) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v16 : Cell := eval% combine 15 u15t v15t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v16ck : v16 = combine 15 u15t v15t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u16t : Cell := eval% twice 16 u16
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u16tok : u16t = twice 16 u16 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u16ok : accurate 16 u16 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v16t : Cell := eval% twice 16 v16
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v16tok : v16t = twice 16 v16 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v16ok : accurate 16 v16 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u17 : Cell := eval% combine 16 (once 16 u16) (once 16 v16)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u17ck : u17 = combine 16 (once 16 u16) (once 16 v16) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v17 : Cell := eval% combine 16 u16t v16t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v17ck : v17 = combine 16 u16t v16t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u17t : Cell := eval% twice 17 u17
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u17tok : u17t = twice 17 u17 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u17ok : accurate 17 u17 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v17t : Cell := eval% twice 17 v17
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v17tok : v17t = twice 17 v17 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v17ok : accurate 17 v17 := by unfold accurate; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18 : Cell := eval% combine 17 (once 17 u17) (once 17 v17)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ck : u18 = combine 17 (once 17 u17) (once 17 v17) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18 : Cell := eval% combine 17 u17t v17t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ck : v18 = combine 17 u17t v17t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18A : Rows := eval% bits (flags 18 u18) u18.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18B : Rows := eval% bits (flags 18 u18) u18.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart0 : (u18A).take 4 = (bits (flags 18 u18) u18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart1 : ((u18A).drop 4).take 4 = ((bits (flags 18 u18) u18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart2 : (((u18A).drop 4).drop 4).take 4 = (((bits (flags 18 u18) u18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart3 : ((((u18A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 u18) u18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofAPart4 : (((((u18A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 18 u18) u18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofA : u18A = bits (flags 18 u18) u18.1 :=
  joinRows 4 u18ProofAPart0 (joinRows 4 u18ProofAPart1 (joinRows 4 u18ProofAPart2 (joinRows 4 u18ProofAPart3 (u18ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart0 : (u18B).take 4 = (bits (flags 18 u18) u18.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart1 : ((u18B).drop 4).take 4 = ((bits (flags 18 u18) u18.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart2 : (((u18B).drop 4).drop 4).take 4 = (((bits (flags 18 u18) u18.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart3 : ((((u18B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart4 : (((((u18B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart5 : ((((((u18B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofBPart6 : (((((((u18B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = (((((((bits (flags 18 u18) u18.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ProofB : u18B = bits (flags 18 u18) u18.2 :=
  joinRows 4 u18ProofBPart0 (joinRows 4 u18ProofBPart1 (joinRows 4 u18ProofBPart2 (joinRows 4 u18ProofBPart3 (joinRows 4 u18ProofBPart4 (joinRows 4 u18ProofBPart5 (u18ProofBPart6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u18t : Cell := eval% (u18A, plus u18.2 u18B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18pair : u18t = (u18A, plus u18.2 u18B 0) := by decide +kernel
theorem u18tok : u18t = twice 18 u18 := makeDouble u18ProofA u18ProofB u18pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart0 : (bits (flags 18 u18) (basis (18+1))).take 4 = (u18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart1 : ((bits (flags 18 u18) (basis (18+1))).drop 4).take 4 = ((u18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart2 : (((bits (flags 18 u18) (basis (18+1))).drop 4).drop 4).take 4 = (((u18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart3 : ((((bits (flags 18 u18) (basis (18+1))).drop 4).drop 4).drop 4).take 4 = ((((u18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18IndexPart4 : (((((bits (flags 18 u18) (basis (18+1))).drop 4).drop 4).drop 4).drop 4) = (((((u18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18Index : bits (flags 18 u18) (basis (18+1)) = u18.1 :=
  joinRows 4 u18IndexPart0 (joinRows 4 u18IndexPart1 (joinRows 4 u18IndexPart2 (joinRows 4 u18IndexPart3 (u18IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u18ok : accurate 18 u18 := ⟨by decide +kernel, u18Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18A : Rows := eval% bits (flags 18 v18) v18.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18B : Rows := eval% bits (flags 18 v18) v18.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart0 : (v18A).take 4 = (bits (flags 18 v18) v18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart1 : ((v18A).drop 4).take 4 = ((bits (flags 18 v18) v18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart2 : (((v18A).drop 4).drop 4).take 4 = (((bits (flags 18 v18) v18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart3 : ((((v18A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 v18) v18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofAPart4 : (((((v18A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 18 v18) v18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofA : v18A = bits (flags 18 v18) v18.1 :=
  joinRows 4 v18ProofAPart0 (joinRows 4 v18ProofAPart1 (joinRows 4 v18ProofAPart2 (joinRows 4 v18ProofAPart3 (v18ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart0 : (v18B).take 4 = (bits (flags 18 v18) v18.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart1 : ((v18B).drop 4).take 4 = ((bits (flags 18 v18) v18.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart2 : (((v18B).drop 4).drop 4).take 4 = (((bits (flags 18 v18) v18.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart3 : ((((v18B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart4 : (((((v18B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart5 : ((((((v18B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofBPart6 : (((((((v18B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = (((((((bits (flags 18 v18) v18.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ProofB : v18B = bits (flags 18 v18) v18.2 :=
  joinRows 4 v18ProofBPart0 (joinRows 4 v18ProofBPart1 (joinRows 4 v18ProofBPart2 (joinRows 4 v18ProofBPart3 (joinRows 4 v18ProofBPart4 (joinRows 4 v18ProofBPart5 (v18ProofBPart6))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v18t : Cell := eval% (v18A, plus v18.2 v18B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18pair : v18t = (v18A, plus v18.2 v18B 0) := by decide +kernel
theorem v18tok : v18t = twice 18 v18 := makeDouble v18ProofA v18ProofB v18pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart0 : (bits (flags 18 v18) (basis (18+1))).take 4 = (v18.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart1 : ((bits (flags 18 v18) (basis (18+1))).drop 4).take 4 = ((v18.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart2 : (((bits (flags 18 v18) (basis (18+1))).drop 4).drop 4).take 4 = (((v18.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart3 : ((((bits (flags 18 v18) (basis (18+1))).drop 4).drop 4).drop 4).take 4 = ((((v18.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18IndexPart4 : (((((bits (flags 18 v18) (basis (18+1))).drop 4).drop 4).drop 4).drop 4) = (((((v18.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18Index : bits (flags 18 v18) (basis (18+1)) = v18.1 :=
  joinRows 4 v18IndexPart0 (joinRows 4 v18IndexPart1 (joinRows 4 v18IndexPart2 (joinRows 4 v18IndexPart3 (v18IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v18ok : accurate 18 v18 := ⟨by decide +kernel, v18Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19 : Cell := eval% combine 18 (once 18 u18) (once 18 v18)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ck : u19 = combine 18 (once 18 u18) (once 18 v18) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19 : Cell := eval% combine 18 u18t v18t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ck : v19 = combine 18 u18t v18t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19A : Rows := eval% bits (flags 19 u19) u19.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19B : Rows := eval% bits (flags 19 u19) u19.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart0 : (u19A).take 4 = (bits (flags 19 u19) u19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart1 : ((u19A).drop 4).take 4 = ((bits (flags 19 u19) u19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart2 : (((u19A).drop 4).drop 4).take 4 = (((bits (flags 19 u19) u19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart3 : ((((u19A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 u19) u19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofAPart4 : (((((u19A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 19 u19) u19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofA : u19A = bits (flags 19 u19) u19.1 :=
  joinRows 4 u19ProofAPart0 (joinRows 4 u19ProofAPart1 (joinRows 4 u19ProofAPart2 (joinRows 4 u19ProofAPart3 (u19ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart0 : (u19B).take 4 = (bits (flags 19 u19) u19.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart1 : ((u19B).drop 4).take 4 = ((bits (flags 19 u19) u19.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart2 : (((u19B).drop 4).drop 4).take 4 = (((bits (flags 19 u19) u19.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart3 : ((((u19B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart4 : (((((u19B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart5 : ((((((u19B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart6 : (((((((u19B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofBPart7 : ((((((((u19B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 19 u19) u19.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ProofB : u19B = bits (flags 19 u19) u19.2 :=
  joinRows 4 u19ProofBPart0 (joinRows 4 u19ProofBPart1 (joinRows 4 u19ProofBPart2 (joinRows 4 u19ProofBPart3 (joinRows 4 u19ProofBPart4 (joinRows 4 u19ProofBPart5 (joinRows 4 u19ProofBPart6 (u19ProofBPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u19t : Cell := eval% (u19A, plus u19.2 u19B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19pair : u19t = (u19A, plus u19.2 u19B 0) := by decide +kernel
theorem u19tok : u19t = twice 19 u19 := makeDouble u19ProofA u19ProofB u19pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart0 : (bits (flags 19 u19) (basis (19+1))).take 4 = (u19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart1 : ((bits (flags 19 u19) (basis (19+1))).drop 4).take 4 = ((u19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart2 : (((bits (flags 19 u19) (basis (19+1))).drop 4).drop 4).take 4 = (((u19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart3 : ((((bits (flags 19 u19) (basis (19+1))).drop 4).drop 4).drop 4).take 4 = ((((u19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19IndexPart4 : (((((bits (flags 19 u19) (basis (19+1))).drop 4).drop 4).drop 4).drop 4) = (((((u19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19Index : bits (flags 19 u19) (basis (19+1)) = u19.1 :=
  joinRows 4 u19IndexPart0 (joinRows 4 u19IndexPart1 (joinRows 4 u19IndexPart2 (joinRows 4 u19IndexPart3 (u19IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u19ok : accurate 19 u19 := ⟨by decide +kernel, u19Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19A : Rows := eval% bits (flags 19 v19) v19.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19B : Rows := eval% bits (flags 19 v19) v19.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart0 : (v19A).take 4 = (bits (flags 19 v19) v19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart1 : ((v19A).drop 4).take 4 = ((bits (flags 19 v19) v19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart2 : (((v19A).drop 4).drop 4).take 4 = (((bits (flags 19 v19) v19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart3 : ((((v19A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 v19) v19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofAPart4 : (((((v19A).drop 4).drop 4).drop 4).drop 4) = (((((bits (flags 19 v19) v19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofA : v19A = bits (flags 19 v19) v19.1 :=
  joinRows 4 v19ProofAPart0 (joinRows 4 v19ProofAPart1 (joinRows 4 v19ProofAPart2 (joinRows 4 v19ProofAPart3 (v19ProofAPart4))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart0 : (v19B).take 4 = (bits (flags 19 v19) v19.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart1 : ((v19B).drop 4).take 4 = ((bits (flags 19 v19) v19.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart2 : (((v19B).drop 4).drop 4).take 4 = (((bits (flags 19 v19) v19.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart3 : ((((v19B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart4 : (((((v19B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart5 : ((((((v19B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart6 : (((((((v19B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofBPart7 : ((((((((v19B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 19 v19) v19.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ProofB : v19B = bits (flags 19 v19) v19.2 :=
  joinRows 4 v19ProofBPart0 (joinRows 4 v19ProofBPart1 (joinRows 4 v19ProofBPart2 (joinRows 4 v19ProofBPart3 (joinRows 4 v19ProofBPart4 (joinRows 4 v19ProofBPart5 (joinRows 4 v19ProofBPart6 (v19ProofBPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v19t : Cell := eval% (v19A, plus v19.2 v19B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19pair : v19t = (v19A, plus v19.2 v19B 0) := by decide +kernel
theorem v19tok : v19t = twice 19 v19 := makeDouble v19ProofA v19ProofB v19pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart0 : (bits (flags 19 v19) (basis (19+1))).take 4 = (v19.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart1 : ((bits (flags 19 v19) (basis (19+1))).drop 4).take 4 = ((v19.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart2 : (((bits (flags 19 v19) (basis (19+1))).drop 4).drop 4).take 4 = (((v19.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart3 : ((((bits (flags 19 v19) (basis (19+1))).drop 4).drop 4).drop 4).take 4 = ((((v19.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19IndexPart4 : (((((bits (flags 19 v19) (basis (19+1))).drop 4).drop 4).drop 4).drop 4) = (((((v19.1).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19Index : bits (flags 19 v19) (basis (19+1)) = v19.1 :=
  joinRows 4 v19IndexPart0 (joinRows 4 v19IndexPart1 (joinRows 4 v19IndexPart2 (joinRows 4 v19IndexPart3 (v19IndexPart4))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v19ok : accurate 19 v19 := ⟨by decide +kernel, v19Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20 : Cell := eval% combine 19 (once 19 u19) (once 19 v19)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ck : u20 = combine 19 (once 19 u19) (once 19 v19) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20 : Cell := eval% combine 19 u19t v19t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ck : v20 = combine 19 u19t v19t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20A : Rows := eval% bits (flags 20 u20) u20.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20B : Rows := eval% bits (flags 20 u20) u20.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart0 : (u20A).take 4 = (bits (flags 20 u20) u20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart1 : ((u20A).drop 4).take 4 = ((bits (flags 20 u20) u20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart2 : (((u20A).drop 4).drop 4).take 4 = (((bits (flags 20 u20) u20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart3 : ((((u20A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 u20) u20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart4 : (((((u20A).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 u20) u20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofAPart5 : ((((((u20A).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((bits (flags 20 u20) u20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofA : u20A = bits (flags 20 u20) u20.1 :=
  joinRows 4 u20ProofAPart0 (joinRows 4 u20ProofAPart1 (joinRows 4 u20ProofAPart2 (joinRows 4 u20ProofAPart3 (joinRows 4 u20ProofAPart4 (u20ProofAPart5)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart0 : (u20B).take 4 = (bits (flags 20 u20) u20.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart1 : ((u20B).drop 4).take 4 = ((bits (flags 20 u20) u20.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart2 : (((u20B).drop 4).drop 4).take 4 = (((bits (flags 20 u20) u20.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart3 : ((((u20B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart4 : (((((u20B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart5 : ((((((u20B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart6 : (((((((u20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofBPart7 : ((((((((u20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 20 u20) u20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ProofB : u20B = bits (flags 20 u20) u20.2 :=
  joinRows 4 u20ProofBPart0 (joinRows 4 u20ProofBPart1 (joinRows 4 u20ProofBPart2 (joinRows 4 u20ProofBPart3 (joinRows 4 u20ProofBPart4 (joinRows 4 u20ProofBPart5 (joinRows 4 u20ProofBPart6 (u20ProofBPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u20t : Cell := eval% (u20A, plus u20.2 u20B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20pair : u20t = (u20A, plus u20.2 u20B 0) := by decide +kernel
theorem u20tok : u20t = twice 20 u20 := makeDouble u20ProofA u20ProofB u20pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart0 : (bits (flags 20 u20) (basis (20+1))).take 4 = (u20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart1 : ((bits (flags 20 u20) (basis (20+1))).drop 4).take 4 = ((u20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart2 : (((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).take 4 = (((u20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart3 : ((((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).drop 4).take 4 = ((((u20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart4 : (((((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).take 4 = (((((u20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20IndexPart5 : ((((((bits (flags 20 u20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((u20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20Index : bits (flags 20 u20) (basis (20+1)) = u20.1 :=
  joinRows 4 u20IndexPart0 (joinRows 4 u20IndexPart1 (joinRows 4 u20IndexPart2 (joinRows 4 u20IndexPart3 (joinRows 4 u20IndexPart4 (u20IndexPart5)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u20ok : accurate 20 u20 := ⟨by decide +kernel, u20Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20A : Rows := eval% bits (flags 20 v20) v20.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20B : Rows := eval% bits (flags 20 v20) v20.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart0 : (v20A).take 4 = (bits (flags 20 v20) v20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart1 : ((v20A).drop 4).take 4 = ((bits (flags 20 v20) v20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart2 : (((v20A).drop 4).drop 4).take 4 = (((bits (flags 20 v20) v20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart3 : ((((v20A).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 v20) v20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart4 : (((((v20A).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 v20) v20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofAPart5 : ((((((v20A).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((bits (flags 20 v20) v20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofA : v20A = bits (flags 20 v20) v20.1 :=
  joinRows 4 v20ProofAPart0 (joinRows 4 v20ProofAPart1 (joinRows 4 v20ProofAPart2 (joinRows 4 v20ProofAPart3 (joinRows 4 v20ProofAPart4 (v20ProofAPart5)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart0 : (v20B).take 4 = (bits (flags 20 v20) v20.2).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart1 : ((v20B).drop 4).take 4 = ((bits (flags 20 v20) v20.2).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart2 : (((v20B).drop 4).drop 4).take 4 = (((bits (flags 20 v20) v20.2).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart3 : ((((v20B).drop 4).drop 4).drop 4).take 4 = ((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart4 : (((((v20B).drop 4).drop 4).drop 4).drop 4).take 4 = (((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart5 : ((((((v20B).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = ((((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart6 : (((((((v20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 = (((((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofBPart7 : ((((((((v20B).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((((bits (flags 20 v20) v20.2).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ProofB : v20B = bits (flags 20 v20) v20.2 :=
  joinRows 4 v20ProofBPart0 (joinRows 4 v20ProofBPart1 (joinRows 4 v20ProofBPart2 (joinRows 4 v20ProofBPart3 (joinRows 4 v20ProofBPart4 (joinRows 4 v20ProofBPart5 (joinRows 4 v20ProofBPart6 (v20ProofBPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v20t : Cell := eval% (v20A, plus v20.2 v20B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20pair : v20t = (v20A, plus v20.2 v20B 0) := by decide +kernel
theorem v20tok : v20t = twice 20 v20 := makeDouble v20ProofA v20ProofB v20pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart0 : (bits (flags 20 v20) (basis (20+1))).take 4 = (v20.1).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart1 : ((bits (flags 20 v20) (basis (20+1))).drop 4).take 4 = ((v20.1).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart2 : (((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).take 4 = (((v20.1).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart3 : ((((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).drop 4).take 4 = ((((v20.1).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart4 : (((((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).take 4 = (((((v20.1).drop 4).drop 4).drop 4).drop 4).take 4 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20IndexPart5 : ((((((bits (flags 20 v20) (basis (20+1))).drop 4).drop 4).drop 4).drop 4).drop 4) = ((((((v20.1).drop 4).drop 4).drop 4).drop 4).drop 4) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20Index : bits (flags 20 v20) (basis (20+1)) = v20.1 :=
  joinRows 4 v20IndexPart0 (joinRows 4 v20IndexPart1 (joinRows 4 v20IndexPart2 (joinRows 4 v20IndexPart3 (joinRows 4 v20IndexPart4 (v20IndexPart5)))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v20ok : accurate 20 v20 := ⟨by decide +kernel, v20Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u21 : Cell := eval% combine 20 (once 20 u20) (once 20 v20)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ck : u21 = combine 20 (once 20 u20) (once 20 v20) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v21 : Cell := eval% combine 20 u20t v20t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ck : v21 = combine 20 u20t v20t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u21A : Rows := eval% bits (flags 21 u21) u21.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u21B : Rows := eval% bits (flags 21 u21) u21.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart0 : ((u21A).drop 0).take 3 = ((bits (flags 21 u21) u21.1).drop 0).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart1 : ((u21A).drop 3).take 3 = ((bits (flags 21 u21) u21.1).drop 3).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart2 : ((u21A).drop 6).take 3 = ((bits (flags 21 u21) u21.1).drop 6).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart3 : ((u21A).drop 9).take 3 = ((bits (flags 21 u21) u21.1).drop 9).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart4 : ((u21A).drop 12).take 3 = ((bits (flags 21 u21) u21.1).drop 12).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart5 : ((u21A).drop 15).take 3 = ((bits (flags 21 u21) u21.1).drop 15).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart6 : ((u21A).drop 18).take 3 = ((bits (flags 21 u21) u21.1).drop 18).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofAPart7 : ((u21A).drop 21) = ((bits (flags 21 u21) u21.1).drop 21) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofA : u21A = bits (flags 21 u21) u21.1 :=
  joinAt 0 3 u21ProofAPart0 (joinAt 3 3 u21ProofAPart1 (joinAt 6 3 u21ProofAPart2 (joinAt 9 3 u21ProofAPart3 (joinAt 12 3 u21ProofAPart4 (joinAt 15 3 u21ProofAPart5 (joinAt 18 3 u21ProofAPart6 (u21ProofAPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart0 : ((u21B).drop 0).take 3 = ((bits (flags 21 u21) u21.2).drop 0).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart1 : ((u21B).drop 3).take 3 = ((bits (flags 21 u21) u21.2).drop 3).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart2 : ((u21B).drop 6).take 3 = ((bits (flags 21 u21) u21.2).drop 6).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart3 : ((u21B).drop 9).take 3 = ((bits (flags 21 u21) u21.2).drop 9).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart4 : ((u21B).drop 12).take 3 = ((bits (flags 21 u21) u21.2).drop 12).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart5 : ((u21B).drop 15).take 3 = ((bits (flags 21 u21) u21.2).drop 15).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart6 : ((u21B).drop 18).take 3 = ((bits (flags 21 u21) u21.2).drop 18).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart7 : ((u21B).drop 21).take 3 = ((bits (flags 21 u21) u21.2).drop 21).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart8 : ((u21B).drop 24).take 3 = ((bits (flags 21 u21) u21.2).drop 24).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart9 : ((u21B).drop 27).take 3 = ((bits (flags 21 u21) u21.2).drop 27).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofBPart10 : ((u21B).drop 30) = ((bits (flags 21 u21) u21.2).drop 30) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ProofB : u21B = bits (flags 21 u21) u21.2 :=
  joinAt 0 3 u21ProofBPart0 (joinAt 3 3 u21ProofBPart1 (joinAt 6 3 u21ProofBPart2 (joinAt 9 3 u21ProofBPart3 (joinAt 12 3 u21ProofBPart4 (joinAt 15 3 u21ProofBPart5 (joinAt 18 3 u21ProofBPart6 (joinAt 21 3 u21ProofBPart7 (joinAt 24 3 u21ProofBPart8 (joinAt 27 3 u21ProofBPart9 (u21ProofBPart10))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u21t : Cell := eval% (u21A, plus u21.2 u21B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21pair : u21t = (u21A, plus u21.2 u21B 0) := by decide +kernel
theorem u21tok : u21t = twice 21 u21 := makeDouble u21ProofA u21ProofB u21pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart0 : ((bits (flags 21 u21) (basis (21+1))).drop 0).take 3 = ((u21.1).drop 0).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart1 : ((bits (flags 21 u21) (basis (21+1))).drop 3).take 3 = ((u21.1).drop 3).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart2 : ((bits (flags 21 u21) (basis (21+1))).drop 6).take 3 = ((u21.1).drop 6).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart3 : ((bits (flags 21 u21) (basis (21+1))).drop 9).take 3 = ((u21.1).drop 9).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart4 : ((bits (flags 21 u21) (basis (21+1))).drop 12).take 3 = ((u21.1).drop 12).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart5 : ((bits (flags 21 u21) (basis (21+1))).drop 15).take 3 = ((u21.1).drop 15).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart6 : ((bits (flags 21 u21) (basis (21+1))).drop 18).take 3 = ((u21.1).drop 18).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21IndexPart7 : ((bits (flags 21 u21) (basis (21+1))).drop 21) = ((u21.1).drop 21) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21Index : bits (flags 21 u21) (basis (21+1)) = u21.1 :=
  joinAt 0 3 u21IndexPart0 (joinAt 3 3 u21IndexPart1 (joinAt 6 3 u21IndexPart2 (joinAt 9 3 u21IndexPart3 (joinAt 12 3 u21IndexPart4 (joinAt 15 3 u21IndexPart5 (joinAt 18 3 u21IndexPart6 (u21IndexPart7)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u21ok : accurate 21 u21 := ⟨by decide +kernel, u21Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v21A : Rows := eval% bits (flags 21 v21) v21.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v21B : Rows := eval% bits (flags 21 v21) v21.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart0 : ((v21A).drop 0).take 3 = ((bits (flags 21 v21) v21.1).drop 0).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart1 : ((v21A).drop 3).take 3 = ((bits (flags 21 v21) v21.1).drop 3).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart2 : ((v21A).drop 6).take 3 = ((bits (flags 21 v21) v21.1).drop 6).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart3 : ((v21A).drop 9).take 3 = ((bits (flags 21 v21) v21.1).drop 9).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart4 : ((v21A).drop 12).take 3 = ((bits (flags 21 v21) v21.1).drop 12).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart5 : ((v21A).drop 15).take 3 = ((bits (flags 21 v21) v21.1).drop 15).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart6 : ((v21A).drop 18).take 3 = ((bits (flags 21 v21) v21.1).drop 18).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofAPart7 : ((v21A).drop 21) = ((bits (flags 21 v21) v21.1).drop 21) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofA : v21A = bits (flags 21 v21) v21.1 :=
  joinAt 0 3 v21ProofAPart0 (joinAt 3 3 v21ProofAPart1 (joinAt 6 3 v21ProofAPart2 (joinAt 9 3 v21ProofAPart3 (joinAt 12 3 v21ProofAPart4 (joinAt 15 3 v21ProofAPart5 (joinAt 18 3 v21ProofAPart6 (v21ProofAPart7)))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart0 : ((v21B).drop 0).take 3 = ((bits (flags 21 v21) v21.2).drop 0).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart1 : ((v21B).drop 3).take 3 = ((bits (flags 21 v21) v21.2).drop 3).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart2 : ((v21B).drop 6).take 3 = ((bits (flags 21 v21) v21.2).drop 6).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart3 : ((v21B).drop 9).take 3 = ((bits (flags 21 v21) v21.2).drop 9).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart4 : ((v21B).drop 12).take 3 = ((bits (flags 21 v21) v21.2).drop 12).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart5 : ((v21B).drop 15).take 3 = ((bits (flags 21 v21) v21.2).drop 15).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart6 : ((v21B).drop 18).take 3 = ((bits (flags 21 v21) v21.2).drop 18).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart7 : ((v21B).drop 21).take 3 = ((bits (flags 21 v21) v21.2).drop 21).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart8 : ((v21B).drop 24).take 3 = ((bits (flags 21 v21) v21.2).drop 24).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart9 : ((v21B).drop 27).take 3 = ((bits (flags 21 v21) v21.2).drop 27).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofBPart10 : ((v21B).drop 30) = ((bits (flags 21 v21) v21.2).drop 30) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ProofB : v21B = bits (flags 21 v21) v21.2 :=
  joinAt 0 3 v21ProofBPart0 (joinAt 3 3 v21ProofBPart1 (joinAt 6 3 v21ProofBPart2 (joinAt 9 3 v21ProofBPart3 (joinAt 12 3 v21ProofBPart4 (joinAt 15 3 v21ProofBPart5 (joinAt 18 3 v21ProofBPart6 (joinAt 21 3 v21ProofBPart7 (joinAt 24 3 v21ProofBPart8 (joinAt 27 3 v21ProofBPart9 (v21ProofBPart10))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v21t : Cell := eval% (v21A, plus v21.2 v21B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21pair : v21t = (v21A, plus v21.2 v21B 0) := by decide +kernel
theorem v21tok : v21t = twice 21 v21 := makeDouble v21ProofA v21ProofB v21pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart0 : ((bits (flags 21 v21) (basis (21+1))).drop 0).take 3 = ((v21.1).drop 0).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart1 : ((bits (flags 21 v21) (basis (21+1))).drop 3).take 3 = ((v21.1).drop 3).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart2 : ((bits (flags 21 v21) (basis (21+1))).drop 6).take 3 = ((v21.1).drop 6).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart3 : ((bits (flags 21 v21) (basis (21+1))).drop 9).take 3 = ((v21.1).drop 9).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart4 : ((bits (flags 21 v21) (basis (21+1))).drop 12).take 3 = ((v21.1).drop 12).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart5 : ((bits (flags 21 v21) (basis (21+1))).drop 15).take 3 = ((v21.1).drop 15).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart6 : ((bits (flags 21 v21) (basis (21+1))).drop 18).take 3 = ((v21.1).drop 18).take 3 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21IndexPart7 : ((bits (flags 21 v21) (basis (21+1))).drop 21) = ((v21.1).drop 21) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21Index : bits (flags 21 v21) (basis (21+1)) = v21.1 :=
  joinAt 0 3 v21IndexPart0 (joinAt 3 3 v21IndexPart1 (joinAt 6 3 v21IndexPart2 (joinAt 9 3 v21IndexPart3 (joinAt 12 3 v21IndexPart4 (joinAt 15 3 v21IndexPart5 (joinAt 18 3 v21IndexPart6 (v21IndexPart7)))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v21ok : accurate 21 v21 := ⟨by decide +kernel, v21Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u22 : Cell := eval% combine 21 (once 21 u21) (once 21 v21)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ck : u22 = combine 21 (once 21 u21) (once 21 v21) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v22 : Cell := eval% combine 21 u21t v21t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ck : v22 = combine 21 u21t v21t := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u22A : Rows := eval% bits (flags 22 u22) u22.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u22B : Rows := eval% bits (flags 22 u22) u22.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart0 : ((u22A).drop 0).take 2 = ((bits (flags 22 u22) u22.1).drop 0).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart1 : ((u22A).drop 2).take 2 = ((bits (flags 22 u22) u22.1).drop 2).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart2 : ((u22A).drop 4).take 2 = ((bits (flags 22 u22) u22.1).drop 4).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart3 : ((u22A).drop 6).take 2 = ((bits (flags 22 u22) u22.1).drop 6).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart4 : ((u22A).drop 8).take 2 = ((bits (flags 22 u22) u22.1).drop 8).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart5 : ((u22A).drop 10).take 2 = ((bits (flags 22 u22) u22.1).drop 10).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart6 : ((u22A).drop 12).take 2 = ((bits (flags 22 u22) u22.1).drop 12).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart7 : ((u22A).drop 14).take 2 = ((bits (flags 22 u22) u22.1).drop 14).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart8 : ((u22A).drop 16).take 2 = ((bits (flags 22 u22) u22.1).drop 16).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart9 : ((u22A).drop 18).take 2 = ((bits (flags 22 u22) u22.1).drop 18).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart10 : ((u22A).drop 20).take 2 = ((bits (flags 22 u22) u22.1).drop 20).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofAPart11 : ((u22A).drop 22) = ((bits (flags 22 u22) u22.1).drop 22) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofA : u22A = bits (flags 22 u22) u22.1 :=
  joinAt 0 2 u22ProofAPart0 (joinAt 2 2 u22ProofAPart1 (joinAt 4 2 u22ProofAPart2 (joinAt 6 2 u22ProofAPart3 (joinAt 8 2 u22ProofAPart4 (joinAt 10 2 u22ProofAPart5 (joinAt 12 2 u22ProofAPart6 (joinAt 14 2 u22ProofAPart7 (joinAt 16 2 u22ProofAPart8 (joinAt 18 2 u22ProofAPart9 (joinAt 20 2 u22ProofAPart10 (u22ProofAPart11)))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart0 : ((u22B).drop 0).take 2 = ((bits (flags 22 u22) u22.2).drop 0).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart1 : ((u22B).drop 2).take 2 = ((bits (flags 22 u22) u22.2).drop 2).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart2 : ((u22B).drop 4).take 2 = ((bits (flags 22 u22) u22.2).drop 4).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart3 : ((u22B).drop 6).take 2 = ((bits (flags 22 u22) u22.2).drop 6).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart4 : ((u22B).drop 8).take 2 = ((bits (flags 22 u22) u22.2).drop 8).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart5 : ((u22B).drop 10).take 2 = ((bits (flags 22 u22) u22.2).drop 10).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart6 : ((u22B).drop 12).take 2 = ((bits (flags 22 u22) u22.2).drop 12).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart7 : ((u22B).drop 14).take 2 = ((bits (flags 22 u22) u22.2).drop 14).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart8 : ((u22B).drop 16).take 2 = ((bits (flags 22 u22) u22.2).drop 16).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart9 : ((u22B).drop 18).take 2 = ((bits (flags 22 u22) u22.2).drop 18).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart10 : ((u22B).drop 20).take 2 = ((bits (flags 22 u22) u22.2).drop 20).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart11 : ((u22B).drop 22).take 2 = ((bits (flags 22 u22) u22.2).drop 22).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart12 : ((u22B).drop 24).take 2 = ((bits (flags 22 u22) u22.2).drop 24).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart13 : ((u22B).drop 26).take 2 = ((bits (flags 22 u22) u22.2).drop 26).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart14 : ((u22B).drop 28).take 2 = ((bits (flags 22 u22) u22.2).drop 28).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofBPart15 : ((u22B).drop 30) = ((bits (flags 22 u22) u22.2).drop 30) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ProofB : u22B = bits (flags 22 u22) u22.2 :=
  joinAt 0 2 u22ProofBPart0 (joinAt 2 2 u22ProofBPart1 (joinAt 4 2 u22ProofBPart2 (joinAt 6 2 u22ProofBPart3 (joinAt 8 2 u22ProofBPart4 (joinAt 10 2 u22ProofBPart5 (joinAt 12 2 u22ProofBPart6 (joinAt 14 2 u22ProofBPart7 (joinAt 16 2 u22ProofBPart8 (joinAt 18 2 u22ProofBPart9 (joinAt 20 2 u22ProofBPart10 (joinAt 22 2 u22ProofBPart11 (joinAt 24 2 u22ProofBPart12 (joinAt 26 2 u22ProofBPart13 (joinAt 28 2 u22ProofBPart14 (u22ProofBPart15)))))))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u22t : Cell := eval% (u22A, plus u22.2 u22B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22pair : u22t = (u22A, plus u22.2 u22B 0) := by decide +kernel
theorem u22tok : u22t = twice 22 u22 := makeDouble u22ProofA u22ProofB u22pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart0 : ((bits (flags 22 u22) (basis (22+1))).drop 0).take 2 = ((u22.1).drop 0).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart1 : ((bits (flags 22 u22) (basis (22+1))).drop 2).take 2 = ((u22.1).drop 2).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart2 : ((bits (flags 22 u22) (basis (22+1))).drop 4).take 2 = ((u22.1).drop 4).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart3 : ((bits (flags 22 u22) (basis (22+1))).drop 6).take 2 = ((u22.1).drop 6).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart4 : ((bits (flags 22 u22) (basis (22+1))).drop 8).take 2 = ((u22.1).drop 8).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart5 : ((bits (flags 22 u22) (basis (22+1))).drop 10).take 2 = ((u22.1).drop 10).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart6 : ((bits (flags 22 u22) (basis (22+1))).drop 12).take 2 = ((u22.1).drop 12).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart7 : ((bits (flags 22 u22) (basis (22+1))).drop 14).take 2 = ((u22.1).drop 14).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart8 : ((bits (flags 22 u22) (basis (22+1))).drop 16).take 2 = ((u22.1).drop 16).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart9 : ((bits (flags 22 u22) (basis (22+1))).drop 18).take 2 = ((u22.1).drop 18).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart10 : ((bits (flags 22 u22) (basis (22+1))).drop 20).take 2 = ((u22.1).drop 20).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22IndexPart11 : ((bits (flags 22 u22) (basis (22+1))).drop 22) = ((u22.1).drop 22) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22Index : bits (flags 22 u22) (basis (22+1)) = u22.1 :=
  joinAt 0 2 u22IndexPart0 (joinAt 2 2 u22IndexPart1 (joinAt 4 2 u22IndexPart2 (joinAt 6 2 u22IndexPart3 (joinAt 8 2 u22IndexPart4 (joinAt 10 2 u22IndexPart5 (joinAt 12 2 u22IndexPart6 (joinAt 14 2 u22IndexPart7 (joinAt 16 2 u22IndexPart8 (joinAt 18 2 u22IndexPart9 (joinAt 20 2 u22IndexPart10 (u22IndexPart11)))))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u22ok : accurate 22 u22 := ⟨by decide +kernel, u22Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v22A : Rows := eval% bits (flags 22 v22) v22.1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v22B : Rows := eval% bits (flags 22 v22) v22.2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart0 : ((v22A).drop 0).take 2 = ((bits (flags 22 v22) v22.1).drop 0).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart1 : ((v22A).drop 2).take 2 = ((bits (flags 22 v22) v22.1).drop 2).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart2 : ((v22A).drop 4).take 2 = ((bits (flags 22 v22) v22.1).drop 4).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart3 : ((v22A).drop 6).take 2 = ((bits (flags 22 v22) v22.1).drop 6).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart4 : ((v22A).drop 8).take 2 = ((bits (flags 22 v22) v22.1).drop 8).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart5 : ((v22A).drop 10).take 2 = ((bits (flags 22 v22) v22.1).drop 10).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart6 : ((v22A).drop 12).take 2 = ((bits (flags 22 v22) v22.1).drop 12).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart7 : ((v22A).drop 14).take 2 = ((bits (flags 22 v22) v22.1).drop 14).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart8 : ((v22A).drop 16).take 2 = ((bits (flags 22 v22) v22.1).drop 16).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart9 : ((v22A).drop 18).take 2 = ((bits (flags 22 v22) v22.1).drop 18).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart10 : ((v22A).drop 20).take 2 = ((bits (flags 22 v22) v22.1).drop 20).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofAPart11 : ((v22A).drop 22) = ((bits (flags 22 v22) v22.1).drop 22) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofA : v22A = bits (flags 22 v22) v22.1 :=
  joinAt 0 2 v22ProofAPart0 (joinAt 2 2 v22ProofAPart1 (joinAt 4 2 v22ProofAPart2 (joinAt 6 2 v22ProofAPart3 (joinAt 8 2 v22ProofAPart4 (joinAt 10 2 v22ProofAPart5 (joinAt 12 2 v22ProofAPart6 (joinAt 14 2 v22ProofAPart7 (joinAt 16 2 v22ProofAPart8 (joinAt 18 2 v22ProofAPart9 (joinAt 20 2 v22ProofAPart10 (v22ProofAPart11)))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart0 : ((v22B).drop 0).take 2 = ((bits (flags 22 v22) v22.2).drop 0).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart1 : ((v22B).drop 2).take 2 = ((bits (flags 22 v22) v22.2).drop 2).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart2 : ((v22B).drop 4).take 2 = ((bits (flags 22 v22) v22.2).drop 4).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart3 : ((v22B).drop 6).take 2 = ((bits (flags 22 v22) v22.2).drop 6).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart4 : ((v22B).drop 8).take 2 = ((bits (flags 22 v22) v22.2).drop 8).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart5 : ((v22B).drop 10).take 2 = ((bits (flags 22 v22) v22.2).drop 10).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart6 : ((v22B).drop 12).take 2 = ((bits (flags 22 v22) v22.2).drop 12).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart7 : ((v22B).drop 14).take 2 = ((bits (flags 22 v22) v22.2).drop 14).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart8 : ((v22B).drop 16).take 2 = ((bits (flags 22 v22) v22.2).drop 16).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart9 : ((v22B).drop 18).take 2 = ((bits (flags 22 v22) v22.2).drop 18).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart10 : ((v22B).drop 20).take 2 = ((bits (flags 22 v22) v22.2).drop 20).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart11 : ((v22B).drop 22).take 2 = ((bits (flags 22 v22) v22.2).drop 22).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart12 : ((v22B).drop 24).take 2 = ((bits (flags 22 v22) v22.2).drop 24).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart13 : ((v22B).drop 26).take 2 = ((bits (flags 22 v22) v22.2).drop 26).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart14 : ((v22B).drop 28).take 2 = ((bits (flags 22 v22) v22.2).drop 28).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofBPart15 : ((v22B).drop 30) = ((bits (flags 22 v22) v22.2).drop 30) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ProofB : v22B = bits (flags 22 v22) v22.2 :=
  joinAt 0 2 v22ProofBPart0 (joinAt 2 2 v22ProofBPart1 (joinAt 4 2 v22ProofBPart2 (joinAt 6 2 v22ProofBPart3 (joinAt 8 2 v22ProofBPart4 (joinAt 10 2 v22ProofBPart5 (joinAt 12 2 v22ProofBPart6 (joinAt 14 2 v22ProofBPart7 (joinAt 16 2 v22ProofBPart8 (joinAt 18 2 v22ProofBPart9 (joinAt 20 2 v22ProofBPart10 (joinAt 22 2 v22ProofBPart11 (joinAt 24 2 v22ProofBPart12 (joinAt 26 2 v22ProofBPart13 (joinAt 28 2 v22ProofBPart14 (v22ProofBPart15)))))))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v22t : Cell := eval% (v22A, plus v22.2 v22B 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22pair : v22t = (v22A, plus v22.2 v22B 0) := by decide +kernel
theorem v22tok : v22t = twice 22 v22 := makeDouble v22ProofA v22ProofB v22pair
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart0 : ((bits (flags 22 v22) (basis (22+1))).drop 0).take 2 = ((v22.1).drop 0).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart1 : ((bits (flags 22 v22) (basis (22+1))).drop 2).take 2 = ((v22.1).drop 2).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart2 : ((bits (flags 22 v22) (basis (22+1))).drop 4).take 2 = ((v22.1).drop 4).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart3 : ((bits (flags 22 v22) (basis (22+1))).drop 6).take 2 = ((v22.1).drop 6).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart4 : ((bits (flags 22 v22) (basis (22+1))).drop 8).take 2 = ((v22.1).drop 8).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart5 : ((bits (flags 22 v22) (basis (22+1))).drop 10).take 2 = ((v22.1).drop 10).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart6 : ((bits (flags 22 v22) (basis (22+1))).drop 12).take 2 = ((v22.1).drop 12).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart7 : ((bits (flags 22 v22) (basis (22+1))).drop 14).take 2 = ((v22.1).drop 14).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart8 : ((bits (flags 22 v22) (basis (22+1))).drop 16).take 2 = ((v22.1).drop 16).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart9 : ((bits (flags 22 v22) (basis (22+1))).drop 18).take 2 = ((v22.1).drop 18).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart10 : ((bits (flags 22 v22) (basis (22+1))).drop 20).take 2 = ((v22.1).drop 20).take 2 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22IndexPart11 : ((bits (flags 22 v22) (basis (22+1))).drop 22) = ((v22.1).drop 22) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22Index : bits (flags 22 v22) (basis (22+1)) = v22.1 :=
  joinAt 0 2 v22IndexPart0 (joinAt 2 2 v22IndexPart1 (joinAt 4 2 v22IndexPart2 (joinAt 6 2 v22IndexPart3 (joinAt 8 2 v22IndexPart4 (joinAt 10 2 v22IndexPart5 (joinAt 12 2 v22IndexPart6 (joinAt 14 2 v22IndexPart7 (joinAt 16 2 v22IndexPart8 (joinAt 18 2 v22IndexPart9 (joinAt 20 2 v22IndexPart10 (v22IndexPart11)))))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v22ok : accurate 22 v22 := ⟨by decide +kernel, v22Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def u23 : Cell := eval% combine 22 (once 22 u22) (once 22 v22)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23ck : u23 = combine 22 (once 22 u22) (once 22 v22) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def v23 : Cell := eval% combine 22 u22t v22t
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23ck : v23 = combine 22 u22t v22t := by decide +kernel
theorem hu0 : validCell 0 0 u0 := startValid _ (by decide)
theorem hv0 : validCell 0 1 v0 := startValid _ (by decide)
theorem hu1 : validCell 1 0 u1 := by
  rw [u1ck]; exact joinPiece (onePiece hu0) (onePiece hv0)
theorem hv1 : validCell 1 1 v1 := by
  rw [v1ck, u0tok, v0tok]
  exact joinPiece (twoPiece hu0 u0ok) (twoPiece hv0 v0ok)
theorem hu2 : validCell 2 0 u2 := by
  rw [u2ck]; exact joinPiece (onePiece hu1) (onePiece hv1)
theorem hv2 : validCell 2 1 v2 := by
  rw [v2ck, u1tok, v1tok]
  exact joinPiece (twoPiece hu1 u1ok) (twoPiece hv1 v1ok)
theorem hu3 : validCell 3 0 u3 := by
  rw [u3ck]; exact joinPiece (onePiece hu2) (onePiece hv2)
theorem hv3 : validCell 3 1 v3 := by
  rw [v3ck, u2tok, v2tok]
  exact joinPiece (twoPiece hu2 u2ok) (twoPiece hv2 v2ok)
theorem hu4 : validCell 4 0 u4 := by
  rw [u4ck]; exact joinPiece (onePiece hu3) (onePiece hv3)
theorem hv4 : validCell 4 1 v4 := by
  rw [v4ck, u3tok, v3tok]
  exact joinPiece (twoPiece hu3 u3ok) (twoPiece hv3 v3ok)
theorem hu5 : validCell 5 0 u5 := by
  rw [u5ck]; exact joinPiece (onePiece hu4) (onePiece hv4)
theorem hv5 : validCell 5 1 v5 := by
  rw [v5ck, u4tok, v4tok]
  exact joinPiece (twoPiece hu4 u4ok) (twoPiece hv4 v4ok)
theorem hu6 : validCell 6 0 u6 := by
  rw [u6ck]; exact joinPiece (onePiece hu5) (onePiece hv5)
theorem hv6 : validCell 6 1 v6 := by
  rw [v6ck, u5tok, v5tok]
  exact joinPiece (twoPiece hu5 u5ok) (twoPiece hv5 v5ok)
theorem hu7 : validCell 7 0 u7 := by
  rw [u7ck]; exact joinPiece (onePiece hu6) (onePiece hv6)
theorem hv7 : validCell 7 1 v7 := by
  rw [v7ck, u6tok, v6tok]
  exact joinPiece (twoPiece hu6 u6ok) (twoPiece hv6 v6ok)
theorem hu8 : validCell 8 0 u8 := by
  rw [u8ck]; exact joinPiece (onePiece hu7) (onePiece hv7)
theorem hv8 : validCell 8 1 v8 := by
  rw [v8ck, u7tok, v7tok]
  exact joinPiece (twoPiece hu7 u7ok) (twoPiece hv7 v7ok)
theorem hu9 : validCell 9 0 u9 := by
  rw [u9ck]; exact joinPiece (onePiece hu8) (onePiece hv8)
theorem hv9 : validCell 9 1 v9 := by
  rw [v9ck, u8tok, v8tok]
  exact joinPiece (twoPiece hu8 u8ok) (twoPiece hv8 v8ok)
theorem hu10 : validCell 10 0 u10 := by
  rw [u10ck]; exact joinPiece (onePiece hu9) (onePiece hv9)
theorem hv10 : validCell 10 1 v10 := by
  rw [v10ck, u9tok, v9tok]
  exact joinPiece (twoPiece hu9 u9ok) (twoPiece hv9 v9ok)
theorem hu11 : validCell 11 0 u11 := by
  rw [u11ck]; exact joinPiece (onePiece hu10) (onePiece hv10)
theorem hv11 : validCell 11 1 v11 := by
  rw [v11ck, u10tok, v10tok]
  exact joinPiece (twoPiece hu10 u10ok) (twoPiece hv10 v10ok)
theorem hu12 : validCell 12 0 u12 := by
  rw [u12ck]; exact joinPiece (onePiece hu11) (onePiece hv11)
theorem hv12 : validCell 12 1 v12 := by
  rw [v12ck, u11tok, v11tok]
  exact joinPiece (twoPiece hu11 u11ok) (twoPiece hv11 v11ok)
theorem hu13 : validCell 13 0 u13 := by
  rw [u13ck]; exact joinPiece (onePiece hu12) (onePiece hv12)
theorem hv13 : validCell 13 1 v13 := by
  rw [v13ck, u12tok, v12tok]
  exact joinPiece (twoPiece hu12 u12ok) (twoPiece hv12 v12ok)
theorem hu14 : validCell 14 0 u14 := by
  rw [u14ck]; exact joinPiece (onePiece hu13) (onePiece hv13)
theorem hv14 : validCell 14 1 v14 := by
  rw [v14ck, u13tok, v13tok]
  exact joinPiece (twoPiece hu13 u13ok) (twoPiece hv13 v13ok)
theorem hu15 : validCell 15 0 u15 := by
  rw [u15ck]; exact joinPiece (onePiece hu14) (onePiece hv14)
theorem hv15 : validCell 15 1 v15 := by
  rw [v15ck, u14tok, v14tok]
  exact joinPiece (twoPiece hu14 u14ok) (twoPiece hv14 v14ok)
theorem hu16 : validCell 16 0 u16 := by
  rw [u16ck]; exact joinPiece (onePiece hu15) (onePiece hv15)
theorem hv16 : validCell 16 1 v16 := by
  rw [v16ck, u15tok, v15tok]
  exact joinPiece (twoPiece hu15 u15ok) (twoPiece hv15 v15ok)
theorem hu17 : validCell 17 0 u17 := by
  rw [u17ck]; exact joinPiece (onePiece hu16) (onePiece hv16)
theorem hv17 : validCell 17 1 v17 := by
  rw [v17ck, u16tok, v16tok]
  exact joinPiece (twoPiece hu16 u16ok) (twoPiece hv16 v16ok)
theorem hu18 : validCell 18 0 u18 := by
  rw [u18ck]; exact joinPiece (onePiece hu17) (onePiece hv17)
theorem hv18 : validCell 18 1 v18 := by
  rw [v18ck, u17tok, v17tok]
  exact joinPiece (twoPiece hu17 u17ok) (twoPiece hv17 v17ok)
theorem hu19 : validCell 19 0 u19 := by
  rw [u19ck]; exact joinPiece (onePiece hu18) (onePiece hv18)
theorem hv19 : validCell 19 1 v19 := by
  rw [v19ck, u18tok, v18tok]
  exact joinPiece (twoPiece hu18 u18ok) (twoPiece hv18 v18ok)
theorem hu20 : validCell 20 0 u20 := by
  rw [u20ck]; exact joinPiece (onePiece hu19) (onePiece hv19)
theorem hv20 : validCell 20 1 v20 := by
  rw [v20ck, u19tok, v19tok]
  exact joinPiece (twoPiece hu19 u19ok) (twoPiece hv19 v19ok)
theorem hu21 : validCell 21 0 u21 := by
  rw [u21ck]; exact joinPiece (onePiece hu20) (onePiece hv20)
theorem hv21 : validCell 21 1 v21 := by
  rw [v21ck, u20tok, v20tok]
  exact joinPiece (twoPiece hu20 u20ok) (twoPiece hv20 v20ok)
theorem hu22 : validCell 22 0 u22 := by
  rw [u22ck]; exact joinPiece (onePiece hu21) (onePiece hv21)
theorem hv22 : validCell 22 1 v22 := by
  rw [v22ck, u21tok, v21tok]
  exact joinPiece (twoPiece hu21 u21ok) (twoPiece hv21 v21ok)
theorem hu23 : validCell 23 0 u23 := by
  rw [u23ck]; exact joinPiece (onePiece hu22) (onePiece hv22)
theorem hv23 : validCell 23 1 v23 := by
  rw [v23ck, u22tok, v22tok]
  exact joinPiece (twoPiece hu22 u22ok) (twoPiece hv22 v22ok)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart0 : ((bits (flags 23 u23) (basis (23+1))).drop 0).take 1 = ((u23.1).drop 0).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart1 : ((bits (flags 23 u23) (basis (23+1))).drop 1).take 1 = ((u23.1).drop 1).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart2 : ((bits (flags 23 u23) (basis (23+1))).drop 2).take 1 = ((u23.1).drop 2).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart3 : ((bits (flags 23 u23) (basis (23+1))).drop 3).take 1 = ((u23.1).drop 3).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart4 : ((bits (flags 23 u23) (basis (23+1))).drop 4).take 1 = ((u23.1).drop 4).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart5 : ((bits (flags 23 u23) (basis (23+1))).drop 5).take 1 = ((u23.1).drop 5).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart6 : ((bits (flags 23 u23) (basis (23+1))).drop 6).take 1 = ((u23.1).drop 6).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart7 : ((bits (flags 23 u23) (basis (23+1))).drop 7).take 1 = ((u23.1).drop 7).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart8 : ((bits (flags 23 u23) (basis (23+1))).drop 8).take 1 = ((u23.1).drop 8).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart9 : ((bits (flags 23 u23) (basis (23+1))).drop 9).take 1 = ((u23.1).drop 9).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart10 : ((bits (flags 23 u23) (basis (23+1))).drop 10).take 1 = ((u23.1).drop 10).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart11 : ((bits (flags 23 u23) (basis (23+1))).drop 11).take 1 = ((u23.1).drop 11).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart12 : ((bits (flags 23 u23) (basis (23+1))).drop 12).take 1 = ((u23.1).drop 12).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart13 : ((bits (flags 23 u23) (basis (23+1))).drop 13).take 1 = ((u23.1).drop 13).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart14 : ((bits (flags 23 u23) (basis (23+1))).drop 14).take 1 = ((u23.1).drop 14).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart15 : ((bits (flags 23 u23) (basis (23+1))).drop 15).take 1 = ((u23.1).drop 15).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart16 : ((bits (flags 23 u23) (basis (23+1))).drop 16).take 1 = ((u23.1).drop 16).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart17 : ((bits (flags 23 u23) (basis (23+1))).drop 17).take 1 = ((u23.1).drop 17).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart18 : ((bits (flags 23 u23) (basis (23+1))).drop 18).take 1 = ((u23.1).drop 18).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart19 : ((bits (flags 23 u23) (basis (23+1))).drop 19).take 1 = ((u23.1).drop 19).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart20 : ((bits (flags 23 u23) (basis (23+1))).drop 20).take 1 = ((u23.1).drop 20).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart21 : ((bits (flags 23 u23) (basis (23+1))).drop 21).take 1 = ((u23.1).drop 21).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart22 : ((bits (flags 23 u23) (basis (23+1))).drop 22).take 1 = ((u23.1).drop 22).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23IndexPart23 : ((bits (flags 23 u23) (basis (23+1))).drop 23) = ((u23.1).drop 23) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23Index : bits (flags 23 u23) (basis (23+1)) = u23.1 :=
  joinAt 0 1 u23IndexPart0 (joinAt 1 1 u23IndexPart1 (joinAt 2 1 u23IndexPart2 (joinAt 3 1 u23IndexPart3 (joinAt 4 1 u23IndexPart4 (joinAt 5 1 u23IndexPart5 (joinAt 6 1 u23IndexPart6 (joinAt 7 1 u23IndexPart7 (joinAt 8 1 u23IndexPart8 (joinAt 9 1 u23IndexPart9 (joinAt 10 1 u23IndexPart10 (joinAt 11 1 u23IndexPart11 (joinAt 12 1 u23IndexPart12 (joinAt 13 1 u23IndexPart13 (joinAt 14 1 u23IndexPart14 (joinAt 15 1 u23IndexPart15 (joinAt 16 1 u23IndexPart16 (joinAt 17 1 u23IndexPart17 (joinAt 18 1 u23IndexPart18 (joinAt 19 1 u23IndexPart19 (joinAt 20 1 u23IndexPart20 (joinAt 21 1 u23IndexPart21 (joinAt 22 1 u23IndexPart22 (u23IndexPart23)))))))))))))))))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u23ok : accurate 23 u23 := ⟨by decide +kernel, u23Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart0 : ((bits (flags 23 v23) (basis (23+1))).drop 0).take 1 = ((v23.1).drop 0).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart1 : ((bits (flags 23 v23) (basis (23+1))).drop 1).take 1 = ((v23.1).drop 1).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart2 : ((bits (flags 23 v23) (basis (23+1))).drop 2).take 1 = ((v23.1).drop 2).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart3 : ((bits (flags 23 v23) (basis (23+1))).drop 3).take 1 = ((v23.1).drop 3).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart4 : ((bits (flags 23 v23) (basis (23+1))).drop 4).take 1 = ((v23.1).drop 4).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart5 : ((bits (flags 23 v23) (basis (23+1))).drop 5).take 1 = ((v23.1).drop 5).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart6 : ((bits (flags 23 v23) (basis (23+1))).drop 6).take 1 = ((v23.1).drop 6).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart7 : ((bits (flags 23 v23) (basis (23+1))).drop 7).take 1 = ((v23.1).drop 7).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart8 : ((bits (flags 23 v23) (basis (23+1))).drop 8).take 1 = ((v23.1).drop 8).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart9 : ((bits (flags 23 v23) (basis (23+1))).drop 9).take 1 = ((v23.1).drop 9).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart10 : ((bits (flags 23 v23) (basis (23+1))).drop 10).take 1 = ((v23.1).drop 10).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart11 : ((bits (flags 23 v23) (basis (23+1))).drop 11).take 1 = ((v23.1).drop 11).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart12 : ((bits (flags 23 v23) (basis (23+1))).drop 12).take 1 = ((v23.1).drop 12).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart13 : ((bits (flags 23 v23) (basis (23+1))).drop 13).take 1 = ((v23.1).drop 13).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart14 : ((bits (flags 23 v23) (basis (23+1))).drop 14).take 1 = ((v23.1).drop 14).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart15 : ((bits (flags 23 v23) (basis (23+1))).drop 15).take 1 = ((v23.1).drop 15).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart16 : ((bits (flags 23 v23) (basis (23+1))).drop 16).take 1 = ((v23.1).drop 16).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart17 : ((bits (flags 23 v23) (basis (23+1))).drop 17).take 1 = ((v23.1).drop 17).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart18 : ((bits (flags 23 v23) (basis (23+1))).drop 18).take 1 = ((v23.1).drop 18).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart19 : ((bits (flags 23 v23) (basis (23+1))).drop 19).take 1 = ((v23.1).drop 19).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart20 : ((bits (flags 23 v23) (basis (23+1))).drop 20).take 1 = ((v23.1).drop 20).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart21 : ((bits (flags 23 v23) (basis (23+1))).drop 21).take 1 = ((v23.1).drop 21).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart22 : ((bits (flags 23 v23) (basis (23+1))).drop 22).take 1 = ((v23.1).drop 22).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23IndexPart23 : ((bits (flags 23 v23) (basis (23+1))).drop 23) = ((v23.1).drop 23) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23Index : bits (flags 23 v23) (basis (23+1)) = v23.1 :=
  joinAt 0 1 v23IndexPart0 (joinAt 1 1 v23IndexPart1 (joinAt 2 1 v23IndexPart2 (joinAt 3 1 v23IndexPart3 (joinAt 4 1 v23IndexPart4 (joinAt 5 1 v23IndexPart5 (joinAt 6 1 v23IndexPart6 (joinAt 7 1 v23IndexPart7 (joinAt 8 1 v23IndexPart8 (joinAt 9 1 v23IndexPart9 (joinAt 10 1 v23IndexPart10 (joinAt 11 1 v23IndexPart11 (joinAt 12 1 v23IndexPart12 (joinAt 13 1 v23IndexPart13 (joinAt 14 1 v23IndexPart14 (joinAt 15 1 v23IndexPart15 (joinAt 16 1 v23IndexPart16 (joinAt 17 1 v23IndexPart17 (joinAt 18 1 v23IndexPart18 (joinAt 19 1 v23IndexPart19 (joinAt 20 1 v23IndexPart20 (joinAt 21 1 v23IndexPart21 (joinAt 22 1 v23IndexPart22 (v23IndexPart23)))))))))))))))))))))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem v23ok : accurate 23 v23 := ⟨by decide +kernel, v23Index⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def pLeft : Rows := eval% search 23 u23 v23 32 (List.replicate 33 0)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def qRight : Rows := eval% mid 23 v23 pLeft
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def pRight : Rows := eval% clip 23 (ask 23 v23 qRight)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def qLeft : Rows := eval% mid 23 u23 pRight
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def valA : Rows := eval% bits (flags 23 u23) qLeft
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart0 : ((valA).drop 0).take 1 = ((bits (flags 23 u23) qLeft).drop 0).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart1 : ((valA).drop 1).take 1 = ((bits (flags 23 u23) qLeft).drop 1).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart2 : ((valA).drop 2).take 1 = ((bits (flags 23 u23) qLeft).drop 2).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart3 : ((valA).drop 3).take 1 = ((bits (flags 23 u23) qLeft).drop 3).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart4 : ((valA).drop 4).take 1 = ((bits (flags 23 u23) qLeft).drop 4).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart5 : ((valA).drop 5).take 1 = ((bits (flags 23 u23) qLeft).drop 5).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart6 : ((valA).drop 6).take 1 = ((bits (flags 23 u23) qLeft).drop 6).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart7 : ((valA).drop 7).take 1 = ((bits (flags 23 u23) qLeft).drop 7).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart8 : ((valA).drop 8).take 1 = ((bits (flags 23 u23) qLeft).drop 8).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart9 : ((valA).drop 9).take 1 = ((bits (flags 23 u23) qLeft).drop 9).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart10 : ((valA).drop 10).take 1 = ((bits (flags 23 u23) qLeft).drop 10).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart11 : ((valA).drop 11).take 1 = ((bits (flags 23 u23) qLeft).drop 11).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart12 : ((valA).drop 12).take 1 = ((bits (flags 23 u23) qLeft).drop 12).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart13 : ((valA).drop 13).take 1 = ((bits (flags 23 u23) qLeft).drop 13).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart14 : ((valA).drop 14).take 1 = ((bits (flags 23 u23) qLeft).drop 14).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart15 : ((valA).drop 15).take 1 = ((bits (flags 23 u23) qLeft).drop 15).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart16 : ((valA).drop 16).take 1 = ((bits (flags 23 u23) qLeft).drop 16).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart17 : ((valA).drop 17).take 1 = ((bits (flags 23 u23) qLeft).drop 17).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart18 : ((valA).drop 18).take 1 = ((bits (flags 23 u23) qLeft).drop 18).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart19 : ((valA).drop 19).take 1 = ((bits (flags 23 u23) qLeft).drop 19).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart20 : ((valA).drop 20).take 1 = ((bits (flags 23 u23) qLeft).drop 20).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart21 : ((valA).drop 21).take 1 = ((bits (flags 23 u23) qLeft).drop 21).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart22 : ((valA).drop 22).take 1 = ((bits (flags 23 u23) qLeft).drop 22).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart23 : ((valA).drop 23).take 1 = ((bits (flags 23 u23) qLeft).drop 23).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart24 : ((valA).drop 24).take 1 = ((bits (flags 23 u23) qLeft).drop 24).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart25 : ((valA).drop 25).take 1 = ((bits (flags 23 u23) qLeft).drop 25).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart26 : ((valA).drop 26).take 1 = ((bits (flags 23 u23) qLeft).drop 26).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart27 : ((valA).drop 27).take 1 = ((bits (flags 23 u23) qLeft).drop 27).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart28 : ((valA).drop 28).take 1 = ((bits (flags 23 u23) qLeft).drop 28).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart29 : ((valA).drop 29).take 1 = ((bits (flags 23 u23) qLeft).drop 29).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart30 : ((valA).drop 30).take 1 = ((bits (flags 23 u23) qLeft).drop 30).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart31 : ((valA).drop 31).take 1 = ((bits (flags 23 u23) qLeft).drop 31).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAPart32 : ((valA).drop 32) = ((bits (flags 23 u23) qLeft).drop 32) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkA : valA = bits (flags 23 u23) qLeft :=
  joinAt 0 1 checkAPart0 (joinAt 1 1 checkAPart1 (joinAt 2 1 checkAPart2 (joinAt 3 1 checkAPart3 (joinAt 4 1 checkAPart4 (joinAt 5 1 checkAPart5 (joinAt 6 1 checkAPart6 (joinAt 7 1 checkAPart7 (joinAt 8 1 checkAPart8 (joinAt 9 1 checkAPart9 (joinAt 10 1 checkAPart10 (joinAt 11 1 checkAPart11 (joinAt 12 1 checkAPart12 (joinAt 13 1 checkAPart13 (joinAt 14 1 checkAPart14 (joinAt 15 1 checkAPart15 (joinAt 16 1 checkAPart16 (joinAt 17 1 checkAPart17 (joinAt 18 1 checkAPart18 (joinAt 19 1 checkAPart19 (joinAt 20 1 checkAPart20 (joinAt 21 1 checkAPart21 (joinAt 22 1 checkAPart22 (joinAt 23 1 checkAPart23 (joinAt 24 1 checkAPart24 (joinAt 25 1 checkAPart25 (joinAt 26 1 checkAPart26 (joinAt 27 1 checkAPart27 (joinAt 28 1 checkAPart28 (joinAt 29 1 checkAPart29 (joinAt 30 1 checkAPart30 (joinAt 31 1 checkAPart31 (checkAPart32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedA : verify 23 u23 pLeft qLeft := makeCheck checkA (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def valB : Rows := eval% bits (flags 23 u23) pRight
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart0 : ((valB).drop 0).take 1 = ((bits (flags 23 u23) pRight).drop 0).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart1 : ((valB).drop 1).take 1 = ((bits (flags 23 u23) pRight).drop 1).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart2 : ((valB).drop 2).take 1 = ((bits (flags 23 u23) pRight).drop 2).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart3 : ((valB).drop 3).take 1 = ((bits (flags 23 u23) pRight).drop 3).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart4 : ((valB).drop 4).take 1 = ((bits (flags 23 u23) pRight).drop 4).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart5 : ((valB).drop 5).take 1 = ((bits (flags 23 u23) pRight).drop 5).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart6 : ((valB).drop 6).take 1 = ((bits (flags 23 u23) pRight).drop 6).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart7 : ((valB).drop 7).take 1 = ((bits (flags 23 u23) pRight).drop 7).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart8 : ((valB).drop 8).take 1 = ((bits (flags 23 u23) pRight).drop 8).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart9 : ((valB).drop 9).take 1 = ((bits (flags 23 u23) pRight).drop 9).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart10 : ((valB).drop 10).take 1 = ((bits (flags 23 u23) pRight).drop 10).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart11 : ((valB).drop 11).take 1 = ((bits (flags 23 u23) pRight).drop 11).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart12 : ((valB).drop 12).take 1 = ((bits (flags 23 u23) pRight).drop 12).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart13 : ((valB).drop 13).take 1 = ((bits (flags 23 u23) pRight).drop 13).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart14 : ((valB).drop 14).take 1 = ((bits (flags 23 u23) pRight).drop 14).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart15 : ((valB).drop 15).take 1 = ((bits (flags 23 u23) pRight).drop 15).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart16 : ((valB).drop 16).take 1 = ((bits (flags 23 u23) pRight).drop 16).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart17 : ((valB).drop 17).take 1 = ((bits (flags 23 u23) pRight).drop 17).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart18 : ((valB).drop 18).take 1 = ((bits (flags 23 u23) pRight).drop 18).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart19 : ((valB).drop 19).take 1 = ((bits (flags 23 u23) pRight).drop 19).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart20 : ((valB).drop 20).take 1 = ((bits (flags 23 u23) pRight).drop 20).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart21 : ((valB).drop 21).take 1 = ((bits (flags 23 u23) pRight).drop 21).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart22 : ((valB).drop 22).take 1 = ((bits (flags 23 u23) pRight).drop 22).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart23 : ((valB).drop 23).take 1 = ((bits (flags 23 u23) pRight).drop 23).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart24 : ((valB).drop 24).take 1 = ((bits (flags 23 u23) pRight).drop 24).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart25 : ((valB).drop 25).take 1 = ((bits (flags 23 u23) pRight).drop 25).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart26 : ((valB).drop 26).take 1 = ((bits (flags 23 u23) pRight).drop 26).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart27 : ((valB).drop 27).take 1 = ((bits (flags 23 u23) pRight).drop 27).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart28 : ((valB).drop 28).take 1 = ((bits (flags 23 u23) pRight).drop 28).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart29 : ((valB).drop 29).take 1 = ((bits (flags 23 u23) pRight).drop 29).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart30 : ((valB).drop 30).take 1 = ((bits (flags 23 u23) pRight).drop 30).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart31 : ((valB).drop 31).take 1 = ((bits (flags 23 u23) pRight).drop 31).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBPart32 : ((valB).drop 32) = ((bits (flags 23 u23) pRight).drop 32) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkB : valB = bits (flags 23 u23) pRight :=
  joinAt 0 1 checkBPart0 (joinAt 1 1 checkBPart1 (joinAt 2 1 checkBPart2 (joinAt 3 1 checkBPart3 (joinAt 4 1 checkBPart4 (joinAt 5 1 checkBPart5 (joinAt 6 1 checkBPart6 (joinAt 7 1 checkBPart7 (joinAt 8 1 checkBPart8 (joinAt 9 1 checkBPart9 (joinAt 10 1 checkBPart10 (joinAt 11 1 checkBPart11 (joinAt 12 1 checkBPart12 (joinAt 13 1 checkBPart13 (joinAt 14 1 checkBPart14 (joinAt 15 1 checkBPart15 (joinAt 16 1 checkBPart16 (joinAt 17 1 checkBPart17 (joinAt 18 1 checkBPart18 (joinAt 19 1 checkBPart19 (joinAt 20 1 checkBPart20 (joinAt 21 1 checkBPart21 (joinAt 22 1 checkBPart22 (joinAt 23 1 checkBPart23 (joinAt 24 1 checkBPart24 (joinAt 25 1 checkBPart25 (joinAt 26 1 checkBPart26 (joinAt 27 1 checkBPart27 (joinAt 28 1 checkBPart28 (joinAt 29 1 checkBPart29 (joinAt 30 1 checkBPart30 (joinAt 31 1 checkBPart31 (checkBPart32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedB : verify 23 u23 qLeft pRight := makeCheck checkB (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def valC : Rows := eval% bits (flags 23 v23) qRight
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart0 : ((valC).drop 0).take 1 = ((bits (flags 23 v23) qRight).drop 0).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart1 : ((valC).drop 1).take 1 = ((bits (flags 23 v23) qRight).drop 1).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart2 : ((valC).drop 2).take 1 = ((bits (flags 23 v23) qRight).drop 2).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart3 : ((valC).drop 3).take 1 = ((bits (flags 23 v23) qRight).drop 3).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart4 : ((valC).drop 4).take 1 = ((bits (flags 23 v23) qRight).drop 4).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart5 : ((valC).drop 5).take 1 = ((bits (flags 23 v23) qRight).drop 5).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart6 : ((valC).drop 6).take 1 = ((bits (flags 23 v23) qRight).drop 6).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart7 : ((valC).drop 7).take 1 = ((bits (flags 23 v23) qRight).drop 7).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart8 : ((valC).drop 8).take 1 = ((bits (flags 23 v23) qRight).drop 8).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart9 : ((valC).drop 9).take 1 = ((bits (flags 23 v23) qRight).drop 9).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart10 : ((valC).drop 10).take 1 = ((bits (flags 23 v23) qRight).drop 10).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart11 : ((valC).drop 11).take 1 = ((bits (flags 23 v23) qRight).drop 11).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart12 : ((valC).drop 12).take 1 = ((bits (flags 23 v23) qRight).drop 12).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart13 : ((valC).drop 13).take 1 = ((bits (flags 23 v23) qRight).drop 13).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart14 : ((valC).drop 14).take 1 = ((bits (flags 23 v23) qRight).drop 14).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart15 : ((valC).drop 15).take 1 = ((bits (flags 23 v23) qRight).drop 15).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart16 : ((valC).drop 16).take 1 = ((bits (flags 23 v23) qRight).drop 16).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart17 : ((valC).drop 17).take 1 = ((bits (flags 23 v23) qRight).drop 17).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart18 : ((valC).drop 18).take 1 = ((bits (flags 23 v23) qRight).drop 18).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart19 : ((valC).drop 19).take 1 = ((bits (flags 23 v23) qRight).drop 19).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart20 : ((valC).drop 20).take 1 = ((bits (flags 23 v23) qRight).drop 20).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart21 : ((valC).drop 21).take 1 = ((bits (flags 23 v23) qRight).drop 21).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart22 : ((valC).drop 22).take 1 = ((bits (flags 23 v23) qRight).drop 22).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart23 : ((valC).drop 23).take 1 = ((bits (flags 23 v23) qRight).drop 23).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart24 : ((valC).drop 24).take 1 = ((bits (flags 23 v23) qRight).drop 24).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart25 : ((valC).drop 25).take 1 = ((bits (flags 23 v23) qRight).drop 25).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart26 : ((valC).drop 26).take 1 = ((bits (flags 23 v23) qRight).drop 26).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart27 : ((valC).drop 27).take 1 = ((bits (flags 23 v23) qRight).drop 27).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart28 : ((valC).drop 28).take 1 = ((bits (flags 23 v23) qRight).drop 28).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart29 : ((valC).drop 29).take 1 = ((bits (flags 23 v23) qRight).drop 29).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart30 : ((valC).drop 30).take 1 = ((bits (flags 23 v23) qRight).drop 30).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart31 : ((valC).drop 31).take 1 = ((bits (flags 23 v23) qRight).drop 31).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkCPart32 : ((valC).drop 32) = ((bits (flags 23 v23) qRight).drop 32) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkC : valC = bits (flags 23 v23) qRight :=
  joinAt 0 1 checkCPart0 (joinAt 1 1 checkCPart1 (joinAt 2 1 checkCPart2 (joinAt 3 1 checkCPart3 (joinAt 4 1 checkCPart4 (joinAt 5 1 checkCPart5 (joinAt 6 1 checkCPart6 (joinAt 7 1 checkCPart7 (joinAt 8 1 checkCPart8 (joinAt 9 1 checkCPart9 (joinAt 10 1 checkCPart10 (joinAt 11 1 checkCPart11 (joinAt 12 1 checkCPart12 (joinAt 13 1 checkCPart13 (joinAt 14 1 checkCPart14 (joinAt 15 1 checkCPart15 (joinAt 16 1 checkCPart16 (joinAt 17 1 checkCPart17 (joinAt 18 1 checkCPart18 (joinAt 19 1 checkCPart19 (joinAt 20 1 checkCPart20 (joinAt 21 1 checkCPart21 (joinAt 22 1 checkCPart22 (joinAt 23 1 checkCPart23 (joinAt 24 1 checkCPart24 (joinAt 25 1 checkCPart25 (joinAt 26 1 checkCPart26 (joinAt 27 1 checkCPart27 (joinAt 28 1 checkCPart28 (joinAt 29 1 checkCPart29 (joinAt 30 1 checkCPart30 (joinAt 31 1 checkCPart31 (checkCPart32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedC : verify 23 v23 pRight qRight := makeCheck checkC (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def valD : Rows := eval% bits (flags 23 v23) pLeft
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart0 : ((valD).drop 0).take 1 = ((bits (flags 23 v23) pLeft).drop 0).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart1 : ((valD).drop 1).take 1 = ((bits (flags 23 v23) pLeft).drop 1).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart2 : ((valD).drop 2).take 1 = ((bits (flags 23 v23) pLeft).drop 2).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart3 : ((valD).drop 3).take 1 = ((bits (flags 23 v23) pLeft).drop 3).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart4 : ((valD).drop 4).take 1 = ((bits (flags 23 v23) pLeft).drop 4).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart5 : ((valD).drop 5).take 1 = ((bits (flags 23 v23) pLeft).drop 5).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart6 : ((valD).drop 6).take 1 = ((bits (flags 23 v23) pLeft).drop 6).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart7 : ((valD).drop 7).take 1 = ((bits (flags 23 v23) pLeft).drop 7).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart8 : ((valD).drop 8).take 1 = ((bits (flags 23 v23) pLeft).drop 8).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart9 : ((valD).drop 9).take 1 = ((bits (flags 23 v23) pLeft).drop 9).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart10 : ((valD).drop 10).take 1 = ((bits (flags 23 v23) pLeft).drop 10).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart11 : ((valD).drop 11).take 1 = ((bits (flags 23 v23) pLeft).drop 11).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart12 : ((valD).drop 12).take 1 = ((bits (flags 23 v23) pLeft).drop 12).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart13 : ((valD).drop 13).take 1 = ((bits (flags 23 v23) pLeft).drop 13).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart14 : ((valD).drop 14).take 1 = ((bits (flags 23 v23) pLeft).drop 14).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart15 : ((valD).drop 15).take 1 = ((bits (flags 23 v23) pLeft).drop 15).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart16 : ((valD).drop 16).take 1 = ((bits (flags 23 v23) pLeft).drop 16).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart17 : ((valD).drop 17).take 1 = ((bits (flags 23 v23) pLeft).drop 17).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart18 : ((valD).drop 18).take 1 = ((bits (flags 23 v23) pLeft).drop 18).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart19 : ((valD).drop 19).take 1 = ((bits (flags 23 v23) pLeft).drop 19).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart20 : ((valD).drop 20).take 1 = ((bits (flags 23 v23) pLeft).drop 20).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart21 : ((valD).drop 21).take 1 = ((bits (flags 23 v23) pLeft).drop 21).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart22 : ((valD).drop 22).take 1 = ((bits (flags 23 v23) pLeft).drop 22).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart23 : ((valD).drop 23).take 1 = ((bits (flags 23 v23) pLeft).drop 23).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart24 : ((valD).drop 24).take 1 = ((bits (flags 23 v23) pLeft).drop 24).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart25 : ((valD).drop 25).take 1 = ((bits (flags 23 v23) pLeft).drop 25).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart26 : ((valD).drop 26).take 1 = ((bits (flags 23 v23) pLeft).drop 26).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart27 : ((valD).drop 27).take 1 = ((bits (flags 23 v23) pLeft).drop 27).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart28 : ((valD).drop 28).take 1 = ((bits (flags 23 v23) pLeft).drop 28).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart29 : ((valD).drop 29).take 1 = ((bits (flags 23 v23) pLeft).drop 29).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart30 : ((valD).drop 30).take 1 = ((bits (flags 23 v23) pLeft).drop 30).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart31 : ((valD).drop 31).take 1 = ((bits (flags 23 v23) pLeft).drop 31).take 1 := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkDPart32 : ((valD).drop 32) = ((bits (flags 23 v23) pLeft).drop 32) := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkD : valD = bits (flags 23 v23) pLeft :=
  joinAt 0 1 checkDPart0 (joinAt 1 1 checkDPart1 (joinAt 2 1 checkDPart2 (joinAt 3 1 checkDPart3 (joinAt 4 1 checkDPart4 (joinAt 5 1 checkDPart5 (joinAt 6 1 checkDPart6 (joinAt 7 1 checkDPart7 (joinAt 8 1 checkDPart8 (joinAt 9 1 checkDPart9 (joinAt 10 1 checkDPart10 (joinAt 11 1 checkDPart11 (joinAt 12 1 checkDPart12 (joinAt 13 1 checkDPart13 (joinAt 14 1 checkDPart14 (joinAt 15 1 checkDPart15 (joinAt 16 1 checkDPart16 (joinAt 17 1 checkDPart17 (joinAt 18 1 checkDPart18 (joinAt 19 1 checkDPart19 (joinAt 20 1 checkDPart20 (joinAt 21 1 checkDPart21 (joinAt 22 1 checkDPart22 (joinAt 23 1 checkDPart23 (joinAt 24 1 checkDPart24 (joinAt 25 1 checkDPart25 (joinAt 26 1 checkDPart26 (joinAt 27 1 checkDPart27 (joinAt 28 1 checkDPart28 (joinAt 29 1 checkDPart29 (joinAt 30 1 checkDPart30 (joinAt 31 1 checkDPart31 (checkDPart32))))))))))))))))))))))))))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedD : verify 23 v23 qRight pLeft := makeCheck checkD (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem belowLeft : below 23 pRight qLeft := by unfold below; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem belowRight : below 23 pLeft qRight := by unfold below; decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finiteProof : Feasible 24 :=
  certificate hu23 hv23 u23ok v23ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    checkedA checkedB belowLeft checkedC checkedD belowRight

end SignBound

namespace SignBound

open OeisA2
open scoped BigOperators

-- The run expansion and prefix lemmas through `rle_seq_eq_seq_L` are adapted from the following proof.
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d3a34c3650b511e01da7f62c48ea824b374ef22/proofs/OeisA2.density_one.R2.H2.R1.H1.lean

/-- Run-length expansion operator on words over `{1, 2}`. -/
def rle : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, c :: w => List.replicate c (p + 1) ++ rle (1 - p) w

@[simp] lemma rle_nil (p : ℕ) : rle p [] = [] := rfl
@[simp] lemma rle_cons (p c : ℕ) (w : List ℕ) :
    rle p (c :: w) = List.replicate c (p + 1) ++ rle (1 - p) w := rfl

lemma rle_append (p : ℕ) (hp : p ≤ 1) (w₁ w₂ : List ℕ) :
    rle p (w₁ ++ w₂) = rle p w₁ ++ rle ((p + w₁.length) % 2) w₂ := by
  induction w₁ generalizing p with
  | nil =>
    simp only [List.nil_append, rle_nil, List.length_nil, add_zero, Nat.mod_eq_of_lt (by omega : p < 2)]
  | cons c w₁ ih =>
    simp only [List.cons_append, rle_cons, List.length_cons, List.append_assoc]
    congr 1
    rw [ih (1 - p) (by omega)]
    congr 2
    omega

lemma rle_length (p : ℕ) (w : List ℕ) : (rle p w).length = w.sum := by
  induction w generalizing p with
  | nil => simp
  | cons c w ih => simp [ih]

/-- The prefix `[a 1, a 2, ..., a m]` of positive-indexed Kolakoski digits. -/
def seq (m : ℕ) : List ℕ :=
  (List.range m).map (fun j => a (j + 1))

@[simp] lemma seq_length (m : ℕ) : (seq m).length = m := by simp [seq]

lemma seq_succ (m : ℕ) : seq (m + 1) = seq m ++ [a (m + 1)] := by
  simp [seq, List.range_succ]

lemma seq_mem_one_or_two (m x : ℕ) (hx : x ∈ seq m) : x = 1 ∨ x = 2 := by
  simp only [seq, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨j, _, rfl⟩
  exact a_one_or_two (by omega)

lemma wordPrefix_prefix_succ (n : ℕ) : wordPrefix n <+: wordPrefix (n + 1) :=
  ⟨_, rfl⟩

lemma wordPrefix_prefix_of_le {n m : ℕ} (h : n ≤ m) : wordPrefix n <+: wordPrefix m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (wordPrefix_prefix_succ _)

lemma wordPrefix_getD_eq_a {n k : ℕ} (hk : k < (wordPrefix n).length) :
    (wordPrefix n).getD k 0 = a (k + 1) := by
  rw [a]
  by_cases h : n ≤ k
  · have hp := wordPrefix_prefix_of_le h
    rw [List.getD_eq_getElem _ _ hk]
    have hk' : k < (wordPrefix k).length := lt_of_lt_of_le hk hp.length_le
    rw [List.getD_eq_getElem _ _ hk']
    exact (List.IsPrefix.getElem hp hk)
  · have hp := wordPrefix_prefix_of_le (le_of_not_ge h)
    have hk' : k < (wordPrefix k).length := by have := prefix_length k; omega
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
    exact (List.IsPrefix.getElem hp hk').symm

lemma a_eq_getD_of_lt {n k : ℕ} (hk : k < (wordPrefix n).length) :
    a (k + 1) = (wordPrefix n).getD k 0 := (wordPrefix_getD_eq_a hk).symm

lemma wordPrefix_eq_rle_seq (n : ℕ) : wordPrefix n = rle 0 (seq (n + 2)) := by
  induction n with
  | zero =>
    have h1 : a 1 = 1 := a_1
    have h2 : a 2 = 2 := a_2
    simp [wordPrefix, seq, List.range_succ, h1, h2, rle]
  | succ n ih =>
    have hlen : n + 2 < (wordPrefix n).length := cursor_lt_prefix_length n
    have ha3 : a (n + 3) = (wordPrefix n).getD (n + 2) 0 := a_eq_getD_of_lt hlen
    have hrun : (if (wordPrefix n).getD (n + 2) 1 = 2 then 2 else 1) = a (n + 3) := by
      have hg : (wordPrefix n).getD (n + 2) 1 = (wordPrefix n).getD (n + 2) 0 := by
        rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
      rw [hg, ← ha3]
      rcases a_one_or_two (by omega : 0 < n + 3) with h | h <;> simp [h]
    have hsym : (if n % 2 = 0 then 1 else 2) = n % 2 + 1 := by
      by_cases h : n % 2 = 0
      · simp [h]
      · simp [h]; omega
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, seq_succ, rle_append 0 (by omega), seq_length,
      show (0 + (n + 2)) % 2 = n % 2 by omega, rle_cons, rle_nil, List.append_nil, ← ih]
    simp only [wordPrefix, hrun, hsym]

/-- `seq m` is a prefix of `wordPrefix n` whenever `m ≤ (wordPrefix n).length`. -/
lemma seq_prefix_wordPrefix {m n : ℕ} (hm : m ≤ (wordPrefix n).length) :
    seq m <+: wordPrefix n := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp only [seq, List.getElem_map, List.getElem_range, List.getElem_take]
    have hi : i < (wordPrefix n).length := by simp at h1; omega
    rw [a_eq_getD_of_lt hi, List.getD_eq_getElem _ _ hi]

/-- The length of the 1-step expansion of `seq m`. -/
def L (m : ℕ) : ℕ := (seq m).sum

lemma rle_seq_eq_seq_L (m : ℕ) : rle 0 (seq m) = seq (L m) := by
  have hp : rle 0 (seq m) <+: wordPrefix m := by
    have := wordPrefix_eq_rle_seq m
    rw [this]
    have hpre : seq m <+: seq (m + 2) := by
      simp [seq, List.range_succ, List.append_assoc]
    rcases hpre with ⟨suf, hsuf⟩
    rw [← hsuf, rle_append 0 (by omega)]
    exact ⟨_, rfl⟩
  have hlen : (rle 0 (seq m)).length = L m := rle_length 0 (seq m)
  have hseq := seq_prefix_wordPrefix (m := L m) (n := m) (by rw [← hlen]; exact hp.length_le)
  have h1 := List.prefix_iff_eq_take.mp hp
  have h2 := List.prefix_iff_eq_take.mp hseq
  rw [hlen] at h1
  rw [seq_length] at h2
  rw [h1, h2]

/-- Total weight of the transitions. The incoming symbols are one-based digits. -/
def gain (d : ℕ) : List ℕ → ℕ → ℤ
  | [], _ => 0
  | c :: w, s =>
      (tr d (c - 1) s).2 + gain d w (tr d (c - 1) s).1

lemma tr_range (d b s : ℕ) : (tr d b s).1 < 2 ^ (d + 1) := by
  induction d generalizing b s with
  | zero =>
    exact Nat.mod_lt _ (by decide)
  | succ d ih =>
    let n := 2 ^ (d + 1)
    let p := s / n
    have h := Nat.mul_le_mul_right n (Nat.sub_le 1 p)
    rw [one_mul] at h
    have hx := ih p (s % n)
    have hy := ih p (tr d p (s % n)).1
    rw [pow_succ 2 (d+1)]
    simp only [tr]
    dsimp only [p, n] at h hx hy
    split <;> omega

/-- A feasible potential pays for every word, by telescoping one letter at a time. -/
lemma gain_le {d : ℕ} (p : ℕ → ℤ)
    (hp : ∀ s < 2^(d+1), 0 ≤ p s)
    (ht : ∀ b < 2, ∀ s < 2^(d+1), let z := tr d b s; z.2 + p z.1 ≤ p s)
    (w : List ℕ) (hw : ∀ c ∈ w, c = 1 ∨ c = 2)
    (s : ℕ) (hs : s < 2^(d+1)) : gain d w s ≤ p s := by
  induction w generalizing s with
  | nil => exact hp s hs
  | cons c w ih =>
    have hc := hw c (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx])) _ (tr_range d (c-1) s)
    have hstep := ht (c-1) (by omega) s hs
    dsimp only at hstep
    rw [gain]
    omega

/-- The extra high bit is the digit emitted at the next run. One or two copies
    of this digit are passed to the lower levels, then the bit is toggled. -/
lemma gain_step (d : ℕ) (w : List ℕ) (hw : ∀ c ∈ w, c = 1 ∨ c = 2)
    (s : ℕ) (hs : s < 2^(d+1)) (p : ℕ) :
    gain (d+1) w (p * 2^(d+1) + s) = gain d (rle p w) s := by
  induction w generalizing s p with
  | nil => rfl
  | cons c w ih =>
    have hdiv : (p * 2^(d+1) + s) / 2^(d+1) = p := by
      rw [Nat.mul_comm p, Nat.mul_add_div (by omega : 0 < 2^(d+1)), Nat.div_eq_of_lt hs, Nat.add_zero]
    have hmod : (p * 2^(d+1) + s) % 2^(d+1) = s := by
      rw [Nat.mul_comm p, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hrest : ∀ x ∈ w, x = 1 ∨ x = 2 := fun x hx => hw x (by simp [hx])
    rcases hw c (by simp) with rfl | rfl
    · have h := ih hrest _ (tr_range d p s) (1-p)
      simp only [gain, tr, hdiv, hmod, Nat.sub_self, if_true, h, rle_cons,
        List.replicate_one, List.singleton_append, Nat.add_sub_cancel]
    · have h := ih hrest _ (tr_range d p (tr d p s).1) (1-p)
      simp only [gain, tr, hdiv, hmod, show 2 - 1 = 1 by rfl, Nat.one_ne_zero, if_false, h,
        rle_cons, show List.replicate 2 (p+1) = [p+1,p+1] by rfl, List.cons_append,
        List.nil_append, Nat.add_sub_cancel, add_assoc]

/-- At input phase 0 or 1 all higher bits vanish. The scan is then the depth-zero
    scan of an expanded prefix of the same infinite word. -/
lemma gain_seq (d m s : ℕ) (hs : s < 2) :
    gain d (seq m) s = gain 0 (seq (L^[d] m)) s := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    have hs' : s < 2 ^ (d+1) := by
      have hh := Nat.pow_pos (by decide : 0 < 2) (n := d)
      rw [pow_succ]
      omega
    have h := gain_step d (seq m) (seq_mem_one_or_two m) s hs' 0
    rw [zero_mul, zero_add, rle_seq_eq_seq_L, ih] at h
    rw [h, Function.iterate_succ_apply]

/-- Count the twos strictly before the next digit. -/
def twos (m : ℕ) := ((Finset.range m).filter (fun i => a (i + 1) = 2)).card

def signedSum (m : ℕ) : ℤ := ∑ j ∈ Finset.range m, (-1 : ℤ) ^ twos j

def spin (s : ℕ) : ℤ := if s = 0 then 1 else -1

lemma twos_succ (m : ℕ) : twos (m+1) = twos m + (a (m+1) - 1) := by
  rcases a_one_or_two (by omega : 0 < m + 1) with h | h <;>
    simp [twos, Finset.range_add_one, Finset.filter_insert, h]

lemma signedSum_succ (m : ℕ) :
    signedSum (m+1) = signedSum m + (-1 : ℤ) ^ twos m :=
  Finset.sum_range_succ _ _

lemma spin_add (s : ℕ) (hs : s < 2) (n : ℕ) :
    spin ((s + n) % 2) = spin s * (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hs]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    unfold spin
    split <;> split <;> first | decide | omega

/-- Keep the remaining input explicit to identify the phase at the end of the prefix. -/
lemma gain_zero_append (s : ℕ) (hs : s < 2) (m : ℕ) (u : List ℕ) :
    gain 0 (seq m ++ u) s =
      301 * spin s * signedSum m - m + gain 0 u ((s + twos m) % 2) := by
  induction m generalizing u with
  | zero =>
    simp [seq, twos, signedSum, Nat.mod_eq_of_lt hs]
  | succ m ih =>
    have hmod : ((s + twos m) % 2 + (a (m+1)-1)) % 2 =
        (s + (twos m + (a (m+1)-1))) % 2 := by omega
    have hc : (if (s + twos m) % 2 = 0 then (300 : ℤ) else -302) =
        301 * (spin s * (-1 : ℤ) ^ twos m) - 1 := by
      rw [← spin_add s hs]
      unfold spin
      split <;> decide
    rw [seq_succ, List.append_assoc, ih, List.singleton_append, gain,
      signedSum_succ, twos_succ]
    simp only [tr, hc, hmod, Int.mul_add, Int.mul_assoc]
    omega

lemma gain_formula (d m s : ℕ) (hs : s < 2) :
    gain d (seq m) s = 301 * spin s * signedSum (L^[d] m) - (L^[d] m : ℤ) := by
  rw [gain_seq d m s hs]
  simpa only [List.append_nil, gain, add_zero] using gain_zero_append s hs (L^[d] m) []

lemma signedSum_gap {m n : ℕ} (h : m ≤ n) :
    signedSum m + (m : ℤ) ≤ signedSum n + n ∧
    signedSum n + (m : ℤ) ≤ signedSum m + n := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step n hn ih =>
    have hs := spin_add 0 (by decide) (twos n)
    rw [show spin 0 = 1 by rfl, one_mul] at hs
    unfold spin at hs
    rw [signedSum_succ]
    split at hs <;> omega

/-- Two consecutive expansion lengths stay within a single depth-d block. -/
lemma L_iter_step (d m : ℕ) :
    L^[d] m < L^[d] (m+1) ∧ L^[d] (m+1) ≤ L^[d] m + 2^d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have hx : L (m+1) = L m + a (m+1) := by simp [L, seq_succ]
    have h₁ := ih (L m)
    have h₂ := ih (L m + 1)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx, pow_succ]
    rcases a_one_or_two (by omega : 0 < m+1) with h | h
    · rw [h]
      omega
    · rw [h, show L m + 2 = L m + 1 + 1 by rfl]
      omega

lemma L_iter_zero (d : ℕ) : L^[d] 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, show L 0 = 0 by rfl, ih]

lemma expansion_cover (d b : ℕ) :
    ∃ m : ℕ, b ≤ L^[d] m ∧ L^[d] m ≤ b + 2 ^ d := by
  induction b with
  | zero =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [L_iter_zero]
    exact Nat.zero_le _
  | succ b ih =>
    obtain ⟨m, hm, hm'⟩ := ih
    by_cases h : L^[d] m = b
    · have hstep := L_iter_step d m
      exact ⟨m+1, by omega, by omega⟩
    · exact ⟨m, by omega, by omega⟩

/-- The two incoming phases bound opposite signs at the next expanded endpoint.
    At most `2^d` digits lie between that endpoint and any prescribed cutoff. -/
theorem enough (d : ℕ) (h : Feasible d) :
    OMA.R_OeisA2_density_one_R3_H2_R1_H1_R1.H2 := by
  obtain ⟨p, C, hp, ht⟩ := h
  have hbound (m s : ℕ) (hs : s < 2) :
      301 * spin s * signedSum (L^[d] m) - (L^[d] m : ℤ) ≤ (C : ℤ) := by
    have hs' : s < 2 ^ (d+1) := by
      have hh := Nat.pow_pos (by decide : 0 < 2) (n := d)
      rw [pow_succ]
      omega
    rw [← gain_formula d m s hs]
    exact (gain_le p (fun x hx => (hp x hx).1) ht (seq m)
      (seq_mem_one_or_two m) s hs').trans (hp s hs').2
  intro k _ hk
  refine ⟨C + 302 * 2^d, ?_⟩
  intro b
  change ((k : ℤ) + 1) * |signedSum b| ≤ (b : ℤ) + ((C + 302 * 2^d : ℕ) : ℤ)
  obtain ⟨m, hm, hm'⟩ := expansion_cover d b
  have hg := signedSum_gap hm
  have hpos := hbound m 0 (by decide)
  have hneg := hbound m 1 (by decide)
  rw [show spin 0 = 1 by rfl, mul_one] at hpos
  rw [show spin 1 = -1 by rfl, mul_neg_one, neg_mul] at hneg
  apply le_trans (mul_le_mul_of_nonneg_right
    (by omega : (k : ℤ) + 1 ≤ 301) (abs_nonneg _))
  rcases le_total 0 (signedSum b) with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

end SignBound


theorem OMA.solution : OMA.R_OeisA2_density_one_R3_H2_R1_H1_R1.H2 :=
  SignBound.enough 24 SignBound.finiteProof
