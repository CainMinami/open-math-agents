import OMAStatements.S_oeis_a306211_c2

/-!
OEIS A306211 · https://oeis.org/A306211
改编自 Nathan M. Nichols 的 Paper/Stack.lean
https://hexagonmath.org/src/2612.10019v1
Copyright © 2026 Nathan M. Nichols
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
本版将游程扫描与代际定义移入题面，截取值域证明并调整命名空间。
OEIS material is copyright The OEIS Foundation Inc. and its contributors.
Adapted OEIS material is shared under https://creativecommons.org/licenses/by-sa/4.0/
-/

namespace OMA.S_oeis_a306211_c2

theorem W_step (n : Nat) : W (n+2) = W (n+1) ++ R (W (n+1)) := by
  rw [W]

private theorem scan_append (a k : Nat) (x y : Word)
    (h : (a::x).getLast? ≠ y.head?) :
    scan a k (x ++ y) = scan a k x ++ R y := by
  induction x generalizing a k with
  | nil =>
    cases y with
    | nil => simp [R]
    | cons b bs =>
      have hba : b ≠ a := by intro e; subst b; exact h rfl
      simp [scan, R, hba]
  | cons b bs ih =>
    have h' : (b::bs).getLast? ≠ y.head? := by simpa using h
    by_cases ba : b = a
    · subst b
      simp only [List.cons_append, scan, ↓reduceIte]
      exact ih _ _ h'
    · simp only [List.cons_append, scan, ba, ↓reduceIte]
      rw [ih b 1 h']

theorem R_split (x y : Word) (h : x.getLast? ≠ y.head?) :
    R (x ++ y) = R x ++ R y := by
  cases x with
  | nil => rfl
  | cons a xs => exact scan_append a 1 xs y h

/-- A join can drop one symbol on the left and a short prefix on the right.
It can insert a short word between the remaining parts. -/
structure Cut where
  left : Bool
  right : Nat
  insert : Word
  deriving Repr, DecidableEq

def keep (q : Cut) (x : Word) := if q.left then x.dropLast else x

def join (q : Cut) (x y : Word) : Word :=
  keep q x ++ (q.insert ++ y.drop q.right)

def plain : Cut := ⟨false,0,[]⟩
def U (s : Word) : Cut := ⟨false,1,s⟩
def X (s : Word) : Cut := ⟨true,1,s⟩
def Z (s : Word) : Cut := ⟨true,0,s⟩
def T (s : Word) : Cut := ⟨true,2,s⟩
def V (s : Word) : Cut := ⟨false,2,s⟩

theorem join_plain (x y : Word) : join plain x y = x ++ y := rfl

theorem join_local (q : Cut) (u s t v : Word)
    (hs : s ≠ []) (ht : q.right ≤ t.length) :
    join q (u ++ s) (t ++ v) = u ++ join q s t ++ v := by
  unfold join keep
  rw [List.drop_append_of_le_length ht, List.dropLast_append_of_ne_nil hs]
  split <;> simp only [List.append_assoc]

/-- A piece specifies a guard symbol and the runs between it and the join. -/
abbrev Piece := Nat × Word

def compatible (l r : Nat) (m : Word) : Bool :=
  m != [] && m.head? != some l && m.getLast? != some r

/-- A local certificate for moving a join through the run transform. -/
def localCheck (q q' : Cut) (a b : Piece) : Bool :=
  let (l,s) := a
  let (r,t) := b
  let m := join q s t
  s != [] && t != [] &&
  s.head? != some l && t.getLast? != some r &&
  decide (q.right ≤ t.length) &&
  R s != [] && decide (q'.right ≤ (R t).length) &&
  compatible l r m && R m == join q' (R s) (R t)

private theorem R_three (u z v : Word) (l r : Nat)
    (hu : u.getLast? = some l) (hv : v.head? = some r)
    (hz : compatible l r z = true) :
    R (u ++ z ++ v) = R u ++ R z ++ R v := by
  simp only [compatible, Bool.and_eq_true, bne_iff_ne] at hz
  obtain ⟨⟨hne,h1⟩,h2⟩ := hz
  have hh : (u ++ z).getLast? ≠ v.head? := by
    rw [hv, List.getLast?_append]
    cases z with
    | nil => contradiction
    | cons a x => cases x <;> simpa using h2
  rw [R_split _ _ hh, R_split _ _ (by rw [hu]; exact Ne.symm h1)]

theorem checked_join (q q' : Cut) (s t u v : Word) (l r : Nat)
    (hu : u.getLast? = some l) (hv : v.head? = some r)
    (check : localCheck q q' (l,s) (r,t) = true) :
    R (join q (u ++ s) (t ++ v)) =
      join q' (R (u ++ s)) (R (t ++ v)) := by
  simp only [localCheck, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, _⟩, hs₁⟩, ht₁⟩, ht⟩, hs'⟩, ht'⟩, hc⟩, he⟩ := check
  rw [join_local q u s t v hs ht, R_three _ _ _ _ _ hu hv hc, he,
      R_split u s (by rw [hu]; exact Ne.symm hs₁),
      R_split t v (by rw [hv]; exact ht₁), join_local q' _ _ _ _ hs' ht']

end OMA.S_oeis_a306211_c2

-- Profile.lean

/-! A row keeps its left profile and inherits the next row's right profile. -/

namespace OMA.S_oeis_a306211_c2

inductive Head where
  | h0 | h1 | h2 | h3 | h4 | h5 | ev | od
  deriving DecidableEq, Repr

def Head.next : Head → Head
  | .h0 => .h1 | .h1 => .h2 | .h2 => .h3 | .h3 => .h4
  | .h4 => .h5 | .h5 => .ev | .ev => .od | .od => .ev

/-- Each pair (r,t) permits a prefix t ++ [r]. -/
def Head.pieces : Head → List Piece
  | .h0 => [(2,[1,1])]
  | .h1 => [(1,[2,2])]
  | .h2 => [(1,[2])]
  | .h3 => [(4,[1])]
  | .h4 => [(3,[1,1])]
  | .h5 => [(5,[2,1])]
  | .ev => [(3,[1,1,1])]
  | .od => [(3,[3,1]),(5,[3,1])]

/-- Letters a,b,c,d,e encode (last digit, length of last run)
as 13,31,11,14,41 respectively. -/
inductive Tag where
  | a | b | c | d | e
  deriving DecidableEq, Repr

def Tag.last : Tag → Nat
  | .b => 3 | .e => 4 | _ => 1

/-- Each pair (l,s) permits a suffix l :: s. -/
def Tag.pieces : Tag → List Piece
  | .a => [2,3,4,5].map (fun l => (l,[1,1,1]))
  | .b => [(1,[3])]
  | .c => [2,3,4,5].map (fun l => (l,[1]))
  | .d => [2,3,4,5].map (fun l => (l,[1,1,1,1]))
  | .e => [(1,[4])]

def valid (x : Word) := x.all (fun z => decide (1 ≤ z ∧ z ≤ 5))

def starts (h : Head) (x : Word) : Bool :=
  h.pieces.any (fun p => x.take (p.2.length+1) == p.2 ++ [p.1])

def ends (t : Tag) (x : Word) : Bool :=
  t.pieces.any (fun p => x.reverse.take (p.2.length+1) == (p.1::p.2).reverse)

def ok (h : Head) (t : Tag) (x : Word) : Bool :=
  decide (10 ≤ x.length) && valid x && starts h x && ends t x

def check (h : Head) (t : Tag) (q q' : Cut) : Bool :=
  decide (q.right ≤ 2) && valid q.insert &&
    t.pieces.all (fun a => h.pieces.all (fun b => localCheck q q' a b))

private theorem front_len (h : Head) :
    ∀ p ∈ h.pieces, p.2.length+1 ≤ 4 := by
  cases h <;> decide

private theorem back_len (t : Tag) :
    ∀ p ∈ t.pieces, p.2.length+1 ≤ 5 := by
  cases t <;> decide

theorem find_end {x : Word} {t : Tag} (hx : ends t x = true) :
    ∃ l s u, (l,s) ∈ t.pieces ∧ x = u ++ [l] ++ s := by
  obtain ⟨⟨l,s⟩,hm,he⟩ := List.any_eq_true.mp hx
  have he' : x.reverse.take (s.length+1) = (l::s).reverse := eq_of_beq he
  have he'' := List.take_append_drop (s.length+1) x.reverse
  rw [he'] at he''
  refine ⟨l,s,(x.reverse.drop (s.length+1)).reverse,hm,?_⟩
  have eq := congrArg List.reverse he''
  simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc,
    List.singleton_append] using eq.symm

theorem find_start {x : Word} {h : Head} (hx : starts h x = true) :
    ∃ r t v, (r,t) ∈ h.pieces ∧ x = t ++ r :: v := by
  obtain ⟨⟨r,t⟩,hm,he⟩ := List.any_eq_true.mp hx
  have he' : x.take (t.length+1) = t ++ [r] := eq_of_beq he
  have he'' := List.take_append_drop (t.length+1) x
  rw [he'] at he''
  exact ⟨r,t,_,hm,by simpa only [List.append_assoc, List.singleton_append] using he''.symm⟩

theorem ok_last {x : Word} {h : Head} {ta : Tag} (hx : ok h ta x = true) :
    x.getLast? = some ta.last := by
  obtain ⟨l,s,u,hm,rfl⟩ := find_end (Bool.and_eq_true _ _ |>.mp hx).2
  have hlast : ∀ p ∈ ta.pieces, p.2.getLast? = some ta.last := by cases ta <;> decide
  have g : s.getLast? = some ta.last := hlast (l,s) hm
  rw [List.getLast?_append,g]; rfl

theorem ok_valid {x : Word} {h : Head} {ta : Tag} (hx : ok h ta x = true) :
    valid x = true := by
  simp only [ok,Bool.and_eq_true] at hx
  exact hx.1.1.2

theorem ok_join {x y : Word} {h h' : Head} {ta tb : Tag} {q q' : Cut}
    (hx : ok h ta x = true) (hy : ok h' tb y = true)
    (law : check h' ta q q' = true) :
    ok h tb (join q x y) = true ∧
      R (join q x y) = join q' (R x) (R y) := by
  simp only [ok, check, Bool.and_eq_true, decide_eq_true_eq] at hx hy law ⊢
  obtain ⟨⟨⟨xl,xv⟩,xs⟩,xe⟩ := hx
  obtain ⟨⟨⟨yl,yv⟩,ys⟩,ye⟩ := hy
  obtain ⟨⟨qr,qv⟩,qcheck⟩ := law
  have kl : 9 ≤ (keep q x).length := by
    unfold keep; split
    · rw [List.length_dropLast]; omega
    · omega
  have dl : 8 ≤ (y.drop q.right).length := by rw [List.length_drop]; omega
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · simp only [join, List.length_append]; omega
  · unfold valid at *
    rw [List.all_eq_true] at xv yv qv ⊢
    intro z hz
    simp only [join,List.mem_append] at hz
    rcases hz with hz | hz | hz
    · apply xv
      unfold keep at hz
      split at hz
      · exact (List.dropLast_sublist x).subset hz
      · exact hz
    · exact qv z hz
    · exact yv _ (List.mem_of_mem_drop hz)
  · obtain ⟨p,hm,he⟩ := List.any_eq_true.mp xs
    have ls := front_len h p hm
    apply List.any_eq_true.mpr
    refine ⟨p,hm,?_⟩
    unfold join
    rw [List.take_append_of_le_length (by omega)]
    have eq : (keep q x).take (p.2.length+1) = x.take (p.2.length+1) := by
      unfold keep; split
      · rw [List.dropLast_eq_take,List.take_take,Nat.min_eq_left (by omega)]
      · rfl
    rw [eq]; exact he
  · obtain ⟨p,hm,he⟩ := List.any_eq_true.mp ye
    have ls := back_len tb p hm
    apply List.any_eq_true.mpr
    refine ⟨p,hm,?_⟩
    have ll : p.2.length+1 ≤ (y.drop q.right).reverse.length := by
      rw [List.length_reverse]; omega
    unfold join
    rw [← List.append_assoc, List.reverse_append, List.take_append_of_le_length ll,
        List.reverse_drop,List.take_take,Nat.min_eq_left (by omega)]
    exact he
  · obtain ⟨l,s,u,hm,rfl⟩ := find_end xe
    obtain ⟨r,t,v,hn,rfl⟩ := find_start ys
    exact checked_join q q' s t (u ++ [l]) (r::v) l r List.getLast?_concat rfl
      (List.all_eq_true.mp (List.all_eq_true.mp qcheck (l,s) hm) (r,t) hn)

end OMA.S_oeis_a306211_c2

-- Rare.lean

/-! In the deep rows a 4 can occur only at the end and a 2 only at
the start of row 5. This makes the fourth differences particularly simple. -/
namespace OMA.S_oeis_a306211_c2

def tracked : Head → Bool
  | .h4 | .h5 | .ev | .od => true
  | _ => false

def num2 (h : Head) : Nat := if h = .h5 then 1 else 0
def num4 (t : Tag) : Nat := if t = .e then 1 else 0

def rare (h : Head) (t : Tag) (x : Word) : Bool :=
  !tracked h || (x.count 2 == num2 h && x.count 4 == num4 t)

def guardOK (h : Head) (t : Tag) (q : Cut) : Bool :=
  !tracked h ||
    (tracked h.next && (t != .e || q.left) &&
     q.insert.count 2 == 0 && q.insert.count 4 == 0 &&
     h.next.pieces.all (fun p =>
       let k := p.2 ++ [p.1]
       decide (q.right ≤ k.length) &&
       (k.take q.right).count 2 == num2 h.next &&
       (k.take q.right).count 4 == 0))

theorem rare_join {x y : Word} {h : Head} {ta tb : Tag} {q : Cut}
    (hx : ok h ta x = true) (hy : ok h.next tb y = true)
    (rx : rare h ta x = true) (ry : rare h.next tb y = true)
    (hg : guardOK h ta q = true) :
    rare h tb (join q x y) = true := by
  by_cases ht : tracked h = true
  · simp only [guardOK,ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨ht',hq⟩,hi₂⟩,hi₄⟩,hg⟩ := hg
    simp only [rare,ht,ht',Bool.not_true, Bool.false_or,Bool.and_eq_true,
      beq_iff_eq] at rx ry ⊢
    have hk : (keep q x).count 2 = num2 h ∧ (keep q x).count 4 = 0 := by
      obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp (ok_last hx)
      rw [hu] at rx ⊢
      unfold keep
      cases ta <;> cases hl : q.left <;>
        simp [hl,Tag.last,num4,List.count_append] at rx hq ⊢ <;> omega
    simp only [ok,Bool.and_eq_true] at hy
    obtain ⟨r,t,v,hm,hv⟩ := find_start hy.1.2
    have hv' : y = (t ++ [r]) ++ v := by simpa using hv
    have htaken := List.all_eq_true.mp hg (r,t) hm
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at htaken
    have eq : y.take q.right = (t ++ [r]).take q.right := by
      rw [hv', List.take_append_of_le_length htaken.1.1]
    have hd : (y.drop q.right).count 2 = 0 ∧ (y.drop q.right).count 4 = num4 tb := by
      have hc (z : Nat) := congrArg (List.count z) (List.take_append_drop q.right y)
      have h₂ := hc 2
      have h₄ := hc 4
      rw [List.count_append,eq,htaken.1.2] at h₂
      rw [List.count_append,eq,htaken.2] at h₄
      omega
    simp only [join,List.count_append,hk.1,hk.2,hd.1,hd.2,hi₂,hi₄]
    omega
  · simp [rare, ht]

end OMA.S_oeis_a306211_c2

-- Stack.lean

/-! A finite description of a stack of successive run transforms. -/
namespace OMA.S_oeis_a306211_c2

inductive Leaf where
  | A | B | C | D | E
  deriving DecidableEq, Repr

def Leaf.word : Leaf → Word
  | .A => [1,1,1,3,1,1,1,3,1,3]
  | .B => [1,1,1,3,1,1,1,3,1,3,1,1,1,3,1,1,1]
  | .C => [1,1,1,3,1,1,1,3,1,3,1,1,1,3,1,1,1,1,1,3,1,1,1,3,1,3]
  | .D => [1,1,1,3,1,1,1,1,1,5,1,5,1]
  | .E => [1,1,1,3,1,1,1,1,1,5,1,5,1,1,1,5,1,1,1,1]

def Leaf.tag : Leaf → Tag
  | .A => .b | .B => .a | .C => .b | .D => .c | .E => .d

def top (ts : List Tag) (z : Leaf) := ts.headD z.tag

def fits (h : Head) (x : Word) (ts : List Tag) (z : Leaf) : Bool :=
  match ts with
  | [] => h == .ev && x == z.word
  | t :: rest => (ok h t x && rare h t x) && fits h.next (R x) rest z

theorem fits_profile {h : Head} {x : Word} {ts : List Tag} {z : Leaf}
    (hx : fits h x ts z = true) :
    (ok h (top ts z) x && rare h (top ts z) x) = true := by
  cases ts with
  | nil =>
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases z <;> decide
  | cons t ts => exact (Bool.and_eq_true _ _ |>.mp hx).1

theorem fits_ok {h : Head} {x : Word} {ts : List Tag} {z : Leaf}
    (hx : fits h x ts z = true) : ok h (top ts z) x = true :=
  (Bool.and_eq_true _ _ |>.mp (fits_profile hx)).1

def lawOK (h : Head) (t : Tag) (q q' : Cut) :=
  check h.next t q q' && guardOK h t q

/-- In the new stack the terminal symbols move up one level. The frontier
can extend by two levels, recorded by the list extra. -/
def shift (ts : List Tag) (z : Leaf) (extra : List Tag) : List Tag :=
  match ts with
  | [] => extra
  | _::rest => rest ++ z.tag :: extra

def Pass (h : Head) (q : Cut) (ts : List Tag) (z : Leaf)
    (extra : List Tag) (z' : Leaf) : Prop :=
  ∀ x, fits h x ts z = true →
    fits h (join q x (R x)) (shift ts z extra) z' = true

theorem Pass.step {h : Head} {q q' : Cut} {t : Tag} {ts : List Tag}
    {z : Leaf} {extra : List Tag} {z' : Leaf}
    (law : lawOK h t q q' = true)
    (ih : Pass h.next q' ts z extra z') :
    Pass h q (t::ts) z extra z' := by
  intro x hx
  simp only [fits, Bool.and_eq_true] at hx
  obtain ⟨hl,hg⟩ := Bool.and_eq_true _ _ |>.mp law
  obtain ⟨ho,he⟩ := ok_join hx.1.1 (fits_ok hx.2) hl
  have hr := rare_join hx.1.1 (fits_ok hx.2) hx.1.2
    (Bool.and_eq_true _ _ |>.mp (fits_profile hx.2)).2 hg
  have hh : shift (t::ts) z extra = top ts z :: shift ts z extra := by
    cases ts <;> rfl
  rw [hh, fits, Bool.and_eq_true, he]
  exact ⟨(Bool.and_eq_true _ _).mpr ⟨ho,hr⟩, ih (R x) hx.2⟩

theorem Pass.stop {q : Cut} {z : Leaf} {extra : List Tag} {z' : Leaf}
    (leaf : fits .ev (join q z.word (R z.word)) extra z' = true) :
    Pass .ev q [] z extra z' := by
  intro x hx
  have : x = z.word := eq_of_beq (Bool.and_eq_true _ _ |>.mp hx).2
  subst x; exact leaf

/-- Prepend n copies of the ordered pair u,v. -/
def rep : Nat → Tag → Tag → List Tag → List Tag
  | 0, _, _, rest => rest
  | n+1, u, v, rest => u :: v :: rep n u v rest

theorem rep_append (n : Nat) (u v : Tag) (s t : List Tag) :
    rep n u v s ++ t = rep n u v (s ++ t) := by
  induction n <;> simp_all [rep]

theorem rep_right (n : Nat) (u v : Tag) (s : List Tag) :
    rep n u v (u::v::s) = rep (n+1) u v s := by
  induction n <;> simp_all only [rep]

theorem Pass.loop {h : Head} {q q' : Cut} {u v : Tag} {ts : List Tag}
    {z : Leaf} {extra : List Tag} {z' : Leaf}
    (hcycle : h.next.next = h)
    (law1 : lawOK h u q q' = true)
    (law2 : lawOK h.next v q' q = true)
    (ih : Pass h q ts z extra z') (n : Nat) :
    Pass h q (rep n u v ts) z extra z' := by
  induction n with
  | zero => exact ih
  | succ n hyp =>
    exact Pass.step law1 (Pass.step law2 (by rw [hcycle]; exact hyp))

end OMA.S_oeis_a306211_c2

-- State.lean

/-! Two counters suffice to describe arbitrarily high stacks. -/
namespace OMA.S_oeis_a306211_c2
open Tag

inductive State where
  | A (m s : Nat)
  | B (m s : Nat)
  | C (s : Nat)
  | D (s : Nat)
  | E (s : Nat)
  deriving DecidableEq, Repr

def State.leaf : State → Leaf
  | .A .. => .A
  | .B .. => .B
  | .C .. => .C
  | .D .. => .D
  | .E .. => .E

def State.rows : State → List Tag
  | .A m s => rep (m+1) a b (c::d::e::rep s a b [a])
  | .B m s => b::rep m a b (c::d::e::rep (s+1) a b [])
  | .C s => c::d::e::rep (s+1) a b [a]
  | .D s => d::e::rep (s+3) a b []
  | .E s => e::rep (s+3) a b [c]

def State.next : State → State
  | .A m s => .B m s
  | .B 0 s => .C s
  | .B (m+1) s => .A m (s+2)
  | .C s => .D s
  | .D s => .E s
  | .E s => .A (s+2) 0

def State.extra : State → List Tag
  | .B (_+1) _ => [b,a]
  | .C _ => [a,b]
  | .E _ => [e,a]
  | _ => []

def holds (st : State) (x : Word) := fits .h0 x st.rows st.leaf

theorem State.shift_next (st : State) :
    shift st.rows st.leaf st.extra = st.next.rows := by
  cases st with
  | A m s =>
    change (b :: rep m a b (c::d::e::rep s a b [a])) ++ [b] = _
    rw [List.cons_append, rep_append]
    simp only [List.cons_append,rep_append]
    rw [List.nil_append, rep_right]
    rfl
  | B m s =>
    cases m with
    | zero =>
      change (c::d::e::rep (s+1) a b []) ++ [a] = _
      simp only [List.cons_append,rep_append]; rfl
    | succ m =>
      change (rep (m+1) a b (c::d::e::rep (s+1) a b [])) ++ [a,b,a] = _
      simp only [rep_append, List.cons_append,List.nil_append]
      rw [rep_right]; rfl
  | C s =>
    change (d::e::rep (s+1) a b [a]) ++ [b,a,b] = _
    simp only [List.cons_append,rep_append,List.nil_append]
    rw [rep_right,rep_right]; rfl
  | D s =>
    change (e::rep (s+3) a b []) ++ [c] = _
    simp only [List.cons_append,rep_append]; rfl
  | E s =>
    change (rep (s+3) a b [c]) ++ [d,e,a] = _
    rw [rep_append]; rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem start : holds (.A 0 0) (W 12) = true := by decide +kernel

end OMA.S_oeis_a306211_c2

-- Closure.lean

/-!
The transition certificate. Every single step is checked by reducing the
local identities at the join. Each loop stands for any number of row pairs.
-/
namespace OMA.S_oeis_a306211_c2
open Tag Head

theorem turn (n : Nat) (u v : Tag) (tail : List Tag) :
    rep n u v (u :: tail) = u :: rep n v u tail := by
  induction n <;> simp_all only [rep]

private theorem postA (s : Nat) :
    Pass ev (X [3,1,1]) (e :: rep s a b [a]) .A [] .B := by
  apply Pass.step (q' := (V [3])) (by decide)
  rw [turn]
  apply Pass.step (q' := (U [1,1])) (by decide)
  apply Pass.loop (q' := (V [3])) rfl (by decide) (by decide)
  exact Pass.stop (by decide)

private theorem passA (m s : Nat) :
    Pass h0 plain (State.A m s).rows .A [] .B := by
  simp only [State.rows,rep]
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  cases m with
  | zero =>
    apply Pass.step (q' := (X [2])) (by decide)
    apply Pass.step (q' := (X [3,1,1])) (by decide)
    apply Pass.step (q' := (V [3])) (by decide)
    rw [turn]
    apply Pass.step (q' := (U [1,1])) (by decide)
    apply Pass.loop (q' := (V [3])) rfl (by decide) (by decide)
    exact Pass.stop (by decide)
  | succ m =>
    apply Pass.step (q' := (X [4])) (by decide)
    apply Pass.step (q' := (U [1])) (by decide)
    cases m with
    | zero =>
      apply Pass.step (q' := (T [3])) (by decide)
      apply Pass.step (q' := (X [3,1,1])) (by decide)
      exact postA s
    | succ m =>
      apply Pass.step (q' := (T [5])) (by decide)
      apply Pass.step (q' := (U [1])) (by decide)
      apply Pass.loop (q' := (T [5])) rfl (by decide) (by decide)
      apply Pass.step (q' := (T [3])) (by decide)
      apply Pass.step (q' := (X [3,1,1])) (by decide)
      exact postA s

private theorem passB0 (s : Nat) :
    Pass h0 plain (State.B 0 s).rows .B [] .C := by
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := (X [5])) (by decide)
  apply Pass.step (q' := (U [1])) (by decide)
  apply Pass.step (q' := (T [5])) (by decide)
  apply Pass.step (q' := (U [1])) (by decide)
  apply Pass.loop (q' := (T [5])) rfl (by decide) (by decide)
  exact Pass.stop (by decide)

private theorem postB (s : Nat) :
    Pass ev plain (rep (s+1) a b []) .B [b,a] .A := by
  apply Pass.loop (q' := plain) rfl (by decide) (by decide)
  exact Pass.stop (by decide)

private theorem passB (m s : Nat) :
    Pass h0 plain (State.B (m+1) s).rows .B [b,a] .A := by
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  cases m with
  | zero =>
    apply Pass.step (q' := (X [3])) (by decide)
    apply Pass.step (q' := (Z [3])) (by decide)
    apply Pass.step (q' := plain) (by decide)
    exact postB s
  | succ m =>
    apply Pass.step (q' := (X [5])) (by decide)
    apply Pass.step (q' := (U [])) (by decide)
    cases m with
    | zero =>
      apply Pass.step (q' := (Z [])) (by decide)
      apply Pass.step (q' := (Z [3])) (by decide)
      apply Pass.step (q' := plain) (by decide)
      exact postB s
    | succ m =>
      apply Pass.step (q' := (X [5])) (by decide)
      rw [← turn]
      apply Pass.loop (q' := (U [])) rfl (by decide) (by decide)
      apply Pass.step (q' := (U [])) (by decide)
      apply Pass.step (q' := (Z [])) (by decide)
      apply Pass.step (q' := (Z [3])) (by decide)
      apply Pass.step (q' := plain) (by decide)
      exact postB s

private theorem passC (s : Nat) :
    Pass h0 plain (State.C s).rows .C [a,b] .D := by
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := (X [5])) (by decide)
  apply Pass.step (q' := (U [])) (by decide)
  rw [turn]
  apply Pass.step (q' := (X [5])) (by decide)
  apply Pass.loop (q' := (U [])) rfl (by decide) (by decide)
  exact Pass.stop (by decide)

private theorem passD (s : Nat) :
    Pass h0 plain (State.D s).rows .D [] .E := by
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := (X [4])) (by decide)
  apply Pass.step (q' := (U [1])) (by decide)
  apply Pass.step (q' := (T [5])) (by decide)
  apply Pass.step (q' := (U [1])) (by decide)
  apply Pass.loop (q' := (T [5])) rfl (by decide) (by decide)
  exact Pass.stop (by decide)

private theorem passE (s : Nat) :
    Pass h0 plain (State.E s).rows .E [e,a] .A := by
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := plain) (by decide)
  apply Pass.step (q' := (X [5])) (by decide)
  apply Pass.step (q' := (U [])) (by decide)
  apply Pass.step (q' := (X [5])) (by decide)
  rw [← turn]
  apply Pass.loop (q' := (U [])) rfl (by decide) (by decide)
  apply Pass.step (q' := (U [])) (by decide)
  apply Pass.step (q' := (Z [])) (by decide)
  exact Pass.stop (by decide)

theorem all_pass (st : State) :
    Pass h0 plain st.rows st.leaf st.extra st.next.leaf := by
  cases st with
  | A m s => exact passA m s
  | B m s => cases m with
    | zero => exact passB0 s
    | succ m => exact passB m s
  | C s => exact passC s
  | D s => exact passD s
  | E s => exact passE s

theorem advance (st : State) (x : Word) (hx : holds st x = true) :
    holds st.next (x ++ R x) = true := by
  have step := all_pass st x hx
  rw [st.shift_next, join_plain] at step
  exact step

end OMA.S_oeis_a306211_c2

-- Bound.lean

/-! Main statements on the maximum and the join between generations. -/

namespace OMA.S_oeis_a306211_c2

def State.run (st : State) : Nat → State
  | 0 => st
  | n+1 => st.next.run n

theorem later {n : Nat} {st : State} (h : 0 < n) (hs : holds st (W n) = true)
    (k : Nat) : holds (st.run k) (W (n+k)) = true := by
  induction k generalizing n st with
  | zero => exact hs
  | succ k ih =>
    rw [State.run, ← Nat.add_assoc, Nat.add_right_comm]
    apply ih (by omega)
    cases n with
    | zero => contradiction
    | succ n =>
      rw [W_step]
      exact advance st _ hs

theorem all_states (n : Nat) (hn : 12 ≤ n) :
    ∃ st, holds st (W n) = true := by
  have hx := later (by decide : 0 < 12) start (n-12)
  rw [Nat.add_sub_of_le hn] at hx
  exact ⟨_,hx⟩

set_option maxRecDepth 10000 in
private theorem small : ∀ i : Fin 12, valid (W i.val) = true := by decide +kernel

theorem all_valid (n : Nat) : valid (W n) = true := by
  by_cases h : 12 ≤ n
  · obtain ⟨st,hs⟩ := all_states n h
    exact ok_valid (fits_ok hs)
  · exact small ⟨n, by omega⟩

/-- Kagey's bound for all finite stages of A306211. -/
theorem kagey (n z : Nat) (hz : z ∈ W n) : 1 ≤ z ∧ z ≤ 5 := by
  have hv := all_valid n
  unfold valid at hv
  exact of_decide_eq_true (List.all_eq_true.mp hv z hz)

set_option maxRecDepth 10000 in
/-- The 255th symbol is already 5 at stage 12. -/
theorem attained : (W 12)[254]? = some 5 := by decide +kernel

/-- The range of the nested words is exactly 1 through 5. -/
theorem range_iff (z : Nat) : (∃ n, z ∈ W n) ↔ 1 ≤ z ∧ z ≤ 5 := by
  constructor
  · rintro ⟨n,h⟩; exact kagey n z h
  · intro h
    have f : ∀ i : Fin 6, 1 ≤ i.val → i.val ∈ W 12 := by decide +kernel
    exact ⟨12, f ⟨z,by omega⟩ h.1⟩

end OMA.S_oeis_a306211_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a306211_c2.main :=
  OMA.S_oeis_a306211_c2.range_iff

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ＂License＂ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ＂Licensor＂ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ＂Legal Entity＂ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ＂control＂ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ＂You＂ (or ＂Your＂) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ＂Source＂ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ＂Object＂ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ＂Work＂ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ＂Derivative Works＂ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ＂Contribution＂ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ＂submitted＂
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ＂Not a Contribution.＂

      ＂Contributor＂ shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a ＂NOTICE＂ text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an ＂AS IS＂ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets ＂[]＂
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ＂printed page＂ as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the ＂License＂);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ＂AS IS＂ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
