import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

section
/-! A symmetric chain certificate. On a two-dimensional rectangle the chain
number is min x (b-1-y). Its rank along the chain is x+y minus this number.
Apply the same construction to rank and the third coordinate. -/
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Chains
def chain (b x y : Nat) := min x (b - 1 - y)
def level (b x y : Nat) := x + y - chain b x y
def len (a b i : Nat) := a + b - 1 - 2*i
theorem bins {a b x y : Nat} (hx : x < a) (hy : y < b) :
    chain b x y < min a b ∧ level b x y < len a b (chain b x y) := by
  unfold level len chain
  omega
theorem along {b x y p q : Nat} (hy : y < b) (hq : q < b)
    (e : chain b x y = chain b p q) (h : level b x y ≤ level b p q) :
    x ≤ p ∧ y ≤ q := by
  unfold level at h
  unfold chain at *
  omega
def upto (a b c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => upto a b c n + min (len a b n) c
def width (a b c : Nat) := upto a b c (min a b)
theorem inc {a b c i j : Nat} (h : i ≤ j) : upto a b c i ≤ upto a b c j := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    rw [upto]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)
theorem offset {a b c i j k : Nat} (h : i < j) (hk : k < min (len a b i) c) :
    upto a b c i + k < upto a b c j := by
  have p := inc (a:=a) (b:=b) (c:=c) (i:=i+1) (j:=j) h
  rw [upto] at p
  omega
def slot (a b c x y z : Nat) :=
  upto a b c (chain b x y) + chain c (level b x y) z
theorem slot_lt {a b c x y z : Nat} (hx : x < a) (hy : y < b) (hz : z < c) :
    slot a b c x y z < width a b c :=
  offset (bins hx hy).1 (bins (bins hx hy).2 hz).1
theorem aligned {a b c x y z p q r : Nat}
    (hx : x < a) (hy : y < b) (hz : z < c)
    (hp : p < a) (hq : q < b) (hr : r < c)
    (e : slot a b c x y z = slot a b c p q r) :
    (x ≤ p ∧ y ≤ q ∧ z ≤ r) ∨ (p ≤ x ∧ q ≤ y ∧ r ≤ z) := by
  unfold slot at e
  have h : chain b x y = chain b p q := by
    rcases Nat.lt_trichotomy (chain b x y) (chain b p q) with lt|eq|gt
    · have := offset lt (bins (bins hx hy).2 hz).1
      omega
    · exact eq
    have := offset gt (bins (bins hp hq).2 hr).1
    omega
  rw [h] at e
  have s := Nat.add_left_cancel e
  rcases Nat.le_total (level c (level b x y) z) (level c (level b p q) r) with le|ge
  · have w := along hz hr s le
    have k := along hy hq h w.1
    exact Or.inl ⟨k.1,k.2,w.2⟩
  have w := along hr hz s.symm ge
  have k := along hq hy h.symm w.1
  exact Or.inr ⟨k.1,k.2,w.2⟩
def repeatedWidth (a b c : Nat) :=
  width a b c + width a (7-b) (6-c) + width (7-a) b (6-c) + width (7-a) (7-b) c
def limited (a b c : Nat) := min (width a b c) (3*(a+b+c-7))
def signedWidth (a b c : Nat) :=
  limited a b c + limited a (7-b) (7-c) + limited (7-a) b (7-c) + limited (7-a) (7-b) c
def majority (a : Nat) := max a (7-a)
def survivor (a b c : Nat) : Bool :=
  let x := majority a
  let y := majority b
  let z := majority c
  (x == 4 && y == 4 && z == 4) || (x == 7 && y == 7 && z == 7) ||
  (x == 5 && y == 4 && z == 4) || (x == 4 && y == 5 && z == 4) ||
  (x == 4 && y == 4 && z == 5)
def test (a b c : Nat) : Bool :=
  (if c ≤ 6 then decide (repeatedWidth a b c ≤ 33) else true) &&
  (if (a+b+c)%2 = 1 ∧ 35 ≤ signedWidth a b c then survivor a b c else true)
set_option maxHeartbeats 6000000 in
theorem all : (List.range 8).all fun a => (List.range 8).all fun b =>
    (List.range 8).all fun c => test a b c := by
  decide +kernel
theorem tested {a b c : Nat} (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7) :
    test a b c = true := by
  have h := all
  simp only [List.all_eq_true,List.mem_range] at h
  exact h a (by omega) b (by omega) c (by omega)
theorem repeated {a b c : Nat} (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 6) :
    repeatedWidth a b c ≤ 33 := by
  have h := tested ha hb (show c ≤ 7 by omega)
  simp [test,hc] at h
  exact h.1
theorem distinct {a b c : Nat} (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7)
    (odd : (a+b+c)%2 = 1) (large : 35 ≤ signedWidth a b c) :
    survivor a b c = true := by
  have h := tested ha hb hc
  simp [test,odd,large] at h
  exact h.2
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Chains
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
def mass : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => mass n x + if x.testBit n then 1 else 0
theorem bound (n x : Nat) : mass n x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [mass]
    split <;> omega
theorem add (n x y : Nat) (dis : x &&& y = 0) :
    mass n (x ||| y) = mass n x + mass n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d := congrArg (fun t : Nat => t.testBit n) dis
    simp only [Nat.testBit_and,Nat.zero_testBit] at d
    rw [mass,mass,mass,ih,Nat.testBit_or]
    cases a : x.testBit n <;> cases b : y.testBit n <;>
      simp [a,b] at d ⊢ <;> omega
def encode (m : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::l => m x ||| encode m l
theorem apart (m : Nat → Nat) (l : List Nat) (x : Nat)
    (h : ∀ y ∈ l, m x &&& m y = 0) : m x &&& encode m l = 0 := by
  induction l with
  | nil => simp [encode]
  | cons y l ih =>
    rw [encode,Nat.and_or_distrib_left,h y (by simp),ih (fun z hz =>
      h z (List.mem_cons_of_mem y hz))]
    rfl
theorem empty (n : Nat) : mass n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mass,ih]
def le (b c i j : Nat) : Bool :=
  decide (i / (b*c) ≤ j / (b*c)) && decide (i / c % b ≤ j / c % b) &&
    decide (i % c ≤ j % c)
def Apart (b c i j : Nat) := le b c i j = false ∧ le b c j i = false
def valid (a b c N : Nat) (m cost : Nat → Nat) :=
  (List.range (a*b*c)).all fun i =>
    (mass N (m i) == cost i) &&
      (List.range (a*b*c)).all fun j =>
        (m i &&& m j == 0) || le b c i j || le b c j i
structure Box (a b c : Nat) (l : List Nat) : Prop where
  ok : ∀ i ∈ l, i < a*b*c
  anti : l.Pairwise (Apart b c)
theorem width {a b c N : Nat} {m cost : Nat → Nat} (v : valid a b c N m cost = true)
    (l : List Nat) (p : Box a b c l) : (l.map cost).sum ≤ N := by
  have eq : (l.map cost).sum = mass N (encode m l) := by
    induction l with
    | nil => simp [encode,empty]
    | cons i l ih =>
      have chk := List.all_eq_true.mp v i (List.mem_range.mpr (p.ok i (by simp)))
      simp only [Bool.and_eq_true] at chk
      obtain ⟨eq,h⟩ := chk
      obtain ⟨none,r⟩ := List.pairwise_cons.mp p.anti
      have tail := ih ⟨fun j hj => p.ok _ (List.mem_cons_of_mem i hj),r⟩
      have dis : m i &&& encode m l = 0 := by
        apply apart
        intro j hj
        have test := List.all_eq_true.mp h j
          (List.mem_range.mpr (p.ok _ (List.mem_cons_of_mem i hj)))
        simpa only [(none j hj).1,(none j hj).2,Bool.or_false,beq_iff_eq] using test
      rw [List.map_cons,List.sum_cons,tail,encode,add N _ _ dis,beq_iff_eq.mp eq]
  rw [eq]
  exact bound _ _
def read (N data i : Nat) := (data >>> (N*i)) % (2^N)
def p3 (x : Nat) := if x = 1 then 0 else 3
def p4 (x : Nat) := if x = 0 ∨ x = 3 then 6 else 3
def price (v : Nat) := max v (2*v - 12)
def h333 (i : Nat) := price (p3 (i/9) + p3 (i/3%3) + p3 (i%3))
def h443 (i : Nat) := price (p4 (i/12) + p4 (i/3%4) + p3 (i%3))
def h533 (i : Nat) := if i / 9 = 2 then 2 else 3
def h544 (i : Nat) := if i / 16 = 2 then 2 else 3
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
/- Rows and vertices are unbounded identifiers. Any point shared by two rows
contributes once to the total number of repeated vertices. -/
abbrev Assignment := Nat → Nat → Prop
def repeated (P : Assignment) (p : Nat) := ∃ i j, i ≠ j ∧ P i p ∧ P j p
structure Game where
  duty : Nat → Nat → Bool
  part : Nat → Nat
  ban : Nat → Nat
  cut : Nat → Nat
  cap : Nat
structure Model (G : Game) (P : Assignment) : Prop where
  need : ∀ i j, G.duty i j → ∃ p, P i p ∧ (G.part j).testBit p
  anti : ∀ i p, P i p → ∀ j q, P j q → p ≠ q → (G.ban p).testBit q = false
  same : ∀ i p, P i p → ∀ q, P i q → p ≠ q → (G.cut p).testBit q = false
  few : ∀ L : List Nat, L.Nodup → (∀ p ∈ L, repeated P p) → L.length ≤ G.cap
structure State where
  free : Nat → Nat
  known : Nat → Nat
structure Holds (S : State) (P : Assignment) : Prop where
  free : ∀ i p, P i p → (S.free i).testBit p
  known : ∀ i p, (S.known i).testBit p → P i p
def initial (pool : Nat → Nat) : State := ⟨pool, fun _ => 0⟩
def drop (a b : Nat) := a ^^^ (a &&& b)
set_option maxHeartbeats 900000 in
theorem retained {a b q : Nat} (h : a.testBit q) (h' : b.testBit q = false) :
    (drop a b).testBit q := by simp [drop,Nat.testBit_xor,Nat.testBit_and,h,h']
def takeV (G : Game) (S : State) (i p : Nat) : State :=
  ⟨fun j => (drop (S.free j) (if i == j then G.ban p ||| G.cut p else G.ban p)) ||| (S.free j &&& 2^p),
   fun j => if i == j then S.known j ||| 2^p else S.known j⟩
def skipV (S : State) (i p : Nat) : State :=
  ⟨fun j => if i == j then drop (S.free j) (2^p) else S.free j, S.known⟩
variable {G : Game} {P : Assignment} {S : State} {i p : Nat}
set_option maxHeartbeats 900000 in
theorem Holds.take (h : Holds S P) (m : Model G P) (hp : P i p) : Holds (takeV G S i p) P := by
  constructor
  · intro j q hq
    dsimp [takeV]
    rw [Nat.testBit_or,Nat.testBit_and,h.free j q hq,Bool.true_and,Nat.testBit_two_pow,Bool.or_eq_true]
    by_cases he : p = q
    · exact Or.inr (decide_eq_true he)
    left
    apply retained (h.free j q hq)
    have a := m.anti i p hp j q hq he
    by_cases hij : i = j
    · subst j
      simp [Nat.testBit_or, a, m.same i p hp q hq he]
    simp [hij,a]
  · intro j q hq
    by_cases hij : i = j
    · subst j
      simp [takeV,Nat.testBit_or,Nat.testBit_two_pow] at hq
      rcases hq with hq|rfl
      · exact h.known i q hq
      exact hp
    exact h.known j q (by simpa [takeV,hij] using hq)
set_option maxHeartbeats 900000 in
theorem Holds.skip (h : Holds S P) (hp : ¬P i p) : Holds (skipV S i p) P := by
  refine ⟨?_,h.known⟩
  intro j q hq
  by_cases hij : i = j
  · subst j
    simp only [skipV,beq_self_eq_true,if_true]
    have hn : p ≠ q := fun h => hp (h.symm ▸ hq)
    exact retained (h.free i q hq) (by simp [hn])
  simpa [skipV,hij] using h.free j q hq
abbrev Record := Nat × Nat × Nat
def overflow (G : Game) (S : State) (L : List Record) : Bool :=
  G.cap < L.length && decide ((L.map Prod.fst).Nodup) &&
    L.all fun r => r.2.1 != r.2.2 && (S.known r.2.1).testBit r.1 && (S.known r.2.2).testBit r.1
set_option maxHeartbeats 900000 in
theorem Holds.short (h : Holds S P) (m : Model G P) (L : List Record)
    (z : overflow G S L) : False := by
  simp only [overflow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at z
  have e : (L.map Prod.fst).length ≤ G.cap := by
    apply m.few _ z.1.2
    intro p hp
    obtain ⟨r,a,rfl⟩ := List.mem_map.mp hp
    have w := z.2 r a
    exact ⟨_,_,w.1.1,h.known _ _ w.1.2,h.known _ _ w.2⟩
  rw [List.length_map] at e
  exact Nat.not_lt.mpr e z.1.1
set_option maxHeartbeats 900000 in
theorem Holds.meets (h : Holds S P) (m : Model G P) (i j : Nat)
    (a : G.duty i j) : S.free i &&& G.part j ≠ 0 := by
  obtain ⟨p,w,q⟩ := m.need i j a
  have h1 := h.free i p w
  intro e
  have hm := congrArg (fun b : Nat => b.testBit p) e
  simp [Nat.testBit_and,h1,q] at hm
inductive Proof where
  | empty (i j : Nat)
  | many (L : List Record)
  | split (i p : Nat) (yes no : Proof)
def verify (G : Game) (S : State) : Proof → Bool
  | .empty i j => G.duty i j && S.free i &&& G.part j == 0
  | .many L => overflow G S L
  | .split i p yes no => verify G (takeV G S i p) yes && verify G (skipV S i p) no
set_option maxHeartbeats 900000 in
theorem sound (m : Model G P) (c : Proof) (h : Holds S P) (v : verify G S c) : False := by
  induction c generalizing S with
  | empty i j =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at v
    exact h.meets m i j v.1 v.2
  | many L => exact h.short m L v
  | split i p yes no ihy ihn =>
    simp only [verify,Bool.and_eq_true] at v
    by_cases a : P i p
    · exact ihy (h.take m a) v.1
    exact ihn (h.skip a) v.2
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Chains
theorem pigeon {n m : Nat} (f : Nat → Nat)
    (ok : ∀ i, i < n → f i < m)
    (inj : ∀ i, i < n → ∀ j, j < n → f i = f j → i = j) : n ≤ m := by
  induction n generalizing f m with
  | zero => omega
  | succ n ih =>
    have fn := ok n (by omega)
    let g := fun i => if f i < f n then f i else f i - 1
    have away (i) (hi : i < n) : f i ≠ f n := fun e => by
      have := inj i (by omega) n (by omega) e
      omega
    have cut : ∀ i, i < n → g i < m-1 := by
      intro i hi
      have := away i hi
      have := ok i (by omega)
      unfold g
      split <;> omega
    have distinct : ∀ i, i < n → ∀ j, j < n → g i = g j → i = j := by
      intro i hi j hj e
      have := away i hi
      have := away j hj
      apply inj i (by omega) j (by omega)
      unfold g at e
      split at e <;> split at e <;> omega
    have := ih g cut distinct
    omega
structure Entry where
  s : Bool
  t : Bool
  x : Nat
  y : Nat
  z : Nat
def pick (a b : Nat) (s : Bool) := if s then a else b-a
def Fits (a b c k : Nat) (p : Entry) :=
  p.x < pick a 7 p.s ∧ p.y < pick b 7 p.t ∧ p.z < pick c k (p.s == p.t)
def Sep (p q : Entry) : Prop :=
  p.s = q.s → p.t = q.t →
    ¬ ((p.x ≤ q.x ∧ p.y ≤ q.y ∧ p.z ≤ q.z) ∨
       (q.x ≤ p.x ∧ q.y ≤ p.y ∧ q.z ≤ p.z))
def group (l : List Entry) (s t : Bool) := l.filter fun p => (p.s == s && p.t == t)
theorem group_size (l : List Entry) :
    l.length = (group l true true).length + (group l true false).length +
      (group l false true).length + (group l false false).length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases hs : p.s <;> cases ht : p.t <;>
      simp [group,hs,ht] at ih ⊢ <;> omega
theorem bins_size {a b c k : Nat} {l : List Entry}
    (ok : ∀ p ∈ l, Fits a b c k p) (anti : l.Pairwise Sep) (s t : Bool) :
    (group l s t).length ≤ width (pick a 7 s) (pick b 7 t) (pick c k (s == t)) := by
  let q := group l s t
  let A := pick a 7 s
  let B := pick b 7 t
  let C := pick c k (s == t)
  let dummy : Entry := ⟨false,false,0,0,0⟩
  let e := fun (i : Nat) => q[i]?.getD dummy
  have read (i) (hi : i < q.length) : e i = q[i] := by
    simp [e,hi]
  have at_i (i) (hi : i < q.length) :
      (e i).s = s ∧ (e i).t = t ∧ (e i).x < A ∧ (e i).y < B ∧ (e i).z < C := by
    have mem : e i ∈ group l s t := by rw [read i hi]; exact List.getElem_mem _
    obtain ⟨hl,v⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    have h := ok _ hl
    unfold Fits at h
    rw [v.1,v.2] at h
    exact ⟨v.1,v.2,h⟩
  have pw : q.Pairwise Sep := anti.filter _
  let code := fun i => slot A B C (e i).x (e i).y (e i).z
  have diff (i) (hi : i < q.length) (j) (hj : j < q.length) (lt : i < j) : code i ≠ code j := by
    intro eq
    obtain ⟨s₁,t₁,x₁,y₁,z₁⟩ := at_i i hi
    obtain ⟨s₂,t₂,x₂,y₂,z₂⟩ := at_i j hj
    have sep : Sep (e i) (e j) := by
      rw [read i hi,read j hj]
      exact List.pairwise_iff_getElem.mp pw i j hi hj lt
    exact sep (s₁.trans s₂.symm) (t₁.trans t₂.symm) (aligned x₁ y₁ z₁ x₂ y₂ z₂ eq)
  apply pigeon code
  · intro i hi
    obtain ⟨_,_,x,y,z⟩ := at_i i hi
    exact slot_lt x y z
  intro i hi j hj eq
  rcases Nat.lt_trichotomy i j with lt|r|gt
  · exact (diff i hi j hj lt eq).elim
  · exact r
  exact (diff j hj i hi gt eq.symm).elim
theorem repeated_impossible {a b c : Nat} {l : List Entry}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 6)
    (ok : ∀ p ∈ l, Fits a b c 6 p) (anti : l.Pairwise Sep) :
    l.length ≤ 33 := by
  rw [group_size]
  apply Nat.le_trans _ (repeated ha hb hc)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (bins_size ok anti true true) (bins_size ok anti true false))
    (bins_size ok anti false true)) (bins_size ok anti false false)
def Demand (l : List Entry) (a b c : Nat) (s t : Bool) :=
  ∃ n : Nat, pick a 7 s + pick b 7 t + pick c 7 (s == t) = 7 + 2*n ∧
    (group l s t).length ≤ 6*n
theorem distinct_modes {a b c : Nat} {l : List Entry}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7)
    (ok : ∀ p ∈ l, Fits a b c 7 p) (anti : l.Pairwise Sep)
    (d : ∀ s t, Demand l a b c s t) (large : 35 ≤ l.length) :
    survivor a b c = true := by
  have each (s t) : (group l s t).length ≤
      limited (pick a 7 s) (pick b 7 t) (pick c 7 (s == t)) := by
    obtain ⟨n,e,bound⟩ := d s t
    have := bins_size ok anti s t
    unfold limited
    omega
  apply distinct ha hb hc
  · obtain ⟨n,e,_⟩ := d true true
    change a+b+c = 7 + 2*n at e
    omega
  apply Nat.le_trans large
  rw [group_size]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (each true true) (each true false)) (each false true)) (each false false)
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Chains
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
def mask333 := read 36 0x57a41081b2000051a4884002040001a408180000059a000000a6400009aa61800000ff800000000000784100032000000078840000000012400000000000260000000400019a005800000007e00000000057a410000762000001fa600000001865000005800000007e000000001ff0000000fc0000001ff
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem test333 : valid 3 3 3 36 mask333 h333 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem width333 (l : List Nat) (box : Box 3 3 3 l) :
    (l.map h333).sum ≤ 36 := width test333 l box
def mask443 := read 102 0xda626c8606400004000408041c82060800000005e401285001805101100000000004001a12180003000220001520a20800100000000000003b817000401000000000000000002800820100400000000313080548019300000000000000000ef07c00000000000000000000042a002680028a00000001016610f80056c00000000000000003ffff000000000000000000000000000000000000ca424486020000040004000414820600000000002400281001805101100000000004001812080003000020000001a0010011000000000000000009804a1400400000000000000001000300c0000000031200000064804004000000000000000003f01300000000000000000000002200028a000000010166000000fec00000000000000000000003ffc0000000000000000000000000000000ca42448602000000000008001c820608000000000000002000f059013000000000000012101800030002200000000000484160000000000000000000033c04c00000000000000000000300c0000080031200000000000c1510000000000000000000003f01300000000000000000000002aa00000001816600000000000fec00000000000000000000003ffc00000000000000000000000000da626c86064000000000000003e98e10000000000000000000ffdf013000000000000000000000011a23a190000000000000000207ec000000000000000000007fc04c00000000000000000000008009fa64000000000000000003fb00000000000000000000000fff00000000000000000000000003ffff0000000000000000000007ff80000000000000000000003ffff
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem test443 : valid 4 4 3 102 mask443 h443 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem width443 (l : List Nat) (box : Box 4 4 3 l) :
    (l.map h443).sum ≤ 102 := width test443 l box
def mask533 := read 24 0xa400430004104000041200a0081a0000200801c10000d000000000a400430004104000041200a0080e00002008012180003800000000240041000010400004100020080600000008010180000180000000a4004300005040000412002208007000000c01000e00000e000000a40001a00001c0000016000038000038000007000007000007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem test533 : valid 5 3 3 24 mask533 h533 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem width533 (l : List Nat) (box : Box 5 3 3 l) :
    (l.map h533).sum ≤ 24 := width test533 l box
def mask544 := read 38 0x1c000000130000000310000208020000001500000008200080200400200304000000000080c00001800800041040000032000000001081000000c080000003020000000e00000000000000001c000000130000000310000208020000001500000008200080200400200106000000000080c00001080800003040000001c0000000008100800003040000000e0000000038000000000000000c0000001100000002100000080200000014000000002000800004002000060000000000804000000808000000600000000180000000008080000006000000001800000000600000000000001c0000001300000003100000080a00000015000000006000800005002000001c0000000005400000003800000000e0000000038000000001c000000007000000001c000000007000000000001c0000001300000001500000000e00000000001c00000003800000007000000001c0000000001c00000003800000000e0000000038000000001c000000007000000001c000000007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem test544 : valid 5 4 4 38 mask544 h544 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem width544 (l : List Nat) (box : Box 5 4 4 l) :
    (l.map h544).sum ≤ 38 := width test544 l box
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
def dx (v : Nat) := v / 49
def dy (v : Nat) := v / 7 % 7
def dz (v : Nat) := v % 7
def mx (k : Nat) := 2^(49*k)-1
def my (k : Nat) := (2^(7*k)-1)*31828687130226401637050536789795514059715404495050094614691019248562308626412218127220737
def mz (k : Nat) := (2^k-1)*141086282971830186491807387752342946653331999825804695111810337068585314720010138291708818473802023041
def rangeAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && rangeAll n p
set_option maxHeartbeats 900000 in
theorem rangeAll.mp {n : Nat} {p : Nat → Bool} (h : rangeAll n p) :
    ∀ i, i < n → p i := by
  induction n with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rw [rangeAll,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih h.2 i lt
    exact h.1
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem masks : rangeAll 8 fun k => rangeAll 343 fun v =>
    ((mx k).testBit v == decide (dx v < k)) &&
    ((my k).testBit v == decide (dy v < k)) &&
    ((mz k).testBit v == decide (dz v < k)) := by decide +kernel
set_option maxHeartbeats 900000 in
theorem mask {k v : Nat} (hk : k ≤ 7) (hv : v < 343) :
    (mx k).testBit v = decide (dx v < k) ∧
    (my k).testBit v = decide (dy v < k) ∧
    (mz k).testBit v = decide (dz v < k) := by
  have a := rangeAll.mp (rangeAll.mp masks k (Nat.lt_succ_of_le hk)) v hv
  simp only [Bool.and_eq_true,beq_iff_eq] at a
  exact ⟨a.1.1,a.1.2,a.2⟩
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Chains
def marg (l : List Entry) (f : Entry → Bool) (s : Bool) :=
  (l.filter fun p => f p == s).length
def tilt (p : Entry) := p.s == p.t
theorem margin (l : List Entry) (f : Entry → Bool) (s : Bool) :
    marg l f s = pick (marg l f true) l.length s := by
  have h : marg l f true + marg l f false = l.length := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      cases b : f p <;> simp [marg,b] at ih ⊢ <;> omega
  cases s
  · change marg l f false = l.length - marg l f true
    omega
  · rfl
theorem incidence (l : List Entry) (s t : Bool) :
    marg l Entry.s s + marg l Entry.t t + marg l tilt (s == t) =
      l.length + 2 * (group l s t).length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases a : p.s <;> cases b : p.t <;> cases s <;> cases t <;>
      simp [marg,tilt,group,a,b] at ih ⊢ <;> omega
structure Row (a b c : Nat) (l : List Entry) : Prop where
  size : l.length = 7
  x : marg l Entry.s true = a
  y : marg l Entry.t true = b
  z : marg l tilt true = c
theorem row_mass {a b c : Nat} {l : List Entry} (h : Row a b c l) (s t : Bool) :
    pick a 7 s + pick b 7 t + pick c 7 (s == t) =
      7 + 2 * (group l s t).length := by
  have k := incidence l s t
  rw [margin l Entry.s s,margin l Entry.t t,margin l tilt (s == t),h.x,h.y,h.z,h.size] at k
  exact k
theorem group_total {a b c : Nat} {l : List (List Entry)}
    (rows : ∀ r ∈ l, Row a b c r) (s t : Bool) :
    (group l.flatten s t).length =
      l.length * ((pick a 7 s + pick b 7 t + pick c 7 (s == t) - 7) / 2) := by
  induction l with
  | nil => simp [group]
  | cons p l ih =>
    have m := row_mass (rows _ (by simp : p ∈ p :: l)) s t
    have rest := ih fun r hr => rows _ (List.mem_cons_of_mem p hr)
    unfold group at *
    rw [List.flatten_cons,List.filter_append,List.length_append,List.length_cons,
      Nat.succ_mul,rest]
    omega
theorem size_total {a b c : Nat} {l : List (List Entry)}
    (rows : ∀ r ∈ l, Row a b c r) : l.flatten.length = l.length * 7 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,
      (rows _ (by simp : p ∈ p :: l)).size,ih (fun r hr => rows _ (List.mem_cons_of_mem p hr))]
    omega
theorem all_demand {a b c : Nat} {m : List (List Entry)} {l extra : List Entry}
    (rows : ∀ r ∈ m, Row a b c r) (six : m.length = 6)
    (decomp : m.flatten.Perm (l ++ extra)) (s t : Bool) :
    Demand l a b c s t := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil m (show m ≠ [] by intro e; simp [e] at six)
  refine ⟨(group r s t).length,row_mass (rows _ hr) s t,?_⟩
  have amt := group_total rows s t
  have eq := (decomp.filter (fun p => p.s == s && p.t == t)).length_eq
  have k := row_mass (rows _ hr) s t
  rw [List.filter_append,List.length_append] at eq
  unfold group at *
  rw [six] at amt
  omega
theorem classify {a b c k : Nat} {m : List (List Entry)} {l extra : List Entry}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ k) (kind : k = 6 ∨ k = 7)
    (ok : ∀ p ∈ l, Fits a b c k p) (anti : l.Pairwise Sep)
    (six : m.length = 6) (sizes : ∀ r ∈ m, r.length = 7)
    (rows : k = 7 → ∀ r ∈ m, Row a b c r)
    (decomp : m.flatten.Perm (l ++ extra)) (few : extra.length ≤ 7) :
    k = 7 ∧ survivor a b c = true := by
  have len : m.flatten.length = 42 := by
    have tally : m.flatten.length = m.length * 7 := by
      clear rows six decomp
      induction m with
      | nil => rfl
      | cons p m ih =>
        rw [List.flatten_cons,List.length_append,List.length_cons,
          sizes _ (by simp : p ∈ p :: m),ih (fun r hr => sizes _ (List.mem_cons_of_mem p hr))]
        omega
    rw [tally,six]
  have eq := decomp.length_eq
  rw [List.length_append] at eq
  have large : 35 ≤ l.length := by omega
  rcases kind with rfl|rfl
  · have := repeated_impossible ha hb hc ok anti
    omega
  exact ⟨rfl,distinct_modes ha hb hc ok anti (all_demand (rows rfl) six decomp) large⟩
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Chains
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
def mask234 := read 18 0x1c00380070380000380070001c0007000038000e00038000e000001c00380070001c00001c0038000e000380001c00070001c0007
theorem test234 : valid 2 3 4 18 mask234 (fun _ => 3) = true := by decide +kernel
theorem width234 (l : List Nat) (box : Box 2 3 4 l) : 3*l.length ≤ 18 := by
  have h := width test234 l box
  have e : (l.map fun _ => 3).sum = (3 : Nat)*l.length := by
    clear h box
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [← e]
  exact h
def mid (d : Nat) (l : List Nat) := (l.filter fun i => i/d == 2).length
theorem mid_eq (d : Nat) (l : List Nat) :
    (l.map fun i => if i/d = 2 then 2 else 3).sum + mid d l = 3*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i/d = 2
    · simp [mid,h] at ih ⊢
      omega
    simp [mid,h] at ih ⊢
    omega
theorem profile544 {a b c d : List Nat} (ha : Box 5 4 4 a) (hb : Box 5 3 3 b)
    (hc : Box 2 3 4 c) (hd : Box 2 3 4 d) (m : mid 16 a + mid 9 b ≤ 6) :
    a.length + b.length + c.length + d.length ≤ 34 := by
  have p : (a.map h544).sum + mid 16 a = 3*a.length := mid_eq _ _
  have q : (b.map h533).sum + mid 9 b = 3*b.length := mid_eq _ _
  have x := width544 a ha
  have y := width533 b hb
  have z := width234 c hc
  have t := width234 d hd
  omega
abbrev Uses := List (Nat × Nat)
def units (l : Uses) := (l.map Prod.snd).sum
def paid (f : Nat → Nat) (l : Uses) := (l.map fun p => p.2 * f p.1).sum
def unit333 (i : Nat) := p3 (i/9) + p3 (i/3%3) + p3 (i%3)
def unit443 (i : Nat) := p4 (i/12) + p4 (i/3%4) + p3 (i%3)
def two (l : Uses) := ∀ p ∈ l, p.2 = 1 ∨ p.2 = 2
theorem charge (f : Nat → Nat) (l : Uses) (ok : two l) :
    12*l.length + paid f l ≤ ((l.map Prod.fst).map (fun i => price (f i))).sum + 12*units l := by
  unfold paid units
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    have h := ih fun q hq => ok q (List.mem_cons_of_mem p hq)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have one : 12 + p.2*f p.1 ≤ price (f p.1) + 12*p.2 := by
      unfold price
      rcases ok p (by simp) with e|e <;> rw [e] <;> omega
    omega
theorem box333 {l : Uses} (h : Box 3 3 3 (l.map Prod.fst)) (ok : two l) :
    12*l.length + paid unit333 l ≤ 36 + 12*units l := by
  have b : ((l.map Prod.fst).map (fun i => price (unit333 i))).sum ≤ 36 := width333 _ h
  exact Nat.le_trans (charge unit333 l ok) (Nat.add_le_add_right b _)
theorem box443 {l : Uses} (h : Box 4 4 3 (l.map Prod.fst)) (ok : two l) :
    12*l.length + paid unit443 l ≤ 102 + 12*units l := by
  have b : ((l.map Prod.fst).map (fun i => price (unit443 i))).sum ≤ 102 := width443 _ h
  exact Nat.le_trans (charge unit443 l ok) (Nat.add_le_add_right b _)
theorem profile444 {a b c d : Uses} (ha : Box 3 3 3 (a.map Prod.fst))
    (hb : Box 4 4 3 (b.map Prod.fst)) (hc : Box 4 4 3 (c.map Prod.fst))
    (hd : Box 4 4 3 (d.map Prod.fst))
    (ca : two a) (cb : two b) (cc : two c) (cd : two d)
    (size : units a + units b + units c + units d = 42)
    (balanced : paid unit333 a + paid unit443 b + paid unit443 c + paid unit443 d =
      3*6*((3+0+3)+(6+3+3+6))) :
    a.length + b.length + c.length + d.length ≤ 34 := by
  have x := box333 ha ca
  have y := box443 hb cb
  have z := box443 hc cc
  have w := box443 hd cd
  omega
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
theorem mass_full {N x j : Nat} (e : mass N x = N) (hj : j < N) :
    x.testBit j = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    have b := bound n x
    rw [mass] at e
    split at e
    · next t =>
      by_cases h : j = n
      · exact h.symm ▸ t
      exact ih (by omega) (by omega)
    omega
theorem encode_mem {m : Nat → Nat} {j : Nat} (l : List Nat)
    (h : (encode m l).testBit j = true) : ∃ x ∈ l, (m x).testBit j = true := by
  induction l with
  | nil => simp [encode] at h
  | cons p l ih =>
    rw [encode,Nat.testBit_or] at h
    by_cases hp : (m p).testBit j = true
    · exact ⟨p,by simp,hp⟩
    have hy : (m p).testBit j = false := by simp_all
    rw [hy,Bool.false_or] at h
    obtain ⟨x,hx,bit⟩ := ih h
    exact ⟨x,List.mem_cons_of_mem _ hx,bit⟩
def rank (i : Nat) := i/49 + i/7%7 + i%7
theorem comparable {m cost : Nat → Nat} (cert : valid 7 7 7 243 m cost = true)
    {i j b : Nat} (hi : i < 343) (hj : j < 343)
    (ib : (m i).testBit b = true) (jb : (m j).testBit b = true)
    (r : rank i ≤ rank j) : le 7 7 i j = true := by
  have chk := List.all_eq_true.mp cert i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at chk
  have q := List.all_eq_true.mp chk.2 j (List.mem_range.mpr hj)
  have nz : m i &&& m j ≠ 0 := by
    intro e
    have h := congrArg (fun v : Nat => v.testBit b) e
    simp [Nat.testBit_and,ib,jb] at h
  have alt : le 7 7 i j = true ∨ le 7 7 j i = true := by simpa [nz] using q
  rcases alt with p|p
  · exact p
  have eq : i = j := by
    clear chk q cert nz
    simp [le] at p
    unfold rank at r
    omega
  subst j
  exact p
theorem strict {i j : Nat} (h : le 7 7 i j = true) (r : rank j ≤ rank i) : i = j := by
  simp [le] at h
  unfold rank at r
  omega
theorem trans {i j k : Nat} (h : le 7 7 i j = true) (e : le 7 7 j k = true) :
    le 7 7 i k = true := by
  simp [le] at h e ⊢
  omega
theorem equal {l : List Nat} (pw : l.Pairwise (Apart 7 7)) {i j : Nat}
    (hi : i ∈ l) (hj : j ∈ l) (e : le 7 7 i j = true) : i = j := by
  induction l with
  | nil => simp at hi
  | cons p l ih =>
    obtain ⟨none,w⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hi with a|a <;> rcases List.mem_cons.mp hj with b|b
    · exact a.trans b.symm
    · subst i
      rw [(none j b).1] at e
      contradiction
    · subst j
      rw [(none i a).2] at e
      contradiction
    exact ih w a b
def Full (m : Nat → Nat) (l : List Nat) :=
  ∀ b, b < 243 → ∃ i ∈ l, (m i).testBit b = true
theorem saturated {m cost : Nat → Nat} (cert : valid 7 7 7 243 m cost = true)
    {l : List Nat} (box : Box 7 7 7 l) (large : 243 ≤ (l.map cost).sum) : Full m l := by
  have eq : (l.map cost).sum = mass 243 (encode m l) := by
    clear large
    induction l with
    | nil => simp [encode,empty]
    | cons i l ih =>
      have chk := List.all_eq_true.mp cert i (List.mem_range.mpr (box.ok i (by simp)))
      simp only [Bool.and_eq_true] at chk
      obtain ⟨eq,h⟩ := chk
      obtain ⟨none,r⟩ := List.pairwise_cons.mp box.anti
      have tail := ih ⟨fun j hj => box.ok _ (List.mem_cons_of_mem i hj),r⟩
      have dis : m i &&& encode m l = 0 := by
        apply apart
        intro j hj
        have test := List.all_eq_true.mp h j
          (List.mem_range.mpr (box.ok _ (List.mem_cons_of_mem i hj)))
        simpa only [(none j hj).1,(none j hj).2,Bool.or_false,beq_iff_eq] using test
      rw [List.map_cons,List.sum_cons,tail,encode,add 243 _ _ dis,beq_iff_eq.mp eq]
  rw [eq] at large
  intro b hb
  exact encode_mem l (mass_full (Nat.le_antisymm (bound _ _) large) hb)
def Arc (m : Nat → Nat) (q j : Nat) :=
  ∃ b, b < 243 ∧ (m q).testBit b = true ∧ (m j).testBit b = true
theorem sibling {m cost : Nat → Nat} (cert : valid 7 7 7 243 m cost = true)
    {l : List Nat} (box : Box 7 7 7 l) (full : Full m l)
    {i j q : Nat} (hi : i ∈ l) (hj : j < 343) (hq : q < 343)
    (top : ∀ k ∈ l, rank k ≤ rank i)
    (same : rank i = rank j) (step : rank q + 1 = rank i)
    (qi : le 7 7 q i = true) (edge : Arc m q j) : j ∈ l := by
  obtain ⟨b,hb,qb,jb⟩ := edge
  obtain ⟨k,hk,kb⟩ := full b hb
  have kr := top k hk
  have kj := comparable cert (box.ok k hk) hj kb jb (by omega)
  by_cases e : rank j ≤ rank k
  · exact (strict kj e) ▸ hk
  have kq := comparable cert (box.ok k hk) hq kb qb (by omega)
  have := equal box.anti hk hi (trans kq qi)
  subst k
  omega
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
def row777 (i : Nat) := (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x1e0000000003f000000000000000000000000007c00000000000000000000000000000007e00000018000000000000000000f800000000000000000000000000000000000000030000030000000000001f00000000000000000000000000000000000000000000006000000000000fe00000000000000000000000000000000000000000000000000000000001ff0000000000000000000000000000000000000000000000000000000003ffe0000000000000000000000000000000000000000000000000000000007fff else (if i < 2 then 0x11e00000000007000000000000000000000000007c00000000000000000003c0000000000800000000800000000000000f800000000000000000000000000000000001000000004000001000000001f000000000000000000000000000000000000000000008000000000000007e00400000000000000000000000000000000000000000000000000000000fe00020000000000000000000000000000000000000000000000000000003fc1c000000000000000000000000000000000000000000000000000000007ff8002 else 0x30000000000007000000000000000000000000003c00000000000000000005c0000000000000000000000000000000000780000000000000000000000080000000000200000000400000000007000000000000000000000000000000000000000040000000000000000001e000400000000000000000000000000000000000000000000000000000003e000020000000000000000000000000000000000000000000000000000007c00200180000000000000000000000000000000000000000000000000000f8000078000)) else (if i < 4 then 0x60000000000007000000000000000000000000003c00000000000000000008c0000000000000000000000004000000000780000000000000000000000100000000000200000000000000800007000000000000000000000000000020000000000000000000000000f000010000000000000000000000000000000000000000000000000000001f000002000000000000000000000000000000000000000000000000000007e00000000000180000000000000000000000000000000000000000000000fc000000000038000 else (if i < 5 then 0x40000000000007000006000000000000000000001c00000000000000000000c00000000000000000c000000400000000038000000000000000000000000000000000020000001c000000000003000000000000000000000000000000000000000000000003800000e000000000000000000000000000000000000000000000000000007c00000100000000000000000000000000000000000000000000000000001f800004000000000000100000000000000000000000000000000000000003f8000000000000000030000 else 0x3c07000006000000000000400000001c00000000000000000000c00000000f800000000000000000000800038000000000000000000000000000000001f000000004000000000003000000000000000000000000000000000000007e00000000000000c00000000000000000000000000000000000000000000fc00000000c0000000000000000000000000000000000000000000000000ff80000001000000000000000000010000000000000000000000000000001ffc000000008000000000000000010000))) else (if i < 9 then (if i < 7 then 0x3f80600000000380000000000000080000000000c000000000000000000007f00c00000000800000000000000100000000001800000000000000000000fe00000000000000000000000000200000200000000000000000000000001fc00000000004000000000000000400000000000000000000000000000003fc0000000000000000000040000000000000000000000000000000000000ff8000000000e000000000000000000000000000010000000000000000001ffe00000000000c000000000000000000000000010000 else (if i < 8 then 0x20000000078000000000000003800000000000000000001f0000000000000000000000f0000000000010000000000010000000000003e000000000000000000000000000000000020000000004000000020000007c00000000000000000000000000000000000000000000800000000000001f800008000000000000000000000000000000000000000000000000000003f80000010000000000000000000000000000000000000000000000000003ff00020000000000000000000000000000000000000000000000000000007ff8000001 else 0x200000000000001e0000000000000000000000000002001e00000400000000000000000000000000001000800000000800000007c00000800000000000000000000000000000000000000000040000000100f800000000000000000000000000000000000000000000000000000000001f001000000400000000000000000000000000000000000000000000000003e000080000020000000000000000000000000000000000000000000000007c03800000400000000000000000000000000000000000000000000000000ff00018000002)) else (if i < 10 then 0x20000000000001000000000000000000000000800002001e00000000000000000000000000100000001000000000000000100007800000000000000000000000000000000000000000000000040400030000000001000000000000000000000000000000000000000000000000006000000010240000000000000000000000000000000000000000000000000c000000000c020000000000000000000000000000000000000000000000018000000380a0000000000000000000000000000000000000000000000000300000700018040000 else (if i < 11 then 0x20000000000002000000000000000002000000800000001c000002000000000000000000000000000010000000004000000000078000004000000000000000000000000000000000000000000c000001000000400100000000000000000000000000000000000000000007000000000000101000000000000000000000000000000000000000000000e000000000000020080000000000000000000000000000000000000000001c000000000000038000008000000000000000000000000000000000000003800000000000700008008000 else 0x20000000000004000000000000000002000000800000001c4000000000000000000000000000000000800000000000000008400380000800000000000000000000000000000000100020000004000001000000000100000000000000000000000000000000020000000006000000020000001000000000000000000000000000000000007000000000000000001000000008000000000000000000000000000000000e000000000000000040000003800000000000000000000000000000000001c000000000000000000000700008020000)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x2000000070000000000000004000000c0000008000000018400000000000000000000e000000000000800000000180000008000200000020000000000000000001c0000000000000000000003440000000000000000000000000000000000038000000000000000000000600000008000000100000000000000000000007000000000000300000000000800000000000000800000000000000000003e000000000000000000000010000000000000380000000000000000000007e0000000000000000000000008000000000700008000000 else (if i < 14 then 0xc000000000000040000004000000000d000000400010c000a00000000000180000000000000000000080800000002000000800021800140000000000030000000000000000000000000000000400000000000320028000000000006000000000000000000000040000000000000000000060105000000000000c0000000000040000000000000000000040000000000c000a0000000000018000000100800000000000e00000000000000000000180004001000000003000000002000e00000000000c000000000000000000700008010000 else 0x4000000000780000000000000038000000000000000000001000000000000e00000004000000000000000000000000010000000e000000000000000000000000008000000000000200000000000000000021c000000000000000000000000000000000000000400000000000000000007800000000008000000000000000000000000000000000000000000000000f800000000000100000000000000000000000000000000000000000000007f00000000020000000000000000000000000000000000000000000000000ff0000000000001)) else (if i < 16 then 0x4000000000000001e00000000008000000000040000000000000004000000400000000000000000000000008000000008038000000000008000000000000000000000000000000020000000000000007001000000000000000000000000000000000000000000000000000000000e000400000000000400000000000000000000000000000000000000000001c000080000000000020000000000000000000000000000000000000000007800600000000000400000000000000000000000000000000000000000000fc00010000000000002 else (if i < 17 then 0x1000000000000800020000004000002000200000000000040000000000000100000000000000004000003000000000000000000000000000000000000000000002000000000800400000000000000000000000000000000000000000000000000000000100000000004000000040000000000000000000000000000000000000000020000000000080000000200000000000000000000000000000000000000004000004000600000002000000000000000000000000000000000000000000c000000c00010000000040000 else 0x20000001000008000200000040000000000000002000000400000000000000000000210000000000000000000040000004000000000000000000000000000000060000000000000000000000040000000000000000000000000000000000008000000000000000000040010000000000000000000000000000000000001000000000000000000000800200000000000000000000000000000000000200000000000000040006000000000008000000000000000000000000000040000000004000000c00010000000008000))) else (if i < 21 then (if i < 19 then 0x40000000000001000008000200000040000000004000000000000400000008000000000000000000000000000000040018000000000000000000000001000000000000020002000000000000000000000000000000000000000000200000000000000000000000000000002040000000000000000000000000040000000000000000000000000000000100800000000000000000000000008000000000000000000000000000040406000000000000000000000000001000000000000000000000004000000c00010000000020000 else (if i < 20 then 0x20000000044000000000000000008000200800000000840000000000000004400000000000000000000000000000000100000040108000002000000000800000000000000000000020000000000060000000020000000000000000100000000000000000000000000000000004000008044000000000000000020000000000000000000000300000000000800000000800000000000000004000000002000000000000000000000001000000002000038000000000000e00000000000000000000000000000004008000c00010000000000000 else 0x120000000000400000000008000000000000000002181400000000000000024000000000080000000001008000000000000000430000000000000000004000000000010000000000200000000000000000006000200000000000000800000000002000000000000400000000000000000c000010000000000001000000000004040000000020000000000040000001000000000000000000200000000100800000000000e00000000000000000200000000001000000040000000002000e00000000000c000000000000000000400000010000)) else (if i < 22 then 0x40000000000780000000000000030000000004000000000001000000000008200000004000000000000000000000000010800000e000000000000000010000000020000000000000000000000000001c000200000000000000000000000000040000000000000000000000000007800000000000000008000000000000000000000000000000000000000000f800000000000000000100000000000000000000000000000000000000007f00000000000000020000000000000000000000000000000000000000000ff0000000000000000001 else (if i < 23 then 0x44000000000000001e00000000000001000000000000000000000004000000000000000000000000000000008000e000180000000000000080000000000000000000000000000000000000001c0000080001000000000000000000000000000000000000000000000000038000040000000000000000040000000000000000000000000000000000007000000800000000000000000200000000000000000000000000000000001e000060000000000000000040000000000000000000000000000000000003f0000010000000000000000002 else 0x40000000000000010000004000000001000000000000020002000000000000000000000000001000000800000000400000030000000000000000000000000000000000000000000100000000000004080000000000000000000000000000000000000000000020000000000000040000000000000400000000000000000000000000000004000000000000000800000000000002000000000000000000000000000000800000001000006000000000000020000000000000000000000000000000180000000030000010000000000000040000))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 0x40000000100000000000004000000001000000000000000002000002000000000000020000000000000010000000400000000000040000004000000000000000004000000000000000000000000000080000000040000000000000000000000800000000000000000000000000040000000010000000000000000000000100000000000000000000000000000800000000200000000000000000000020000000000000000000001000006000000000000000008000000000000004000000000000080000000030000010000000000000008000 else (if i < 26 then 0xc0000000100000000000000000000001000000040000000002000000000010000000000000000000000010000000400000000000050000000000000002000000000000000000000000002000000000080000000000000000000000400000000000000000000000000000000000040002000000000000000000080000000000000000000000000000000000000800100000000000000000010000000000000000000000000000001000000040404000000000000000002000000000000000000000080000000030000010000000000000020000 else 0xe000000001000000000000000000000b000000400000000000000000000000000000002000000000000010000001400000080000040000002000000000000000000400000000000000000000200040090000000000000000000000000000000080000000000000000000040000042008000000000000000000000000000010000000000000100000008000000c00000000000000000000000000000002000000000000000000001001000080000000038000000000000200000000000000000000080000000004008010c00010000000000000)) else (if i < 28 then 0x20800000020004028002002100000000000000000000000000000000000004108000000000805000000420000000000000000000000000000000000000800000000000100a000000042000000000000000000000000000000000001004000000000204400000008000000000000000000000000000040000000220000000000040080000001000000000000000000000000100000000000040e00000000000000000000202000001000000000000000002000e00000008000c000000000000000000400000010000 else (if i < 29 then 0x100000000000780000000000000030000000004000000000001000000000020200000004000000000000000000018000000000000e00000000000000004000000002000000000000000000003000000040002000000000000000000800000000000000000000000000001e000000000000000000000000800000000000000000000000000000000003e00000000000000000000000001000000000000000000000000000000001fc00000000000000000000002000000000000000000000000000000000003fc00000000000000000000000001 else 0x104000000000000001e000800000000000000000000000000000000040000000000000000000000000100000080088000180000000000000080000000000000000000000000000038000000000000000000030000000000000000000000000000000000000007000000008000000000000000000000000400000000000000000000000000e000000002000000000000000000000000020000000000000000000000003c000000180000000000000000000000004000000000000000000000000007e00000000400000000000000000000000002))) else (if i < 33 then (if i < 31 then 0x104000000400000000000080000000000000000000000020000000004000000000000080000001000000000000008000000030000000000000000000000000000010000000000001000000000000004000000000000000000000000000000002000000000000000000000800000000000000000000400000000000000000400000000000000000000020000000000000000000002000000000000000080000000000020000000180000000000000000000020000000000000000018000000000000600000000400000000000000000000040000 else (if i < 32 then 0x304000000400000000000004000000000000000000000000000000004000040000000000000000000000000000008000000030000000000004000000008000000000000000000001000000000000000000000000040000000000001000000000000000000000000000000800000000000000010000000000000200000000000000000000000000000020000000000000000200000000000040000000000000000000000000000080000006000000000000000008000008000000008000000000000600000000400000000000000000000008000 else 0x30400000000000000000000000000001000000000000000000200000400000000000000000000000000000000000a000000030000010000000000000000000000000000000000001000002000400000000000000000000000000000000000000000000000000000000000880000000002000000000000000000000000000000000000000000000000030000000000100000000000000000000000000000000000000000000000082000000040404000000000000000000000000000000000000000600000000430000000000000000000020000)) else (if i < 34 then 0x4000000010000000000010000000010000000280020000000000004000000000000000000000000002000000008000000070004000000002000000000000000000000000000001400000000000040008000800000000000000000000000000000000000000080000000800000001008100000000000000000000000000000000000000010100000020000000200020000000000000000000000000000000000000002000000080001000040004000018000000000000200000000000000000000600000000004008000c00010000000000000 else (if i < 35 then 0x800000000000000000004004000044000000018000020000000008000000100000000000000000000800880008800000002000000000000001000000020000000000000000000100100001000000000000000002000000200000004000000000000000000000020000280000004000000000000000040000000800000000000040000000004000042000000000000000000000008000000100000000100000000000000e00008000000000000000002000001000000020000000002000e00000020000c000000000000000000000000010000 else 0x78000003e000000030000000004000000000001000000000000200000004000000007c00000000010000000000000e00000000000000000000000002000000000fc00000000000000000400000000000000000000000000000000000000001f800000000100000000000000000000000008000000000000000000000003f80000000000000000000000000000000000010000000000000000000003ff00000000000000000000000000000000020000000000000000000000007ff8000000000000000000000000000000000001)))) else (if i < 42 then (if i < 39 then (if i < 37 then 0x1c02000000023e0000000000040000000000000000000000000000000000038040000000000000000080008000180000000000000080000000000000007000000000000408000000000000000000030000000000000000000000003e00000000000000000000000000000000000000000000000c000000000007c00000000000080000000000000000000000000000000000020000000000f800000000038000000000000000000000000000000000004000000000001fe0000000000018000000000000000000000000000000000002 else (if i < 38 then 0x180200000000800800000000040000000000c00000000000000000000000000000000010100000000080000000180000180000000000000000000000000000000000020400000000000000040000030000000000000000000000003000000000004000000000000000000000000000000004000800008000000000000000000c08000000000000000000000000000000020000001000000000000000000380200000001000000000000000000000200000000300000000e0000000000018000000000000000000000000000000040000 else 0x6a4000000000800000000000000000000000c000000000000000000000000c4000000000000000000080000000180000000000000040000000000000018800000000000400000000000000000000000000400000000000000000003100000000000000000000000000000000000000100000000800008000000020000000000408000000000000000000000000002000000000000000000004000000000200200000000000000060000000000000200080000100000000e8000000000018000000000000000000000000000000008000)) else (if i < 40 then 0xd0000006a000000000040000000000000000000000000000000000000000180000000000000000008000000008000000018000000010000000000000030000000000000000001040000002000000000000000000000000000000006000000000000000000200000000000000000000002000000000000080000c00000000000000000040800000000000000000000100000000000000000080000000000000000020020000000000000006000400000000020000000010000000060000000000018000000000030000000000000000000020000 else (if i < 41 then 0xc0000000a00000000014010000000000080002000002000000010000000000000000000000000002002000000800010001c000000000000022000000000000000000000000004044000000000020040800000000000004000000000000000000000000000800800000000004000100008000000000800080000000000000000000000100900100000000800020000000000000100000000000000000000000000020020000000000101006000000000018020000000000000000060000000000018000000000034008000c00010000000000000 else 0x10008000001010000003400004000e010000000000000040000000000000020010000000020000086800008001800000000000000008000000000000004002000000004000000c0000100000000000000200000100000000000000080040000000000000018008020000000000000000000020800000000000010008000000008000003000204000000000000000000004000000000000003001000000000c000406000008000200000000000000008000000000000006002000e00001820000c000010000000000000000000010000))) else (if i < 45 then (if i < 43 then 0xfe00080780000000000000000080000004000000000001000000000000201fc0010000000000000000000010000000000000e000000000000000000003f80020000000000000000000000000000400000000000000000000000000ff00000000000000000000000100000000000000000000000000000000001fe0000000000000000000000000000000000000000000000000010000003ffc0000000000000000000000000000000000000000000000020000000007ffe000000000000000000000000000000000000000000000000001 else (if i < 44 then 0x1e000000c00400000000000000000000028000000000000700000000010003c000200000000000000000000000000040000000000000e00000008020007800000000000000000000000800000008000000040000000000000004000f000000800000000000000000000000010000000000000000000000008401f000000000000000000000000000000000000000000000000000000010033e00003c000000000000000000000000000000000000000000000000024007fc0000006000000000000000000000000000000000000000000000000003 else 0x11000000000000002000000000000000100000300000004000028000020002000000000100000400000000000000020000000000000800005000000000400000000000000080000000000000404000000000000000000a00000008080000000000000000000000000000000000000000000040004141000000010000000000000000000000000000000000000000000000200038000003c0200000000000000000000001000000000000000000000000040103c0000006000000000000000000000000000000000000000000000040003)) else (if i < 47 then (if i < 46 then 0x100000000000080000000000008000001000000400000000c100008000020200000000000100000000000010000002000000000000001420000000000040000000000000000000000002000000400000000004000204000000000008000000000000000000000000400000000000000001000040804001000000000000000000000000000000080000000000000000020000300010000003c00000000000000000000000010000000000000000000000020c0003c0000002008000000000000000000000000000000000000000000048001 else 0x1000001002000000000800000000000000000000000000000120008020010200020000000000000000000000000000000000000000001024000404002040000000000000000000000000000200000000000000000004800000800408000000000000000000000000000000000000000000200000100000104081000000000000000000000000000000000000000000010000020000220010000003c00000000000000000000000000000000000040000000000004c0003c0000002008000000000000000000000000000000000000000000028001) else (if i < 48 then 0x100001e0000000000000000000000080000000000002000080200100a0010000023c000000000000000000000010000000000000400010000006100000000007800000000000000000000002000000040000080000000000020000000000f000000000000000000000000000000000000180000000000040400000001e000000000000000000010000000000000000200000000000280000000003c00000000000000000000000000000100000040000001800010c0003c0000002008000000000000000000000004008000c00010000000020001 else 0x7001000080200000000000000004000000001080020000080800030000040e002000100400000000000000008000000002000040000001000060000081c00000020080000000000000000000000000400008000000200000000010380000004010000000000000000000000000000001000000000000000c0207000000080200000000000800000000000000000020000000000002000040e000000101400000000000000000000000200400060000800000000040083c000000200800000e000000000000000004008000c00010000000000001))))))
def mask777 (i : Nat) := read 243 (row777 (i/7)) (i%7)
def u7 (x : Nat) := if x = 0 ∨ x = 6 then 4 else if x = 1 ∨ x = 5 then 3 else 1
def bill (i : Nat) := u7 (i/49) + u7 (i/7%7) + u7 (i%7)
def h777 (i : Nat) := max (bill i) (2*bill i - 9)
def validRow (i : Nat) :=
  (mass 243 (mask777 i) == h777 i) &&
   (List.range 343).all fun j => (mask777 i &&& mask777 j == 0) || le 7 7 i j || le 7 7 j i
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert0 : (List.range' 0 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert1 : (List.range' 49 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert2 : (List.range' 98 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert3 : (List.range' 147 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert4 : (List.range' 196 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert5 : (List.range' 245 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem cert6 : (List.range' 294 49).all validRow = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem test777 : valid 7 7 7 243 mask777 h777 = true := by
  have split : List.range 343 = (List.range' 0 49) ++ (List.range' 49 49) ++ (List.range' 98 49) ++ (List.range' 147 49) ++ (List.range' 196 49) ++ (List.range' 245 49) ++ (List.range' 294 49) := by decide +kernel
  change (List.range 343).all validRow = true
  rw [split]
  simp only [List.all_append,cert0,cert1,cert2,cert3,cert4,cert5,cert6]
  rfl
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
theorem width777 (l : List Nat) (box : Box 7 7 7 l) :
    (l.map h777).sum ≤ 243 := width test777 l box
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
structure Span where
  x : Nat
  y : Nat
  z : Nat
  k : Nat
  w : Nat
structure Legal (s : Span) : Prop where
  x : s.x ≤ 7
  y : s.y ≤ 7
  z : s.z ≤ 7
  k : s.k ≤ 7
def line (f : Nat → Nat) (i : Nat) := f (i+1) ^^^ f i
def side (f : Nat → Nat) (b r : Nat) := if r < b then f b else f 7 ^^^ f b
def lower (p : Nat) := mx (dx p + 1) &&& my (dy p + 1) &&& mz (dz p + 1)
def upper (p : Nat) := mx 7 ^^^ (mx (dx p) ||| my (dy p) ||| mz (dz p))
def Span.ok (s : Span) := mz s.k &&& (mx s.x ^^^ my s.y ^^^ mz s.z)
def Span.ban (s : Span) (p : Nat) :=
  (lower p ||| upper p) &&& side mx s.x (dx p) &&& side my s.y (dy p)
def Span.cut (s : Span) (p : Nat) :=
  line mx (dx p) ||| line my (dy p) ||| if dz p = s.w then 0 else line mz (dz p)
def part (j : Nat) := if j < 7 then line mx j else
  if j < 14 then line my (j-7) else line mz (j-14)
def Span.game (s : Span) : Game :=
  ⟨fun i j => i < 6 && j < 14+s.k && j != 14+s.w, part, s.ban, s.cut, 8⟩
def Favourable (s : Span) (p : Nat) : Prop :=
  dz p < s.k ∧ ((dx p < s.x ↔ dy p < s.y) ↔ dz p < s.z)
def Comparable (s : Span) (p q : Nat) : Prop :=
  ((dx q ≤ dx p ∧ dy q ≤ dy p ∧ dz q ≤ dz p) ∨
   (dx p ≤ dx q ∧ dy p ≤ dy q ∧ dz p ≤ dz q)) ∧
  (dx p < s.x ↔ dx q < s.x) ∧ (dy p < s.y ↔ dy q < s.y)
def Share (s : Span) (p q : Nat) : Prop :=
  dx q = dx p ∨ dy q = dy p ∨ (dz p ≠ s.w ∧ dz q = dz p)
variable {s : Span} {p q k : Nat}
set_option maxHeartbeats 900000 in
theorem sx (h : k ≤ 7) (hv : p < 343) : (mx k).testBit p = decide (dx p < k) :=
  (mask h hv).1
set_option maxHeartbeats 900000 in
theorem sy (h : k ≤ 7) (hv : p < 343) : (my k).testBit p = decide (dy p < k) :=
  (mask h hv).2.1
set_option maxHeartbeats 900000 in
theorem sz (h : k ≤ 7) (hv : p < 343) : (mz k).testBit p = decide (dz p < k) :=
  (mask h hv).2.2
set_option maxHeartbeats 900000 in
theorem lx (h : k < 7) (hv : p < 343) : (line mx k).testBit p = decide (dx p = k) := by
  rw [line,Nat.testBit_xor,sx h hv,sx (Nat.le_of_lt h) hv]
  by_cases e : dx p = k
  · simp [e]
  rw [show decide (dx p < k + 1) = decide (dx p < k) by
    exact decide_eq_decide.mpr (by omega)]
  simp [e]
set_option maxHeartbeats 900000 in
theorem ly (h : k < 7) (hv : p < 343) : (line my k).testBit p = decide (dy p = k) := by
  rw [line,Nat.testBit_xor,sy h hv,sy (Nat.le_of_lt h) hv]
  by_cases e : dy p = k
  · simp [e]
  rw [show decide (dy p < k + 1) = decide (dy p < k) by
    exact decide_eq_decide.mpr (by omega)]
  simp [e]
set_option maxHeartbeats 900000 in
theorem lz (h : k < 7) (hv : p < 343) : (line mz k).testBit p = decide (dz p = k) := by
  rw [line,Nat.testBit_xor,sz h hv,sz (Nat.le_of_lt h) hv]
  by_cases e : dz p = k
  · simp [e]
  rw [show decide (dz p < k + 1) = decide (dz p < k) by
    exact decide_eq_decide.mpr (by omega)]
  simp [e]
set_option maxHeartbeats 900000 in
theorem bx (h : p < 343) : dx p < 7 := by unfold dx; omega
theorem by' (p : Nat) : dy p < 7 := Nat.mod_lt _ (by decide)
theorem bz (p : Nat) : dz p < 7 := Nat.mod_lt _ (by decide)
set_option maxHeartbeats 900000 in
theorem ok_spec (h : Legal s) (hp : p < 343) (a : Favourable s p) :
    s.ok.testBit p := by
  rw [Span.ok,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,
    sx h.x hp,sy h.y hp,sz h.z hp,sz h.k hp,decide_eq_true a.1,Bool.true_and]
  have b := a.2
  by_cases hx : dx p < s.x <;> by_cases hy : dy p < s.y <;>
    simp [hx,hy] at b <;> simp [hx,hy,b]
set_option maxHeartbeats 900000 in
theorem ban_spec (h : Legal s) (hp : p < 343) (hq : q < 343)
    (hb : (s.ban p).testBit q) : Comparable s p q := by
  unfold Span.ban at hb
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at hb
  refine ⟨?_,?_,?_⟩
  · rcases hb.1.1 with a|a
    · left
      simp only [lower,Nat.testBit_and,Bool.and_eq_true,sx (bx hp) hq,sy (by' p) hq,
        sz (bz p) hq,decide_eq_true_eq,Nat.lt_succ_iff] at a
      exact ⟨a.1.1,a.1.2,a.2⟩
    right
    simp [upper,Nat.testBit_xor,Nat.testBit_or,sx (Nat.le_refl 7) hq,bx hq,
      sx (Nat.le_of_lt (bx hp)) hq,sy (Nat.le_of_lt (by' p)) hq,
      sz (Nat.le_of_lt (bz p)) hq] at a
    omega
  · have a := hb.1.2
    by_cases hx : dx p < s.x <;>
      simp [side,hx,Nat.testBit_xor,sx h.x hq,sx (Nat.le_refl 7) hq,bx hq] at a <;> omega
  have a := hb.2
  by_cases hy : dy p < s.y <;>
    simp [side,hy,Nat.testBit_xor,sy h.y hq,sy (Nat.le_refl 7) hq,by' q] at a <;> omega
set_option maxHeartbeats 900000 in
theorem cut_spec (hp : p < 343) (hq : q < 343)
    (hb : (s.cut p).testBit q) : Share s p q := by
  by_cases h : dz p = s.w <;> simp [Span.cut,Share,h,Nat.testBit_or,
    lx (bx hp) hq,ly (by' p) hq,lz (bz p) hq,or_assoc] at * <;> exact hb
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
def stepData (i : Nat) := read 34 0x80c692c90a71a49230ac691c8a571a4521c5c690c82af1a411f1a9e92c785a7a3d1d5a9e8ec710a7a391b869e8dc69767a351962658cc632fa63d1731e98bc59e7a62d1540e98ac50fba6291343e889c4847a225113ccc8bc405f32210f2acc87c38af321d0d27c786c30331e190bc3c785c2b2b262109a59d84c215a761107199d83c184e760d0571e982c104ba60903c8ca84c08632a05018fca80c00272a00ff03cc7fbf82f31fcfd01cc7ebf2e26e04fbde9b7dbeb066df4f96f9b7cbe00a6df0f70e9b7bbd80279ecf50000000020385e8f329e179bc9bb85e4f16be178bc20f85e0efb9e177bb8ed25e8ed168e76bb16a39d8eb428e75baa1a39d4e95d8e74ba18a39d0e7e6e076b98c5a9cce5796a72b9101a9c8e33e6a71b890da9c4e1656a70b83139dccdf17e76fb78ab9dbcdd2be76eb709f9db8db53e76db6b0f9db4d991e66fb629711b0d756c46bb586711acd513c46ab524b11a8d312c469b4a7f99b0d1789168b423e45a0cf099167b380e459ccd0b9166b30064998cbb8e668b2b7b9994c9c1e664b21bf9990c7026f63b1839bd8cc5007162b1000000000808b61b08a62d84c1518b60b02b22d80bfbd8b5fafae62d7cbdbe6761af05af978bb5abe5dae90af974b986be5cae176f970b7e14c5bad87f9578b531e55aad1e79568b340e559ac8fb9564b14be558ac1979560af8ce45aab85f095cad2ac256ab0af0958ab27c255aa94f0954a90fc254aa0bf915ca7a58c53a995a314ca5198c52a904e3148a31a8c51a884a3144a1e0e453a81e199409f3c684fa7825a13c9d03684ea702da1389b01694da6ae3914099dee44ca63079130970ac14ba5809452c950e514aa50014d28930000000020389249129e248a420789208face247a3af7891c8db9e246a338cc1248b16e345a296b8d148942e344a221b8d1087bee343a1b878d0c8548c045a10c701088379c041a09030104813ec040a012f01007f11c03f9f81e29087d858a3e9f0aa28f87b2b8a3d9e89e28f4790c8a3c9e03e28f077a6753e9da958cec7556633a9d0658ce8731363399c8698ce4711263389c381d4ec6f7848379b8f128dc6d094a369b00d28d86b0b4a359a8052cd469b8e0379a37b80d0673dbf339982a24cc6502393299038e4c863003b319880000000080dd30980a774c05f81dd2f97ab374bc5dbddd2e972e774b85bbc61309685af0b4595abc2c9610af0b05787bc2b95afaf0ac5557be2a950836cb4533f1c29949e620a451408828940fa20a04f43882793846209c4da7db29932157c984b2a5f25928ad7c9449276124920318490470f612391a9b6c9845a54522911591488431945219084d1484411a45209004914803fa2db228f9e0bc7c3d3c331e8f024cc783b03331d8e82ccc743901331c8e2e36c7c3755b81b8d8f6146c350a5e1a8d0088c68330e23198c80098643100000000202cc602f29b3178ba06cc5c2dacb3168b2d2cc582babb4158a9f1fc6029167f148a16a00502742801389966044c255d81128915e104823a87414888fd704421795c108810170401f3e5c0f8790d703c1d115d0e8729ea0441b17a80d868aaa034192ba80c8609d0830170c420b8583d0c2c15a6a70d852969c281356a70984865e42411132b0884068ac200f122b0783a8a98280d78a606830f1e0180b0956058280c6414090b19048200468100777a20681955dc0c053d550281028f40803020a0180838280401000e0080000000000a47f148a0a600502781801389962044c25848112891ee104823000000002917044215a5c108810970401f595c0f87975703c1d575d0e87000000000a4a80d869e6a0341942a80c860f908301743420b858450c2c15000000002929c281379a709848ade42411272b0884034ac200f112b0783800000000a5a60683159e0180b1956058284c6414091a19048204868100700000000151dc0c053c550281024f40803030a0180834280401010e0080000000000000000000000000000000000000000000000000000000000000 i
def lower (i : Nat) := stepData i % 512
def parent (i : Nat) := stepData i / 512 % 512
def arcP (i : Nat) := stepData i / 262144 % 256
def arcI (i : Nat) := stepData i / 67108864 % 256
def centre (r : Nat) := (r-12)*49 + min (r-6) 6 * 7 + min r 6
def edgeOK (i : Nat) : Bool :=
  (centre (rank i) == i) ||
    (decide (parent i < i) && decide (lower i < 343) &&
     rank (parent i) == rank i && rank (lower i) + 1 == rank i &&
     le 7 7 (lower i) i && le 7 7 (lower i) (parent i) &&
     decide (arcP i < 243) && decide (arcI i < 243) &&
     (mask777 (lower i)).testBit (arcP i) && (mask777 (parent i)).testBit (arcP i) &&
     (mask777 (lower i)).testBit (arcI i) && (mask777 i).testBit (arcI i))
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem steps : (List.range 343).all edgeOK = true := by decide +kernel
theorem connect {l : List Nat} (box : Box 7 7 7 l) (full : Full mask777 l)
    (i : Nat) (hi : i < 343) (top : ∀ k ∈ l, rank k ≤ rank i) :
    i ∈ l ↔ centre (rank i) ∈ l := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have v := List.all_eq_true.mp steps i (List.mem_range.mpr hi)
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    rcases v with e | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,u⟩,w⟩,j⟩,k⟩,b⟩,c⟩,d⟩,f⟩
    · rw [e]
    have h : parent i < 343 := Nat.lt_trans p hi
    have t : ∀ x ∈ l, rank x ≤ rank (parent i) := by rw [r]; exact top
    have z := ih (parent i) p h t
    rw [r] at z
    rw [← z]
    constructor
    · intro a
      exact sibling test777 box full a h q top r.symm s u ⟨arcP i,j,b,c⟩
    intro a
    exact sibling test777 box full a hi q t r (s.trans r.symm) w ⟨arcI i,k,d,f⟩
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
structure Frame (s : Span) (P : Assignment) : Prop where
  legal : Legal s
  shape : ∀ i p, P i p → i < 6 ∧ p < 343 ∧ Favourable s p
  x : ∀ i, i < 6 → ∀ a, a < 7 → ∃ p, P i p ∧ dx p = a
  y : ∀ i, i < 6 → ∀ a, a < 7 → ∃ p, P i p ∧ dy p = a
  z : ∀ i, i < 6 → ∀ a, a < s.k → ∃ p, P i p ∧ dz p = a
  anti : ∀ i p, P i p → ∀ j q, P j q → Comparable s p q → p = q
  once : ∀ i p, P i p → ∀ q, P i q → Share s p q → p = q
  few : ∀ L : List Nat, L.Nodup → (∀ p ∈ L, repeated P p) → L.length ≤ 8
abbrev Ray := Nat → Nat
structure Roots (P : Assignment) (r : Ray) : Prop where
  onRow : ∀ i, i < 6 → P i (r i)
  unique : ∀ i p, P i p → ∀ j, j < 6 → r j = p → r i = p
def block (s : Span) (v : Nat) := s.ban v ||| 2^v
def blocks (s : Span) (r : Ray) :=
  block s (r 0) ||| block s (r 1) ||| block s (r 2) |||
  block s (r 3) ||| block s (r 4) ||| block s (r 5)
def start (s : Span) (r : Ray) : State :=
  initial fun i => drop (drop s.ok (blocks s r)) (s.cut (r i)) ||| 2^(r i)
variable {s : Span} {P : Assignment} {r : Ray}
set_option maxHeartbeats 900000 in
theorem Frame.model (h : Frame s P) : Model s.game P := by
  constructor
  · intro i j a
    simp only [Span.game,Bool.and_eq_true,decide_eq_true_eq] at a
    have hi := a.1.1
    have hj := a.1.2
    by_cases x : j < 7
    · obtain ⟨p,b,c⟩ := h.x i hi j x
      exact ⟨p,b,by simp [Span.game,part,x,lx x (h.shape _ _ b).2.1,c]⟩
    by_cases y : j < 14
    · have d : j - 7 < 7 := by omega
      obtain ⟨p,b,c⟩ := h.y i hi _ d
      exact ⟨p,b,by simp [Span.game,part,x,y,ly d (h.shape _ _ b).2.1,c]⟩
    have d : j - 14 < s.k := by omega
    obtain ⟨p,b,c⟩ := h.z i hi _ d
    exact ⟨p,b,by simp [Span.game,part,x,y,lz (Nat.lt_of_lt_of_le d h.legal.k)
      (h.shape _ _ b).2.1,c]⟩
  · intro i p hp j q hq ne
    apply Bool.eq_false_iff.mpr
    exact fun a => ne (h.anti i p hp j q hq (ban_spec h.legal
      (h.shape _ _ hp).2.1 (h.shape _ _ hq).2.1 a))
  · intro i p hp q hq ne
    apply Bool.eq_false_iff.mpr
    exact fun a => ne (h.once i p hp q hq (cut_spec
      (h.shape _ _ hp).2.1 (h.shape _ _ hq).2.1 a))
  exact h.few
set_option maxHeartbeats 900000 in
theorem Frame.start (h : Frame s P) (a : Roots P r) : Holds (start s r) P := by
  constructor
  · intro i p hp
    dsimp [NoCover.start,initial]
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow]
    by_cases e : r i = p
    · exact .inr (decide_eq_true e)
    have u := h.shape i p hp
    have hi := a.onRow i u.1
    have aux : ∀ j, j < 6 → (block s (r j)).testBit p = false := by
      intro j hj
      have d : r j ≠ p := fun e1 => e (a.unique i p hp j hj e1)
      have ne := h.model.anti _ _ (a.onRow j hj) i p hp d
      change (s.ban (r j)).testBit p = false at ne
      simp [block,Nat.testBit_or,ne,d]
    have off : (blocks s r).testBit p = false := by
      simp [blocks,Nat.testBit_or,aux 0 (by decide),aux 1 (by decide),aux 2 (by decide),
        aux 3 (by decide),aux 4 (by decide),aux 5 (by decide)]
    exact .inl (retained (retained (ok_spec h.legal u.2.1 u.2.2) off)
      (h.model.same _ _ hi _ hp e))
  · simp [NoCover.start,initial]
set_option maxHeartbeats 900000 in
theorem rejected (h : Frame s P) (a : Roots P r) (c : Proof)
    (v : verify s.game (start s r) c) : False :=
  sound h.model c (h.start a) v
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
def layer (r : Nat) := (List.range 343).filter fun i => rank i == r
def up (i : Nat) := if i%7 < 6 then i+1 else if i/7%7 < 6 then i+7 else i+49
set_option maxRecDepth 4096 in
theorem no_layer : (List.range 19).all fun r => (layer r).length != 35 := by
  decide +kernel
set_option maxRecDepth 4096 in
theorem ascend : (List.range 343).all fun i =>
    if rank i < 18 then
      decide (up i < 343) && le 7 7 i (up i) && rank (up i) == rank i + 1
    else true := by decide +kernel
theorem extend {i : Nat} (hi : i < 343) (r : Nat) (ri : rank i ≤ r) (rm : r ≤ 18) :
    ∃ j, j < 343 ∧ le 7 7 i j = true ∧ rank j = r := by
  have easy : le 7 7 i i = true := by simp [le]
  induction r with
  | zero => exact ⟨i,hi,easy,by omega⟩
  | succ r ih =>
    by_cases e : rank i = r+1
    · exact ⟨i,hi,easy,e⟩
    obtain ⟨j,hj,k,a⟩ := ih (by omega) (by omega)
    have z := List.all_eq_true.mp ascend j (List.mem_range.mpr hj)
    have b : rank j < 18 := by omega
    simp only [if_pos b,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
    exact ⟨up j,z.1.1,trans k z.1.2,by omega⟩
theorem top_exists (l : List Nat) (h : l ≠ []) : ∃ i ∈ l, ∀ j ∈ l, rank j ≤ rank i := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases e : l = []
    · subst l
      exact ⟨p,by simp,by simp⟩
    obtain ⟨q,hq,m⟩ := ih e
    rcases Nat.le_total (rank p) (rank q) with u|u
    · refine ⟨q,List.mem_cons_of_mem p hq,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|k
      · exact u
      exact m j k
    refine ⟨p,by simp,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|k
    · exact Nat.le_refl _
    exact Nat.le_trans (m j k) u
theorem size_ne {l : List Nat} (box : Box 7 7 7 l) (full : Full mask777 l) : l.length ≠ 35 := by
  intro target
  obtain ⟨i,hi,h⟩ := top_exists l (by intro e; simp [e] at target)
  have hi' : i < 343 := box.ok i hi
  have r : rank i ≤ 18 := by unfold rank; omega
  have peak := (connect box full i hi' h).mp hi
  have entire (j) (hj : j < 343) (e : rank j = rank i) : j ∈ l := by
    apply (connect box full j hj (by rw [e]; exact h)).mpr
    rw [e]
    exact peak
  have forward : l ⊆ layer (rank i) := by
    intro k hk
    obtain ⟨j,hj,kj,rj⟩ := extend (box.ok k hk) _ (h k hk) r
    have eq := equal box.anti hk (entire j hj rj) kj
    subst k
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,beq_iff_eq.mpr rj⟩
  have back : layer (rank i) ⊆ l := by
    intro j hj
    obtain ⟨z,b⟩ := List.mem_filter.mp hj
    exact entire j (List.mem_range.mp z) (beq_iff_eq.mp b)
  have n : l.Nodup := by
    refine box.anti.imp ?_
    intro a b h e
    subst b
    have n := h.1
    simp [le] at n
  have b : (layer (rank i)).Nodup := List.nodup_range.filter _
  have card := Nat.le_antisymm (n.length_le_of_subset forward) (b.length_le_of_subset back)
  have w := List.all_eq_true.mp no_layer (rank i) (List.mem_range.mpr (by omega))
  rw [← card,target] at w
  contradiction
theorem profile777 {l : Uses} (h : Box 7 7 7 (l.map Prod.fst)) (ok : two l)
    (size : units l = 42) (balanced : paid bill l = 3*6*(4+3+1+1+1+3+4)) : l.length ≤ 34 := by
  have cost : 9*l.length + paid bill l ≤ ((l.map Prod.fst).map h777).sum + 9*units l := by
    clear size balanced h
    unfold paid units
    induction l with
    | nil => exact Nat.le_refl _
    | cons p l ih =>
      have z := ih fun q hq => ok q (List.mem_cons_of_mem p hq)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have one : 9 + p.2*bill p.1 ≤ h777 p.1 + 9*p.2 := by
        unfold h777
        rcases ok p (by simp) with e|e <;> rw [e] <;> omega
      omega
  have bound := width777 _ h
  by_cases lo : l.length ≤ 34
  · exact lo
  have full := saturated test777 h (by omega)
  have impossible := size_ne h full
  rw [List.length_map] at impossible
  omega
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Prices
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
def spanCode (k : Nat) : Span := ⟨k%8,(k/8)%8,(k/64)%8,(k/512)%8,(k/4096)%8⟩
def rayCode (k : Nat) : Ray := fun i => (k >>> (i*9))%512
def manyCode : Nat → Nat → List Record
  | 0, _ => []
  | n+1, k => (k%512,(k/512)%8,(k/4096)%8) :: manyCode n (k >>> 15)
def unpack : Nat → Nat → Proof
  | 0, _ => .empty 0 0
  | n+1, k =>
    let t := k%4096
    if t < 192 then .empty (t/32) (t%32)
    else if t == 255 then .many (manyCode 9 (k >>> 12))
    else .split ((t-256)/512) ((t-256)%512)
      (unpack n (k >>> 28)) (unpack n (k >>> (28 + (k/4096)%65536)))
def solve (d a b : Nat) : Bool :=
  verify (spanCode d).game (start (spanCode d) (rayCode a)) (unpack 64 b)
set_option maxHeartbeats 900000 in
theorem refused {d a b : Nat} {P : Assignment}
    (m : Frame (spanCode d) P) (r : Roots P (rayCode a)) (v : solve d a b) : False :=
  rejected m r _ v
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
def parse : Nat → Nat → Proof
  | 0, _ => .empty 0 0
  | n+1, k =>
    let t := k%4096
    if t < 192 then .empty (t/32) (t%32)
    else if t == 255 then .many (manyCode 9 (k >>> 12))
    else .split ((t-256)/512) ((t-256)%512)
      (parse n (k >>> 36)) (parse n (k >>> (36 + (k/4096)%16777216)))
def check (d a b : Nat) : Bool :=
  verify (spanCode d).game (start (spanCode d) (rayCode a)) (parse 64 b)
set_option maxHeartbeats 900000 in
theorem excluded {d a b : Nat} {P : Assignment}
    (m : Frame (spanCode d) P) (r : Roots P (rayCode a)) (v : check d a b) : False :=
  rejected m r _ v
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
structure Form where
  x : Nat
  y : Nat
  z : Nat
  a : Bool
  b : Bool
def formCode (k : Nat) : Form :=
  ⟨k%8,k/8%8,k/64%8,k/512%2 == 1,k/1024%2 == 1⟩
def turn (orient : Bool) (i : Nat) := if orient then 5-i else i
def ay (n i : Nat) := if i < 6-n then n+i else 5-i
def az (n i : Nat) := if i < 6-n then 5-i else i-(6-n)
def pos (n i : Nat) := if i < n then 6-n+i else 5-i
def invPos (n i : Nat) := if i < n then 5-i else i-n
def Form.cy (f : Form) (i : Nat) := ay f.y (turn f.a (pos f.x i))
def Form.cz (f : Form) (i : Nat) := az f.z (turn f.b (invPos f.x i))
abbrev Gap := Nat × Nat × Nat
def skips (n p c : Nat) : List Nat :=
  if n == 6 then (if p == c then [6] else [])
  else if c == p then (List.range 7).filter fun t => p ≤ t
  else if c+1 == p then List.range p else []
def gaps (s : Span) (f : Form) : List Gap :=
  (skips 7 s.x f.x).flatMap fun u =>
  (skips 7 s.y f.y).flatMap fun v =>
  (skips s.k s.z f.z).map fun t => (u,v,t)
def step (u i : Nat) := if i < u then i else i+1
def ray (f : Form) (g : Gap) : Ray := fun i =>
  49 * step g.1 i + 7 * step g.2.1 (f.cy i) + step g.2.2 (f.cz i)
def Guard (s : Span) (f : Form) :=
  ∀ P, Frame s P → ∀ g ∈ gaps s f, Roots P (ray f g) → False
def agree (s : Span) (f : Form) : List Gap → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | g::gs, t::ts =>
    verify s.game (start s (ray f g)) (parse 64 t) && agree s f gs ts
set_option maxHeartbeats 900000 in
theorem complete {s : Span} {f : Form} (ts : List Nat)
    (h : agree s f (gaps s f) ts) : Guard s f := by
  intro P m g a r
  generalize gaps s f = gs at *
  induction gs generalizing ts with
  | nil => simp at a
  | cons v vs ih =>
    cases ts with
    | nil => simp [agree] at h
    | cons t ts =>
      rw [agree,Bool.and_eq_true] at h
      rcases List.mem_cons.mp a with rfl|b
      · exact rejected m r _ h.1
      exact ih ts h.2 b
def coherent (s : Span) : Bool :=
  let u := s.z + if s.w < s.z then 1 else 0
  (4 ≤ s.x && s.x ≤ 7 && 4 ≤ s.y && s.y ≤ 7 && s.z ≤ s.k &&
    ((s.k == 7 && s.w == 7) || (s.k == 6 && s.w < 6))) &&
    (s.x+s.y+u)%2 == 1 && 7 ≤ s.x+s.y+u && s.y+u ≤ s.x+7 &&
    s.x+u ≤ s.y+7 && s.x+s.y ≤ u+7
def matchAt (f : Form) (i : Nat) : Bool :=
  ((decide (i < f.x) == decide (f.cy i < f.y)) == decide (f.cz i < f.z))
def cross (f : Form) (i j : Nat) : Bool :=
  (decide (i < f.x) != decide (j < f.x)) ||
  (decide (f.cy i < f.y) != decide (f.cy j < f.y)) ||
  f.cy j < f.cy i || f.cz j < f.cz i
def admissible (f : Form) : Bool :=
  (3 ≤ f.x && f.x ≤ 6 && 3 ≤ f.y && f.y ≤ 6 && f.z ≤ 6) &&
  rangeAll 6 (matchAt f) && rangeAll 6 fun j => rangeAll j fun i => cross f i j
def Classification :=
  ∀ s f, coherent s → admissible f → Guard s f
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Prices
abbrev Axis := Entry → Nat
structure Spread (l : List Entry) (x y z : Axis) (a b c : Nat) : Prop where
  ok : ∀ p ∈ l, x p < a ∧ y p < b ∧ z p < c
  anti : l.Pairwise fun p q => ¬ ((x p ≤ x q ∧ y p ≤ y q ∧ z p ≤ z q) ∨
    (x q ≤ x p ∧ y q ≤ y p ∧ z q ≤ z p))
variable {l : List Entry} {x y z n : Axis} {a b c : Nat}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem Spread.swap (g : Spread l x y z a b c) : Spread l y x z b a c := by
  refine ⟨fun p hp => ?_,g.anti.imp ?_⟩
  · obtain ⟨u,v,w⟩ := g.ok p hp
    exact ⟨v,u,w⟩
  intro p q e r
  rcases r with ⟨u,v,w⟩|⟨u,v,w⟩
  · exact e (.inl ⟨v,u,w⟩)
  exact e (.inr ⟨v,u,w⟩)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem Spread.rot (g : Spread l x y z a b c) : Spread l y z x b c a := by
  refine ⟨fun p hp => ?_,g.anti.imp ?_⟩
  · obtain ⟨u,v,w⟩ := g.ok p hp
    exact ⟨v,w,u⟩
  intro p q e r
  rcases r with ⟨u,v,w⟩|⟨u,v,w⟩
  · exact e (.inl ⟨w,u,v⟩)
  exact e (.inr ⟨w,u,v⟩)
def index (b c : Nat) (x y z : Axis) (p : Entry) := z p + y p*c + x p*(b*c)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem encBound {k m t : Nat} (h : k < m) (ht : t < a) : k+t*m < a*m := by
  have r := Nat.mul_le_mul_right m (show t+1 ≤ a from ht)
  rw [Nat.succ_mul] at r
  omega
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem decode (s : Spread l x y z a b c) {p : Entry} (hp : p ∈ l) :
    let i := index b c x y z p
    i < a*b*c ∧ i/(b*c) = x p ∧ i/c%b = y p ∧ i%c = z p := by
  obtain ⟨u,v,w⟩ := s.ok _ hp
  have low := encBound w v
  have hi := encBound low u
  have bc : 0 < b*c := Nat.lt_of_le_of_lt (Nat.zero_le _) low
  have pc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) w
  unfold index
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.mul_assoc a b c]
    exact hi
  · rw [Nat.add_mul_div_right _ _ bc,Nat.div_eq_of_lt low,Nat.zero_add]
  · rw [← Nat.mul_assoc (x p) b c,Nat.add_mul_div_right _ _ pc,
      Nat.add_mul_div_right _ _ pc,Nat.div_eq_of_lt w,Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt v]
  rw [← Nat.mul_assoc (x p) b c,Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt w]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem Spread.box (s : Spread l x y z a b c) :
    Box a b c (l.map (index b c x y z)) := by
  constructor
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact (decode s hp).1
  rw [List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  obtain ⟨_,u,v,w⟩ := decode s (List.getElem_mem hi)
  obtain ⟨_,r,t,k⟩ := decode s (List.getElem_mem hj)
  have nd := List.pairwise_iff_getElem.mp s.anti i j hi hj lt
  have off (i j) (h : ¬(i/(b*c) ≤ j/(b*c) ∧ i/c%b ≤ j/c%b ∧ i%c ≤ j%c)) :
      Prices.le b c i j = false := by
    unfold Prices.le
    by_cases q : i/(b*c) ≤ j/(b*c)
    · by_cases o : i/c%b ≤ j/c%b
      · have no : ¬i%c ≤ j%c := fun ij => h ⟨q,o,ij⟩
        simp [no]
      simp [o]
    simp [q]
  constructor <;> apply off <;> rw [u,v,w,r,t,k]
  · exact fun e => nd (.inl e)
  exact fun e => nd (.inr e)
def twice (n : Axis) (l : List Entry) := ∀ p ∈ l, n p = 1 ∨ n p = 2
def values (n : Axis) (l : List Entry) := (l.map n).sum
def pack (b c : Nat) (x y z n : Axis) (l : List Entry) : Uses :=
  l.map fun p => (index b c x y z p, n p)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem package (s : Spread l x y z a b c) (hn : twice n l) :
    let d := pack b c x y z n l
    Box a b c (d.map Prod.fst) ∧ two d ∧ d.length = l.length ∧ units d = values n l := by
  refine ⟨?_,?_,List.length_map _,?_⟩
  · simpa only [pack,List.map_map,Function.comp_def] using s.box
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact hn p hp
  simp only [pack,units,values,List.map_map,Function.comp_def]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem bill_eq {f : Nat → Nat} {cost : Axis}
    (eq : ∀ p ∈ l, f (index b c x y z p) = cost p) :
    paid f (pack b c x y z n l) = values (fun p => n p * cost p) l := by
  unfold paid pack values
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact congrArg (n p * ·) (eq _ hp)
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
def codes : List Nat := [612,1124,1636,2148,2660,3684,164,676,1764,2276,2788,3812,292,804,1316,1828] ++ ([2916,3940,420,932,1444,1956,2468,2980,4068,108,1196,1708,2220,2732,3756,236] ++ ([748,1260,2348,2860,3884,364,876,1388,1900,2412,4012,180,692,1780,2292,2804] ++ ([3828,308,820,1332,1844,2932,3956,252,764,1276,2364,2876,3900,101,1189,1701] ++ ([2213,2725,3749,229,741,1253,2341,2853,3877,357,869,1381,1893,2405,4005,173] ++ ([685,1773,2285,2797,3821,301,813,1325,1837,2925,3949,429,941,1453,1965,2477] ++ ([2989,4077,245,757,1269,2357,2869,3893,373,885,1397,1909,2421,4021,317,829] ++ ([1341,1853,2941,3965,166,678,1766,2278,2790,3814,294,806,1318,1830,2918,3942] ++ ([238,750,1262,2350,2862,3886,366,878,1390,1902,2414,4014,310,822,1334,1846] ++ ([2934,3958,438,950,1462,1974,2486,2998,4086,382,894,1406,1918,2430,4030,231] ++ ([743,1255,2343,2855,3879,303,815,1327,1839,2927,3951,375,887,1399,1911,2423] ++ ([4023,447,959,1471,1983,2495,3007,4095])))))))))))
def forms : List Nat := [539,1563,411,1435,611,355,683,299,243,755,604,1372,676,420,1444,748,364,308,820,669,1309,741,1381,813,429,1453,373,885,1246,734,1318,806,1390,878,438,1462,950]
def keys : List Nat := [995580,996092,996604,997108,997620,998132,999156,999228,1225012,1225524,1226036,1226548,1227052,1227564,1228588,1228660,1261876,1261885,1262388,1262397,1262900,1262909,1263412,1263421,1263925,1263932,1264437,1264444,1265461,1265468,1265524,1265533,1454444,1454956,1455468,1455980,1456492,1456996,1458020,1458092,1491308,1491317,1491820,1491829,1492332,1492341,1492844,1492853,1493356,1493365,1493869,1493876,1494893,1494900,1494956,1494965,1528181,1528190,1528693,1528702,1529205,1529214,1529717,1529726,1530229,1530238,1530742,1530749,1531766,1531773,1531829,1531838,1683876,1684388,1684900,1685412,1685924,1686436,1687524,1720740,1720749,1721252,1721261,1721764,1721773,1722276,1722285,1722788,1722797,1723300,1723309,1724325,1724332,1724388,1724397,1757613,1757622,1758125,1758134,1758637,1758646,1759149,1759158,1759661,1759670,1760173,1760182,1761198,1761205,1761261,1761270,1794486,1794495,1794998,1795007,1795510,1795519,1796022,1796031,1796534,1796543,1797046,1797055,1798071,1798078,1798134,1798143,2211428,2474085,2474596,2475108,2475620,2476132,2476644,2477668,2477733,2502764,2503268,2503780,2504292,2504804,2505316,2506340,2506412,2740390,2740902,2741413,2741925,2742437,2742949,2743973,2744038,2769060,2769069,2769572,2769581,2770085,2770092,2770597,2770604,2771109,2771116,2771621,2771628,2772645,2772652,2772708,2772717,2797748,2798260,2798764,2799276,2799788,2800300,2801324,2801396,3006695,3007207,3007719,3008230,3008742,3009254,3010278,3010343,3035365,3035374,3035877,3035886,3036389,3036398,3036902,3036909,3037414,3037421,3037926,3037933,3038950,3038957,3039013,3039022,3064044,3064053,3064556,3064565,3065068,3065077,3065581,3065588,3066093,3066100,3066605,3066612,3067629,3067636,3067692,3067701,3092732,3093244,3093756,3094260,3094772,3095284,3096308,3096380,3301670,3301679,3302182,3302191,3302694,3302703,3303206,3303215,3303719,3303726,3304231,3304238,3305255,3305262,3305318,3305327,3330349,3330358,3330861,3330870,3331373,3331382,3331885,3331894,3332398,3332405,3332910,3332917,3333934,3333941,3333997,3334006,3359028,3359037,3359540,3359549,3360052,3360061,3360564,3360573,3361077,3361084,3361589,3361596,3362613,3362620,3362676,3362685,3596654,3596663,3597166,3597175,3597678,3597687,3598190,3598199,3598702,3598711,3599215,3599222,3600239,3600246,3600302,3600311,3625333,3625342,3625845,3625854,3626357,3626366,3626869,3626878,3627381,3627390,3627894,3627901,3628918,3628925,3628981,3628990,3891638,3891647,3892150,3892159,3892662,3892671,3893174,3893183,3893686,3893695,3894198,3894207,3895223,3895230,3895286,3895295,5103847,5104359,5104871,5105382,5105894,5106406,5107430,5107495,5361958,5362470,5362982,5363494,5364005,5364517,5365541,5365606,5398822,5398831,5399334,5399343,5399846,5399855,5400358,5400367,5400871,5400878,5401383,5401390,5402407,5402414,5402470,5402479,5620069,5620581,5621093,5621605,5622117,5622628,5623652,5623717,5656933,5656942,5657445,5657454,5657957,5657966,5658469,5658478,5658981,5658990,5659494,5659501,5660518,5660525,5660581,5660590,5693806,5693815,5694318,5694327,5694830,5694839,5695342,5695351,5695854,5695863,5696367,5696374,5697391,5697398,5697454,5697463,5878180,5878692,5879204,5879716,5880228,5880740,5881828,5915044,5915053,5915556,5915565,5916068,5916077,5916580,5916589,5917092,5917101,5917604,5917613,5918629,5918636,5918692,5918701,5951917,5951926,5952429,5952438,5952941,5952950,5953453,5953462,5953965,5953974,5954477,5954486,5955502,5955509,5955565,5955574,5988790,5988799,5989302,5989311,5989814,5989823,5990326,5990335,5990838,5990847,5991350,5991359,5992375,5992382,5992438,5992447,6405732]
def plan (d : Nat) : Span :=
  let w := d/512%8
  ⟨d%8,d/8%8,d/64%8,if w == 7 then 7 else 6,w⟩
def combine (d e : Nat) := d+4096*e
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem codes_complete :
    rangeAll 64 fun a => rangeAll 64 fun b =>
      !coherent (plan (a+64*b)) || decide (a+64*b ∈ codes) := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem forms_complete :
    rangeAll 32 fun a => rangeAll 64 fun b =>
      !admissible (formCode (a+32*b)) || decide (a+32*b ∈ forms) := by decide +kernel
def pairOK (d : Nat) := forms.all fun e =>
  (gaps (plan d) (formCode e)).isEmpty || keys.contains (combine d e)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof0 : [612,1124,1636,2148,2660,3684,164,676,1764,2276,2788,3812,292,804,1316,1828].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof1 : [2916,3940,420,932,1444,1956,2468,2980,4068,108,1196,1708,2220,2732,3756,236].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof2 : [748,1260,2348,2860,3884,364,876,1388,1900,2412,4012,180,692,1780,2292,2804].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof3 : [3828,308,820,1332,1844,2932,3956,252,764,1276,2364,2876,3900,101,1189,1701].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof4 : [2213,2725,3749,229,741,1253,2341,2853,3877,357,869,1381,1893,2405,4005,173].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof5 : [685,1773,2285,2797,3821,301,813,1325,1837,2925,3949,429,941,1453,1965,2477].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof6 : [2989,4077,245,757,1269,2357,2869,3893,373,885,1397,1909,2421,4021,317,829].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof7 : [1341,1853,2941,3965,166,678,1766,2278,2790,3814,294,806,1318,1830,2918,3942].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof8 : [238,750,1262,2350,2862,3886,366,878,1390,1902,2414,4014,310,822,1334,1846].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof9 : [2934,3958,438,950,1462,1974,2486,2998,4086,382,894,1406,1918,2430,4030,231].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof10 : [743,1255,2343,2855,3879,303,815,1327,1839,2927,3951,375,887,1399,1911,2423].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem proof11 : [4023,447,959,1471,1983,2495,3007,4095].all pairOK := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem keys_complete :
    codes.all pairOK := by
  simp only [codes,List.all_append,Bool.and_eq_true]
  exact ⟨proof0, proof1, proof2, proof3, proof4, proof5, proof6, proof7, proof8, proof9, proof10, proof11⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem to_plan {s : Span} (h : coherent s) : ∃ d ∈ codes, d < 4096 ∧ plan d = s := by
  obtain ⟨x,y,z,k,w⟩ := s
  have old := h
  simp only [coherent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have b : z < 8 ∧ w < 8 ∧ x ≤ 7 ∧ y ≤ 7 ∧ (if w == 7 then 7 else 6) = k := by
    split <;> rename_i hq <;> simp only [beq_iff_eq] at hq <;> omega
  have hx := b.2.2.1
  have hy := b.2.2.2.1
  have hz := b.1
  have hw := b.2.1
  let a := x+8*y
  let c := z+8*w
  have ha : a < 64 := by unfold a; omega
  have hc : c < 64 := by unfold c; omega
  have he : plan (a+64*c) = ⟨x,y,z,k,w⟩ := by
    clear h old
    unfold plan a c
    dsimp only
    rw [show (x+8*y+64*(z+8*w))/512%8 = w by omega,b.2.2.2.2]
    congr 1 <;> omega
  have hm := rangeAll.mp (rangeAll.mp codes_complete a ha) c hc
  rw [he] at hm
  refine ⟨_,?_,show a+64*c < 4096 by omega,he⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hm
  exact hm.resolve_left (by simp [old])
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem to_form {f : Form} (h : admissible f) : ∃ e ∈ forms, formCode e = f := by
  obtain ⟨x,y,z,a,b⟩ := f
  have w := h
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at w
  have hb : x < 8 ∧ y < 8 ∧ z < 8 := by omega
  let d := x+8*y+64*z+(if a then 512 else 0)+(if b then 1024 else 0)
  have hd : d < 2048 := by unfold d; split <;> split <;> omega
  have he : formCode d = ⟨x,y,z,a,b⟩ := by
    clear h w hd
    cases a <;> cases b <;> simp only [formCode,d,Bool.false_eq_true,if_false,if_true]
      <;> congr 1 <;> (try simp) <;> omega
  have hm := rangeAll.mp (rangeAll.mp forms_complete (d%32) (Nat.mod_lt _ (by decide)))
    (d/32) (by omega)
  rw [Nat.mod_add_div,he,h] at hm
  exact ⟨d,by simpa using hm,he⟩
def Solved (q : Nat) := Guard (plan (q%4096)) (formCode (q/4096))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem complete_keys (closed : ∀ q ∈ keys, Solved q) : Classification := by
  intro s f hs hf
  obtain ⟨d,a,hd,rfl⟩ := to_plan hs
  obtain ⟨e,b,rfl⟩ := to_form hf
  intro P m g w r
  have t := List.all_eq_true.mp (List.all_eq_true.mp keys_complete _ a) _ b
  have ng : (gaps (plan d) (formCode e)).isEmpty = false := by
    cases he : gaps (plan d) (formCode e) with
    | nil => simp [he] at w
    | cons _ _ => rfl
  simp [ng] at t
  have done := closed _ t
  unfold Solved combine at done
  rw [show (d+4096*e)%4096 = d by omega,show (d+4096*e)/4096 = e by omega] at done
  exact done P m g w r
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Prices
abbrev Rate := Nat → Nat → Nat
def p : Rate := fun d i => if d = 3 then p3 i else p4 i
def q : Rate := fun d i => if d = 5 ∧ i = 2 then 0 else 1
def u : Rate := fun _ i => u7 i
def cost (f : Rate) (a b c : Nat) (x y z n : Axis) (v : Entry) :=
  n v * (f a (x v) + f b (y v) + f c (z v))
def Budget (f : Rate) (r t a b c : Nat) : Prop :=
  ∀ (l : List Entry) (x y z n : Axis), Spread l x y z a b c → twice n l →
    r*l.length + values (cost f a b c x y z n) l ≤ t + r*values n l
variable {a b c r t : Nat} {f : Rate} {l : List Entry} {x y z n : Axis}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem Budget.swap (w : Budget f r t a b c) : Budget f r t b a c := by
  intro l x y z n s hn
  have eq : cost f b a c x y z n = cost f a b c y x z n := by
    funext v
    unfold cost
    rw [Nat.add_comm (f b (x v)) (f a (y v))]
  rw [eq]
  exact w l _ _ _ n s.swap hn
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem Budget.rot (w : Budget f r t a b c) : Budget f r t c a b := by
  intro l x y z n s hn
  have eq : cost f c a b x y z n = cost f a b c y z x n := by
    funext v
    unfold cost
    rw [Nat.add_assoc,Nat.add_comm (f c (x v))]
  rw [eq]
  exact w l _ _ _ n s.rot hn
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem budget333 : Budget p 12 36 3 3 3 := by
  intro l x y z n s hn
  obtain ⟨b,t,e,h⟩ := package s hn
  have charge := box333 b t
  have eq : paid unit333 (pack 3 3 x y z n l) = values (cost p 3 3 3 x y z n) l := by
    apply bill_eq (cost:=fun i => p3 (x i) + p3 (y i) + p3 (z i))
    intro i hi
    obtain ⟨_,a,b,c⟩ := decode s hi
    unfold unit333
    change index 3 3 x y z i / 9 = _ at a
    rw [a,b,c]
  rw [e,h,eq] at charge
  exact charge
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem budget443 : Budget p 12 102 4 4 3 := by
  intro l x y z n s hn
  obtain ⟨b,t,e,h⟩ := package s hn
  have charge := box443 b t
  have eq : paid unit443 (pack 4 3 x y z n l) = values (cost p 4 4 3 x y z n) l := by
    apply bill_eq (cost:=fun i => p4 (x i) + p4 (y i) + p3 (z i))
    intro i hi
    obtain ⟨_,a,b,c⟩ := decode s hi
    unfold unit443
    change index 4 3 x y z i / 12 = _ at a
    rw [a,b,c]
  rw [e,h,eq] at charge
  exact charge
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem full777 (s : Spread l x y z 7 7 7) (hn : twice n l) (size : values n l = 42)
    (h : values (cost u 7 7 7 x y z n) l = 306) : l.length ≤ 34 := by
  obtain ⟨b,t,e,d⟩ := package s hn
  rw [← e]
  apply profile777 b t (d.trans size)
  have eq : paid bill (pack 7 7 x y z n l) = values (cost u 7 7 7 x y z n) l := by
    apply bill_eq (cost:=fun i => u7 (x i) + u7 (y i) + u7 (z i))
    intro i hi
    obtain ⟨_,a,b,c⟩ := decode s hi
    unfold bill
    change index 7 7 x y z i / 49 = _ at a
    rw [a,b,c]
  exact eq.trans h
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem less (l : List Entry) (n v : Axis) (hn : twice n l)
    (small : ∀ i ∈ l, v i ≤ 3) :
    3*l.length + values (fun i => n i * v i) l ≤ values v l + 3*values n l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have b := ih (fun j hj => hn j (List.mem_cons_of_mem _ hj))
      (fun j hj => small j (List.mem_cons_of_mem _ hj))
    have vi := small i (by simp)
    have eq := hn i (by simp)
    unfold values at *
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rcases eq with r|r <;> rw [r] <;> omega
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem extra {a b c t : Nat} {g : Nat → Nat}
    (h : ∀ s : List Nat, Box a b c s → (s.map g).sum ≤ t)
    (v : Axis) (s : Spread l x y z a b c)
    (hn : twice n l)
    (eq : ∀ i ∈ l, g (index b c x y z i) = v i)
    (small : ∀ i ∈ l, v i ≤ 3) :
    3*l.length + values (fun i => n i * v i) l ≤ t + 3*values n l := by
  have k := h _ s.box
  rw [List.map_map,List.map_congr_left (f:=g ∘ index b c x y z) (g:=v) eq] at k
  exact Nat.le_trans (less l n v hn small) (Nat.add_le_add_right k _)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem budget544 : Budget q 3 38 5 4 4 := by
  intro l x y z n s hn
  apply extra width544 (fun i => q 5 (x i) + q 4 (y i) + q 4 (z i)) s hn
  · intro i hi
    have a : index 4 4 x y z i / 16 = _ := (decode s hi).2.1
    simp [h544,q,a]
    split <;> decide
  intro i _
  simp [q]
  split <;> decide
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem budget533 : Budget q 3 24 5 3 3 := by
  intro l x y z n s hn
  apply extra width533 (fun i => q 5 (x i) + q 3 (y i) + q 3 (z i)) s hn
  · intro i hi
    have a : index 3 3 x y z i / 9 = _ := (decode s hi).2.1
    simp [h533,q,a]
    split <;> decide
  intro i _
  simp [q]
  split <;> decide
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem budget234 : Budget q 3 18 2 3 4 := by
  intro l x y z n s hn
  apply extra (fun l z => width test234 l z)
    (fun i => q 2 (x i) + q 3 (y i) + q 4 (z i)) s hn
  · intro _ _; rfl
  intro _ _; exact Nat.le_refl _
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
def Veto (G : Game) (S : State) := ∃ c, verify G S c
set_option maxHeartbeats 900000 in
theorem forkV {G : Game} {S : State} (i p : Nat)
    (a : Veto G (takeV G S i p)) (b : Veto G (skipV S i p)) : Veto G S := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨.split i p x y, by rw [verify,hx,hy]; rfl⟩
set_option maxHeartbeats 900000 in
theorem leafV {G : Game} {S : State} (n : Nat)
    (a : verify G S (parse 64 n)) : Veto G S := ⟨_,a⟩
def Done (s : Span) (f : Form) (gs : List Gap) :=
  ∀ g ∈ gs, Veto s.game (start s (ray f g))
set_option maxHeartbeats 900000 in
theorem Done.cons {s : Span} {f : Form} {g : Gap} {gs : List Gap}
    (v : Veto s.game (start s (ray f g))) (t : Done s f gs) :
    Done s f (g::gs) := by
  intro a m
  rcases List.mem_cons.mp m with rfl|h
  · exact v
  exact t _ h
set_option maxHeartbeats 900000 in
theorem Done.nil {s : Span} {f : Form} : Done s f [] := by intro g h; simp at h
set_option maxHeartbeats 900000 in
theorem finish {s : Span} {f : Form} {gs : List Gap}
    (e : gaps s f = gs) (t : Done s f gs) : Guard s f := by
  intro P m g hg r
  rw [e] at hg
  obtain ⟨z,hz⟩ := t g hg
  exact rejected m r z hz
def Book (L : List Nat) := ∀ q ∈ L, Solved q
set_option maxHeartbeats 900000 in
theorem Book.append {l r : List Nat} (h : Book l) (k : Book r) : Book (l ++ r) := by
  intro q hq
  rcases List.mem_append.mp hq with a|b
  · exact h _ a
  exact k _ b
set_option maxHeartbeats 900000 in
theorem Book.cons {q : Nat} {l : List Nat} (h : Solved q) (k : Book l) : Book (q::l) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|a
  · exact h
  exact k _ a
set_option maxHeartbeats 900000 in
theorem Book.nil : Book [] := by intro q h; simp at h
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Prices
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem group_values (f : Axis) (l : List Entry) :
    values f l =
      values f (group l true true) + values f (group l true false) +
      values f (group l false true) + values f (group l false false) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases s : i.s <;> cases t : i.t <;> simp [values,group,s,t] at ih ⊢ <;> omega
def invoice (f : Rate) (a b c : Nat) (n : Axis) (i : Entry) : Nat :=
  n i * (f (pick a 7 i.s) i.x + f (pick b 7 i.t) i.y + f (pick c 7 (i.s == i.t)) i.z)
def axisBill (f : Rate) (a : Nat) : Nat := ((List.range a).map (f a)).sum
def signedBill (f : Rate) (a : Nat) : Nat := axisBill f a + axisBill f (7-a)
def totalBill (f : Rate) (a b c : Nat) : Nat :=
  6 * (signedBill f a + signedBill f b + signedBill f c)
structure Family (l : List Entry) (n : Axis) (a b c : Nat) : Prop where
  ok : ∀ i ∈ l, Fits a b c 7 i
  anti : l.Pairwise Sep
  hn : twice n l
  size : values n l = 42
  balance : ∀ f : Rate, values (invoice f a b c n) l = totalBill f a b c
variable {l : List Entry} {n : Axis} {a b c r t : Nat} {f : Rate}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem localBill (g : Family l n a b c) (s u : Bool)
    (lim : Budget f r t (pick a 7 s) (pick b 7 u) (pick c 7 (s == u))) :
    r*(group l s u).length + values (invoice f a b c n) (group l s u) ≤
      t + r*values n (group l s u) := by
  have fixed (i) (hi : i ∈ group l s u) : i.s = s ∧ i.t = u := by
    have eq := (List.mem_filter.mp hi).2
    simpa only [Bool.and_eq_true,beq_iff_eq] using eq
  have h : Spread (group l s u) Entry.x Entry.y Entry.z
      (pick a 7 s) (pick b 7 u) (pick c 7 (s == u)) := by
    constructor
    · intro i hi
      have w := g.ok i (List.mem_filter.mp hi).1
      unfold Fits at w
      rw [(fixed _ hi).1,(fixed _ hi).2] at w
      exact w
    have h : (group l s u).Pairwise Sep := g.anti.filter _
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have si := fixed _ (List.getElem_mem hi)
    have sj := fixed _ (List.getElem_mem hj)
    exact List.pairwise_iff_getElem.mp h i j hi hj lt (si.1.trans sj.1.symm)
      (si.2.trans sj.2.symm)
  have eq : (group l s u).map (invoice f a b c n) =
      (group l s u).map (cost f (pick a 7 s) (pick b 7 u) (pick c 7 (s == u))
        Entry.x Entry.y Entry.z n) := by
    apply List.map_congr_left
    intro i hi
    unfold invoice cost
    rw [(fixed _ hi).1,(fixed _ hi).2]
  unfold values
  rw [eq]
  exact lim _ _ _ _ n h (fun i hi => g.hn i (List.mem_filter.mp hi).1)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem bound {d₁ d₂ d₃ d₄ : Nat} (g : Family l n a b c)
    (tt : Budget f r d₁ a b c)
    (tf : Budget f r d₂ a (7-b) (7-c))
    (ft : Budget f r d₃ (7-a) b (7-c))
    (ff : Budget f r d₄ (7-a) (7-b) c)
    (strict : d₁ + d₂ + d₃ + d₄ + r*42 < r*35 + totalBill f a b c) : l.length ≤ 34 := by
  have u := localBill g true true tt
  have v := localBill g true false tf
  have w := localBill g false true ft
  have x := localBill g false false ff
  have h : r*l.length + totalBill f a b c ≤ d₁+d₂+d₃+d₄+r*42 := by
    rw [group_size, ← g.balance f, ← g.size, group_values,group_values n]
    simp only [Nat.mul_add]
    omega
  apply Nat.le_of_not_gt
  intro impossible
  have := Nat.mul_le_mul_left r (show 35 ≤ l.length by omega)
  omega
def Edge (a : Nat) := a = 0 ∨ a = 7
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem full_range {a i : Nat} {s : Bool} (ha : Edge a) (hi : i < pick a 7 s) :
    i < 7 ∧ s = decide (a = 7) := by
  rcases ha with rfl|rfl <;> cases s <;> simp [pick] at hi ⊢ <;> exact hi
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem big (g : Family l n a b c)
    (ha : Edge a) (hb : Edge b) (hc : Edge c) : l.length ≤ 34 := by
  have s : Spread l Entry.x Entry.y Entry.z 7 7 7 := by
    constructor
    · intro i hi
      obtain ⟨x,y,z⟩ := g.ok i hi
      exact ⟨(full_range ha x).1,(full_range hb y).1,(full_range hc z).1⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    obtain ⟨xi,yi,_⟩ := g.ok _ (List.getElem_mem hi)
    obtain ⟨xj,yj,_⟩ := g.ok _ (List.getElem_mem hj)
    exact List.pairwise_iff_getElem.mp g.anti i j hi hj lt
      ((full_range ha xi).2.trans (full_range ha xj).2.symm)
      ((full_range hb yi).2.trans (full_range hb yj).2.symm)
  have eq : totalBill u a b c = 306 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      decide +kernel
  apply full777 s g.hn g.size
  exact (g.balance u).trans eq
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Prices
def Profiles (a b c : Nat) :=
  ((a = 0 ∨ a = 7) ∧ (b = 0 ∨ b = 7) ∧ (c = 0 ∨ c = 7)) ∨
  (a = 2 ∧ b = 3 ∧ c = 4) ∨
  (a = 2 ∧ b = 4 ∧ c = 3) ∨
  (a = 3 ∧ b = 2 ∧ c = 4) ∨
  (a = 3 ∧ b = 3 ∧ c = 3) ∨
  (a = 3 ∧ b = 3 ∧ c = 5) ∨
  (a = 3 ∧ b = 4 ∧ c = 2) ∨
  (a = 3 ∧ b = 4 ∧ c = 4) ∨
  (a = 3 ∧ b = 5 ∧ c = 3) ∨
  (a = 4 ∧ b = 2 ∧ c = 3) ∨
  (a = 4 ∧ b = 3 ∧ c = 2) ∨
  (a = 4 ∧ b = 3 ∧ c = 4) ∨
  (a = 4 ∧ b = 4 ∧ c = 3) ∨
  (a = 4 ∧ b = 4 ∧ c = 5) ∨
  (a = 4 ∧ b = 5 ∧ c = 4) ∨
  (a = 5 ∧ b = 3 ∧ c = 3) ∨
  (a = 5 ∧ b = 4 ∧ c = 4)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
instance profilesDec (a b c : Nat) : Decidable (Profiles a b c) := by
  unfold Profiles
  infer_instance
def correct (a b c : Nat) := decide ((a+b+c)%2 = 1 → survivor a b c = true →
  Profiles a b c)
set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
theorem coverage : (List.range 8).all (fun a => (List.range 8).all
    (fun b => (List.range 8).all (fun c => correct a b c))) = true := by
  decide +kernel
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem enough {l : List Entry} {n : Axis} {a b c : Nat}
    (g : Family l n a b c) (ok : Profiles a b c) : l.length ≤ 34 := by
  rcases ok with ⟨ha,hb,hc⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact big g ha hb hc
  · exact bound g budget234 budget234.swap.rot.rot budget533 budget544 (by decide +kernel)
  · exact bound g budget234.swap.rot.rot budget234 budget544 budget533 (by decide +kernel)
  · exact bound g budget234.swap budget533.rot budget234.rot budget544.rot (by decide +kernel)
  · exact bound g budget333 budget443.rot budget443.rot.rot budget443 (by decide +kernel)
  · exact bound g budget533.rot.rot budget234.rot.rot budget234.swap.rot budget544.rot.rot (by decide +kernel)
  · exact bound g budget234.rot.rot budget533.rot.rot budget544.rot.rot budget234.swap.rot (by decide +kernel)
  · exact bound g budget443.rot budget333 budget443 budget443.rot.rot (by decide +kernel)
  · exact bound g budget533.rot budget234.swap budget544.rot budget234.rot (by decide +kernel)
  · exact bound g budget234.rot budget544.rot budget234.swap budget533.rot (by decide +kernel)
  · exact bound g budget234.swap.rot budget544.rot.rot budget533.rot.rot budget234.rot.rot (by decide +kernel)
  · exact bound g budget443.rot.rot budget443 budget333 budget443.rot (by decide +kernel)
  · exact bound g budget443 budget443.rot.rot budget443.rot budget333 (by decide +kernel)
  · exact bound g budget544.rot.rot budget234.swap.rot budget234.rot.rot budget533.rot.rot (by decide +kernel)
  · exact bound g budget544.rot budget234.rot budget533.rot budget234.swap (by decide +kernel)
  · exact bound g budget533 budget544 budget234 budget234.swap.rot.rot (by decide +kernel)
  · exact bound g budget544 budget533 budget234.swap.rot.rot budget234 (by decide +kernel)
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem small {l : List Entry} {n : Axis} {a b c : Nat}
    (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7)
    (g : Family l n a b c) (d : ∀ s t, Demand l a b c s t) :
    l.length ≤ 34 := by
  apply Nat.le_of_not_gt
  intro large
  have v := distinct_modes ha hb hc g.ok g.anti d large
  have all := coverage
  simp only [List.all_eq_true,List.mem_range] at all
  have w := all a (by omega) b (by omega) c (by omega)
  obtain ⟨j,eq,_⟩ := d true true
  change a+b+c = 7+2*j at eq
  unfold correct at w
  have r := enough g ((of_decide_eq_true w) (by omega) v)
  omega
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.NoCover
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Finset
open scoped Classical
noncomputable section
abbrev Key := Bool × ℕ
def lane (D : Finset Key) (s : Bool) := D.filter fun p => p.1 = s
def wide (D : Finset Key) := (lane D true).card
def rankIn (D : Finset Key) (p : Key) := ((lane D p.1).filter fun q => q.2 < p.2).card
def amount (f : Rate) (D : Finset Key) (p : Key) := f (lane D p.1).card (rankIn D p)
variable {D : Finset Key} {i j : Key} {s : Bool}
theorem wide_le (D : Finset Key) : wide D ≤ D.card := card_filter_le ..
set_option maxHeartbeats 750000 in
theorem lane_card (D : Finset Key) (s : Bool) :
    (lane D s).card = pick (wide D) D.card s := by
  cases s
  · have eq : lane D false = D.filter (fun p => ¬ p.1 = true) := by
      ext p
      simp [lane]
    have k := card_filter_add_card_filter_not (s:=D) (fun p => p.1 = true)
    rw [eq]
    change _ = D.card - (D.filter fun p => p.1 = true).card
    omega
  rfl
set_option maxHeartbeats 750000 in
theorem bounded (hi : i ∈ D) : rankIn D i < (lane D i.1).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro h
  have w := (mem_filter.mp (h (mem_filter.mpr ⟨hi,rfl⟩))).2
  exact (Nat.lt_irrefl _) w
set_option maxHeartbeats 750000 in
theorem increases (hi : i ∈ D) (eq : i.1 = j.1) (lt : i.2 < j.2) :
    rankIn D i < rankIn D j := by
  unfold rankIn
  rw [← eq]
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨h,l⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,l.trans lt⟩
  intro h
  have w := (mem_filter.mp (h (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,lt⟩))).2
  exact (Nat.lt_irrefl _) w
set_option maxHeartbeats 750000 in
theorem recover (hj : j ∈ D) (eq : i.1 = j.1) (le : rankIn D i ≤ rankIn D j) :
    i.2 ≤ j.2 := by
  by_contra h
  exact Nat.not_le_of_gt (increases hj eq.symm (Nat.lt_of_not_ge h)) le
set_option maxHeartbeats 750000 in
theorem lane_inj (D : Finset Key) (s : Bool) : Set.InjOn (rankIn D) ↑(lane D s) := by
  intro p hp q hq e
  obtain ⟨pd,ps⟩ := mem_filter.mp hp
  obtain ⟨qd,qs⟩ := mem_filter.mp hq
  have eq := ps.trans qs.symm
  exact Prod.ext eq (Nat.le_antisymm (recover qd eq e.le) (recover pd eq.symm e.ge))
set_option maxHeartbeats 750000 in
theorem lane_image (D : Finset Key) (s : Bool) :
    (lane D s).image (rankIn D) = range (lane D s).card := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨pd,ps⟩ := mem_filter.mp hp
    exact mem_range.mpr (ps ▸ bounded pd)
  rw [card_image_of_injOn (lane_inj D s),card_range]
set_option maxHeartbeats 750000 in
theorem axis_sum (f : Rate) (d : ℕ) : (∑ i ∈ range d, f d i) = axisBill f d := by
  suffices ∀ n, (∑ i ∈ range n, f d i) = ((List.range n).map (f d)).sum from this d
  intro n
  induction n with
  | zero => simp
  | succ n ih => simp [sum_range_succ,List.range_succ,ih]
set_option maxHeartbeats 750000 in
theorem lane_sum (f : Rate) (D : Finset Key) (s : Bool) :
    (∑ p ∈ lane D s, amount f D p) = axisBill f (lane D s).card := by
  rw [← axis_sum]
  have w := lane_image D s
  conv_rhs => arg 1; rw [← w]
  rw [sum_image (lane_inj D s)]
  apply sum_congr rfl
  intro p hp
  unfold amount
  rw [(mem_filter.mp hp).2]
set_option maxHeartbeats 750000 in
theorem spectrum (f : Rate) (hd : D.card = 7) :
    (∑ p ∈ D, amount f D p) = signedBill f (wide D) := by
  have eq : lane D false = D.filter (fun p => ¬ p.1 = true) := by
    ext p
    simp [lane]
  rw [← sum_filter_add_sum_filter_not D (fun p => p.1 = true),← eq]
  change (∑ p ∈ lane D true, amount f D p) + _ = _
  rw [lane_sum,lane_sum,lane_card D false,hd]
  rfl
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Finset
open scoped Classical
noncomputable section
variable {α : Type}
variable {E Q : Finset α} {X Y Z : Finset Key} {x y z : α → Key}
structure Board (E : Finset α) (X Y Z : Finset Key) (x y z : α → Key) : Prop where
  sx : X.card = 7
  sy : Y.card = 7
  good : ∀ i ∈ E, x i ∈ X ∧ y i ∈ Y ∧ z i ∈ Z ∧ (z i).1 = ((x i).1 == (y i).1)
  anti : ∀ i ∈ E, ∀ j ∈ E,
    ((x i).1 = (x j).1 ∧ (x i).2 ≤ (x j).2) →
    ((y i).1 = (y j).1 ∧ (y i).2 ≤ (y j).2) →
    ((z i).1 = (z j).1 ∧ (z i).2 ≤ (z j).2) → i = j
def code (X Y Z : Finset Key) (x y z : α → Key) (i : α) : Entry :=
  ⟨(x i).1,(y i).1,rankIn X (x i), rankIn Y (y i), rankIn Z (z i)⟩
abbrev view (Q : Finset α) (X Y Z : Finset Key) (x y z : α → Key) :=
  Q.toList.map (code X Y Z x y z)
set_option maxHeartbeats 750000 in
theorem Board.fits (b : Board E X Y Z x y z) :
    ∀ v ∈ view E X Y Z x y z, Fits (wide X) (wide Y) (wide Z) Z.card v := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨xi,yi,zi,sg⟩ := b.good i (mem_toList.mp hi)
  have u := bounded xi
  have v := bounded yi
  have w := bounded zi
  rw [lane_card,b.sx] at u
  rw [lane_card,b.sy] at v
  rw [lane_card,sg] at w
  exact ⟨u,v,w⟩
set_option maxHeartbeats 750000 in
theorem Board.align (b : Board E X Y Z x y z) {i j : α} (hi : i ∈ E) (hj : j ∈ E)
    (s : (x i).1 = (x j).1) (t : (y i).1 = (y j).1)
    (e : rankIn X (x i) ≤ rankIn X (x j) ∧ rankIn Y (y i) ≤ rankIn Y (y j) ∧
      rankIn Z (z i) ≤ rankIn Z (z j)) : i = j := by
  obtain ⟨xj,yj,zj,sj⟩ := b.good _ hj
  have w : (z i).1 = (z j).1 := by rw [(b.good _ hi).2.2.2,sj,s,t]
  exact b.anti _ hi _ hj ⟨s,recover xj s e.1⟩ ⟨t,recover yj t e.2.1⟩
    ⟨w,recover zj w e.2.2⟩
set_option maxHeartbeats 750000 in
theorem Board.unique (b : Board E X Y Z x y z) : Set.InjOn (code X Y Z x y z) ↑E := by
  intro i hi j hj eq
  exact b.align hi hj (congrArg Entry.s eq) (congrArg Entry.t eq)
    ⟨(congrArg Entry.x eq).le,(congrArg Entry.y eq).le,(congrArg Entry.z eq).le⟩
set_option maxHeartbeats 750000 in
theorem Board.apart (b : Board E X Y Z x y z) : (view E X Y Z x y z).Pairwise Sep := by
  unfold view
  rw [List.pairwise_map]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have pi := mem_toList.mp (List.getElem_mem hi)
  have pj := mem_toList.mp (List.getElem_mem hj)
  have ne := List.pairwise_iff_getElem.mp E.nodup_toList i j hi hj lt
  intro s t h
  rcases h with h|h
  · exact ne (b.align pi pj s t h)
  exact ne (b.align pj pi s.symm t.symm h).symm
set_option maxHeartbeats 750000 in
theorem Board.six (b : Board E X Y Z x y z) (sz : Z.card = 6) : E.card ≤ 33 := by
  have ok := b.fits
  rw [sz] at ok
  have h := repeated_impossible ((wide_le X).trans b.sx.le)
    ((wide_le Y).trans b.sy.le) ((wide_le Z).trans sz.le) ok b.apart
  simpa [view] using h
structure Project (Q : Finset α) (X Y Z : Finset Key) (x y z : α → Key) : Prop where
  size : Q.card = 7
  fst : Q.image x = X
  snd : Q.image y = Y
  trd : Q.image z = Z
set_option maxHeartbeats 750000 in
theorem tally_filter (Q : Finset α) (P : α → Prop) [DecidablePred P] :
    (Q.filter P).card = ∑ i ∈ Q, if P i then 1 else 0 := by
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
set_option maxHeartbeats 750000 in
theorem marg_count {f : Entry → Bool} {g : α → Entry} {h : α → Key}
    (size : Q.card = 7) (sz : X.card = 7) (onto : Q.image h = X)
    (ident : ∀ i ∈ Q, f (g i) = (h i).1) : marg (Q.toList.map g) f true = wide X := by
  have inj : Set.InjOn h ↑Q := injOn_of_card_image_eq (by rw [onto,size,sz])
  have sum : ∀ l : List α,
      marg (l.map g) f true = (l.map fun i => if f (g i) = true then 1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases e : f (g i) <;> simp [marg,e] at ih ⊢ <;> omega
  rw [sum,sum_map_toList]
  unfold wide lane
  rw [tally_filter,← onto,sum_image inj]
  exact sum_congr rfl fun i hi => by rw [ident i hi]
set_option maxHeartbeats 750000 in
theorem Board.row (b : Board E X Y Z x y z) (sz : Z.card = 7) (sub : Q ⊆ E)
    (h : Project Q X Y Z x y z) :
    Row (wide X) (wide Y) (wide Z) (view Q X Y Z x y z) := by
  refine ⟨by simp [view,h.size],marg_count h.size b.sx h.fst (fun _ _ => rfl),
    marg_count h.size b.sy h.snd (fun _ _ => rfl),marg_count h.size sz h.trd ?_⟩
  exact fun _ hi => (b.good _ (sub hi)).2.2.2.symm
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Finset
open scoped Classical
noncomputable section
variable {α β : Type} {E Q : Finset α} {X Y Z : Finset Key} {x y z : α → Key}
  {d : Finset β} {F : β → Finset α}
set_option maxHeartbeats 750000 in
theorem Board.amounts (b : Board E X Y Z x y z) (sz : Z.card = 7)
    (sub : Q ⊆ E) (h : Project Q X Y Z x y z) (f : Rate) :
    (∑ i ∈ Q, invoice f (wide X) (wide Y) (wide Z) (fun _ => 1)
        (code X Y Z x y z i)) =
      signedBill f (wide X) + signedBill f (wide Y) + signedBill f (wide Z) := by
  have one (U : Finset Key) (v : α → Key) (uv : Q.image v = U) (su : U.card = 7) :
      signedBill f (wide U) = ∑ i ∈ Q, amount f U (v i) := by
    have inj : Set.InjOn v ↑Q := injOn_of_card_image_eq (by rw [uv,su,h.size])
    rw [← spectrum f su]
    calc
      _ = ∑ j ∈ Q.image v, amount f U j := by rw [uv]
      _ = _ := sum_image inj
  rw [one X x h.fst b.sx,one Y y h.snd b.sy,one Z z h.trd sz,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have w := (b.good _ (sub hi)).2.2.2
  simp only [invoice,code,amount,Nat.one_mul,lane_card,b.sx,b.sy,sz,w]
def users (d : Finset β) (F : β → Finset α) (e : α) :=
  (d.filter fun i => e ∈ F i).card
structure Use (E : Finset α) (d : Finset β) (F : β → Finset α) : Prop where
  six : d.card = 6
  sub : ∀ i ∈ d, F i ⊆ E
  used : ∀ e ∈ E, ∃ i ∈ d, e ∈ F i
  cap : ∀ e ∈ E, users d F e ≤ 2
set_option maxHeartbeats 750000 in
theorem exchange (A : Finset α) (B : Finset β) (f : α → β → ℕ) :
    (∑ a ∈ A, ∑ b ∈ B, f a b) = ∑ b ∈ B, ∑ a ∈ A, f a b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp only [sum_insert hi,sum_add_distrib,ih]
set_option maxHeartbeats 750000 in
theorem Use.account (u : Use E d F) (g : α → ℕ)
    {k : ℕ} (each : ∀ i ∈ d, (∑ e ∈ F i, g e) = k) :
    (∑ e ∈ E, users d F e * g e) = 6*k := by
  have one (e : α) :
      users d F e * g e = ∑ i ∈ d, if e ∈ F i then g e else 0 := by
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    rfl
  have cols (i) (hi : i ∈ d) : (∑ e ∈ E, if e ∈ F i then g e else 0) = k := by
    have eq : (E.filter fun e => e ∈ F i) = F i := by
      ext e
      exact mem_filter.trans ⟨And.right,fun h => ⟨u.sub i hi h,h⟩⟩
    rw [← sum_filter,eq]
    exact each i hi
  simp only [one]
  rw [exchange,sum_congr rfl cols,sum_const,Nat.nsmul_eq_mul,u.six]
set_option maxHeartbeats 750000 in
theorem Use.weighted (u : Use E d F) (g : α → Entry) (n : Axis)
    (hn : ∀ e ∈ E, n (g e) = users d F e)
    (v : Axis) {k : ℕ} (each : ∀ i ∈ d, (∑ e ∈ F i, v (g e)) = k) :
    values (fun p => n p * v p) (E.toList.map g) = 6*k := by
  unfold values
  rw [List.map_map,sum_map_toList]
  refine Eq.trans ?_ (u.account (fun e => v (g e)) each)
  exact sum_congr rfl fun i hi => congrArg (· * v (g i)) (hn i hi)
set_option maxHeartbeats 750000 in
theorem Use.twice (u : Use E d F) (g : α → Entry) (n : Axis)
    (hn : ∀ e ∈ E, n (g e) = users d F e) :
    Transport.twice n (E.toList.map g) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have he := mem_toList.mp hi
  obtain ⟨j,hj,e⟩ := u.used i he
  have lo : 0 < users d F i := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
  have up := u.cap _ he
  rw [hn _ he]
  omega
set_option maxHeartbeats 750000 in
theorem Board.family (b : Board E X Y Z x y z) (sz : Z.card = 7) (u : Use E d F)
    (h : ∀ i ∈ d, Project (F i) X Y Z x y z)
    (n : Axis) (hn : ∀ e ∈ E, n (code X Y Z x y z e) = users d F e) :
    Family (view E X Y Z x y z) n (wide X) (wide Y) (wide Z) := by
  have ok := b.fits
  rw [sz] at ok
  refine ⟨ok,b.apart,u.twice _ n hn,?_,?_⟩
  · have block (i) (hi : i ∈ d) :
        (∑ _e ∈ F i, (1:ℕ)) = 7 := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,(h _ hi).size]
    have s := u.weighted _ _ hn (fun _ => 1) block
    simpa only [Nat.mul_one,view] using s
  intro f
  have s := u.weighted _ _ hn (invoice f (wide X) (wide Y) (wide Z) (fun _ => 1))
    (fun i hi => b.amounts sz (u.sub i hi) (h _ hi) f)
  simp only [invoice,Nat.one_mul] at s
  exact s
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
open Chains Finset
open scoped Classical
noncomputable section
variable {α β : Type} {E Q : Finset α} {X Y Z : Finset Key} {x y z : α → Key}
  {d : Finset β} {F : β → Finset α}
set_option maxHeartbeats 750000 in
def indicator (s t : Bool) (i : Entry) := if i.s = s ∧ i.t = t then 1 else 0
set_option maxHeartbeats 750000 in
theorem measured (s t : Bool) (l : List Entry) :
    (group l s t).length = values (indicator s t) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i.s = s ∧ i.t = t
    · simp [group,indicator,values,h] at ih ⊢
      omega
    simp [group,indicator,values,h] at ih ⊢
    omega
set_option maxHeartbeats 750000 in
theorem dominated (s t : Bool) (l : List Entry) (n : Axis) (hn : twice n l) :
    values (indicator s t) l ≤ values (fun i => n i * indicator s t i) l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have r := ih (fun j hj => hn _ (List.mem_cons_of_mem _ hj))
    have k := hn i (by simp)
    unfold values at *
    simp only [List.map_cons,List.sum_cons]
    rcases k with v|v <;> rw [v] <;> omega
set_option maxHeartbeats 750000 in
theorem Board.demand (b : Board E X Y Z x y z) (sz : Z.card = 7) (u : Use E d F)
    (h : ∀ i ∈ d, Project (F i) X Y Z x y z)
    (n : Axis) (hn : ∀ e ∈ E, n (code X Y Z x y z e) = users d F e)
    (s t : Bool) :
    Demand (view E X Y Z x y z) (wide X) (wide Y) (wide Z) s t := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < d.card by rw [u.six]; decide)
  let row := fun j => view (F j) X Y Z x y z
  let k := (group (row i) s t).length
  have eq (j) (hj : j ∈ d) :
      pick (wide X) 7 s + pick (wide Y) 7 t + pick (wide Z) 7 (s == t)
        = 7 + 2*(group (row j) s t).length :=
    row_mass (b.row sz (u.sub _ hj) (h _ hj)) s t
  have each (j) (hj : j ∈ d) :
      (∑ e ∈ F j, indicator s t (code X Y Z x y z e)) = k := by
    have pair := (eq j hj).symm.trans (eq i hi)
    have eq' : (group (row j) s t).length = k := by unfold k; omega
    rw [measured] at eq'
    unfold row view values at eq'
    rw [List.map_map,sum_map_toList] at eq'
    exact eq'
  refine ⟨k,eq _ hi,?_⟩
  rw [measured]
  exact (dominated _ _ _ _ (u.twice _ n hn)).trans
    (u.weighted _ n hn (indicator s t) each).le
set_option maxHeartbeats 750000 in
theorem Board.limit (b : Board E X Y Z x y z) (sz : Z.card = 7) (u : Use E d F)
    (h : ∀ i ∈ d, Project (F i) X Y Z x y z) : E.card ≤ 34 := by
  by_cases zero : E.card = 0
  · omega
  obtain ⟨e,_⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  let inst : Nonempty α := ⟨e⟩
  let n : Axis := fun p => users d F (Function.invFunOn (code X Y Z x y z) ↑E p)
  have hn (i) (hi : i ∈ E) : n (code X Y Z x y z i) = users d F i :=
    congrArg (users d F) (b.unique.leftInvOn_invFunOn hi)
  have k := small ((wide_le X).trans b.sx.le) ((wide_le Y).trans b.sy.le)
    ((wide_le Z).trans sz.le) (b.family sz u h n hn) (b.demand sz u h n hn)
  simpa [view] using k
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Transport
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
noncomputable section
open Finset Transport
open scoped Classical
section
variable {ι : Type} [DecidableEq ι]
abbrev Tag := Bool × ℕ
variable {a b c d : Finset ι} {x y u : ι → Tag} {z : ι × ι → Tag}
  {F : ι → Finset (ι × ι)} {spare : Tag}
def mag (i j : Tag) : Prop := i.1 = j.1 ∧ i.2 ≤ j.2
def before (i j : Tag) : Prop :=
  (i.1 = false ∧ j.1 = true) ∨
  (i.1 = true ∧ j.1 = true ∧ i.2 < j.2) ∨
  (i.1 = false ∧ j.1 = false ∧ j.2 < i.2)
def rev (i j : Tag) : Prop :=
  (i.1 = false ∧ j.1 = true) ∨
  (i.1 = true ∧ j.1 = true ∧ j.2 < i.2) ∨
  (i.1 = false ∧ j.1 = false ∧ i.2 < j.2)
def monotone (I : Finset ι) (f g : ι → ι → Prop) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, f i j ↔ g i j) ∨ (∀ i ∈ I, ∀ j ∈ I, f i j ↔ g j i)
def Ray (F : ι → Finset (ι × ι)) (I : Finset ι)
    (x y : ι → Tag) (z : ι × ι → Tag) (k : ι → ι × ι) : Prop :=
  (∀ i ∈ I, k i ∈ F i ∧ ∀ j ∈ I, k i ∈ F j → i = j) ∧
  monotone I (fun i j => before (x (k i).1) (x (k j).1))
    (fun i j => rev (y (k i).2) (y (k j).2)) ∧
  monotone I (fun i j => rev (x (k i).1) (x (k j).1))
    (fun i j => before (z (k i)) (z (k j)))
structure Data (a b c d : Finset ι) (x y u : ι → Tag) (z : ι × ι → Tag)
    (F : ι → Finset (ι × ι)) (spare : Tag) : Prop where
  na : a.card = 7
  nb : b.card = 7
  nc : c.card = 6
  nd : d.card = 6
  valid : (∀ i ∈ a, (x i).2 < 7) ∧ (∀ j ∈ b, (y j).2 < 7) ∧
    (∀ l ∈ c, (u l).2 < 7) ∧ spare.2 < 7
  inj : Set.InjOn x ↑a ∧ Set.InjOn y ↑b ∧ Set.InjOn u ↑c
  good : ∀ e ∈ d.biUnion F, ((x e.1).1 = (y e.2).1 ↔ (z e).1 = true) ∧
    (z e = spare ∨ ∃ l ∈ c, z e = u l)
  anti : ∀ e ∈ d.biUnion F, ∀ f ∈ d.biUnion F,
    mag (x e.1) (x f.1) → mag (y e.2) (y f.2) → mag (z e) (z f) → e = f
  perm : ∀ i ∈ d, ∃ f : ι → ι, a.image f = b ∧ F i = a.image (fun j => (j, f j)) ∧
    ∀ r : Tag, (a.filter (fun j => z (j,f j) = r)).card =
      (if spare = r then 1 else 0) + (c.filter (fun l => u l = r)).card
set_option maxHeartbeats 1000000 in
theorem Data.frequency (h : Data a b c d x y u z F spare) (i : ι) (hi : i ∈ d)
    (r : Tag) :
    ((F i).filter fun e => z e = r).card =
      (if spare = r then 1 else 0) + (c.filter fun j => u j = r).card := by
  obtain ⟨f,_,ef,per⟩ := h.perm i hi
  have inj : Function.Injective (fun j => (j,f j)) := fun _ _ eq => congrArg Prod.fst eq
  rw [ef,filter_image,card_image_of_injective _ inj]
  exact per r
def Catalogue : Prop :=
  ∀ a b c d : Finset ι, ∀ x y u : ι → Tag, ∀ z : ι × ι → Tag,
  ∀ F : ι → Finset (ι × ι), ∀ spare : Tag, Data a b c d x y u z F spare →
  let simple := fun p => ∀ i ∈ d, ∀ j ∈ d, ∀ e ∈ F i, e ∈ F j → z e = u p → i = j
  let count := fun e => (d.filter fun i => e ∈ F i).card
  let reps := (d.biUnion F).filter fun e => 2 ≤ count e
  ( (∃ p ∈ c, spare ≠ u p ∧ simple p ∧ ∃ q ∈ d,
        let I := d.erase q
        ∃ k h l, Ray F I x y z k ∧ Ray F I x y z h ∧ Ray F I x y z l ∧
          Disjoint (I.image k) (I.image h) ∧
          Disjoint (I.image k) (I.image l) ∧
          Disjoint (I.image h) (I.image l)) ∨
    (reps.card ≤ 8 ∧ ((∃ k, Ray F d x y z k) ∨ (35 ≤ (d.biUnion F).card ∧ ∀ e, count e ≤ 2))) ) → False
set_option maxHeartbeats 1000000 in
theorem Data.project (h : Data a b c d x y u z F spare) (i : ι) (hi : i ∈ d) :
    Project (F i) (a.image x) (b.image y) (insert spare (c.image u))
      (fun e => x e.1) (fun e => y e.2) z := by
  obtain ⟨f,ef,hf,_⟩ := h.perm i hi
  have inj : Function.Injective (fun j => (j,f j)) := fun _ _ e => congrArg Prod.fst e
  constructor
  · rw [hf,card_image_of_injective _ inj,h.na]
  · rw [hf,image_image]; rfl
  · rw [hf,← ef,image_image,image_image]; rfl
  ext r
  constructor
  · intro hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    rcases (h.good _ (mem_biUnion.mpr ⟨i,hi,he⟩)).2 with eq|⟨j,hj,eq⟩
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,hj,eq.symm⟩))
  intro hr
  have pos : 0 < ((F i).filter fun e => z e = r).card := by
    rw [h.frequency i hi]
    rcases mem_insert.mp hr with rfl|hc
    · rw [if_pos rfl]
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    have : 0 < (c.filter fun l => u l = u j).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  exact mem_image.mpr ⟨e,mem_filter.mp he⟩
set_option maxHeartbeats 1000000 in
theorem Data.board (h : Data a b c d x y u z F spare) :
    Board (d.biUnion F) (a.image x) (b.image y) (insert spare (c.image u))
      (fun e => x e.1) (fun e => y e.2) z := by
  refine ⟨(card_image_of_injOn h.inj.1).trans h.na,
    (card_image_of_injOn h.inj.2.1).trans h.nb,?_,h.anti⟩
  intro e he
  obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
  have t := h.project _ hi
  refine ⟨?_,?_,?_,?_⟩
  · rw [← t.fst]; exact mem_image_of_mem _ ei
  · rw [← t.snd]; exact mem_image_of_mem _ ei
  · rw [← t.trd]; exact mem_image_of_mem _ ei
  have w := (h.good _ he).1
  cases a : (x e.1).1 <;> cases b : (y e.2).1 <;> cases c : (z e).1 <;>
    simp [a,b,c] at w ⊢
set_option maxHeartbeats 1000000 in
theorem Data.four_axes (h : Data a b c d x y u z F spare)
    (cap : ∀ e, (d.filter fun i => e ∈ F i).card ≤ 2) :
    (d.biUnion F).card ≤ 34 := by
  have six : (c.image u).card = 6 := (card_image_of_injOn h.inj.2.2).trans h.nc
  by_cases rep : spare ∈ c.image u
  · have sz : (insert spare (c.image u)).card = 6 := by rw [insert_eq_of_mem rep,six]
    exact (h.board.six sz).trans (by decide)
  have sz : (insert spare (c.image u)).card = 7 := by rw [card_insert_of_notMem rep,six]
  apply h.board.limit sz (d:=d) (F:=F) _ h.project
  refine ⟨h.nd,fun i hi e he => mem_biUnion.mpr ⟨i,hi,he⟩,
    fun _ he => mem_biUnion.mp he,?_⟩
  intro e _
  have hcap := cap e
  apply le_trans _ hcap
  unfold users
  apply le_of_eq
  apply congrArg Finset.card
  exact filter_congr_decidable d (fun i => e ∈ F i) _
def RaysOnly : Prop :=
  ∀ a b c d : Finset ι, ∀ x y u : ι → Tag, ∀ z : ι × ι → Tag,
  ∀ F : ι → Finset (ι × ι), ∀ spare : Tag, Data a b c d x y u z F spare →
  let simple := fun p => ∀ i ∈ d, ∀ j ∈ d, ∀ e ∈ F i, e ∈ F j → z e = u p → i = j
  let count := fun e => (d.filter fun i => e ∈ F i).card
  let reps := (d.biUnion F).filter fun e => 2 ≤ count e
  ( (∃ p ∈ c, spare ≠ u p ∧ simple p ∧ ∃ q ∈ d,
        let I := d.erase q
        ∃ k h l, Ray F I x y z k ∧ Ray F I x y z h ∧ Ray F I x y z l ∧
          Disjoint (I.image k) (I.image h) ∧
          Disjoint (I.image k) (I.image l) ∧
          Disjoint (I.image h) (I.image l)) ∨
    (reps.card ≤ 8 ∧ (∃ k, Ray F d x y z k)) ) → False
set_option maxHeartbeats 1000000 in
theorem without_four (r : RaysOnly (ι:=ι)) : Catalogue (ι:=ι) := by
  intro a b c d x y u z F spare h single count reps cases
  rcases cases with marked|⟨few,ray|⟨large,cap⟩⟩
  · exact r a b c d x y u z F spare h (.inl marked)
  · exact r a b c d x y u z F spare h (.inr ⟨few,ray⟩)
  have : (d.biUnion F).card ≤ 34 := h.four_axes cap
  omega
end
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport
noncomputable section
open scoped Classical
abbrev V := Tag × Tag × Tag
abbrev Face := Finset V
abbrev Batch := Finset Face
def x₀ (p : V) := p.1
def y₀ (p : V) := p.2.1
def z₀ (p : V) := p.2.2
def tt (D : Finset Tag) (p : Tag) : Tag := (p.1,rankIn D p)
def spectrum (D : Finset Tag) := D.image (tt D)
def band (D : Finset Tag) := ∀ p ∈ D, p.2 < (lane D p.1).card
def chart (X Y Z : Finset Tag) {α : Type} (x y z : α → Tag) (i : α) : V :=
  (tt X (x i),tt Y (y i),tt Z (z i))
def mono (R : Face) (f g : V → V → Prop) :=
  (∀ i ∈ R, ∀ j ∈ R, f i j ↔ g i j) ∨ (∀ i ∈ R, ∀ j ∈ R, f i j ↔ g j i)
def unit (Q : Face) (M : Batch) : Prop :=
  (∀ p ∈ Q, ∃ f ∈ M, p ∈ f ∧ ∀ e ∈ M, p ∈ e → f = e) ∧
  ∀ f ∈ M, ∃ p ∈ Q, p ∈ f ∧ ∀ v ∈ Q, v ∈ f → p = v
def ribbon (M : Batch) (R : Face) :=
  unit R M ∧ R.card = M.card ∧
  mono R (fun p q => before (x₀ p) (x₀ q)) (fun p q => rev (y₀ p) (y₀ q)) ∧
  mono R (fun p q => rev (x₀ p) (x₀ q)) (fun p q => before (z₀ p) (z₀ q))
def visits (M : Batch) (v : V) := (M.filter fun f => v ∈ f).card
def repeats (M : Batch) := (M.biUnion id).filter fun v => 2 ≤ visits M v
structure Layout (X Y Z : Finset Tag) (w : Tag) (M : Batch) : Prop where
  x : X.card = 7
  y : Y.card = 7
  z : Z.card = 6 ∨ Z.card = 7
  pack : band X ∧ band Y ∧ band Z
  size : M.card = 6
  spare : w ∈ Z
  hits : ∀ f ∈ M, f.card = 7 ∧ f.image x₀ = X ∧ f.image y₀ = Y ∧ f.image z₀ = Z ∧
    (Z.card = 6 → (f.filter fun v => z₀ v = w).card = 2)
  signs : ∀ p ∈ M.biUnion id, ((x₀ p).1 = (y₀ p).1 ↔ (z₀ p).1 = true)
  anti : ∀ p ∈ M.biUnion id, ∀ q ∈ M.biUnion id,
    mag (x₀ p) (x₀ q) → mag (y₀ p) (y₀ q) → mag (z₀ p) (z₀ q) → p = q
def uncovered : Prop :=
  ∀ X Y Z w M, Layout X Y Z w M → (repeats M).card ≤ 8 → ∀ R, ribbon M R → False
def marked : Prop :=
  ∀ X Y Z w M, Layout X Y Z w M → ∀ h ∈ Z, h ≠ w →
  unit ((M.biUnion id).filter fun v => z₀ v = h) M →
  ∀ f ∈ M, ∀ A B C, ribbon (M.erase f) A → ribbon (M.erase f) B → ribbon (M.erase f) C →
    Disjoint A B → Disjoint A C → Disjoint B C → False
variable {D : Finset Tag} {i j : Tag}
set_option maxHeartbeats 800000 in
theorem tt_inj (D : Finset Tag) : Set.InjOn (tt D) ↑D := by
  intro v hv w hw eq
  have a := congrArg Prod.fst eq
  have b : rankIn D v = rankIn D w := congrArg Prod.snd eq
  exact Prod.ext a (Nat.le_antisymm (recover hw a b.le) (recover hv a.symm b.ge))
set_option maxHeartbeats 800000 in
theorem tt_card (D : Finset Tag) : (spectrum D).card = D.card :=
  card_image_of_injOn (tt_inj D)
set_option maxHeartbeats 800000 in
theorem tt_band (D : Finset Tag) : band (spectrum D) := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  have eq : lane (spectrum D) v.1 = (lane D v.1).image (tt D) := by
    unfold lane spectrum
    rw [filter_image]
    rfl
  change rankIn D v < (lane (spectrum D) v.1).card
  have inj : Set.InjOn (tt D) ↑(lane D v.1) :=
    fun _ hx _ hy e => tt_inj D (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  rw [eq,card_image_of_injOn inj]
  exact bounded hv
set_option maxHeartbeats 800000 in
theorem tt_mag (hj : j ∈ D) (h : mag (tt D i) (tt D j)) : mag i j :=
  ⟨h.1,recover hj h.1 h.2⟩
set_option maxHeartbeats 800000 in
theorem tt_lt (hi : i ∈ D) (hj : j ∈ D) (eq : i.1 = j.1) :
    rankIn D i < rankIn D j ↔ i.2 < j.2 := by
  constructor
  · intro a
    exact Nat.lt_of_not_ge (fun h =>
      Nat.not_le_of_gt a (show rankIn D j ≤ rankIn D i from by
        rcases lt_or_eq_of_le h with h|h
        · exact (increases hj eq.symm h).le
        rw [show j = i from Prod.ext eq.symm h]))
  exact increases hi eq
set_option maxHeartbeats 800000 in
theorem tt_before (hi : i ∈ D) (hj : j ∈ D) :
    before (tt D i) (tt D j) ↔ before i j := by
  by_cases eq : i.1 = j.1
  · simp only [before,tt,tt_lt hi hj eq,tt_lt hj hi eq.symm]
  cases s : i.1 <;> cases t : j.1 <;> simp [before,tt,s,t] at eq ⊢
set_option maxHeartbeats 800000 in
theorem tt_rev (hi : i ∈ D) (hj : j ∈ D) :
    rev (tt D i) (tt D j) ↔ rev i j := by
  by_cases eq : i.1 = j.1
  · simp only [rev,tt,tt_lt hi hj eq,tt_lt hj hi eq.symm]
  cases s : i.1 <;> cases t : j.1 <;> simp [rev,tt,s,t] at eq ⊢
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
structure Axis where
  D : Finset Tag
  polarity : Bool
  tight : band D
def Axis.width (A : Axis) := (lane A.D A.polarity).card
def Axis.idx (A : Axis) (p : Tag) :=
  if p.1 = A.polarity then p.2 else A.width + p.2
def majority (D : Finset Tag) := decide (4 ≤ wide D)
variable {A : Axis} {p q : Tag}
theorem Axis.wide (A : Axis) : A.width ≤ A.D.card := card_filter_le ..
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.lanes (A : Axis) (b : Bool) :
    (lane A.D b).card = if b = A.polarity then A.width else A.D.card-A.width := by
  have h := Transport.wide_le A.D
  unfold Axis.width
  rw [lane_card,lane_card]
  cases b <;> cases hb : A.polarity <;> simp [Chains.pick]
  omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem majority_size {D : Finset Tag} (h : band D) (c : D.card = 7) :
    4 ≤ (Axis.mk D (majority D) h).width := by
  unfold Axis.width majority
  rw [lane_card]
  by_cases s : 4 ≤ wide D <;> simp [s,Chains.pick,c]
  omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.bound (hp : p ∈ A.D) : A.idx p < A.D.card := by
  have l := A.tight _ hp
  rw [A.lanes] at l
  have h := A.wide
  unfold idx
  split <;> split at l <;> first | contradiction | omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.sgn (hp : p ∈ A.D) : A.idx p < A.width ↔ p.1 = A.polarity := by
  have l := A.tight _ hp
  rw [A.lanes] at l
  unfold idx
  by_cases h : p.1 = A.polarity <;> simp [h] at l ⊢
  omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.mag' (hp : p ∈ A.D) (hq : q ∈ A.D)
    (e : A.idx p < A.width ↔ A.idx q < A.width)
    (le : A.idx p ≤ A.idx q) : mag p q := by
  rw [Axis.sgn hp,Axis.sgn hq] at e
  have he : p.1 = q.1 := by
    cases u : p.1 <;> cases v : q.1 <;> cases b : A.polarity <;> simp [u,v,b] at e ⊢
  refine ⟨he,?_⟩
  simp only [idx,he] at le
  split at le <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.inj (A : Axis) : Set.InjOn A.idx ↑A.D := by
  intro p hp q hq eq
  have h := Axis.mag' hp hq (by rw [eq]) eq.le
  have t := Axis.mag' hq hp (by rw [eq]) eq.ge
  exact Prod.ext h.1 (Nat.le_antisymm h.2 t.2)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.image (A : Axis) : A.D.image A.idx = range A.D.card := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Axis.bound hp)
  rw [card_range,card_image_of_injOn A.inj]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Axis.pull {F : Face} {x : V → Tag} (im : F.image x = A.D)
    {j : Nat} (hj : j < A.D.card) : ∃ i ∈ F, A.idx (x i) = j := by
  have h := A.image
  rw [← im,image_image] at h
  have h1 : j ∈ F.image (A.idx ∘ x) := by
    rw [h,im]
    exact mem_range.mpr hj
  exact mem_image.mp h1
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem step_inj {u i j : Nat} (e : step u i = step u j) : i = j := by
  unfold step at e
  split at e <;> split at e <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem step_lt {u i j : Nat} : step u i < step u j ↔ i < j := by
  unfold step
  split <;> split <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem step_le {u i j : Nat} : step u i ≤ step u j ↔ i ≤ j :=
  by rw [← not_lt,step_lt,not_lt]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem axis_gap (A : Axis) (h : A.D.card = 6 ∨ A.D.card = 7)
    {R : Face} {x : V → Tag} (hR : R.card = 6) (sub : ∀ i ∈ R, x i ∈ A.D)
    (_inj : Set.InjOn x ↑R) :
    ∃ u, u ≤ 6 ∧ (A.D.card = 6 → u = 6) ∧ ∀ i ∈ R, A.idx (x i) ≠ u := by
  rcases h with h|h
  · exact ⟨6,Nat.le_refl _,fun _ => rfl,fun i hi =>
      (show A.idx (x i) < 6 from h ▸ Axis.bound (sub i hi)).ne⟩
  let U := R.image (A.idx ∘ x)
  have sm : U.card ≤ 6 := card_image_le.trans hR.le
  have nf : ¬range 7 ⊆ U := fun a => by
    have v := card_le_card a
    rw [card_range] at v
    omega
  obtain ⟨u,hu,n⟩ := not_subset.mp nf
  exact ⟨u,Nat.le_of_lt_succ (mem_range.mp hu),by omega,fun i hi e =>
    n (mem_image.mpr ⟨i,hi,e⟩)⟩
def squeeze (u i : Nat) := if i < u then i else i-1
def widthAt (p u : Nat) := if u < p then p-1 else p
structure Track (R : Face) (A : Axis) (x : V → Tag) (u : Nat) : Prop where
  six : R.card = 6
  size : A.D.card = 6 ∨ A.D.card = 7
  sub : ∀ i ∈ R, x i ∈ A.D
  inj : Set.InjOn x ↑R
  gap : u ≤ 6
  small : A.D.card = 6 → u = 6
  avoids : ∀ i ∈ R, A.idx (x i) ≠ u
def rankAt (A : Axis) (x : V → Tag) (u : Nat) (i : V) := squeeze u (A.idx (x i))
variable {R : Face} {x : V → Tag} {u : Nat} {i j : V}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.rank (h : Track R A x u) (hi : i ∈ R) : rankAt A x u i < 6 := by
  have l := Axis.bound (h.sub _ hi)
  have d := h.avoids _ hi
  have z := h.size
  have g := h.gap
  unfold rankAt squeeze
  split <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.lift (h : Track R A x u) (hi : i ∈ R) :
    step u (rankAt A x u i) = A.idx (x i) := by
  have d := h.avoids _ hi
  unfold rankAt step squeeze
  split <;> (try split) <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.sign (h : Track R A x u) (hi : i ∈ R) :
    rankAt A x u i < widthAt A.width u ↔ (x i).1 = A.polarity := by
  rw [← Axis.sgn (h.sub _ hi),← h.lift hi]
  unfold step widthAt
  split <;> split <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.width (h : Track R A x u) : widthAt A.width u ≤ 6 := by
  have p := h.size
  have q := h.gap
  have r := A.wide
  unfold widthAt
  split <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.skips (h : Track R A x u) : u ∈ skips A.D.card A.width (widthAt A.width u) := by
  have p := h.gap
  have d := A.wide
  rcases h.size with e|e
  · have hu := h.small e
    simp [NoCover.skips,e,widthAt,hu,show ¬6 < A.width by omega]
  by_cases v : u < A.width
  · have z : A.width - 1 ≠ A.width := by omega
    simp [NoCover.skips,e,widthAt,v,z,show A.width-1+1=A.width by omega]
  simp [NoCover.skips,e,widthAt,v]
  omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.unique (h : Track R A x u) : Set.InjOn (rankAt A x u) ↑R := by
  intro v hv w hw eq
  exact h.inj hv hw (A.inj (h.sub _ hv) (h.sub _ hw)
    (by rw [← h.lift hv,← h.lift hw,eq]))
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
variable {R : Face} {A : Axis} {x : V → Tag} {u : Nat} {i j : V}
def enumeration (R : Face) (r : V → Nat) : Prop :=
  ∀ i ∈ R, r i < 6
def bijection (R : Face) (r : V → Nat) := enumeration R r ∧ Set.InjOn r ↑R
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem bijection.image {r : V → Nat} (h : bijection R r) (six : R.card = 6) :
    R.image r = range 6 := by
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_range.mpr (h.1 p hp)
  rw [card_range,card_image_of_injOn h.2,six]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem bijection.ordinal {r : V → Nat} (h : bijection R r)
    (six : R.card = 6) (hi : i ∈ R) : (R.filter fun j => r j < r i).card = r i := by
  have eq : (R.filter fun j => r j < r i).image r = range (r i) := by
    ext k
    rw [mem_range]
    constructor
    · intro hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact (mem_filter.mp hj).2
    intro hk
    have m : k ∈ R.image r := by
      rw [h.image six]
      exact mem_range.mpr (hk.trans (h.1 i hi))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hk⟩,rfl⟩
  have inj : Set.InjOn r ↑(R.filter fun j => r j < r i) :=
    fun _ hp _ hq e => h.2 (mem_filter.mp hp).1 (mem_filter.mp hq).1 e
  rw [← card_image_of_injOn inj,eq,card_range]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem bijection.same {r t : V → Nat} (h : bijection R r) (k : bijection R t)
    (six : R.card = 6) (e : ∀ i ∈ R, ∀ j ∈ R, r i < r j ↔ t i < t j) :
    ∀ i ∈ R, r i = t i := by
  intro i hi
  have a := h.ordinal six hi
  have b := k.ordinal six hi
  exact a.symm.trans ((congrArg card (filter_congr fun j hj => e j hj i hi)).trans b)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem bijection.opposite {r : V → Nat} (h : bijection R r) :
    bijection R (fun i => 5 - r i) := by
  refine ⟨fun i _ => by dsimp; omega,?_⟩
  intro i hi j hj eq
  have a := h.1 i hi
  have b := h.1 j hj
  apply h.2 hi hj
  dsimp at eq
  omega
def ahead (A : Axis) (x : V → Tag) (u : Nat) (i : V) :=
  pos (widthAt A.width u) (rankAt A x u i)
def behind (A : Axis) (x : V → Tag) (u : Nat) (i : V) :=
  invPos (widthAt A.width u) (rankAt A x u i)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem ay_inv {n t : Nat} (hn : n ≤ 6) (ht : t < 6) : ay n (invPos n t) = t := by
  unfold ay invPos
  split <;> split <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem az_inv {n t : Nat} (hn : n ≤ 6) (ht : t < 6) : az n (pos n t) = t := by
  unfold az pos
  split <;> split <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.front (h : Track R A x u) : bijection R (ahead A x u) := by
  have z := h.width
  constructor
  · intro i hi
    have k := h.rank hi
    unfold ahead pos
    split <;> omega
  intro i hi j hj e
  apply h.unique hi hj
  have a := congrArg (az (widthAt A.width u)) e
  unfold ahead at a
  rwa [az_inv h.width (h.rank hi),az_inv h.width (h.rank hj)] at a
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.back (h : Track R A x u) : bijection R (behind A x u) := by
  have z := h.width
  constructor
  · intro i hi
    have k := h.rank hi
    unfold behind invPos
    split <;> omega
  intro i hi j hj e
  apply h.unique hi hj
  have a := congrArg (ay (widthAt A.width u)) e
  unfold behind at a
  rwa [ay_inv h.width (h.rank hi),ay_inv h.width (h.rank hj)] at a
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.rank_lt (h : Track R A x u) (hi : i ∈ R) (hj : j ∈ R)
    (e : (x i).1 = (x j).1) :
    rankAt A x u i < rankAt A x u j ↔ (x i).2 < (x j).2 := by
  rw [← step_lt (u := u),h.lift hi,h.lift hj]
  simp only [Axis.idx,e]
  split <;> omega
def oriented (b : Bool) (r : V → Nat) (i j : V) :=
  if b then r i < r j else r j < r i
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.ahead_less (h : Track R A x u) (hi : i ∈ R) (hj : j ∈ R) :
    before (x i) (x j) ↔ oriented A.polarity (ahead A x u) i j := by
  have zi := h.rank hi
  have zj := h.rank hj
  have d := h.width
  have e := h.rank_lt hi hj
  have f := h.rank_lt hj hi
  have si := h.sign hi
  have sj := h.sign hj
  cases p : A.polarity <;> cases a : (x i).1 <;> cases b : (x j).1 <;>
    simp only [a,b,p] at e f si sj <;>
    simp [oriented,ahead,pos,before,a,b,si,sj] <;> simp at e f si sj <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.behind_less (h : Track R A x u) (hi : i ∈ R) (hj : j ∈ R) :
    rev (x i) (x j) ↔ oriented A.polarity (behind A x u) i j := by
  have zi := h.rank hi
  have zj := h.rank hj
  have d := h.width
  have e := h.rank_lt hi hj
  have f := h.rank_lt hj hi
  have si := h.sign hi
  have sj := h.sign hj
  cases p : A.polarity <;> cases a : (x i).1 <;> cases b : (x j).1 <;>
    simp only [a,b,p] at e f si sj <;>
    simp [oriented,behind,invPos,rev,a,b,si,sj] <;> simp at e f si sj <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem direction {a b : Bool} {r t : V → Nat} {P Q : V → V → Prop}
    (six : R.card = 6) (hr : bijection R r) (ht : bijection R t)
    (p : ∀ i ∈ R, ∀ j ∈ R, P i j ↔ oriented a r i j)
    (q : ∀ i ∈ R, ∀ j ∈ R, Q i j ↔ oriented b t i j)
    (m : mono R P Q) :
    ∃ c, ∀ i ∈ R, t i = turn c (r i) := by
  have g : mono R (fun i j => r i < r j) (fun i j => t i < t j) := by
    have z : mono R (oriented a r) (oriented b t) := by
      rcases m with m|m
      · exact .inl fun i hi j hj => (p i hi j hj).symm.trans ((m i hi j hj).trans (q i hi j hj))
      exact .inr fun i hi j hj => (p i hi j hj).symm.trans ((m i hi j hj).trans (q j hj i hi))
    cases a <;> cases b <;> simp only [mono,oriented,Bool.false_eq_true,if_true,if_false] at z ⊢
    · exact z.imp (fun h i hi j hj => h j hj i hi) (fun h i hi j hj => h j hj i hi)
    · exact z.symm.imp (fun h i hi j hj => h j hj i hi) (fun h i hi j hj => h j hj i hi)
    · exact z.symm
    exact z
  rcases g with d|d
  · exact ⟨false,fun i hi => (hr.same ht six d i hi).symm⟩
  refine ⟨true,ht.same hr.opposite six ?_⟩
  intro i hi j hj
  have z := d j hj i hi
  have e := hr.1 i hi
  have f := hr.1 j hj
  change t i < t j ↔ 5 - r i < 5 - r j
  omega
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
structure Setup (A B C : Axis) (w : Tag) (M : Batch) : Prop where
  lay : Layout A.D B.D C.D w M
  left : 4 ≤ A.width
  right : 4 ≤ B.width
  sign : C.polarity = (A.polarity == B.polarity)
def grid (A B C : Axis) (w : Tag) : Span :=
  ⟨A.width,B.width,C.width,C.D.card,if C.D.card = 7 then 7 else C.idx w⟩
def number (A B C : Axis) (v : V) :=
  49*A.idx (x₀ v) + 7*B.idx (y₀ v) + C.idx (z₀ v)
variable {A B C : Axis} {w : Tag} {M : Batch} {v t : V} {F : Face}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem active {F : Face} (hf : F ∈ M) (hv : v ∈ F) : v ∈ M.biUnion id :=
  mem_biUnion.mpr ⟨F,hf,hv⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.axes (h : Setup A B C w M) (v : V) (hv : v ∈ M.biUnion id) :
    x₀ v ∈ A.D ∧ y₀ v ∈ B.D ∧ z₀ v ∈ C.D := by
  obtain ⟨f,hf,k⟩ := mem_biUnion.mp hv
  obtain ⟨_,a,b,c,_⟩ := h.lay.hits f hf
  rw [← a,← b,← c]
  exact ⟨mem_image_of_mem _ k,mem_image_of_mem _ k,mem_image_of_mem _ k⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.readout (h : Setup A B C w M) (hv : v ∈ M.biUnion id) :
    let n := number A B C v
    n < 343 ∧ dx n = A.idx (x₀ v) ∧ dy n = B.idx (y₀ v) ∧ dz n = C.idx (z₀ v) := by
  obtain ⟨a,b,c⟩ := h.axes v hv
  have ax := Axis.bound a
  have byy := Axis.bound b
  have cz := Axis.bound c
  have d := h.lay.x
  have e := h.lay.y
  have f := h.lay.z
  dsimp [dx,dy,dz,number]
  omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.locate (h : Setup A B C w M) (hv : v ∈ M.biUnion id)
    (ht : t ∈ M.biUnion id) (eq : number A B C v = number A B C t) : v = t := by
  obtain ⟨av,bv,cv⟩ := h.axes v hv
  obtain ⟨at',bt,ct⟩ := h.axes t ht
  obtain ⟨_,x,y,z⟩ := h.readout hv
  obtain ⟨_,p,q,r⟩ := h.readout ht
  have hx := A.inj av at' (x.symm.trans ((congrArg dx eq).trans p))
  have hy := B.inj bv bt (y.symm.trans ((congrArg dy eq).trans q))
  have hz := C.inj cv ct (z.symm.trans ((congrArg dz eq).trans r))
  exact Prod.ext hx (Prod.ext hy hz)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.favour (h : Setup A B C w M) (hv : v ∈ M.biUnion id) :
    Favourable (grid A B C w) (number A B C v) := by
  obtain ⟨a,b,c⟩ := h.axes v hv
  obtain ⟨_,x,y,z⟩ := h.readout hv
  have e := h.lay.signs v hv
  simp only [Favourable,grid,x,y,z,Axis.sgn a,Axis.sgn b,Axis.sgn c,h.sign]
  refine ⟨Axis.bound c,?_⟩
  cases p : (x₀ v).1 <;> cases q : (y₀ v).1 <;> cases r : (z₀ v).1 <;>
    cases A.polarity <;> cases B.polarity <;> simp [p,q,r] at e ⊢
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.less (h : Setup A B C w M) (hv : v ∈ M.biUnion id)
    (ht : t ∈ M.biUnion id) (e : A.idx (x₀ v) < A.width ↔ A.idx (x₀ t) < A.width)
    (f : B.idx (y₀ v) < B.width ↔ B.idx (y₀ t) < B.width)
    (x : A.idx (x₀ v) ≤ A.idx (x₀ t)) (y : B.idx (y₀ v) ≤ B.idx (y₀ t))
    (z : C.idx (z₀ v) ≤ C.idx (z₀ t)) : v = t := by
  obtain ⟨av,bv,cv⟩ := h.axes v hv
  obtain ⟨at',bt,ct⟩ := h.axes t ht
  have a := Axis.mag' av at' e x
  have b := Axis.mag' bv bt f y
  have c : (z₀ v).1 = (z₀ t).1 := by
    have p := h.lay.signs v hv
    have q := h.lay.signs t ht
    rw [a.1,b.1] at p
    exact Bool.eq_iff_iff.mpr (p.symm.trans q)
  exact h.lay.anti _ hv _ ht a b (Axis.mag' cv ct
    (by rw [Axis.sgn cv,Axis.sgn ct,c]) z)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.order (h : Setup A B C w M) (hv : v ∈ M.biUnion id)
    (ht : t ∈ M.biUnion id)
    (e : NoCover.Comparable (grid A B C w) (number A B C v) (number A B C t)) : v = t := by
  obtain ⟨_,x,y,z⟩ := h.readout hv
  obtain ⟨_,p,q,r⟩ := h.readout ht
  simp only [NoCover.Comparable,grid,x,y,z,p,q,r] at e
  obtain ⟨a,b,c⟩ := e
  rcases a with ⟨u,d,g⟩|⟨u,d,g⟩
  · exact (h.less ht hv b.symm c.symm u d g).symm
  exact h.less hv ht b c u d g
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.erase (h : Setup A B C w M) (hf : F ∈ M) (e : C.D.card = 6) :
    ∃ p ∈ F, z₀ p = w ∧ (F.erase p).image z₀ = C.D ∧ Set.InjOn z₀ ↑(F.erase p) := by
  obtain ⟨sz,_,_,onto,tw⟩ := h.lay.hits F hf
  obtain ⟨p,hp,hz⟩ := mem_image.mp (show w ∈ F.image z₀ from onto.symm ▸ h.lay.spare)
  let Q := F.filter fun i => z₀ i = w
  have pm : p ∈ Q := mem_filter.mpr ⟨hp,hz⟩
  have eq : (Q.erase p).card = 1 := by rw [card_erase_of_mem pm]; have : Q.card = 2 := tw e; omega
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (Q.erase p).card by omega)
  obtain ⟨ne,qq⟩ := mem_erase.mp hq
  obtain ⟨inF,zw⟩ := mem_filter.mp qq
  have same : (F.erase p).image z₀ = C.D := by
    rw [← onto]
    apply Subset.antisymm (image_mono z₀ (erase_subset ..))
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    by_cases he : t = p
    · subst t
      exact mem_image.mpr ⟨q,mem_erase.mpr ⟨ne,inF⟩,zw.trans hz.symm⟩
    exact mem_image.mpr ⟨t,mem_erase.mpr ⟨he,ht⟩,rfl⟩
  exact ⟨p,hp,hz,same,injOn_of_card_image_eq (by rw [same,e,card_erase_of_mem hp,sz])⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.unique (h : Setup A B C w M) (hf : F ∈ M) (hv : v ∈ F)
    (ht : t ∈ F) (sh : Share (grid A B C w) (number A B C v) (number A B C t)) : v = t := by
  have a := active hf hv
  have b := active hf ht
  obtain ⟨_,x,y,z⟩ := h.readout a
  obtain ⟨_,p,q,r⟩ := h.readout b
  obtain ⟨ax,ay,az⟩ := h.axes _ a
  obtain ⟨bx,byy,bz⟩ := h.axes _ b
  obtain ⟨size,e,g,k,_⟩ := h.lay.hits _ hf
  simp only [Share,grid,p,q,r,x,y,z] at sh
  rcases sh with l|l|⟨d,l⟩
  · have j : Set.InjOn x₀ ↑F := injOn_of_card_image_eq (by rw [e,h.lay.x,size])
    exact j hv ht (A.inj ax bx l.symm)
  · have j : Set.InjOn y₀ ↑F := injOn_of_card_image_eq (by rw [g,h.lay.y,size])
    exact j hv ht (B.inj ay byy l.symm)
  have eq := C.inj az bz l.symm
  rcases h.lay.z with s|s
  · obtain ⟨i,_,zi,_,j⟩ := h.erase hf s
    have off : z₀ v ≠ w := by
      intro hv'
      exact d (by simp [hv',s])
    have iv : v ≠ i := fun o => off (o.symm ▸ zi)
    have it : t ≠ i := fun o => off (eq.trans (o.symm ▸ zi))
    exact j (mem_erase.mpr ⟨iv,hv⟩) (mem_erase.mpr ⟨it,ht⟩) eq
  have j : Set.InjOn z₀ ↑F := injOn_of_card_image_eq (by rw [k,s,size])
  exact j hv ht eq
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
def cost (A : Axis) (p : Tag) : Nat := if p.1 = A.polarity then 1 else 0
def parity (n x y z : Nat) : Prop :=
  (x + y + z)%2 = n%2 ∧ n ≤ x+y+z ∧ y+z ≤ x+n ∧ x+z ≤ y+n ∧ x+y ≤ z+n
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem count_parity {A B C : Axis} (F : Face)
    (hs : ∀ v ∈ F, (((x₀ v).1 = A.polarity ↔ (y₀ v).1 = B.polarity) ↔
      (z₀ v).1 = C.polarity)) :
    parity F.card (∑ v ∈ F, cost A (x₀ v)) (∑ v ∈ F, cost B (y₀ v)) (∑ v ∈ F, cost C (z₀ v)) := by
  induction F using Finset.induction_on with
  | empty => simp [parity]
  | @insert v F hv ih =>
    have one := hs v (mem_insert_self ..)
    have step := ih fun i hi => hs i (mem_insert_of_mem hi)
    rw [card_insert_of_notMem hv,sum_insert hv,sum_insert hv,sum_insert hv]
    unfold parity at step ⊢
    unfold cost at step ⊢
    split <;> rename_i a <;> split <;> rename_i b <;> split <;> rename_i c <;>
      simp [a,b,c] at one <;> omega
variable {A B C : Axis} {w : Tag} {M : Batch} {F : Face}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem cost_axis {x : V → Tag} (im : F.image x = A.D) (inj : Set.InjOn x ↑F) :
    (∑ v ∈ F, cost A (x v)) = A.width := by
  unfold Axis.width lane
  rw [tally_filter,← im,sum_image inj]
  rfl
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.signs (h : Setup A B C w M) {v : V} (hv : v ∈ M.biUnion id) :
    (((x₀ v).1 = A.polarity ↔ (y₀ v).1 = B.polarity) ↔ (z₀ v).1 = C.polarity) := by
  have hz := (h.favour hv).2
  obtain ⟨_,x,y,z⟩ := h.readout hv
  obtain ⟨a,b,c⟩ := h.axes _ hv
  simp only [grid,x,y,z,Axis.sgn a,Axis.sgn b,Axis.sgn c] at hz
  exact hz
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.costZ (h : Setup A B C w M) (hf : F ∈ M) :
    (∑ v ∈ F, cost C (z₀ v)) = C.width +
      (if (grid A B C w).w < C.width then 1 else 0) := by
  obtain ⟨size,_,_,onto,_⟩ := h.lay.hits _ hf
  rcases h.lay.z with e|e
  · obtain ⟨p,hp,hz,im,inj⟩ := h.erase hf e
    rw [← add_sum_erase F (fun i => cost C (z₀ i)) hp,cost_axis im inj,hz,Nat.add_comm]
    simp [grid,e,Axis.sgn h.lay.spare,cost]
  rw [cost_axis onto (injOn_of_card_image_eq (by rw [onto,e,size]))]
  have d := C.wide
  simp [grid,e,show ¬ 7 < C.width by omega]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Setup.profile (h : Setup A B C w M) : coherent (grid A B C w) := by
  have hy := h.lay.y
  have hx := h.lay.x
  have hz := h.lay.z
  have u := A.wide
  have v := B.wide
  have t := C.wide
  have m := h.left
  have n := h.right
  have w0 := Axis.bound h.lay.spare
  obtain ⟨F,hf⟩ := card_pos.mp (show 0 < M.card by rw [h.lay.size]; decide)
  obtain ⟨size,ix,iy,_,_⟩ := h.lay.hits _ hf
  have p := count_parity (A:=A) (B:=B) (C:=C) F fun _ hv => h.signs (active hf hv)
  rw [cost_axis ix (injOn_of_card_image_eq (by rw [ix,hx,size])),
    cost_axis iy (injOn_of_card_image_eq (by rw [iy,hy,size])),h.costZ hf,size] at p
  have base : 4 ≤ A.width ∧ A.width ≤ 7 ∧ 4 ≤ B.width ∧ B.width ≤ 7 ∧
      C.width ≤ C.D.card := by omega
  have bottom : (C.D.card = 7 ∧ (grid A B C w).w = 7) ∨
      (C.D.card = 6 ∧ (grid A B C w).w < 6) := by
    rcases hz with g|g
    · exact .inr ⟨g,by simp [grid,g]; omega⟩
    exact .inl ⟨g,by simp [grid,g]⟩
  simp only [coherent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base.1,base.2.1⟩,base.2.2.1⟩,base.2.2.2.1⟩,base.2.2.2.2⟩,
    bottom⟩,p.1⟩,p.2.1⟩,p.2.2.1⟩,p.2.2.2.1⟩,p.2.2.2.2⟩
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
structure Panel (A B C : Axis) (w : Tag) (M : Batch) (R : Face) (g : Gap) : Prop where
  chart : Setup A B C w M
  thin : (repeats M).card ≤ 8
  marks : ribbon M R
  X : Track R A x₀ g.1
  Y : Track R B y₀ g.2.1
  Z : Track R C z₀ g.2.2
def atRow (A : Axis) (R F : Face) (u i : Nat) : Prop :=
  ∃ p ∈ R, p ∈ F ∧ rankAt A x₀ u p = i
def chartRows (A B C : Axis) (M : Batch) (R : Face) (u : Nat) : Assignment :=
  fun i p => ∃ F ∈ M, atRow A R F u i ∧ ∃ v ∈ F, number A B C v = p
variable {A B C : Axis} {w : Tag} {M : Batch} {R F H : Face} {g : Gap} {i j p : Nat}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.face (h : Panel A B C w M R g) (hi : i < 6) :
    ∃ F ∈ M, atRow A R F g.1 i := by
  have b : bijection R (rankAt A x₀ g.1) := ⟨fun _ => h.X.rank,h.X.unique⟩
  have a : i ∈ R.image (rankAt A x₀ g.1) := by
    rw [b.image h.X.six]
    exact mem_range.mpr hi
  obtain ⟨v,hv,eq⟩ := mem_image.mp a
  obtain ⟨f,hf,mem,_⟩ := h.marks.1.1 v hv
  exact ⟨f,hf,v,hv,mem,eq⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.in_union (h : Panel A B C w M R g) {v : V} (hv : v ∈ R) :
    v ∈ M.biUnion id := by
  obtain ⟨f,hf,k,_⟩ := h.marks.1.1 v hv
  exact active hf k
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.sameFace (h : Panel A B C w M R g) (hf : F ∈ M) (hh : H ∈ M)
    (a : atRow A R F g.1 i) (b : atRow A R H g.1 i) : F = H := by
  obtain ⟨p,hp,kp,ip⟩ := a
  obtain ⟨q,hq,kq,iq⟩ := b
  have eq := h.X.unique hp hq (ip.trans iq.symm)
  subst q
  obtain ⟨f,_,_,only⟩ := h.marks.1.1 p hp
  exact (only F hf kp).symm.trans (only H hh kq)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.samePoint (h : Panel A B C w M R g) (hf : F ∈ M)
    (a : atRow A R F g.1 i) (b : atRow A R F g.1 j) : i = j := by
  obtain ⟨p,hp,kp,ip⟩ := a
  obtain ⟨q,hq,kq,iq⟩ := b
  obtain ⟨v,_,_,only⟩ := h.marks.1.2 F hf
  have eq := (only p hp kp).symm.trans (only q hq kq)
  subst q
  exact ip.symm.trans iq
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.repeated (h : Panel A B C w M R g)
    (rep : NoCover.repeated (chartRows A B C M R g.1) p) :
    p ∈ (repeats M).image (number A B C) := by
  obtain ⟨i,j,ne,⟨F,hf,a,v,hv,rfl⟩,H,hh,b,t,ht,eq⟩ := rep
  have ev := h.chart.locate (active hh ht) (active hf hv) eq
  subst t
  have off : F ≠ H := by
    intro e
    subst H
    exact ne (h.samePoint hf a b)
  have lb : 2 ≤ visits M v := by
    apply one_lt_card.mpr
    exact ⟨F,mem_filter.mpr ⟨hf,hv⟩,H,mem_filter.mpr ⟨hh,ht⟩,off⟩
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨active hf hv,lb⟩,rfl⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.frame (h : Panel A B C w M R g) :
    NoCover.Frame (grid A B C w) (chartRows A B C M R g.1) := by
  have k := h.chart
  have lay := h.chart.lay
  have sx := lay.x
  have sy := lay.y
  have sz := lay.z
  have u := A.wide
  have v := B.wide
  have t := C.wide
  constructor
  · constructor <;> dsimp [grid] <;> omega
  · rintro i _ ⟨f,hf,⟨p,hp,_,rfl⟩,v,hv,rfl⟩
    exact ⟨h.X.rank hp,(k.readout (active hf hv)).1,k.favour (active hf hv)⟩
  · intro i hi a ha
    obtain ⟨f,hf,atf⟩ := h.face hi
    obtain ⟨p,hp,e⟩ := Axis.pull (A:=A) (lay.hits _ hf).2.1 (sx.symm ▸ ha)
    exact ⟨_,⟨f,hf,atf,p,hp,rfl⟩,(k.readout (active hf hp)).2.1.trans e⟩
  · intro i hi a ha
    obtain ⟨f,hf,atf⟩ := h.face hi
    obtain ⟨p,hp,e⟩ := Axis.pull (A:=B) (lay.hits _ hf).2.2.1 (sy.symm ▸ ha)
    exact ⟨_,⟨f,hf,atf,p,hp,rfl⟩,(k.readout (active hf hp)).2.2.1.trans e⟩
  · intro i hi a ha
    obtain ⟨f,hf,atf⟩ := h.face hi
    obtain ⟨p,hp,e⟩ := Axis.pull (A:=C) (lay.hits _ hf).2.2.2.1 ha
    exact ⟨_,⟨f,hf,atf,p,hp,rfl⟩,(k.readout (active hf hp)).2.2.2.trans e⟩
  · rintro i _ ⟨f,hf,_,p,hp,rfl⟩ j _ ⟨d,hd,_,q,hq,rfl⟩ a
    exact congrArg _ (k.order (active hf hp) (active hd hq) a)
  · rintro i _ ⟨f,hf,m,p,hp,rfl⟩ _ ⟨d,hd,n,q,hq,rfl⟩ a
    have eq := h.sameFace hf hd m n
    subst d
    exact congrArg _ (k.unique hf hp hq a)
  · intro L hn hr
    have sub : L.toFinset ⊆ (repeats M).image (number A B C) :=
      fun _ hp => h.repeated (hr _ (List.mem_toFinset.mp hp))
    rw [← List.toFinset_card_of_nodup hn]
    exact (card_le_card sub).trans (card_image_le.trans h.thin)
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
structure Marking (A B C : Axis) (w : Tag) (M : Batch) (R : Face) (g : Gap)
    (f : Form) : Prop extends Panel A B C w M R g where
  first : f.x = widthAt A.width g.1
  second : f.y = widthAt B.width g.2.1
  third : f.z = widthAt C.width g.2.2
  cy : ∀ p ∈ R, f.cy (rankAt A x₀ g.1 p) = rankAt B y₀ g.2.1 p
  cz : ∀ p ∈ R, f.cz (rankAt A x₀ g.1 p) = rankAt C z₀ g.2.2 p
variable {A B C : Axis} {w : Tag} {M : Batch} {R : Face} {g : Gap} {f : Form}
  {v t : V} {i j : Nat}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.mark (h : Panel A B C w M R g) : ∃ f, Marking A B C w M R g f := by
  obtain ⟨a,ha⟩ := direction (a:=A.polarity) (b:=B.polarity)
    h.X.six h.X.front h.Y.back (fun _ hi _ hj => h.X.ahead_less hi hj)
    (fun _ hi _ hj => h.Y.behind_less hi hj) h.marks.2.2.1
  obtain ⟨b,hb⟩ := direction (a:=A.polarity) (b:=C.polarity)
    h.X.six h.X.back h.Z.front (fun _ hi _ hj => h.X.behind_less hi hj)
    (fun _ hi _ hj => h.Z.ahead_less hi hj) h.marks.2.2.2
  refine ⟨⟨widthAt A.width g.1,widthAt B.width g.2.1,widthAt C.width g.2.2,a,b⟩,
    h,rfl,rfl,rfl,?_,?_⟩
  · intro p hp
    change ay (widthAt B.width g.2.1) (turn a (ahead A x₀ g.1 p)) = _
    rw [← ha p hp,behind,ay_inv h.Y.width (h.Y.rank hp)]
  intro p hp
  change az (widthAt C.width g.2.2) (turn b (behind A x₀ g.1 p)) = _
  rw [← hb p hp,ahead,az_inv h.Z.width (h.Z.rank hp)]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.num (h : Marking A B C w M R g f) (hv : v ∈ R) :
    ray f g (rankAt A x₀ g.1 v) = number A B C v := by
  rw [ray,h.cy _ hv,h.cz _ hv,h.X.lift hv,h.Y.lift hv,h.Z.lift hv]
  rfl
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.roots (h : Marking A B C w M R g f) :
    Roots (chartRows A B C M R g.1) (ray f g) := by
  constructor
  · intro i hi
    obtain ⟨F,hf,v,hv,inF,rfl⟩ := h.face hi
    exact ⟨F,hf,⟨v,hv,inF,rfl⟩,v,inF,(h.num hv).symm⟩
  rintro i _ ⟨F,hf,a,v,hv,rfl⟩ j hj e
  obtain ⟨H,_,p,hp,_,rfl⟩ := h.face hj
  rw [h.num hp] at e
  have eq := h.chart.locate (h.in_union hp) (active hf hv) e
  subst p
  have ei := h.samePoint hf a (show atRow A R F g.1 (rankAt A x₀ g.1 v) from ⟨v,hp,hv,rfl⟩)
  rw [ei,h.num hp]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.gaps (h : Marking A B C w M R g f) : g ∈ NoCover.gaps (grid A B C w) f := by
  have a := h.X.skips
  have b := h.Y.skips
  have c := h.Z.skips
  rw [h.chart.lay.x] at a
  rw [h.chart.lay.y] at b
  simp only [NoCover.gaps,grid,h.first,h.second,h.third]
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr ⟨_,c,rfl⟩⟩⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.signs (h : Marking A B C w M R g f) (hv : v ∈ R) :
    let r := rankAt A x₀ g.1 v
    (r < f.x ↔ A.idx (x₀ v) < A.width) ∧
    (f.cy r < f.y ↔ B.idx (y₀ v) < B.width) ∧
    (f.cz r < f.z ↔ C.idx (z₀ v) < C.width) := by
  simp only [h.first,h.second,h.third,h.cy _ hv,h.cz _ hv,
    h.X.sign hv,h.Y.sign hv,h.Z.sign hv,
    Axis.sgn (h.X.sub _ hv),Axis.sgn (h.Y.sub _ hv),Axis.sgn (h.Z.sub _ hv)]
  exact ⟨trivial,trivial,trivial⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.matchAt (h : Marking A B C w M R g f) (hi : i < 6) :
    NoCover.matchAt f i := by
  obtain ⟨_,_,v,hv,_,rfl⟩ := h.face hi
  have e := h.chart.signs (h.in_union hv)
  simp only [NoCover.matchAt,beq_iff_eq,h.first,h.second,h.third,
    h.cy _ hv,h.cz _ hv,h.X.sign hv,h.Y.sign hv,h.Z.sign hv]
  exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq,decide_eq_decide,decide_eq_true_eq] using e)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.cross (h : Marking A B C w M R g f) (hj : j < 6) (hi : i < j) :
    NoCover.cross f i j := by
  obtain ⟨_,_,v,hv,_,rfl⟩ := h.face (hi.trans hj)
  obtain ⟨_,_,t,ht,_,rfl⟩ := h.face hj
  simp only [NoCover.cross,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  by_contra ne
  have a := not_or.mp ne
  have b := not_or.mp a.1
  have d := not_or.mp b.1
  have sx := decide_eq_decide.mp (Classical.byContradiction d.1)
  have sy := decide_eq_decide.mp (Classical.byContradiction d.2)
  have ex := (h.signs hv).1.symm.trans (sx.trans (h.signs ht).1)
  have ey := (h.signs hv).2.1.symm.trans (sy.trans (h.signs ht).2.1)
  have ly := Nat.le_of_not_gt b.2
  have lz := Nat.le_of_not_gt a.2
  rw [h.cy _ hv,h.cy _ ht] at ly
  rw [h.cz _ hv,h.cz _ ht] at lz
  have eq := h.chart.less (h.in_union hv) (h.in_union ht) ex ey
    (by rw [← h.X.lift hv,← h.X.lift ht,step_le]; exact hi.le)
    (by rw [← h.Y.lift hv,← h.Y.lift ht,step_le]; exact ly)
    (by rw [← h.Z.lift hv,← h.Z.lift ht,step_le]; exact lz)
  subst t
  exact (Nat.lt_irrefl _) hi
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Marking.admissible (h : Marking A B C w M R g f) : NoCover.admissible f := by
  have a := h.chart.left
  have b := h.chart.right
  have lo (n u : Nat) (p : 4 ≤ n) : 3 ≤ widthAt n u := by unfold widthAt; split <;> omega
  have hL : 3 ≤ f.x := h.first.symm ▸ lo _ _ a
  have hR : 3 ≤ f.y := h.second.symm ▸ lo _ _ b
  have hx : f.x ≤ 6 := h.first.symm ▸ h.X.width
  have hy : f.y ≤ 6 := h.second.symm ▸ h.Y.width
  have hz : f.z ≤ 6 := h.third.symm ▸ h.Z.width
  have all {n : Nat} {P : Nat → Bool} (q : ∀ i, i < n → P i) : rangeAll n P := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rangeAll,Bool.and_eq_true]
      exact ⟨q _ (Nat.lt_succ_self _),ih fun i hi => q i (Nat.lt_succ_of_lt hi)⟩
  simp only [NoCover.admissible,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hL,hx⟩,hR⟩,hy⟩,hz⟩,all (fun _ k => h.matchAt k)⟩,
    all fun _ k => all fun _ l => h.cross k l⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Panel.no (h : Panel A B C w M R g) (c : Classification) : False := by
  obtain ⟨f,z⟩ := h.mark
  exact c _ _ h.chart.profile z.admissible _ h.frame _ z.gaps z.roots
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
variable {v t : V} {R : Face} {M : Batch}
def separates (u : Tag → Tag → Prop) :=
  (∀ p, ¬u p p) ∧ (∀ p q, ¬u p q → ¬u q p → p = q)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem before_sep : separates before := by
  constructor
  · rintro ⟨b,n⟩
    cases b <;> simp [before]
  rintro ⟨a,m⟩ ⟨b,n⟩
  cases a <;> cases b <;> simp [before] <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem rev_sep : separates rev := by
  constructor
  · rintro ⟨b,n⟩
    cases b <;> simp [rev]
  rintro ⟨a,m⟩ ⟨b,n⟩
  cases a <;> cases b <;> simp [rev] <;> omega
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem mono.equal {x y : V → Tag} {p q : Tag → Tag → Prop}
    (h : mono R (fun i j => p (x i) (x j)) (fun i j => q (y i) (y j)))
    (a : separates p) (b : separates q) (hv : v ∈ R) (ht : t ∈ R) :
    x v = x t ↔ y v = y t := by
  rcases h with h|h
  · have u := h v hv t ht
    have w := h t ht v hv
    constructor
    · intro e
      dsimp only at u w
      rw [e] at u w
      exact b.2 _ _ (fun z => a.1 _ (u.mpr z)) (fun z => a.1 _ (w.mpr z))
    intro e
    dsimp only at u w
    rw [e] at u w
    exact a.2 _ _ (fun z => b.1 _ (u.mp z)) (fun z => b.1 _ (w.mp z))
  have u := h v hv t ht
  have w := h t ht v hv
  constructor
  · intro e
    dsimp only at u w
    rw [e] at u w
    exact b.2 _ _ (fun z => a.1 _ (w.mpr z)) (fun z => a.1 _ (u.mpr z))
  intro e
  dsimp only at u w
  rw [e] at u w
  exact a.2 _ _ (fun z => b.1 _ (u.mp z)) (fun z => b.1 _ (w.mp z))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem ribbon.inj (h : ribbon M R) :
    Set.InjOn x₀ ↑R ∧ Set.InjOn y₀ ↑R ∧ Set.InjOn z₀ ↑R := by
  have a : Set.InjOn x₀ ↑R := by
    intro i hi j hj e
    have b := (mono.equal h.2.2.1 before_sep rev_sep hi hj).mp e
    have c := (mono.equal h.2.2.2 rev_sep before_sep hi hj).mp e
    exact Prod.ext e (Prod.ext b c)
  exact ⟨a,fun _ hi _ hj eq => a hi hj ((mono.equal h.2.2.1 before_sep rev_sep hi hj).mpr eq),
    fun _ hi _ hj eq => a hi hj ((mono.equal h.2.2.2 rev_sep before_sep hi hj).mpr eq)⟩
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem unmarked_of (solved : Classification) : uncovered := by
  intro X Y Z w M lay few R marks
  let A : Axis := ⟨X,majority X,lay.pack.1⟩
  let B : Axis := ⟨Y,majority Y,lay.pack.2.1⟩
  let C : Axis := ⟨Z,A.polarity == B.polarity,lay.pack.2.2⟩
  have setup : Setup A B C w M :=
    ⟨lay,majority_size _ lay.x,majority_size _ lay.y,rfl⟩
  have six := marks.2.1.trans lay.size
  have member : ∀ v ∈ R, v ∈ M.biUnion id := by
    intro v hv
    obtain ⟨f,hf,k,_⟩ := marks.1.1 _ hv
    exact active hf k
  have sx := fun v hv => (setup.axes v (member v hv)).1
  have sy := fun v hv => (setup.axes v (member v hv)).2.1
  have sz := fun v hv => (setup.axes v (member v hv)).2.2
  obtain ⟨u,hu,nx,ox⟩ := axis_gap A (.inr lay.x) six sx marks.inj.1
  obtain ⟨v,hv,ny,oy⟩ := axis_gap B (.inr lay.y) six sy marks.inj.2.1
  obtain ⟨r,hr,nz,oz⟩ := axis_gap C lay.z six sz marks.inj.2.2
  have panel : Panel A B C w M R (u,v,r) :=
    ⟨setup,few,marks,⟨six,.inr lay.x,sx,marks.inj.1,hu,nx,ox⟩,
      ⟨six,.inr lay.y,sy,marks.inj.2.1,hv,ny,oy⟩,
      ⟨six,lay.z,sz,marks.inj.2.2,hr,nz,oz⟩⟩
  exact panel.no solved
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
def inside (X Y Z : Finset Tag) (S : Face) :=
  (∀ p ∈ S, x₀ p ∈ X ∧ y₀ p ∈ Y ∧ z₀ p ∈ Z ∧
    ((x₀ p).1 = (y₀ p).1 ↔ (z₀ p).1 = true)) ∧
  (∀ p ∈ S, ∀ q ∈ S, mag (x₀ p) (x₀ q) → mag (y₀ p) (y₀ q) →
    mag (z₀ p) (z₀ q) → p = q)
def meets (R F : Face) := ∃ p ∈ R, p ∈ F ∧ ∀ q ∈ R, q ∈ F → p = q
def projected (R : Face) :=
  R.card = 5 ∧
  mono R (fun p q => before (x₀ p) (x₀ q)) (fun p q => rev (y₀ p) (y₀ q)) ∧
  mono R (fun p q => rev (x₀ p) (x₀ q)) (fun p q => before (z₀ p) (z₀ q))
def candidate (X Y Z : Finset Tag) (w h : Tag) (Q S F : Face) :=
  F.card = 7 ∧ F.image x₀ = X ∧ F.image y₀ = Y ∧ F.image z₀ = Z ∧
  (Z.card = 6 → (F.filter fun p => z₀ p = w).card = 2) ∧
  meets Q F ∧ (∀ p ∈ F, z₀ p = h → p ∈ Q) ∧ inside X Y Z (S ∪ F)
def localTest : Prop :=
  ∀ X Y Z : Finset Tag, X.card = 7 → Y.card = 7 → (Z.card = 6 ∨ Z.card = 7) →
  band X → band Y → band Z →
  ∀ w ∈ Z, ∀ h ∈ Z, h ≠ w → ∀ Q A B C : Face,
  Q.card = 6 → (∀ p ∈ Q, z₀ p = h) →
  projected A → projected B → projected C →
  Disjoint A B → Disjoint A C → Disjoint B C →
  let S := Q ∪ (A ∪ B ∪ C)
  inside X Y Z S → (∀ p ∈ S, z₀ p = h → p ∈ Q) →
  (∀ p ∈ Q, ∃ F, p ∈ F ∧ candidate X Y Z w h Q S F) →
  (∀ p ∈ A ∪ B ∪ C, ∃ F, p ∈ F ∧ candidate X Y Z w h Q S F ∧
    meets A F ∧ meets B F ∧ meets C F) → False
variable {X Y Z : Finset Tag} {w h : Tag} {M : Batch} {Q S R : Face}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem unit.card (u : unit Q M) : Q.card = M.card := by
  have k : ∀ p, ∃ f, p ∈ Q → f ∈ M ∧ p ∈ f ∧ ∀ e ∈ M, p ∈ e → f = e := by
    intro p
    by_cases hp : p ∈ Q
    · obtain ⟨f,a,b,c⟩ := u.1 p hp
      exact ⟨f,fun _ => ⟨a,b,c⟩⟩
    exact ⟨∅,fun a => False.elim (hp a)⟩
  let g := fun p => Classical.choose (k p)
  have ok := fun p => Classical.choose_spec (k p)
  have inj : Set.InjOn g ↑Q := by
    intro p hp q hq e
    obtain ⟨v,_,_,single⟩ := u.2 (g p) (ok p hp).1
    have t : q ∈ g p := e.symm ▸ (show q ∈ g q from (ok q hq).2.1)
    exact (single p hp (ok p hp).2.1).symm.trans (single q hq t)
  have eq : Q.image g = M := by
    ext f
    constructor
    · intro hf
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
      exact (ok p hp).1
    intro hf
    obtain ⟨p,hp,kp,_⟩ := u.2 f hf
    exact mem_image.mpr ⟨p,hp,(ok p hp).2.2 _ hf kp⟩
  exact (card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Layout.inside (l : Layout X Y Z w M) (sub : S ⊆ M.biUnion id) :
    Ranked.inside X Y Z S := by
  refine ⟨?_,fun i hi j hj => l.anti _ (sub hi) _ (sub hj)⟩
  intro p hp
  obtain ⟨f,hf,k⟩ := mem_biUnion.mp (sub hp)
  obtain ⟨_,a,b,c,_⟩ := l.hits _ hf
  refine ⟨?_,?_,?_,l.signs _ (sub hp)⟩
  · rw [← a]; exact mem_image_of_mem _ k
  · rw [← b]; exact mem_image_of_mem _ k
  rw [← c]; exact mem_image_of_mem _ k
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem marked_of_local (no : localTest) : marked := by
  intro X Y Z w M l h hz ne unitQ f hf A B C a b c ab ac bc
  let Q := (M.biUnion id).filter fun p => z₀ p = h
  let S := Q ∪ (A ∪ B ∪ C)
  let I := M.erase f
  have e : I.card = 5 := by unfold I; rw [card_erase_of_mem hf,l.size]
  have shape (U : Face) (u : ribbon I U) : projected U := ⟨u.2.1.trans e,u.2.2⟩
  have pick (U : Face) (u : ribbon I U) (p : V) (hp : p ∈ U) :
      ∃ F ∈ I, p ∈ F := by
    obtain ⟨F,i,j,_⟩ := u.1.1 p hp
    exact ⟨F,i,j⟩
  have any (p : V) (hp : p ∈ A ∪ B ∪ C) : ∃ F ∈ I, p ∈ F := by
    rcases mem_union.mp hp with v|v
    · rcases mem_union.mp v with k|k
      · exact pick A a p k
      exact pick B b p k
    exact pick C c p v
  have sub : S ⊆ M.biUnion id := by
    intro p hp
    rcases mem_union.mp hp with v|v
    · exact (mem_filter.mp v).1
    obtain ⟨F,i,j⟩ := any p v
    exact mem_biUnion.mpr ⟨F,(mem_erase.mp i).2,j⟩
  have row (F : Face) (i : F ∈ M) : candidate X Y Z w h Q S F := by
    obtain ⟨size,x,y,z,tw⟩ := l.hits F i
    have sf : F ⊆ M.biUnion id := fun p hp => mem_biUnion.mpr ⟨F,i,hp⟩
    exact ⟨size,x,y,z,tw,unitQ.2 _ i,fun p hp eq => mem_filter.mpr ⟨sf hp,eq⟩,
      l.inside (union_subset sub sf)⟩
  refine no _ _ _ l.x l.y l.z l.pack.1 l.pack.2.1 l.pack.2.2 _ l.spare h hz ne
    Q A B C (unitQ.card.trans l.size) (fun _ i => (mem_filter.mp i).2)
    (shape _ a) (shape _ b) (shape _ c) ab ac bc (l.inside sub)
    (fun p hp t => mem_filter.mpr ⟨sub hp,t⟩) ?_ ?_
  · intro p hp
    obtain ⟨F,i,j,_⟩ := unitQ.1 _ hp
    exact ⟨F,j,row F i⟩
  intro p hp
  obtain ⟨F,i,j⟩ := any p hp
  exact ⟨F,j,row F (mem_erase.mp i).2,a.1.2 _ i,b.1.2 _ i,c.1.2 _ i⟩
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
structure Tilt (A B : Axis) (h : Tag) (Q : Face) : Prop where
  sx : A.D.card = 7
  sy : B.D.card = 7
  size : Q.card = 6
  left : 4 ≤ A.width
  right : B.polarity = (A.polarity == h.1)
  nodes : ∀ i ∈ Q, x₀ i ∈ A.D ∧ y₀ i ∈ B.D ∧ z₀ i = h ∧
    ((x₀ i).1 = (y₀ i).1 ↔ h.1 = true)
  anti : ∀ i ∈ Q, ∀ j ∈ Q, mag (x₀ i) (x₀ j) → mag (y₀ i) (y₀ j) → i = j
variable {A B : Axis} {h : Tag} {Q : Face} {i j : V}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.sameSign (z : Tilt A B h Q) (hi : i ∈ Q) :
    (x₀ i).1 = A.polarity ↔ (y₀ i).1 = B.polarity := by
  have a := (z.nodes _ hi).2.2.2
  rw [z.right]
  cases u : (x₀ i).1 <;> cases v : (y₀ i).1 <;> cases t : h.1 <;>
    cases A.polarity <;> simp [u,v,t] at a ⊢
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.signs (z : Tilt A B h Q) (hi : i ∈ Q) (hj : j ∈ Q) :
    (x₀ i).1 = (x₀ j).1 ↔ (y₀ i).1 = (y₀ j).1 := by
  have a := (z.nodes _ hi).2.2.2
  have b := (z.nodes _ hj).2.2.2
  cases u : (x₀ i).1 <;> cases v : (y₀ i).1 <;>
    cases d : (x₀ j).1 <;> cases e : (y₀ j).1 <;>
    cases f : h.1 <;> simp [u,v,d,e,f] at a b ⊢
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.axis (z : Tilt A B h Q) : Set.InjOn x₀ ↑Q ∧ Set.InjOn y₀ ↑Q := by
  constructor
  · intro i hi j hj e
    have a := congrArg Prod.fst e
    have b := (z.signs hi hj).mp a
    rcases Nat.le_total (y₀ i).2 (y₀ j).2 with k|k
    · exact z.anti _ hi _ hj ⟨a,(congrArg Prod.snd e).le⟩ ⟨b,k⟩
    exact (z.anti _ hj _ hi ⟨a.symm,(congrArg Prod.snd e).ge⟩ ⟨b.symm,k⟩).symm
  intro i hi j hj e
  have b := congrArg Prod.fst e
  have a := (z.signs hi hj).mpr b
  rcases Nat.le_total (x₀ i).2 (x₀ j).2 with k|k
  · exact z.anti _ hi _ hj ⟨a,k⟩ ⟨b,(congrArg Prod.snd e).le⟩
  exact (z.anti _ hj _ hi ⟨a.symm,k⟩ ⟨b.symm,(congrArg Prod.snd e).ge⟩).symm
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.opp (z : Tilt A B h Q) (hi : i ∈ Q) (hj : j ∈ Q)
    (sx : (x₀ i).1 = (x₀ j).1) : (x₀ i).2 < (x₀ j).2 ↔ (y₀ j).2 < (y₀ i).2 := by
  have sy := (z.signs hi hj).mp sx
  constructor
  · intro x
    apply Nat.lt_of_not_ge
    intro y
    have e := z.anti _ hi _ hj ⟨sx,x.le⟩ ⟨sy,y⟩
    subst j
    exact (Nat.lt_irrefl _) x
  intro y
  apply Nat.lt_of_not_ge
  intro x
  have e := z.anti _ hj _ hi ⟨sx.symm,x⟩ ⟨sy.symm,y.le⟩
  subst j
  exact (Nat.lt_irrefl _) y
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.parallel (z : Tilt A B h Q) (hi : i ∈ Q) (hj : j ∈ Q) :
    before (x₀ i) (x₀ j) ↔ if h.1 then rev (y₀ i) (y₀ j) else rev (y₀ j) (y₀ i) := by
  have a := (z.nodes _ hi).2.2.2
  have b := (z.nodes _ hj).2.2.2
  have d := z.opp hi hj
  have e := z.opp hj hi
  cases p : h.1 <;> cases v : (x₀ i).1 <;> cases w : (y₀ i).1 <;>
    cases u : (x₀ j).1 <;> cases t : (y₀ j).1 <;>
    simp [before,rev,p,u,v,w,t] at a b d e ⊢ <;> omega
variable {u v : Nat} {R : Face} {x : V → Tag}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Track.count (tr : Track R A x u) :
    (R.filter fun i => (x i).1 = A.polarity).card = widthAt A.width u := by
  let r := rankAt A x u
  have b : bijection R r := ⟨fun _ => tr.rank,tr.unique⟩
  let T := R.filter fun i => (x i).1 = A.polarity
  have sub : T ⊆ R := filter_subset _ _
  have inj := b.2.mono (show (↑T : Set V) ⊆ ↑R from sub)
  change T.card = _
  rw [← card_image_of_injOn inj]
  have eq : T.image r = range (widthAt A.width u) := by
    ext n
    rw [mem_range]
    constructor
    · intro hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact (tr.sign (sub hp)).mpr (mem_filter.mp hp).2
    intro hn
    have hn' : n ∈ R.image r := by
      rw [b.image tr.six]
      exact mem_range.mpr (Nat.lt_of_lt_of_le hn tr.width)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn'
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(tr.sign hp).mp hn⟩,rfl⟩
  rw [eq,card_range]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.sync (z : Tilt A B h Q)
    (tx : Track Q A x₀ u) (ty : Track Q B y₀ v) :
    ∀ i ∈ Q, ahead A x₀ u i = behind B y₀ v i := by
  apply tx.front.same ty.back z.size
  intro p hp q hq
  have a := tx.ahead_less hp hq
  have b := ty.behind_less hp hq
  have c := ty.behind_less hq hp
  have d := tx.ahead_less hq hp
  have l := z.parallel hp hq
  have m := z.parallel hq hp
  rw [z.right] at b c
  cases e : A.polarity <;> cases k : h.1 <;>
    simp [oriented,e,k] at a b c d l m
  · exact d.symm.trans (m.trans b)
  · exact d.symm.trans (m.trans c)
  · exact a.symm.trans (l.trans c)
  exact a.symm.trans (l.trans b)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.align (z : Tilt A B h Q) :
    ∃ u v, Track Q A x₀ u ∧ Track Q B y₀ v ∧
      3 ≤ B.width ∧ A.width ≤ B.width + 1 ∧ B.width ≤ A.width + 1 ∧
      widthAt A.width u = widthAt B.width v ∧
      ∀ i ∈ Q, rankAt B y₀ v i = ay (widthAt A.width u) (ahead A x₀ u i) := by
  have sx := fun i hi => (z.nodes i hi).1
  have sy := fun i hi => (z.nodes i hi).2.1
  obtain ⟨u,hu,ex,ox⟩ := axis_gap A (.inr z.sx) z.size sx z.axis.1
  obtain ⟨v,hv,ey,oy⟩ := axis_gap B (.inr z.sy) z.size sy z.axis.2
  have tx : Track Q A x₀ u := ⟨z.size,.inr z.sx,sx,z.axis.1,hu,ex,ox⟩
  have ty : Track Q B y₀ v := ⟨z.size,.inr z.sy,sy,z.axis.2,hv,ey,oy⟩
  have same : widthAt A.width u = widthAt B.width v := by
    rw [← tx.count,← ty.count]
    exact congrArg card (filter_congr fun _ hi => z.sameSign hi)
  have d : 3 ≤ B.width ∧ A.width ≤ B.width + 1 ∧ B.width ≤ A.width + 1 := by
    have a := z.left
    unfold widthAt at same
    split at same <;> split at same <;> omega
  refine ⟨u,v,tx,ty,d.1,d.2.1,d.2.2,same,?_⟩
  intro p hp
  rw [z.sync tx ty p hp,same,behind,ay_inv ty.width (ty.rank hp)]
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
def sixMarks (m u v r i : Nat) :=
  49 * step u i + 7 * step v (ay m (pos m i)) + r
def listed (A B C : Axis) (h : Tag) (Q : Face) : Prop :=
  ∃ u v : Nat, u ≤ 6 ∧ v ≤ 6 ∧ widthAt A.width u = widthAt B.width v ∧
    Q.image (number A B C) =
      (range 6).image (sixMarks (widthAt A.width u) u v (C.idx h))
variable {A B C : Axis} {w h : Tag} {Q F S : Face}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.listed (z : Tilt A B h Q) (C : Axis) : Ranked.listed A B C h Q := by
  obtain ⟨u,v,tx,ty,_,_,_,eq,order⟩ := z.align
  refine ⟨u,v,tx.gap,ty.gap,eq,?_⟩
  have r : bijection Q (rankAt A x₀ u) := ⟨fun _ => tx.rank,tx.unique⟩
  rw [← r.image z.size,image_image]
  apply image_congr
  intro p hp
  simp only [number,Function.comp_apply,sixMarks,tx.lift hp,(z.nodes _ hp).2.2.1]
  change 49 * A.idx (x₀ p) + 7 * B.idx (y₀ p) + C.idx h =
    49 * A.idx (x₀ p) + 7 * step v (ay (widthAt A.width u) (ahead A x₀ u p)) + C.idx h
  rw [← order _ hp,ty.lift hp]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem candidate.zcost (c : candidate A.D B.D C.D w h Q S F) (hw : w ∈ C.D)
    (sz : C.D.card = 6 ∨ C.D.card = 7) :
    (∑ p ∈ F, cost C (z₀ p)) =
      C.width + (if (grid A B C w).w < C.width then 1 else 0) := by
  obtain ⟨n,_,_,onto,tw,_⟩ := c
  rcases sz with e|e
  · obtain ⟨p,hp,hz⟩ := mem_image.mp (show w ∈ F.image z₀ from onto.symm ▸ hw)
    let U := F.filter fun i => z₀ i = w
    have pm : p ∈ U := mem_filter.mpr ⟨hp,hz⟩
    have up : 0 < (U.erase p).card := by
      have t : U.card = 2 := tw e
      rw [card_erase_of_mem pm,t]
      decide
    obtain ⟨q,hq⟩ := card_pos.mp up
    obtain ⟨ne,qq⟩ := mem_erase.mp hq
    obtain ⟨inF,zw⟩ := mem_filter.mp qq
    have im : (F.erase p).image z₀ = C.D := by
      rw [← onto]
      apply Subset.antisymm (image_mono z₀ (erase_subset ..))
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      by_cases he : t = p
      · subst t
        exact mem_image.mpr ⟨q,mem_erase.mpr ⟨ne,inF⟩,zw.trans hz.symm⟩
      exact mem_image.mpr ⟨t,mem_erase.mpr ⟨he,ht⟩,rfl⟩
    have inj : Set.InjOn z₀ ↑(F.erase p) :=
      injOn_of_card_image_eq (by rw [im,e,card_erase_of_mem hp,n])
    rw [← add_sum_erase F (fun i => cost C (z₀ i)) hp,cost_axis im inj,hz,Nat.add_comm]
    simp [grid,e,Axis.sgn hw,cost]
  rw [cost_axis onto (injOn_of_card_image_eq (by rw [onto,e,n]))]
  have d := C.wide
  simp [grid,e,show ¬ 7 < C.width by omega]
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem Tilt.profile (z : Tilt A B h Q) (cw : C.polarity = h.1)
    (hz : C.D.card = 6 ∨ C.D.card = 7) (hw : w ∈ C.D)
    (c : candidate A.D B.D C.D w h Q S F) :
    parity 7 A.width B.width (C.width + (if (grid A B C w).w < C.width then 1 else 0)) := by
  have sub : ∀ p ∈ F, (((x₀ p).1 = A.polarity ↔ (y₀ p).1 = B.polarity) ↔
      (z₀ p).1 = C.polarity) := by
    intro p hp
    have a := (c.2.2.2.2.2.2.2.1 p (mem_union_right _ hp)).2.2.2
    rw [z.right,cw]
    cases d : (x₀ p).1 <;> cases e : (y₀ p).1 <;> cases f : (z₀ p).1 <;>
      cases h.1 <;> cases A.polarity <;> simp [d,e,f] at a ⊢
  have a := count_parity (A:=A) (B:=B) (C:=C) F sub
  have sx := c.2.1
  have sy := c.2.2.1
  rw [cost_axis sx (injOn_of_card_image_eq (by rw [sx,z.sx,c.1])),
    cost_axis sy (injOn_of_card_image_eq (by rw [sy,z.sy,c.1])),
    candidate.zcost (A:=A) (B:=B) (C:=C) c hw hz,c.1] at a
  exact a
structure ListedCase (A B C : Axis) (w h : Tag) (Q : Face) : Prop where
  tilt : Tilt A B h Q
  label : C.polarity = h.1
  count : C.D.card = 6 ∨ C.D.card = 7
  spare : w ∈ C.D
  mark : h ∈ C.D
  off : h ≠ w
  y : 3 ≤ B.width
  xy : A.width ≤ B.width+1
  yx : B.width ≤ A.width+1
  positive : C.idx h < C.width
  pay : parity 7 A.width B.width (C.width + (if (grid A B C w).w < C.width then 1 else 0))
  enumeration : listed A B C h Q
def catalogueLocal : Prop :=
  ∀ A B C : Axis, ∀ w h Q, ListedCase A B C w h Q →
  ∀ R T U : Face, projected R → projected T → projected U →
    Disjoint R T → Disjoint R U → Disjoint T U →
  let S := Q ∪ (R ∪ T ∪ U)
  inside A.D B.D C.D S → (∀ p ∈ S, z₀ p = h → p ∈ Q) →
  (∀ p ∈ Q, ∃ F, p ∈ F ∧ candidate A.D B.D C.D w h Q S F) →
  (∀ p ∈ R ∪ T ∪ U, ∃ F, p ∈ F ∧ candidate A.D B.D C.D w h Q S F ∧
    meets R F ∧ meets T F ∧ meets U F) → False
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem listed_suffices (no : catalogueLocal) : localTest := by
  intro X Y Z sx sy sz bx byy bz w hw h hh ne Q R T U nq eq r t u rt ru tu S good all marks rows
  let A : Axis := ⟨X,majority X,bx⟩
  let B : Axis := ⟨Y,A.polarity == h.1,byy⟩
  let C : Axis := ⟨Z,h.1,bz⟩
  have sub : Q ⊆ S := subset_union_left
  have tilt : Tilt A B h Q := by
    refine ⟨sx,sy,nq,majority_size bx sx,rfl,?_,?_⟩
    · intro i hi
      obtain ⟨a,b,_,c⟩ := good.1 i (sub hi)
      rw [eq _ hi] at c
      exact ⟨a,b,eq i hi,c⟩
    intro i hi j hj e f
    exact good.2 _ (sub hi) _ (sub hj) e f (by rw [eq i hi,eq j hj]; exact ⟨rfl,le_rfl⟩)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨f,_,cf⟩ := marks _ hi
  obtain ⟨_,_,_,_,y,xy,yx,_⟩ := tilt.align
  have key : ListedCase A B C w h Q := ⟨tilt,rfl,sz,hw,hh,ne,y,xy,yx,
    (Axis.sgn (A:=C) hh).mpr rfl,tilt.profile (C:=C) rfl sz hw cf,tilt.listed C⟩
  exact no A B C w h Q key R T U r t u rt ru tu good all marks rows
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end
section
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical
variable {A B C : Axis} {w h : Tag} {Q S : Face}
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem ListedCase.strict (l : ListedCase A B C w h Q)
    (cover : ∀ p ∈ Q, ∃ F, p ∈ F ∧ candidate A.D B.D C.D w h Q S F) :
    (6 ≤ A.width ∧ 6 ≤ B.width) ∨
    A.width + B.width ≤ C.width + (if (grid A B C w).w < C.width then 1 else 0) + 5 := by
  by_cases all : ∀ p ∈ Q, (x₀ p).1 = A.polarity
  · left
    have s : Q.image x₀ ⊆ lane A.D A.polarity := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨(l.tilt.nodes _ hp).1,all p hp⟩
    have t : Q.image y₀ ⊆ lane B.D B.polarity := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨(l.tilt.nodes _ hp).2.1,(l.tilt.sameSign hp).mp (all p hp)⟩
    have a := card_le_card s
    have b := card_le_card t
    rw [card_image_of_injOn l.tilt.axis.1,l.tilt.size] at a
    rw [card_image_of_injOn l.tilt.axis.2,l.tilt.size] at b
    exact ⟨a,b⟩
  right
  simp only [not_forall] at all
  obtain ⟨p,hp,neg⟩ := all
  have ny : (y₀ p).1 ≠ B.polarity := fun e => neg ((l.tilt.sameSign hp).mpr e)
  have hz := (l.tilt.nodes _ hp).2.2.1
  obtain ⟨F,ip,c⟩ := cover _ hp
  have sub : ∀ q ∈ F.erase p, (((x₀ q).1 = A.polarity ↔ (y₀ q).1 = B.polarity) ↔
      (z₀ q).1 = C.polarity) := by
    intro q hq
    have a := (c.2.2.2.2.2.2.2.1 q (mem_union_right _ (mem_erase.mp hq).2)).2.2.2
    rw [l.tilt.right,l.label]
    cases d : (x₀ q).1 <;> cases e : (y₀ q).1 <;> cases f : (z₀ q).1 <;>
      cases h.1 <;> cases A.polarity <;> simp [d,e,f] at a ⊢
  have a := (count_parity (A:=A) (B:=B) (C:=C) _ sub).2.2.2.2
  rw [card_erase_of_mem ip,c.1] at a
  have x := cost_axis (A:=A) c.2.1 (injOn_of_card_image_eq (by rw [c.2.1,l.tilt.sx,c.1]))
  have y := cost_axis (A:=B) c.2.2.1 (injOn_of_card_image_eq (by rw [c.2.2.1,l.tilt.sy,c.1]))
  have z := candidate.zcost (A:=A) (B:=B) (C:=C) c l.spare l.count
  rw [← add_sum_erase F (fun i => cost A (x₀ i)) ip,
    show cost A (x₀ p) = 0 by simp [cost,neg]] at x
  rw [← add_sum_erase F (fun i => cost B (y₀ i)) ip,
    show cost B (y₀ p) = 0 by simp [cost,ny]] at y
  rw [← add_sum_erase F (fun i => cost C (z₀ i)) ip,
    show cost C (z₀ p) = 1 by simp [cost,hz,l.label]] at z
  omega
def admitted45 : List Nat := [668,1244,796,1372,1188,740,1316,868,1444,1260,812,1388,1253,805,1381,1325,877,1453,1397,1390,1334,886,1462,1406,1399,1471,156,284,412,228,356,484,300,428,293,421,365,493,437,430,374,502,446,439,511]
def profileNumber (x y z d : Nat) := x+8*y+64*z+512*d
def signFeasible (x y z d : Nat) : Bool :=
  let u := z + if d == 2 then 1 else 0
  (4 ≤ x && 3 ≤ y && x ≤ y+1 && y ≤ x+1 && 1 ≤ z) &&
  ((d == 0 && z ≤ 7) || (d == 1 && z < 6) || (d == 2 && 2 ≤ z && z ≤ 6)) &&
  (x+y+u)%2 == 1 && 7 ≤ x+y+u && y+u ≤ x+7 && x+u ≤ y+7 && x+y ≤ u+7 &&
  ((6 ≤ x && 6 ≤ y) || x+y ≤ u+5)
set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem certified45 : rangeAll 8 fun x => rangeAll 8 fun y =>
    rangeAll 8 fun z => rangeAll 3 fun d =>
      !signFeasible x y z d || decide (profileNumber x y z d ∈ admitted45) := by decide +kernel
def category (s : Span) := if s.k = 7 then 0 else if s.w < s.z then 2 else 1
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem ListedCase.allowed (l : ListedCase A B C w h Q)
    (cover : ∀ p ∈ Q, ∃ F, p ∈ F ∧ candidate A.D B.D C.D w h Q S F) :
    profileNumber A.width B.width C.width (category (grid A B C w)) ∈ admitted45 := by
  have px := l.tilt.sx
  have py := l.tilt.sy
  have pz := l.count
  have a := A.wide
  have b := B.wide
  have c := C.wide
  have r := l.positive
  have w0 := Axis.bound l.spare
  let d := category (grid A B C w)
  have c0 : d < 3 := by unfold d category; split <;> (try split) <;> decide
  have signs :
      ((d = 0 ∧ C.width ≤ 7) ∨ (d = 1 ∧ C.width < 6)) ∨
      ((d = 2 ∧ 2 ≤ C.width) ∧ C.width ≤ 6) := by
    rcases pz with six|seven
    · by_cases e : C.idx w < C.width
      · have two : 1 < (lane C.D C.polarity).card := by
          apply one_lt_card.mpr
          exact ⟨h,mem_filter.mpr ⟨l.mark,l.label.symm⟩,w,
            mem_filter.mpr ⟨l.spare,(Axis.sgn l.spare).mp e⟩,l.off⟩
        exact .inr ⟨⟨by simp [d,category,grid,six,e],two⟩,by omega⟩
      exact .inl (.inr ⟨by simp [d,category,grid,six,e],by omega⟩)
    exact .inl (.inl ⟨by simp [d,category,grid,seven],by omega⟩)
  have ee : (if d == 2 then 1 else 0 : Nat) =
      (if (grid A B C w).w < C.width then 1 else 0) := by
    rcases pz with six|seven
    · by_cases e : C.idx w < C.width <;> simp [d,category,grid,six,e]
    simp [d,category,grid,seven,show ¬7 < C.width by omega]
  have pa := l.pay
  have v : signFeasible A.width B.width C.width d := by
    simp only [signFeasible,ee]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l.tilt.left,l.y⟩,l.xy⟩,l.yx⟩,by omega⟩,signs⟩,pa.1⟩,
      pa.2.1⟩,pa.2.2.1⟩,pa.2.2.2.1⟩,pa.2.2.2.2⟩,l.strict cover⟩
  have t := rangeAll.mp (rangeAll.mp (rangeAll.mp (rangeAll.mp certified45
    A.width (by omega)) B.width (by omega)) C.width (by omega)) d c0
  simpa [v] using t
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
end

namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport NoCover
noncomputable section
open scoped Classical

private theorem families : ∀ n ∈ admitted45,
      n ∈ [156,228,284,293,300,356,365,374,412,421,428,430,437,439,446,484,493,502,511] ∨
      n ∈ [668,740,796,805,812,868,877,886] ∨
      n ∈ [1188,1244,1253,1260,1316,1325,1334,1372,1381,1388,1390,1397,1399,1406,1444,1453,1462,1471] := by
  intro n hn
  have check : ∀ n ∈ admitted45, decide (
      n ∈ [156,228,284,293,300,356,365,374,412,421,428,430,437,439,446,484,493,502,511] ∨
      n ∈ [668,740,796,805,812,868,877,886] ∨
      n ∈ [1188,1244,1253,1260,1316,1325,1334,1372,1381,1388,1390,1397,1399,1406,1444,1453,1462,1471]) = true := by
    rw [← List.all_eq_true]
    decide +kernel
  exact of_decide_eq_true (check n hn)

set_option maxHeartbeats 1400000 in
theorem classify : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X Y Z w h M W ok
  obtain ⟨sx,sy,sz,bands,size,hw,hits,signs,anti,hh,ne,one⟩ := ok
  have l : Layout X Y Z w M := ⟨sx,sy,sz,bands,size,hw,hits,signs,anti⟩
  let Q := (M.biUnion id).filter fun p => z₀ p = h
  have unitQ : unit Q M := one
  have nq : Q.card = 6 := unitQ.card.trans l.size
  have subQ : Q ⊆ M.biUnion id := filter_subset _ _
  have good := l.inside subQ
  have eq : ∀ p ∈ Q, z₀ p = h := fun _ i => (mem_filter.mp i).2
  have marks : ∀ p ∈ Q, ∃ F, p ∈ F ∧ candidate X Y Z w h Q Q F := by
    intro p hp
    obtain ⟨F,i,j,_⟩ := unitQ.1 _ hp
    obtain ⟨length,xx,yy,zz,tw⟩ := l.hits F i
    have sf : F ⊆ M.biUnion id := fun v hv => mem_biUnion.mpr ⟨F,i,hv⟩
    exact ⟨F,j,length,xx,yy,zz,tw,unitQ.2 _ i,fun v hv e => mem_filter.mpr ⟨sf hv,e⟩,
      l.inside (union_subset subQ sf)⟩
  obtain ⟨bx,byy,bz⟩ := bands
  let A : Axis := ⟨X,majority X,bx⟩
  let B : Axis := ⟨Y,A.polarity == h.1,byy⟩
  let C : Axis := ⟨Z,h.1,bz⟩
  have tilt : Tilt A B h Q := by
    refine ⟨sx,sy,nq,majority_size bx sx,rfl,?_,?_⟩
    · intro i hi
      obtain ⟨a,b,_,c⟩ := good.1 i hi
      rw [eq _ hi] at c
      exact ⟨a,b,eq i hi,c⟩
    intro i hi j hj e f
    exact good.2 _ hi _ hj e f (by rw [eq i hi,eq j hj]; exact ⟨rfl,le_rfl⟩)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by rw [nq]; decide)
  obtain ⟨f,_,cf⟩ := marks _ hi
  obtain ⟨_,_,_,_,y,xy,yx,_⟩ := tilt.align
  have key : ListedCase A B C w h Q := ⟨tilt,rfl,sz,hw,hh,ne,y,xy,yx,
    (Axis.sgn (A:=C) hh).mpr rfl,tilt.profile (C:=C) rfl sz hw cf,tilt.listed C⟩

  exact families _ (key.allowed marks)
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked.classify
