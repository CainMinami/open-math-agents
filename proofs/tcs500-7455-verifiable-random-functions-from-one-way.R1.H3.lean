import OMAReductions.R_tcs500_7455_verifiable_random_functions_from_one_way_R1
-- Credit: @Zac0dev

open OMA.S_tcs500_7455_verifiable_random_functions_from_one_way
open scoped Classical

namespace Framed
noncomputable section

/- Use coordinates relative to the head on each tape. The alphabet is shared
   by all stages, while tape and control indices may be any finite types. -/
abbrev Sym (k : ℕ) := Fin (k+3)
abbrev Tape (k : ℕ) := ℤ → Sym k
abbrev Act (k : ℕ) := Sym k × Fin 3
abbrev Bank (k : ℕ) (I : Type) := I → Tape k

variable {k : ℕ} {I J Q R : Type}

def code (b : Bool) : Sym k := if b then 2 else 1

def word (w : Bits) : Tape k := fun z =>
  if 0 ≤ z then (w[z.toNat]?.map code).getD 0 else 0

def init (i : I) (w : Bits) : Bank k I := fun j => if j = i then word w else word []

def move (t : Tape k) (a : Act k) : Tape k := fun z =>
  let x := (a.2.val : ℤ) - 1 + z
  if x = 0 then a.1 else t x

def view (t : Bank k I) := fun i => t i 0
def tick (t : Bank k I) (a : I → Act k) : Bank k I := fun i => move (t i) (a i)
def stay (v : I → Sym k) : I → Act k := fun i => (v i, 1)

@[simp] lemma stationary (t : Tape k) : move t (t 0, 1) = t := by
  funext z
  simp [move]
  rintro rfl; rfl

@[simp] lemma idle (t : Bank k I) : tick t (stay (view t)) = t :=
  funext fun i => stationary (t i)

structure Prog (k : ℕ) (I Q : Type) where
  start : Q
  step : Q → (I → Sym k) → Option (Q × (I → Act k) × Option Bool)

inductive Run (p : Prog k I Q) : Q → Bank k I → ℕ → Bits → Bank k I → Prop
  | halt {q t} (e : p.step q (view t) = none) : Run p q t 0 [] t
  | next {q t s a b n w u} (e : p.step q (view t) = some (s,a,b))
      (h : Run p s (tick t a) n w u) : Run p q t (n+1) (b.toList ++ w) u

lemma Run.size {p : Prog k I Q} {q t n w u} (h : Run p q t n w u) : w.length ≤ n := by
  induction h with
  | halt => simp
  | @next _ _ _ _ b _ _ _ _ _ ih => cases b <;> simp <;> omega

def Works (p : Prog k I Q) (t : Bank k I) (n : ℕ) (w : Bits) :=
  ∃ m u, m ≤ n ∧ Run p p.start t m w u

def Poly (u : Bits → ℕ) := ∃ c d, ∀ x, u x ≤ budget c d x.length

def Easy (k : ℕ) (f : MapBits) :=
  ∃ (I Q : Type) (_ : Finite I) (_ : Finite Q) (i : I) (p : Prog k I Q)
    (u : Bits → ℕ), Poly u ∧ ∀ x, Works p (init i x) (u x) (f x)

def relative (pos : I → ℤ) (mem : I → ℤ → Sym k) : Bank k I :=
  fun i z => mem i (pos i + z)

lemma advance (pos : I → ℤ) (mem : I → ℤ → Sym k) (a : I → Act k) :
    relative (fun i => pos i + ((a i).2.val : ℤ) - 1)
      (fun i j => if j = pos i then (a i).1 else mem i j) =
    tick (relative pos mem) a := by
  funext i z
  simp only [relative, tick, move]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

def startMem (k : ℕ) {n : ℕ} (w : Bits) : Bank k (Fin (n+1)) := fun i z =>
  if i = 0 ∧ 0 ≤ z then
    match w[z.toNat]? with
    | some true => 2
    | some false => 1
    | none => 0
  else 0

lemma start_eq (n : ℕ) (w : Bits) :
    relative (fun _ => 0) (startMem k (n := n) w) = init 0 w := by
  funext i z
  simp only [relative, startMem, init, zero_add]
  by_cases hi : i = 0 <;> by_cases hz : 0 ≤ z <;> simp [hi, hz, word]
  cases w[z.toNat]? with
  | none => rfl
  | some b => cases b <;> rfl

/- Compile by numbering the states and tapes, assigning zero to both
   distinguished indices. -/
def numbering [Finite I] (i : I) : I ≃ Fin (Nat.card I - 1 + 1) :=
  letI : Nonempty I := ⟨i⟩
  letI := Fintype.ofFinite I
  let e : I ≃ Fin (Nat.card I - 1 + 1) := Fintype.equivFinOfCardEq (by
    rw [Nat.sub_add_cancel Nat.card_pos, Nat.card_eq_fintype_card])
  e.trans (Equiv.swap (e i) 0)

@[simp] lemma num_zero [Finite I] (i : I) : numbering i i = 0 := by simp [numbering]

abbrev compile {s n : ℕ} (p : Prog k I Q) (e : Q ≃ Fin (s+1)) (l : I ≃ Fin (n+1)) :
    Device where
  a := k
  q := s
  t := n
  transition q v := (p.step (e.symm q) (v ∘ l)).map fun (r,a,b) => (e r,a ∘ l.symm,b)

lemma compile_run {p : Prog k I Q} {q t m w u} (h : Run p q t m w u)
    {s n : ℕ} (e : Q ≃ Fin (s+1)) (l : I ≃ Fin (n+1)) (fuel : ℕ) (hf : m < fuel)
    (pos : Fin (n+1) → ℤ) (mem : Bank k (Fin (n+1))) (out : Bits)
    (ht : relative pos mem ∘ l = t) :
    compute (compile p e l) fuel (e q) pos mem out = some (out ++ w) := by
  induction h generalizing fuel pos mem out with
  | @halt q t he =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hv : (fun i => mem i (pos i)) ∘ l = view t := by
        rw [← ht]; funext j; simp [view, relative]
      rw [compute]
      simp only [compile, Equiv.symm_apply_apply, hv, he, Option.map_none, List.append_nil]
  | @next q t r a b m w u he _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hv : (fun i => mem i (pos i)) ∘ l = view t := by
        rw [← ht]; funext j; simp [view, relative]
      rw [compute]
      simp only [compile, Equiv.symm_apply_apply, hv, he, Option.map_some]
      rw [← List.append_assoc]
      apply ih fuel (by omega)
      rw [advance, ← ht]
      funext i
      simp [tick]

lemma Easy.fast {f : MapBits} (h : Easy k f) : fast f := by
  obtain ⟨I,Q,hI,hQ,i,p,u,⟨c,d,hu⟩,hp⟩ := h
  refine ⟨compile p (numbering p.start) (numbering i),c+1,d,?_⟩
  intro x
  obtain ⟨m,t,hm,hr⟩ := hp x
  have ht : m < budget (c+1) d x.length := by
    have := hm.trans (hu x)
    unfold budget at *
    rw [add_mul, one_mul]
    have : 0 < (x.length + 1)^d := by positivity
    omega
  have hs := compile_run hr (numbering p.start) (numbering i) _ ht (fun _ => 0)
    (startMem k x) [] (by
      rw [start_eq]
      funext j
      simp only [Function.comp_apply, init, ← num_zero i, EmbeddingLike.apply_eq_iff_eq])
  rw [num_zero, List.nil_append] at hs
  exact hs

/- Run an existing device using a larger alphabet. -/
variable {j : ℕ}

def up (h : j ≤ k) (x : Sym j) : Sym k := ⟨x.val, by omega⟩

lemma down_up (h : j ≤ k) (x : Sym j) : Function.invFun (up h) (up h x) = x :=
  Function.leftInverse_invFun (f := up h) (fun _ _ he => Fin.ext (congrArg (fun v : Sym k => v.val) he)) x

def widen (h : j ≤ k) (t : Bank j I) : Bank k I := fun i z => up h (t i z)

def expand (D : Device) (h : D.a ≤ k) : Prog k (Fin (D.t+1)) (Fin (D.q+1)) where
  start := 0
  step q v := (D.transition q (Function.invFun (up h) ∘ v)).map fun (r,a,b) =>
    (r,fun i => (up h (a i).1, (a i).2), b)

lemma expanded (D : Device) (h : D.a ≤ k) (fuel : ℕ) (q : Fin (D.q+1))
    (pos : Fin (D.t+1) → ℤ) (mem : Bank D.a (Fin (D.t+1))) (out y : Bits)
    (he : compute D fuel q pos mem out = some y) :
    ∃ n w u, n ≤ fuel ∧ y = out ++ w ∧
      Run (expand D h) q (widen h (relative pos mem)) n w u := by
  induction fuel generalizing q pos mem out with
  | zero => simp [compute] at he
  | succ fuel ih =>
    have hv : Function.invFun (up h) ∘ view (widen h (relative pos mem)) =
        fun i => mem i (pos i) := by
      funext i; simp [view,widen,relative,down_up]
    rw [compute] at he
    cases hs : D.transition q (fun i => mem i (pos i)) with
    | none =>
      simp [hs] at he
      exact ⟨0,[],_,by omega,by simp [he],.halt (by simp [expand,hv,hs])⟩
    | some z =>
      obtain ⟨s,a,b⟩ := z
      simp only [hs] at he
      obtain ⟨n,w,u,hn,hw,hr⟩ := ih _ _ _ _ he
      refine ⟨n+1,b.toList ++ w,u,by omega,by rw [hw,List.append_assoc],?_⟩
      apply Run.next (s := s) (a := fun i => (up h (a i).1,(a i).2))
        (by simp [expand,hv,hs])
      rw [advance] at hr
      convert hr using 1
      funext i z
      simp only [tick, move, widen]
      split <;> rfl

lemma of_fast {f : MapBits} (hf : fast f) : ∃ j, ∀ k ≥ j, Easy k f := by
  obtain ⟨D,c,d,hD⟩ := hf
  refine ⟨D.a, fun k h => ⟨_,_,inferInstance,inferInstance,0,expand D h,
    fun x => budget c d x.length,⟨c,d,fun _ => le_rfl⟩,?_⟩⟩
  intro x
  obtain ⟨n,w,u,hn,hw,hr⟩ :=
    expanded D h _ 0 (fun _ => 0) (startMem D.a x) [] (f x) (hD x)
  rw [start_eq] at hr
  have he : widen h (init (0 : Fin (D.t+1)) x) = init 0 x := by
    suffices ∀ y : Bits, ∀ z, up h (word y z) = word y z by
      funext i z; simp only [widen,init]; split <;> apply this
    intro y z
    simp only [word]
    split
    · cases y[z.toNat]? with
      | none => rfl
      | some b => cases b <;> rfl
    · rfl
  rw [he] at hr
  rw [hw,List.nil_append]
  exact ⟨n,u,hn,hr⟩

/- Sequential composition and disjoint tape banks. -/
def seqP (p : Prog k I Q) (r : Prog k I R) : Prog k I (Q ⊕ R) where
  start := .inl p.start
  step q v := match q with
    | .inl s => match p.step s v with
      | none => some (.inr r.start,stay v,none)
      | some (s',a,b) => some (.inl s',a,b)
    | .inr s => (r.step s v).map fun (s',a,b) => (.inr s',a,b)

lemma Run.second (p : Prog k I Q) {r : Prog k I R} {s t n w u}
    (h : Run r s t n w u) : Run (seqP p r) (.inr s) t n w u := by
  induction h with
  | halt he => exact .halt (by simp [seqP,he])
  | @next _ _ s a b _ _ _ he _ ih =>
    exact .next (s := .inr s) (a := a) (b := b) (by simp [seqP,he]) ih

lemma Run.seq {p : Prog k I Q} {r : Prog k I R} {s t n w u m y v}
    (h : Run p s t n w u) (g : Run r r.start u m y v) :
    Run (seqP p r) (.inl s) t (m+1+n) (w ++ y) v := by
  induction h with
  | @halt _ t he =>
    apply Run.next (s := .inr r.start) (a := stay (view t)) (b := none) (by simp [seqP,he])
    rw [idle]
    exact g.second p
  | @next _ _ s a b _ _ _ he _ ih =>
    rw [List.append_assoc]
    exact .next (s := .inl s) (a := a) (b := b) (by simp [seqP,he]) (ih g)

def rightP (I : Type) (p : Prog k J Q) : Prog k (I ⊕ J) Q where
  start := p.start
  step s v := (p.step s (v ∘ Sum.inr)).map fun (r,a,b) =>
    (r,Sum.elim (stay (v ∘ Sum.inl)) a,b)

lemma Run.right {p : Prog k J Q} {s t n w u}
    (h : Run p s t n w u) (z : Bank k I) :
    Run (rightP I p) s (Sum.elim z t) n w (Sum.elim z u) := by
  induction h with
  | @halt s t he =>
    apply Run.halt
    change (p.step s (view t)).map _ = none
    rw [he]; rfl
  | @next s t r a b _ _ _ he _ ih =>
    apply Run.next (s := r) (a := Sum.elim (stay (view z)) a) (b := b)
    · change (p.step s (view t)).map _ = _
      rw [he]; rfl
    · convert ih using 1
      funext i
      cases i with
      | inl i => exact stationary (z i)
      | inr i => rfl

/- The left part of a tape is stored nearest cell first. -/
def zipT (l r : Bits) : Tape k
  | .ofNat n => (r[n]?.map code).getD 0
  | .negSucc n => (l[n]?.map code).getD 0

@[simp] lemma zip_start (w : Bits) : zipT (k := k) [] w = word w := by
  funext z
  cases z <;> simp [zipT,word]

lemma read_cons (l r : Bits) (b : Bool) : zipT (k := k) l (b::r) 0 = code b := rfl
lemma read_nil (l : Bits) : zipT (k := k) l [] 0 = 0 := rfl

lemma push (l r : Bits) (b x : Bool) :
    move (zipT (k := k) l (x::r)) (code b,2) = zipT (b::l) r := by
  funext z
  cases z with
  | ofNat n =>
    simp only [move, show (2 : Fin 3).val = 2 by rfl,
      show ((2:ℕ):ℤ) - 1 + Int.ofNat n = Int.ofNat (n+1) by
        change ((2:ℕ):ℤ) - 1 + (n:ℤ) = ((n+1 : ℕ):ℤ)
        omega]
    rfl
  | negSucc n => cases n <;> rfl

lemma write_end (l : Bits) (b : Bool) :
    move (zipT (k := k) l []) (code b,2) = zipT (b::l) [] := by
  funext z
  cases z with
  | ofNat n =>
    simp only [move, show (2 : Fin 3).val = 2 by rfl,
      show ((2:ℕ):ℤ) - 1 + Int.ofNat n = Int.ofNat (n+1) by
        change ((2:ℕ):ℤ) - 1 + (n:ℤ) = ((n+1 : ℕ):ℤ)
        omega]
    rfl
  | negSucc n => cases n <;> rfl

def shift (t : Tape k) (d : Fin 3) := move t (t 0,d)

lemma unshift (t : Tape k) : shift (shift t 0) 2 = t := by
  have e (u : Tape k) (d : Fin 3) (z : ℤ) : shift u d z = u (d.val - (1:ℤ) + z) := by
    simp only [shift,move]
    split <;> simp_all
  funext z
  rw [e,e]
  simp

lemma pop_left (l r : Bits) (b : Bool) :
    shift (zipT (k := k) (b::l) r) 0 = zipT l (b::r) := by
  have h : shift (zipT (k := k) l (b::r)) 2 = zipT (b::l) r := push l r b b
  rw [← h]
  have e (u : Tape k) (d : Fin 3) (z : ℤ) : shift u d z = u (d.val - (1:ℤ) + z) := by
    simp only [shift,move]
    split <;> simp_all
  funext z
  rw [e,e]
  simp

@[simp] lemma code_ne (x : Bool) : code (k := k) x ≠ 0 := by
  cases x <;> apply Fin.ne_of_val_ne <;> simp [code,Nat.mod_eq_of_lt (show 2 < k+3 by omega)]

def put (t : Bank k I) (i : I) (x : Tape k) := Function.update t i x
def oneAct (v : I → Sym k) (i : I) (a : Act k) := Function.update (stay v) i a

@[simp] lemma at_put (t : Bank k I) (i : I) (x : Tape k) :
    view (put t i x) i = x 0 := by simp [view,put]

lemma one_tick (t : Bank k I) (i : I) (x : Tape k) (a : Act k) :
    tick (put t i x) (oneAct (view (put t i x)) i a) = put t i (move x a) := by
  funext j
  by_cases h : j = i <;> simp [tick,oneAct,stay,view,put,h]

def rewind (k : ℕ) (i : I) : Prog k I (Option Bool) where
  start := none
  step s v :=
    if s = some true then none
    else if s = some false ∧ v i = 0 then some (some true,oneAct v i (v i,2),none)
    else some (some false,oneAct v i (v i,0),none)

lemma Run.changeState {p : Prog k I Q} {q q' t n w u} (h : Run p q t n w u)
    (e : p.step q' (view t) = p.step q (view t)) : Run p q' t n w u := by
  cases h with
  | halt he => exact .halt (e.trans he)
  | next he hr => exact .next (e.trans he) hr

lemma rewind_run (t : Bank k I) (i : I) (l r : Bits) :
    Run (rewind k i) none (put t i (zipT l r)) (l.length+2) []
      (put t i (word (l.reverse ++ r))) := by
  induction l generalizing r with
  | nil =>
    let x : Tape k := zipT [] r
    apply Run.next (s := some false) (a := oneAct (view (put t i x)) i (x 0,0)) (b := none)
      (by simp [rewind,x])
    rw [one_tick]
    change Run _ _ (put t i (shift x 0)) 1 _ _
    have hx : shift x 0 0 = 0 := rfl
    apply Run.next (s := some true)
      (a := oneAct (view (put t i (shift x 0))) i (shift x 0 0,2)) (b := none)
      (by simp [rewind,hx])
    rw [one_tick]
    change Run _ _ (put t i (shift (shift x 0) 2)) 0 _ _
    rw [unshift]
    simp only [x, zip_start,List.reverse_nil,List.nil_append]
    exact .halt (by rfl)
  | cons b l ih =>
    let x : Tape k := zipT (b::l) r
    apply Run.next (s := some false)
      (a := oneAct (view (put t i x)) i (x 0,0)) (b := none) (by simp [rewind,x])
    rw [one_tick]
    change Run _ _ (put t i (shift (zipT (b::l) r) 0)) _ _ _
    rw [pop_left,List.reverse_cons,List.append_assoc]
    apply (ih (b::r)).changeState
    simp only [rewind, at_put, read_cons, code_ne, and_false, reduceCtorEq, Option.some.injEq, ↓reduceIte]

/- Capture emitted bits on a fresh tape of the second bank. -/
def recordAct (v : J → Sym k) (j : J) (b : Option Bool) : J → Act k :=
  match b with
  | none => stay v
  | some x => oneAct v j (code x,2)

def recordP (p : Prog k I Q) (j : J) : Prog k (I ⊕ J) Q where
  start := p.start
  step s v := (p.step s (v ∘ Sum.inl)).map fun (r,a,b) =>
    (r,Sum.elim a (recordAct (v ∘ Sum.inr) j b),none)

lemma tick_join (t : Bank k I) (u : Bank k J) (a : I → Act k) (b : J → Act k) :
    tick (Sum.elim t u) (Sum.elim a b) = Sum.elim (tick t a) (tick u b) := by
  funext i; cases i <;> rfl

lemma Run.record {p : Prog k I Q} {s t n w u}
    (h : Run p s t n w u) (z : Bank k J) (j : J) (l : Bits) :
    Run (recordP p j) s (Sum.elim t (put z j (zipT l []))) n []
      (Sum.elim u (put z j (zipT (w.reverse ++ l) []))) := by
  induction h generalizing l with
  | @halt s t he =>
    apply Run.halt
    change (p.step s (view t)).map _ = none
    rw [he]; rfl
  | @next s t r a b _ w _ he _ ih =>
    apply Run.next (s := r)
      (a := Sum.elim a (recordAct (view (put z j (zipT l []))) j b)) (b := none)
    · change (p.step s (view t)).map _ = _
      rw [he]; rfl
    rw [tick_join]
    cases b with
    | none =>
      rw [recordAct,idle]
      exact ih l
    | some x =>
      rw [recordAct,one_tick,write_end,List.reverse_append,List.append_assoc]
      exact ih (x::l)

def feed (p : Prog k I Q) (j : J) (r : Prog k J R) :=
  seqP (recordP p j) (rightP I (seqP (rewind k j) r))

lemma Run.feed {p : Prog k I Q} {r : Prog k J R} {t n w u m y v}
    (h : Run p p.start t n w u) (z : Bank k J) (j : J)
    (g : Run r r.start (put z j (word w)) m y v) :
    Run (feed p j r) (feed p j r).start (Sum.elim t (put z j (word [])))
      (m+1+(w.length+2)+1+n) y (Sum.elim u v) := by
  have h₁ := h.record z j []
  have h₂ := rewind_run z j w.reverse []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h₂
  rw [List.append_nil,zip_start] at h₁
  exact h₁.seq ((h₂.seq g).right u)

def decode (x : Sym k) : Bool := decide (x = 2)

@[simp] lemma decode_code (b : Bool) : decode (code (k := k) b) = b := by
  have h : (1 : Sym k) ≠ 2 := by
    apply Fin.ne_of_val_ne; simp [Nat.mod_eq_of_lt (show 2 < k+3 by omega)]
  cases b <;> simp [decode,code,h]

def scan (k : ℕ) (i : I) (f : Bool → Bool) : Prog k I Unit where
  start := ()
  step _ v := if v i = 0 then none
    else some ((),oneAct v i (v i,2),some (f (decode (v i))))

lemma scan_run (t : Bank k I) (i : I) (f : Bool → Bool) (l r : Bits) :
    Run (scan k i f) () (put t i (zipT l r)) r.length (r.map f)
      (put t i (zipT (r.reverse ++ l) [])) := by
  induction r generalizing l with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.map_nil,List.length_nil]
    exact .halt (by simp only [scan,at_put,read_nil,↓reduceIte])
  | cons b r ih =>
    apply Run.next (s := ()) (b := some (f b))
      (a := oneAct (view (put t i (zipT l (b::r)))) i (code b,2))
      (by simp only [scan,at_put,read_cons,code_ne,↓reduceIte,decode_code])
    rw [one_tick,push,List.reverse_cons,List.append_assoc]
    exact ih (b::l)

def copyP (k : ℕ) (i : I) := seqP (scan k i id) (rewind k i)

lemma copy_run (t : Bank k I) (i : I) (x : Bits) :
    Run (copyP k i) (copyP k i).start (put t i (word x)) (x.length+2+1+x.length)
      x (put t i (word x)) := by
  have h := (scan_run t i id [] x)
  have g := rewind_run t i x.reverse []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at g
  rw [zip_start,List.append_nil,List.map_id] at h
  have e := h.seq g
  rw [List.append_nil] at e
  exact e

def blank (k : ℕ) (I : Type) : Bank k I := fun _ => word []

lemma init_eq (i : I) (x : Bits) : init (k := k) i x = put (blank k I) i (word x) := by
  funext j
  by_cases h : j = i <;> simp [init,put,blank,h]

lemma empty_put (i : I) : put (blank k I) i (word []) = blank k I := by
  funext j
  by_cases h : j = i <;> simp [put,blank,h]

lemma init_sum (i : I) (x : Bits) :
    init (Sum.inl i : I ⊕ J) x = Sum.elim (init i x) (blank k J) := by
  funext j; cases j <;> simp [init,blank]

def dup (k : ℕ) (i : I) (j : J) :=
  seqP (recordP (copyP k i) j) (rightP I (rewind k j))

lemma dup_run (k : ℕ) (i : I) (j : J) (x : Bits) :
    Run (dup k i j) (dup k i j).start (init (.inl i) x)
      (x.length+2+1+(x.length+2+1+x.length)) [] (Sum.elim (init i x) (init j x)) := by
  have h := (copy_run (blank k I) i x).record (blank k J) j []
  rw [List.append_nil,zip_start,empty_put,← init_eq] at h
  have g := rewind_run (blank k J) j x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,← init_eq] at g
  rw [init_sum]
  exact h.seq (g.right _)

/- Pointwise polynomial majorants keep the actual running times out of
   the algebra of constants and exponents. -/
variable {u v : Bits → ℕ} {f g : MapBits}

lemma Poly.add (h : Poly u) (g : Poly v) : Poly (fun x => u x + v x) := by
  obtain ⟨a,b,hu⟩ := h
  obtain ⟨c,d,hv⟩ := g
  refine ⟨a+c,b+d,fun x => ?_⟩
  rw [budget,add_mul]
  exact Nat.add_le_add
    ((hu x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((hv x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

lemma Poly.mul (h : Poly u) (g : Poly v) : Poly (fun x => u x * v x) := by
  obtain ⟨a,b,hu⟩ := h
  obtain ⟨c,d,hv⟩ := g
  refine ⟨a*c,b+d,fun x => (Nat.mul_le_mul (hu x) (hv x)).trans_eq ?_⟩
  simp only [budget,pow_add]
  ac_rfl

lemma Poly.const (a : ℕ) : Poly (fun _ => a) := ⟨a,0,fun _ => by simp [budget]⟩
lemma Poly.len : Poly List.length := ⟨1,1,fun _ => by simp [budget]⟩

lemma Poly.pow (h : Poly u) (d : ℕ) : Poly (fun x => (u x)^d) := by
  induction d with
  | zero => simpa using Poly.const 1
  | succ d ih => simp only [pow_succ]; exact ih.mul h

lemma Poly.comp (h : Poly v) (g : Poly (fun x => (f x).length)) :
    Poly (fun x => v (f x)) := by
  obtain ⟨a,b,hv⟩ := h
  obtain ⟨c,d,hc⟩ := (Poly.const a).mul ((g.add (Poly.const 1)).pow b)
  exact ⟨c,d,fun x => (hv (f x)).trans (hc x)⟩

lemma lengths {i : I} {p : Prog k I Q} (h : Poly u)
    (hr : ∀ x, Works p (init i x) (u x) (f x)) : Poly (fun x => (f x).length) := by
  obtain ⟨a,b,ha⟩ := h
  refine ⟨a,b,fun x => ?_⟩
  obtain ⟨_,_,hn,e⟩ := hr x
  exact e.size.trans (hn.trans (ha x))

lemma Easy.comp (hg : Easy k g) (hf : Easy k f) : Easy k (fun x => g (f x)) := by
  obtain ⟨I,Q,hI,hQ,i,p,u,hu,hp⟩ := hf
  obtain ⟨J,R,hJ,hR,j,r,v,hv,hr⟩ := hg
  have hl := lengths hu hp
  have hb := ((hv.comp hl).add (hl.add hu)).add (Poly.const 4)
  refine ⟨_,_,inferInstance,inferInstance,.inl i,feed p j r,_,hb,fun x => ?_⟩
  obtain ⟨n,t,hn,he⟩ := hp x
  obtain ⟨m,z,hm,ge⟩ := hr (f x)
  rw [init_eq] at ge
  have e := he.feed (blank k J) j ge
  rw [empty_put,← init_sum] at e
  refine ⟨_,_,?_,e⟩
  omega

def pair (a b : Tape k) : Bank k Bool := fun i => if i then a else b

lemma pair_eq (a b : Bits) : pair (word (k := k) a) (word b) =
    put (put (blank k Bool) false (word b)) true (word a) := by
  funext i; cases i <;> simp [pair,put]

def Binary (k : ℕ) (F : Bits → Bits → Bits) :=
  ∃ (Q : Type) (_ : Finite Q) (p : Prog k Bool Q), ∀ a b,
    Works p (pair (word a) (word b)) ((a.length+3)*(2*b.length+6)) (F a b)

lemma Binary.apply {F : Bits → Bits → Bits} (h : Binary k F) (hf : Easy k f)
    (hg : Easy k g) : Easy k (fun x => F (f x) (g x)) := by
  obtain ⟨I,Q,hI,hQ,i,p,u,hu,hp⟩ := hf
  obtain ⟨J,R,hJ,hR,j,r,v,hv,hr⟩ := hg
  obtain ⟨S,hS,s,hs⟩ := h
  have ha := lengths hu hp
  have hb := lengths hv hr
  have bound := ((((ha.add (Poly.const 3)).mul (((Poly.const 2).mul hb).add (Poly.const 6))).add
    ((ha.add hb).add (hu.add hv))).add ((Poly.const 3).mul Poly.len)).add (Poly.const 16)
  let stage := feed p (Sum.inr true : J ⊕ Bool) (feed r false s)
  let both := dup k i (Sum.inl j : J ⊕ Bool)
  refine ⟨_,_,inferInstance,inferInstance,.inl i,seqP both stage,_,bound,fun x => ?_⟩
  obtain ⟨n,t,hn,he⟩ := hp x
  obtain ⟨m,z,hm,ge⟩ := hr x
  obtain ⟨l,w,hl,se⟩ := hs (f x) (g x)
  rw [pair_eq] at se
  have eq (y : Bits) : put (put (blank k Bool) false (word y)) true (word (f x)) =
      put (put (blank k Bool) true (word (f x))) false (word y) := by
    funext i; cases i <;> simp [put]
  rw [eq] at se
  have g₁ := ge.feed (put (blank k Bool) true (word (f x))) false se
  have input : Sum.elim (init j x) (put (put (blank k Bool) true (word (f x))) false (word [])) =
      put (init (Sum.inl j : J ⊕ Bool) x) (.inr true) (word (f x)) := by
    funext b
    cases b with
    | inl a => simp [put,init]
    | inr a => cases a <;> simp [put,init]
  rw [input] at g₁
  have f₁ := he.feed (init (Sum.inl j : J ⊕ Bool) x) (.inr true) g₁
  have empty : put (init (k := k) (Sum.inl j : J ⊕ Bool) x) (.inr true) (word []) =
      init (.inl j) x := by
    funext a
    by_cases e : a = Sum.inr true <;> simp [e,put,init]
  rw [empty] at f₁
  have e := (dup_run k i (Sum.inl j : J ⊕ Bool) x).seq f₁
  refine ⟨_,_,?_,e⟩
  omega

/- Word operations. -/
lemma map_easy (k : ℕ) (f : Bool → Bool) : Easy k (fun x => x.map f) := by
  refine ⟨Unit,Unit,inferInstance,inferInstance,(),scan k () f,_,Poly.len,fun x => ?_⟩
  have e := scan_run (blank k Unit) () f [] x
  rw [zip_start,← init_eq] at e
  exact ⟨_,_,le_rfl,e⟩

lemma identity (k : ℕ) : Easy k (fun x => x) := by
  simpa using map_easy k id

lemma Easy.unary (h : Easy k f) : Easy k (fun x => marks (f x).length) := by
  have eq (w : Bits) : w.map (fun _ => true) = marks w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [ih,marks,List.replicate_succ] at *
  simpa only [eq] using (map_easy k (fun _ => true)).comp h

def single (k : ℕ) (b : Bool) : Prog k Unit Bool where
  start := true
  step q v := if q then some (false,stay v,some b) else none

lemma bit_easy (k : ℕ) (b : Bool) : Easy k (fun _ => [b]) := by
  refine ⟨Unit,Bool,inferInstance,inferInstance,(),single k b,_,Poly.const 1,fun x =>
    ⟨1,init () x,le_rfl,?_⟩⟩
  apply Run.next (a := stay (view (init () x))) (s := false) (b := some b) (by rfl)
  rw [idle]
  exact .halt rfl

def front (k : ℕ) : Prog k Unit Unit where
  start := ()
  step _ v := if v () = code true then some ((),oneAct v () (code true,2),some true)
    else none

def leading : Bits → Bits
  | true::w => true::leading w
  | _ => []

lemma front_run (t : Bank k Unit) (l r : Bits) :
    ∃ u, Run (front k) () (put t () (zipT l r)) (leading r).length (leading r) u := by
  induction r generalizing l with
  | nil => exact ⟨_,.halt (by simp only [front,at_put,read_nil,Ne.symm (code_ne true),↓reduceIte])⟩
  | cons x r ih =>
    cases x with
    | false =>
      have ne : code (k := k) false ≠ code true := by
        intro e; have := congrArg decode e; simp at this
      exact ⟨_,.halt (by simp only [front,at_put,read_cons,ne,↓reduceIte])⟩
    | true =>
      obtain ⟨u,hu⟩ := ih (true::l)
      refine ⟨u,?_⟩
      apply Run.next (s := ()) (b := some true)
        (a := oneAct (view (put t () (zipT l (true::r)))) () (code true,2))
        (by simp only [front,at_put,read_cons,↓reduceIte])
      rw [one_tick,push]
      exact hu

lemma leading_easy (k : ℕ) : Easy k leading := by
  refine ⟨Unit,Unit,inferInstance,inferInstance,(),front k,_,Poly.len,fun x => ?_⟩
  obtain ⟨u,h⟩ := front_run (blank k Unit) [] x
  rw [zip_start,← init_eq] at h
  refine ⟨_,_,?_,h⟩
  clear h
  induction x with
  | nil => exact le_rfl
  | cons b x ih =>
    cases b <;> simp [leading] at *
    exact ih

lemma put_first (a b t : Tape k) : put (pair t b) true a = pair a b := by
  funext i; cases i <;> simp [put,pair]

lemma put_second (a b t : Tape k) : put (pair a t) false b = pair a b := by
  funext i; cases i <;> simp [put,pair]

lemma first_scan (t : Tape k) (l r : Bits) :
    Run (scan k true id) () (pair (zipT l r) t) r.length r
      (pair (zipT (r.reverse ++ l) []) t) := by
  have e := scan_run (pair t t) true id l r
  rw [put_first,put_first,List.map_id] at e
  exact e

lemma second_scan (t : Tape k) (r : Bits) :
    Run (scan k false id) () (pair t (word r)) r.length r
      (pair t (zipT r.reverse [])) := by
  have e := scan_run (pair t t) false id [] r
  rw [put_second,put_second,List.map_id,zip_start,List.append_nil] at e
  exact e

lemma append_bin (k : ℕ) : Binary k (fun a b => a ++ b) := by
  refine ⟨_,inferInstance,seqP (scan k true id) (scan k false id),fun a b => ?_⟩
  have h := first_scan (word (k := k) b) [] a
  rw [zip_start] at h
  refine ⟨_,_,?_,h.seq (second_scan _ b)⟩
  nlinarith

lemma Easy.append (h : Easy k f) (e : Easy k g) : Easy k (fun x => f x ++ g x) :=
  (append_bin k).apply h e

/- Move two heads together until one word runs out. We can either emit
   the visited part of the first word, or scan the rest afterwards. -/
def tandem (k : ℕ) (emit : Bool) : Prog k Bool Unit where
  start := ()
  step _ v := if v true = 0 ∨ v false = 0 then none
    else some ((),fun i => (v i,2),if emit then some (decode (v true)) else none)

lemma tandem_run (k : ℕ) (emit : Bool) (a b l r : Bits) :
    ∃ l' t n, n ≤ a.length ∧
      Run (tandem k emit) () (pair (zipT l a) (zipT r b)) n
        (if emit then a.take b.length else []) (pair (zipT l' (a.drop b.length)) t) := by
  induction a generalizing b l r with
  | nil =>
    simp only [List.take_nil,List.drop_nil,ite_self]
    exact ⟨l,_,0,le_rfl,.halt (by simp only [tandem,view,pair,↓reduceIte,read_nil,true_or])⟩
  | cons x a ih =>
    cases b with
    | nil =>
      simp only [List.length_nil,List.take_zero,List.drop_zero,ite_self]
      exact ⟨l,_,0,Nat.zero_le _,.halt (by simp only [tandem,view,pair,reduceCtorEq,↓reduceIte,read_nil,or_true])⟩
    | cons y b =>
      obtain ⟨l',t,n,hn,e⟩ := ih b (x::l) (y::r)
      let z : Bank k Bool := pair (zipT l (x::a)) (zipT r (y::b))
      let bit := if emit then some x else none
      have he : (tandem k emit).step () (view z) =
          some ((),fun i => (view z i,2),bit) := by
        simp only [tandem,view,z,pair,reduceCtorEq,↓reduceIte,read_cons,code_ne,false_or,decode_code,bit]
      have ht : tick z (fun i => (view z i,2)) = pair (zipT (x::l) a) (zipT (y::r) b) := by
        funext i; cases i <;> exact push _ _ _ _
      refine ⟨l',t,n+1,Nat.succ_le_succ hn,?_⟩
      rw [← ht] at e
      have g := Run.next he e
      cases emit <;> exact g

lemma take_bin (k : ℕ) : Binary k (fun a b => a.take b.length) := by
  refine ⟨_,inferInstance,tandem k true,fun a b => ?_⟩
  obtain ⟨l,t,n,hn,e⟩ := tandem_run k true a b [] []
  rw [zip_start,zip_start] at e
  refine ⟨_,_,?_,e⟩
  nlinarith

lemma drop_bin (k : ℕ) : Binary k (fun a b => a.drop b.length) := by
  refine ⟨_,inferInstance,seqP (tandem k false) (scan k true id),fun a b => ?_⟩
  obtain ⟨l,t,n,hn,e⟩ := tandem_run k false a b [] []
  rw [zip_start,zip_start] at e
  refine ⟨_,_,?_,e.seq (first_scan t l (a.drop b.length))⟩
  rw [List.length_drop]
  nlinarith [Nat.sub_le a.length b.length]

/- Unary multiplication. For every cell of the first word run a complete
   scan and rewind of the second word. -/
def loopP (p : Prog k Bool Q) : Prog k Bool (Option Q) where
  start := none
  step s v := match s with
    | none => if v true = 0 then none
      else some (some p.start,oneAct v true (v true,2),none)
    | some q => match p.step q v with
      | none => some (none,stay v,none)
      | some (q',a,b) => some (some q',a,b)

lemma Run.loop {p : Prog k Bool Q} {s t n w u m y v}
    (h : Run p s t n w u) (g : Run (loopP p) none u m y v) :
    Run (loopP p) (some s) t (m+1+n) (w ++ y) v := by
  induction h with
  | @halt _ t he =>
    apply Run.next (s := none) (a := stay (view t)) (b := none) (by simp [loopP,he])
    rw [idle]; exact g
  | @next _ _ s a b _ _ _ he _ ih =>
    rw [List.append_assoc]
    exact .next (s := some s) (a := a) (b := b) (by simp [loopP,he]) (ih g)

def copies : Bits → Bits → Bits
  | [], _ => []
  | _::a, b => b ++ copies a b

lemma copies_length (a b : Bits) : (copies a b).length = a.length * b.length := by
  induction a with
  | nil => simp [copies]
  | cons x a ih => simp [copies,ih,add_mul,add_comm]

lemma product_run (k : ℕ) (a b l : Bits) :
    ∃ t, Run (loopP (copyP k false)) none (pair (zipT l a) (word b))
      (a.length*(2*b.length+5)) (copies a b) t := by
  induction a generalizing l with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact ⟨_,.halt (by simp only [loopP,view,pair,↓reduceIte,read_nil])⟩
  | cons x a ih =>
    obtain ⟨t,e⟩ := ih (x::l)
    have h := copy_run (pair (zipT (k := k) (x::l) a) (word b)) false b
    rw [put_second] at h
    have g := h.loop e
    let z : Bank k Bool := pair (zipT l (x::a)) (word b)
    have ht : tick z (oneAct (view z) true (code x,2)) = pair (zipT (x::l) a) (word b) := by
      have step := one_tick z true (zipT l (x::a)) (code x,2)
      unfold z at *
      rw [put_first,push,put_first] at step
      exact step
    rw [← ht] at g
    refine ⟨t,?_⟩
    rw [List.length_cons,add_mul,one_mul,show
      a.length * (2*b.length+5) + (2*b.length+5) =
        a.length * (2*b.length+5) + 1 + (b.length+2+1+b.length) + 1 by omega]
    exact .next (s := some (copyP k false).start) (a := oneAct (view z) true (code x,2))
      (b := none) (by simp only [loopP,z,view,pair,↓reduceIte,read_cons,code_ne]) g

lemma copies_bin (k : ℕ) : Binary k copies := by
  refine ⟨_,inferInstance,loopP (copyP k false),fun a b => ?_⟩
  obtain ⟨t,e⟩ := product_run k a b []
  rw [zip_start] at e
  refine ⟨_,_,?_,e⟩
  nlinarith

lemma Easy.mul (h : Easy k f) (e : Easy k g) :
    Easy k (fun x => marks ((f x).length * (g x).length)) := by
  simpa only [copies_length] using ((copies_bin k).apply h e).unary

@[simp] lemma marks_len (n : ℕ) : (marks n).length = n := List.length_replicate ..

lemma fixed (k n : ℕ) : Easy k (fun _ => marks n) := by
  induction n with
  | zero =>
    have e := (drop_bin k).apply (identity k) (identity k)
    simpa [marks] using e
  | succ n ih =>
    simpa [marks,List.replicate_succ] using (bit_easy k true).append ih

lemma Easy.power (h : Easy k f) (d : ℕ) :
    Easy k (fun x => marks ((f x).length ^ d)) := by
  induction d with
  | zero => simpa using fixed k 1
  | succ d ih => simpa only [marks_len,pow_succ] using ih.mul h

lemma Easy.budgetWord (h : Easy k f) (a b : ℕ) :
    Easy k (fun x => marks (budget a b (f x).length)) := by
  simpa only [marks_len,List.length_append,List.length_cons,List.length_nil,budget]
    using (fixed k a).mul ((h.append (bit_easy k true)).power b)

lemma Easy.frame (h : Easy k f) : Easy k (fun x => pack [f x]) := by
  simpa [pack] using h.unary.append ((bit_easy k false).append h)

lemma Easy.packPair (h : Easy k f) (e : Easy k g) :
    Easy k (fun x => pack [f x,g x]) := by
  simpa [pack] using h.frame.append e.frame

/- Parsing is total. Only the values on well-formed pairs are prescribed. -/
def rest (x : Bits) := x.drop (pack [leading x]).length
def coins (x : Bits) := (rest x).drop ((leading (rest x)) ++ [false]).length

lemma coins_easy (k : ℕ) : Easy k coins := by
  have h : Easy k rest := (drop_bin k).apply (identity k) (leading_easy k).frame
  exact (drop_bin k).apply h (((leading_easy k).comp h).append (bit_easy k false))

lemma leading_marks (n : ℕ) (x : Bits) :
    leading (marks n ++ false :: x) = marks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show marks (n+1) = true :: marks n from List.replicate_succ ..]
    rw [List.cons_append,leading,ih]

lemma leading_pair (n : ℕ) (r : Bits) : leading (pack [marks n,r]) = marks n := by
  simp only [pack,List.flatMap_cons,List.flatMap_nil,marks_len,List.append_assoc,
    List.cons_append,leading_marks]

lemma coins_pair (n : ℕ) (r : Bits) : coins (pack [marks n,r]) = r := by
  have first : rest (pack [marks n,r]) = marks r.length ++ false :: r := by
    rw [rest, leading_pair, show pack [marks n,r] = pack [marks n] ++
      (marks r.length ++ false :: r) by simp [pack],List.drop_left]
  rw [coins,first,leading_marks]
  have e := @List.drop_left Bool (marks r.length ++ [false]) r
  rw [List.append_assoc,List.singleton_append] at e
  exact e

def firstInput (a b : ℕ) (x : Bits) :=
  pack [leading x,(coins x).take (budget a b (leading x).length)]

def middle (f : MapBits) (a b : ℕ) (x : Bits) :=
  pack [leading x,f (firstInput a b x)]

def combined (f g : MapBits) (a b c d : ℕ) (x : Bits) :=
  let w := middle f a b x
  let tail := (coins x).drop (budget a b (leading x).length)
  g (pack [w,tail.take (budget c d w.length)])

lemma combined_easy (hf : Easy k f) (hg : Easy k g) (a b c d : ℕ) :
    Easy k (combined f g a b c d) := by
  have hn := leading_easy k
  have hr := coins_easy k
  have hm := hn.budgetWord a b
  have h₁ : Easy k (firstInput a b) := by
    have h := hn.packPair ((take_bin k).apply hr hm)
    simp only [marks_len] at h
    exact h
  have hw : Easy k (middle f a b) := hn.packPair (hf.comp h₁)
  have ht := (drop_bin k).apply hr hm
  have hs := (take_bin k).apply ht (hw.budgetWord c d)
  simp only [marks_len] at hs
  exact hg.comp (hw.packPair hs)

end
end Framed

open Framed

theorem OMA.solution : OMA.R_tcs500_7455_verifiable_random_functions_from_one_way_R1.H3 := by
  intro f g hf hg a b c d
  obtain ⟨i,hi⟩ := of_fast hf
  obtain ⟨j,hj⟩ := of_fast hg
  have h := combined_easy (hi (max i j) (le_max_left _ _)) (hj _ (le_max_right _ _)) a b c d
  refine ⟨combined f g a b c d,h.fast,fun n r => ?_⟩
  simp only [combined,middle,firstInput,leading_pair,coins_pair,marks_len]
