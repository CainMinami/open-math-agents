import OMAReductions.R_tcs500_7455_verifiable_random_functions_from_one_way_R1
-- Credit: @Zac0dev

open OMA.S_tcs500_7455_verifiable_random_functions_from_one_way
open OMA.R_tcs500_7455_verifiable_random_functions_from_one_way_R1
open scoped Classical

namespace BoundedPlay
noncomputable section

/- Polynomial bounds with a common size parameter. -/
variable {U W X Y Z : Type}

def Bound (m f : U → ℕ) := ∃ c d, ∀ i, f i ≤ budget c d (m i)

namespace Bound
variable {m f g : U → ℕ}
lemma const (m : U → ℕ) (k : ℕ) : Bound m (fun _ => k) :=
  ⟨k,0,by simp [budget]⟩
lemma self (m : U → ℕ) : Bound m m := ⟨1,1,by simp [budget]⟩
lemma le (h : Bound m f) (e : ∀ i, g i ≤ f i) : Bound m g := by
  obtain ⟨c,d,H⟩ := h
  exact ⟨c,d,fun i => (e i).trans (H i)⟩
lemma add (h : Bound m f) (k : Bound m g) : Bound m (fun i => f i + g i) := by
  obtain ⟨a,b,H⟩ := h
  obtain ⟨c,d,K⟩ := k
  refine ⟨a+c,b+d,fun i => (Nat.add_le_add (H i) (K i)).trans ?_⟩
  unfold budget
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
lemma mul (h : Bound m f) (k : Bound m g) : Bound m (fun i => f i * g i) := by
  obtain ⟨a,b,H⟩ := h
  obtain ⟨c,d,K⟩ := k
  refine ⟨a*c,b+d,fun i => (Nat.mul_le_mul (H i) (K i)).trans ?_⟩
  unfold budget
  rw [pow_add, mul_mul_mul_comm]
lemma bd (h : Bound m f) (c d : ℕ) : Bound m (fun i => budget c d (f i)) := by
  induction d with
  | zero => simpa [budget] using const m c
  | succ d ih =>
    simpa only [budget,pow_succ,← mul_assoc] using ih.mul (h.add (const m 1))
lemma pull (h : Bound m f) (u : W → U) : Bound (m ∘ u) (f ∘ u) := by
  obtain ⟨c,d,H⟩ := h
  exact ⟨c,d,fun i => H (u i)⟩
end Bound

/- Banks of stacks. A product of banks can be operated in parallel. -/
inductive Edit (α : Type) where
  | stay
  | pop
  | push (x : α)

def changeStack {α : Type} (a : Edit α) (l : List α) :=
  match a with
  | .stay => l
  | .pop => l.tail
  | .push x => x :: l

class Bank (X : Type) where
  I : Type
  fin : Finite I
  V : Type
  A : Type
  see : X → V
  act : A → X → X
  idle : A
  skip : ∀ x, act idle x = x
  blank : X
  mem : X → I → List ℕ
  empty : ∀ i, mem blank i = []
  lim : ℕ
  small : ∀ x i n, n ∈ mem x i → n < lim
  read : (I → Option ℕ) → V
  look : ∀ x, read (fun i => (mem x i).head?) = see x
  op : A → I → Edit ℕ
  step : ∀ a x i, mem (act a x) i = changeStack (op a i) (mem x i)

open Bank
instance bankFin (X : Type) [Bank X] : Finite (I (X := X)) := Bank.fin

class Letter (α : Type) where
  code : α → ℕ
  inj : Function.Injective code
  size : ℕ
  lt : ∀ a, code a < size

instance : Letter Bool := ⟨Bool.toNat, by decide, 2, by decide⟩
instance (n : ℕ) : Letter (Fin n) := ⟨Fin.val, Fin.val_injective, n, Fin.isLt⟩

instance listBank {α : Type} [Letter α] : Bank (List α) where
  I := Unit
  fin := inferInstance
  V := Option α
  A := Edit α
  see := List.head?
  act := changeStack
  idle := .stay
  skip _ := rfl
  blank := []
  mem l _ := l.map Letter.code
  empty _ := rfl
  lim := Letter.size (α := α)
  small := by
    intro l _ n hn
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
    exact Letter.lt x
  read v := Function.invFun (Option.map (Letter.code (α := α))) (v ())
  look := by
    intro x
    rw [List.head?_map]
    apply Function.leftInverse_invFun
    intro a b h
    cases a <;> cases b <;> simp_all [Letter.inj.eq_iff]
  op a _ := match a with
    | .stay => .stay
    | .pop => .pop
    | .push x => .push (Letter.code x)
  step := by intro a l i; cases a <;> cases l <;> rfl

instance prodBank [Bank X] [Bank Y] : Bank (X × Y) where
  I := I (X := X) ⊕ I (X := Y)
  fin := inferInstance
  V := V (X := X) × V (X := Y)
  A := A (X := X) × A (X := Y)
  see x := (see x.1,see x.2)
  act a x := (act a.1 x.1,act a.2 x.2)
  idle := (idle,idle)
  skip := by simp [skip]
  blank := (blank,blank)
  mem x := Sum.elim (mem x.1) (mem x.2)
  empty := by rintro (i|i) <;> exact empty i
  lim := lim (X := X) + lim (X := Y)
  small := by
    rintro x (i|i) n hn
    · exact (small x.1 i n hn).trans_le (Nat.le_add_right ..)
    · exact (small x.2 i n hn).trans_le (Nat.le_add_left ..)
  read r := (read (r ∘ Sum.inl),read (r ∘ Sum.inr))
  look x := congrArg₂ Prod.mk (look x.1) (look x.2)
  op a := Sum.elim (op a.1) (op a.2)
  step := by
    rintro a x (i|i)
    · exact step a.1 x.1 i
    · exact step a.2 x.2 i

instance vecBank [Finite Y] [Bank X] : Bank (Y → X) where
  I := Y × I (X := X)
  fin := inferInstance
  V := Y → V (X := X)
  A := Y → A (X := X)
  see x i := see (x i)
  act a x i := act (a i) (x i)
  idle _ := idle
  skip x := funext fun i => skip (x i)
  blank _ := blank
  mem x i := mem (x i.1) i.2
  empty i := empty i.2
  lim := lim (X := X)
  small x i := small (x i.1) i.2
  read r i := read (fun j => r (i,j))
  look x := funext fun i => look (x i)
  op a i := op (a i.1) i.2
  step a x i := step (a i.1) (x i.1) i.2

variable [Bank X] [Bank Y] [Bank Z]
abbrev Obs (X : Type) [Bank X] := V (X := X)
abbrev Cmd (X : Type) [Bank X] := A (X := X)

structure Prog (X : Type) [Bank X] where
  Q : Type
  finite : Finite Q
  start : Q
  next : Q → Obs X → Option (Q × Cmd X)

instance (p : Prog X) : Finite p.Q := p.finite

inductive Run (p : Prog X) : p.Q → X → ℕ → X → Prop where
  | done {q x} (e : p.next q (see x) = none) (n) : Run p q x n x
  | more {q x q' a n y} (e : p.next q (see x) = some (q',a))
      (h : Run p q' (act a x) n y) : Run p q x (n+1) y

lemma Run.weaken {p : Prog X} {q x n y} (h : Run p q x n y) :
    ∀ {k}, n ≤ k → Run p q x k y := by
  induction h with
  | done e n => exact fun _ => .done e _
  | more e h ih =>
    rintro (_|k) hk
    · omega
    · exact .more e (ih (by omega))

structure Lens (X Y : Type) [Bank X] [Bank Y] where
  obs : Obs Y → Obs X
  cmd : Cmd X → Cmd Y
  put : X → Y
  peek : ∀ x, obs (see (put x)) = see x
  push : ∀ a x, act (cmd a) (put x) = put (act a x)

def liftP (p : Prog X) (r : Obs Y → Obs X) (w : Cmd X → Cmd Y) : Prog Y where
  Q := p.Q
  finite := inferInstance
  start := p.start
  next q v := (p.next q (r v)).map fun z => (z.1,w z.2)

lemma Run.lift {p : Prog X} {q x n y} (h : Run p q x n y) (l : Lens X Y) :
    Run (liftP p l.obs l.cmd) q (l.put x) n (l.put y) := by
  induction h with
  | done e n => exact .done (by simp [liftP,l.peek,e]) _
  | @more _ _ s a _ _ e h ih =>
    refine Run.more (p := liftP p l.obs l.cmd) (a := l.cmd a) (q' := s) ?_ ?_
    · simp [liftP,l.peek,e]
    · rw [l.push]; exact ih

def chain (p r : Prog X) : Prog X where
  Q := p.Q ⊕ r.Q
  finite := inferInstance
  start := .inl p.start
  next
    | .inl q, v => some (match p.next q v with
      | some (s,a) => (.inl s,a)
      | none => (.inr r.start,idle))
    | .inr q, v => (r.next q v).map fun z => (.inr z.1,z.2)

lemma Run.thenRun {p r : Prog X} {q x n y m z} (h : Run p q x n y)
    (k : Run r r.start y m z) : Run (chain p r) (Sum.inl q) x (m+1+n) z := by
  have aux {s x j} (w : Run r s x j z) : Run (chain p r) (Sum.inr s) x j z := by
    clear k
    induction w with
    | done e _ => exact .done (by simp [chain,e]) _
    | @more _ _ q' a _ _ e _ ih =>
      exact .more (q' := Sum.inr q') (a := a) (by simp [chain,e]) ih
  induction h with
  | done e n =>
    apply Run.weaken (n := m+1) _ (by omega)
    exact .more (q' := Sum.inr r.start) (a := idle) (by simp [chain,e]) (by rw [skip]; exact aux k)
  | @more _ _ s a _ _ e _ ih =>
    exact .more (q' := Sum.inl s) (a := a) (by simp [chain,e]) (ih k)

/- A subroutine may use any finite bank of private scratch stacks. -/
def Works (m : U → ℕ) (f g : U → X) :=
  ∃ (S : Type) (_ : Bank S) (p : Prog (X × S)) (t : U → ℕ), Bound m t ∧
    ∀ i, Run p p.start (f i,blank) (t i) (g i,blank)

def stopP (X : Type) [Bank X] : Prog X :=
  ⟨Unit,inferInstance,(),fun _ _ => none⟩

namespace Works
variable {m : U → ℕ} {f g h : U → X}
lemma raw (p : Prog X) {t : U → ℕ} (b : Bound m t) (e : ∀ i, Run p p.start (f i) (t i) (g i)) :
    Works m f g := by
  let l : Lens X (X × Bits) := ⟨Prod.fst,fun a => (a,idle),fun x => (x,[]),
    fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨Bits,inferInstance,liftP p l.obs l.cmd,t,b,fun i => (e i).lift l⟩
lemma refl (m : U → ℕ) (f : U → X) : Works m f f :=
  raw (stopP X) (.const m 0) fun _ => .done rfl _
lemma seq (a : Works m f g) (b : Works m g h) : Works m f h := by
  obtain ⟨S,s,p,t,bt,hp⟩ := a
  obtain ⟨T,r,q,u,bu,hq⟩ := b
  let l : Lens (X × S) (X × S × T) :=
    ⟨fun v => (v.1,v.2.1),fun a => (a.1,a.2,idle),fun x => (x.1,x.2,blank),
      fun _ => rfl,fun a x => by change (_,_,act idle (blank : T)) = _; rw [skip]; rfl⟩
  let k : Lens (X × T) (X × S × T) :=
    ⟨fun v => (v.1,v.2.2),fun a => (a.1,idle,a.2),fun x => (x.1,blank,x.2),
      fun _ => rfl,fun a x => by change (_,act idle (blank : S),_) = _; rw [skip]; rfl⟩
  exact ⟨S × T,inferInstance,chain (liftP p l.obs l.cmd) (liftP q k.obs k.cmd),_,
    (bu.add (.const m 1)).add bt,fun i => ((hp i).lift l).thenRun ((hq i).lift k)⟩
lemma pull (a : Works m f g) (v : W → U) {n : W → ℕ} (b : Bound n (m ∘ v)) :
    Works n (f ∘ v) (g ∘ v) := by
  obtain ⟨S,s,p,t,⟨c,d,bt⟩,hp⟩ := a
  exact ⟨S,s,p,t ∘ v,(b.bd c d).le fun i => bt (v i),fun i => hp (v i)⟩
lemma frame (a : Works m f g) (r : Obs Y → Obs X) (w : Cmd X → Cmd Y)
    (j : U → X → Y) (e : ∀ i x, r (see (j i x)) = see x)
    (d : ∀ i u x, act (w u) (j i x) = j i (act u x)) :
    Works m (fun i => j i (f i)) (fun i => j i (g i)) := by
  obtain ⟨S,s,p,t,bt,hp⟩ := a
  let l (i : U) : Lens (X × S) (Y × S) :=
    ⟨fun v => (r v.1,v.2),fun u => (w u.1,u.2),fun x => (j i x.1,x.2),
      fun x => congrArg (fun z => (z,see x.2)) (e i x.1),
      fun u x => congrArg (fun z => (z,act u.2 x.2)) (d i u.1 x.1)⟩
  exact ⟨S,s,liftP p (fun v => (r v.1,v.2)) (fun u => (w u.1,u.2)),t,bt,
    fun i => (hp i).lift (l i)⟩
end Works

def cycling (p : Prog X) (test : Obs X → Bool) : Prog X where
  Q := Option p.Q
  finite := inferInstance
  start := none
  next
    | none, v => if test v then some (some p.start,idle) else none
    | some s,v => some (match p.next s v with
      | none => (none,idle)
      | some (q,a) => (some q,a))

lemma cycleStep {p : Prog X} {test : Obs X → Bool} {x y z : X} {n j : ℕ}
    (a : test (see x) = true) (b : Run p p.start x n y)
    (c : Run (cycling p test) none y j z) :
    Run (cycling p test) none x (j+1+n+1) z := by
  refine .more (q' := some p.start) (a := idle) (by simp [cycling,a]) ?_
  rw [skip]
  clear a
  generalize p.start = q at b ⊢
  induction b with
  | done e k =>
    apply Run.weaken (n := j+1) _ (by omega)
    exact .more (q' := none) (a := idle) (by simp [cycling,e]) (by rw [skip]; exact c)
  | @more _ _ s a _ _ e _ ih =>
    exact .more (q' := some s) (a := a) (by simp [cycling,e]) (ih c)

abbrev Tick (l : U → ℕ) := Σ i, Fin (l i)

namespace Works
variable {m : U → ℕ} {f g : U → X}
lemma loop {l : U → ℕ} (hl : Bound m l) (s : U → ℕ → X) (test : Obs X → Bool)
    (on : ∀ i k, k < l i → test (see (s i k)) = true)
    (off : ∀ i, test (see (s i (l i))) = false)
    (body : Works (fun j : Tick l => m j.1) (fun j => s j.1 j.2.val)
      (fun j => s j.1 (j.2.val + 1))) :
    Works m (fun i => s i 0) (fun i => s i (l i)) := by
  obtain ⟨S,r,p,t,⟨c,d,bt⟩,hp⟩ := body
  let a i := budget c d (m i)
  have ba : Bound m a := (Bound.self m).bd c d
  let v : Obs (X × S) → Bool := fun x => test x.1
  refine ⟨S,r,cycling p v,_,hl.mul (ba.add (.const m 2)),?_⟩
  intro i
  suffices ∀ k j, k+j = l i → Run (cycling p v) none (s i k,blank)
      (j * (a i + 2)) (s i (l i),blank) from this 0 _ (zero_add _)
  intro k j
  induction j generalizing k with
  | zero =>
    intro e
    simp only [Nat.add_zero] at e
    rw [e]
    exact .done (by change (if test (see (s i (l i))) then _ else _) = _; rw [off]; rfl) _
  | succ j ih =>
    intro e
    have h : k < l i := by omega
    let u : Tick l := ⟨i,k,h⟩
    have w := (hp u).weaken (show t u ≤ a i from bt u)
    rw [Nat.succ_mul, show j*(a i+2)+(a i+2) = j*(a i+2)+1+a i+1 by omega]
    exact cycleStep (test := v) (on i k h) w (ih (k+1) (by omega))

lemma left (b : Works m f g) (y : U → Y) :
    Works m (fun i => (f i,y i)) (fun i => (g i,y i)) :=
  b.frame Prod.fst (fun a => (a,idle)) (fun i x => (x,y i)) (fun _ _ => rfl)
    fun i a x => congrArg (Prod.mk (act a x)) (skip (y i))
lemma right (b : Works m f g) (y : U → Y) :
    Works m (fun i => (y i,f i)) (fun i => (y i,g i)) :=
  b.frame Prod.snd (fun a => (idle,a)) (fun i x => (y i,x)) (fun _ _ => rfl)
    fun i a x => congrArg (fun z => (z,act a x)) (skip (y i))
lemma perm (b : Works m f g) (j : X → Y) (r : Obs Y → Obs X) (w : Cmd X → Cmd Y)
    (e : ∀ x, r (see (j x)) = see x := by intros; rfl)
    (d : ∀ u x, act (w u) (j x) = j (act u x) := by intros; rfl) :
    Works m (fun i => j (f i)) (fun i => j (g i)) :=
  b.frame r w (fun _ => j) (fun _ => e) (fun _ => d)
lemma hide {y z : U → X}
    (b : Works m (fun i => (y i,(blank : Y))) (fun i => (z i,blank))) :
    Works m y z := by
  obtain ⟨S,r,p,t,bt,hp⟩ := b
  let l : Lens ((X × Y) × S) (X × Y × S) :=
    ⟨fun v => ((v.1,v.2.1),v.2.2),fun a => (a.1.1,a.1.2,a.2),
      fun x => (x.1.1,x.1.2,x.2),fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨Y × S,inferInstance,liftP p l.obs l.cmd,t,bt,fun i => (hp i).lift l⟩
lemma one (a : Obs X → Cmd X) (e : ∀ i, act (a (see (f i))) (f i) = g i) :
    Works m f g := by
  let p : Prog X := ⟨Bool,inferInstance,true,fun b v => if b then some (false,a v) else none⟩
  apply raw p (.const m 1)
  intro i
  rw [← e i]
  exact .more (q' := false) (a := a (see (f i))) rfl (.done rfl 0)
end Works

/- Compilation of stack programs. The position of each head is the top
   of its stack. Cells to the left of the head need no invariant. -/
abbrev Sym (a : ℕ) := Fin (a+3)
abbrev Motor (J Q : Type) (a : ℕ) :=
  Q → (J → Sym a) → Option (Q × (J → Sym a × Fin 3) × Option Bool)

variable {J Q : Type} {a : ℕ}
def advance (p : J → ℤ) (w : J → Sym a × Fin 3) :=
  fun i => p i + ((w i).2.val : ℤ) - 1
def write (p : J → ℤ) (r : J → ℤ → Sym a) (w : J → Sym a × Fin 3) :=
  fun i j => if j = p i then (w i).1 else r i j

inductive Ends (d : Motor J Q a) :
    Q → (J → ℤ) → (J → ℤ → Sym a) → Bits → ℕ → Bits → Prop where
  | halt {q p r o} (e : d q (fun i => r i (p i)) = none) (n) :
      Ends d q p r o (n+1) o
  | move {q p r o s w b n z} (e : d q (fun i => r i (p i)) = some (s,w,b))
      (h : Ends d s (advance p w) (write p r w) (o ++ b.toList) n z) :
      Ends d q p r o (n+1) z

lemma number [Finite J] (x : J) : ∃ n, ∃ e : Fin (n+1) ≃ J, e 0 = x := by
  let _ := Fintype.ofFinite J
  have : Nonempty J := ⟨x⟩
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  let e := (Fintype.equivFinOfCardEq h).symm
  exact ⟨n,e.trans (Equiv.swap (e 0) x),Equiv.swap_apply_left _ _⟩

variable {t qn : ℕ}
abbrev device (d : Motor J Q a) (e : Fin (t+1) ≃ J) (f : Fin (qn+1) ≃ Q) : Device where
  q := qn
  t := t
  a := a
  transition q v := (d (f q) (v ∘ e.symm)).map fun z =>
    (f.symm z.1,z.2.1 ∘ e,z.2.2)

lemma Ends.correct {d : Motor J Q a} (e : Fin (t+1) ≃ J) (f : Fin (qn+1) ≃ Q)
    {q p r o n z} (h : Ends d q p r o n z) :
    compute (device d e f) n (f.symm q) (p ∘ e) (r ∘ e) o = some z := by
  induction h with
  | halt E n => simp [compute,device,E,Function.comp_def]
  | @move q p r o s w b n z E h ih =>
    simp only [compute,Function.comp_def,Equiv.apply_symm_apply,E,Option.map_some]
    exact ih

def digit (a : ℕ) (v : Option ℕ) : Sym a :=
  match v with
  | none => 0
  | some n => ⟨(n+1) % (a+3),Nat.mod_lt _ (by omega)⟩
def undigit (v : Sym a) : Option ℕ := if v.val = 0 then none else some (v.val-1)
lemma undigit_ok {n : ℕ} (h : n < a) : undigit (digit a (some n)) = some n := by
  simp [digit,undigit,Nat.mod_eq_of_lt (show n+1 < a+3 by omega)]

def Fits (p : ℤ) (r : ℤ → Sym a) (l : List ℕ) :=
  ∀ k : ℕ, r (p+k) = digit a l[k]?
lemma Fits.top {p : ℤ} {r : ℤ → Sym a} {l} (h : Fits p r l) :
    r p = digit a l.head? := by simpa [List.head?_eq_getElem?] using h 0

def shift (v : Sym a) : Edit ℕ → Fin 3
  | .stay => 1
  | .pop => if v = 0 then 1 else 2
  | .push _ => 0
def pending (a : ℕ) : Edit ℕ → Option (Sym a)
  | .push n => some (digit a (some n))
  | _ => none

lemma Fits.edit {p : ℤ} {r : ℤ → Sym a} {l} (h : Fits p r l)
    (hl : ∀ n ∈ l, n < a) (u : Edit ℕ) :
    let p' := p + ((shift (r p) u).val : ℤ) - 1
    Fits p' (fun j => if j = p' then (pending a u).getD (r p') else r j)
      (changeStack u l) := by
  have same (q : ℤ) : (fun j => if j = q then r q else r j) = r := by
    funext j; split <;> simp_all
  cases u with
  | stay => simpa [shift,pending,changeStack,same] using h
  | pop =>
    cases l with
    | nil =>
      have e : r p = 0 := h.top
      have E : shift (r p) .pop = 1 := by simp [shift,e]
      simpa [E,pending,changeStack,same] using h
    | cons x l =>
      have ne : r p ≠ 0 := by
        have E : undigit (r p) = some x := h.top ▸ undigit_ok (hl x (by simp))
        intro H; rw [H] at E; contradiction
      simp only [shift,if_neg ne,pending,Option.getD_none,same,changeStack,List.tail_cons]
      intro k
      convert h (k+1) using 1
      · congr 1; simp; ring
      · simp
  | push x =>
    intro p' k
    cases k with
    | zero => simp [changeStack,pending]
    | succ k =>
      have e : p' + ((k+1 : ℕ) : ℤ) = p + k := by simp [p',shift]
      dsimp only
      rw [if_neg (show p' + ((k+1 : ℕ) : ℤ) ≠ p' by omega), e]
      exact h k

abbrev Ix (X : Type) [Bank X] := I (X := X)
abbrev cap (X : Type) [Bank X] := lim (X := X)
abbrev Control (X Q : Type) [Bank X] := Q × Option (Ix X → Option (Sym (cap X)))
abbrev Rule (X Q : Type) [Bank X] := Q → Obs X → Option (Q × Cmd X × Option Bool)
def motor (d : Rule X Q) : Motor (Ix X) (Control X Q) (cap X) :=
  fun z v => match z.2 with
    | some u => some ((z.1,none),fun i => ((u i).getD (v i),1),none)
    | none => (d z.1 (read (undigit ∘ v))).map fun y =>
        ((y.1,some fun i => pending _ (op y.2.1 i)),
          fun i => (v i,shift (v i) (op y.2.1 i)),y.2.2)

def Rep (x : X) (p : Ix X → ℤ) (r : Ix X → ℤ → Sym (cap X)) :=
  ∀ i, Fits (p i) (r i) (mem x i)
lemma Rep.peek {x : X} {p r} (h : Rep x p r) :
    read (X := X) (undigit ∘ (fun i => r i (p i))) = see x := by
  rw [← look x]
  congr 1
  funext i
  simp only [Function.comp_apply,(h i).top]
  cases e : mem x i with
  | nil => rfl
  | cons n l => exact undigit_ok (small x i n (by simp [e]))

inductive Finish (d : Rule X Q) : Q → X → Bits → ℕ → Bits → Prop where
  | halt {q x o} (e : d q (see x) = none) (n) : Finish d q x o (n+1) o
  | move {q x o s u b n z} (e : d q (see x) = some (s,u,b))
      (h : Finish d s (act u x) (o ++ b.toList) n z) :
      Finish d q x o (n+2) z

lemma Finish.correct {d : Rule X Q} {q x o n z} (h : Finish d q x o n z)
    {p r} (hr : Rep x p r) : Ends (motor d) (q,none) p r o n z := by
  induction h generalizing p r with
  | halt e n => exact .halt (by simp only [motor,hr.peek,e,Option.map_none]) _
  | @move q x o s u b n z e h ih =>
    let w : Ix X → Sym (cap X) × Fin 3 := fun i => (r i (p i),shift (r i (p i)) (op u i))
    let v := fun i => pending (cap X) (op u i)
    refine .move (s := (s,some v)) (w := w) (b := b) (by simp only [motor,hr.peek,e]; rfl) ?_
    have same : write p r w = r := by
      funext i j
      simp [write,w]
      intro e; rw [e]
    rw [same]
    let p' := advance p w
    let w' : Ix X → Sym (cap X) × Fin 3 := fun i => ((v i).getD (r i (p' i)),1)
    refine .move (s := (s,none)) (w := w') (b := none) rfl ?_
    have ep : advance p' w' = p' := by funext i; simp [advance,w']
    change Ends _ _ (advance p' w') (write p' r w') ((o ++ b.toList) ++ []) _ _
    rw [ep,List.append_nil]
    apply ih
    intro i
    rw [step]
    exact (hr i).edit (small x i) (op u i)

def emitRule (p : Prog (Bits × X)) : Rule (Bits × X) (Option p.Q)
  | some q, v => some (match p.next q v with
    | none => (none,idle,none)
    | some (s,u) => (some s,u,none))
  | none,v => (show Option Bool from v.1).map fun b => (none,(Edit.pop,idle),some b)

lemma emitEnd (p : Prog (Bits × X)) (x : X) (y o : Bits) (n : ℕ) :
    Finish (emitRule p) none (y,x) o (n+1+2*y.length) (o ++ y) := by
  induction y generalizing o with
  | nil => rw [List.append_nil]; exact .halt rfl n
  | cons b y ih =>
    rw [List.length_cons,mul_add,mul_one,← Nat.add_assoc]
    refine .move (s := none) (u := (Edit.pop,idle)) (b := some b) rfl ?_
    change Finish _ _ (y,act idle x) (o ++ [b]) _ _
    rw [skip,← List.singleton_append (x := b) (l := y),← List.append_assoc]
    exact ih _

lemma emitRun (p : Prog (Bits × X)) {q x n y} (h : Run p q x n y) (k : ℕ) :
    Finish (emitRule p) (some q) x [] (k+3+2*y.1.length+2*n) y.1 := by
  induction h with
  | @done q x e n =>
    rw [show k+3+2*x.1.length+2*n = (k+2*n+1+2*x.1.length)+2 by omega]
    refine .move (s := none) (u := idle) (b := none) (by simp [emitRule,e]) ?_
    rw [skip]
    exact emitEnd p x.2 x.1 [] (k+2*n)
  | @more q x s a n y e h ih =>
    rw [mul_add 2 n,mul_one,← Nat.add_assoc]
    exact .move (s := some s) (u := a) (b := none) (by simp [emitRule,e]) ih

lemma implement {f : MapBits} (b : Bound List.length (fun x => (f x).length))
    (h : Works List.length (fun x : Bits => ([],x) : Bits → Bits × Bits)
      (fun x => (f x,[]))) : fast f := by
  obtain ⟨S,r,p,t,bt,hp⟩ := h
  let l : Lens ((Bits × Bits) × S) (Bits × Bits × S) :=
    ⟨fun v => ((v.1,v.2.1),v.2.2),fun a => (a.1.1,a.1.2,a.2),
      fun x => (x.1.1,x.1.2,x.2),fun _ => rfl,fun _ _ => rfl⟩
  let g := liftP p l.obs l.cmd
  let d := motor (emitRule g)
  let j : Ix (Bits × Bits × S) := Sum.inr (Sum.inl ())
  let q : Control (Bits × Bits × S) (Option g.Q) := (some g.start,none)
  obtain ⟨nt,E,hE⟩ := number j
  obtain ⟨nq,F,hF⟩ := number q
  obtain ⟨c,k,hk⟩ := ((Bound.const List.length 3).add ((Bound.const _ 2).mul b)).add
    ((Bound.const _ 2).mul bt)
  refine ⟨device d E F,c,k,?_⟩
  intro x
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (hk x)
  let z : Bits × Bits × S := ([],x,blank)
  let R := fun (i : Ix (Bits × Bits × S)) (p : ℤ) =>
    if 0 ≤ p then digit (cap (Bits × Bits × S)) (mem z i)[p.toNat]? else 0
  have hr : Rep z (fun _ => 0) R := by intro i u; simp [R]
  have H := ((emitRun g ((hp x).lift l) m).correct hr).correct E F
  have hq : F.symm (some g.start,none) = 0 := F.symm_apply_eq.mpr hF.symm
  change compute (device d E F) _ (F.symm (some g.start,none)) (fun _ => 0)
    (R ∘ E) [] = some (f x) at H
  dsimp only at hm
  have len : budget c k x.length = m+3+2*(f x).length+2*t x := by omega
  rw [hq,← len] at H
  refine Eq.trans ?_ H
  congr 1
  funext i u
  conv_rhs => change R (E i) u
  by_cases hi : i = 0
  · subst i
    conv_rhs => change R (E (0 : Fin (nt+1))) u
    rw [hE]
    simp only [true_and,R]
    split
    · change _ = digit _ (x.map Letter.code)[u.toNat]?
      rw [List.getElem?_map]
      cases x[u.toNat]? with
      | none => rfl
      | some v =>
        cases v
        · exact (show (1 : Sym (cap (Bits × Bits × S))) = digit _ (some 0) by
            apply Fin.ext; simp [digit,Nat.mod_eq_of_lt])
        · exact (show (2 : Sym (cap (Bits × Bits × S))) = digit _ (some 1) by
            apply Fin.ext; simp [digit,Nat.mod_eq_of_lt])
    · rfl
  · have ne : E i ≠ j := by rw [← hE]; exact E.injective.ne hi
    have em : mem z (E i) = [] := by
      generalize E i = a at *
      rcases a with a|(_|a)
      · rfl
      · exact (ne rfl).elim
      · exact empty a
    simp [hi,R,em,digit]

/- Conversely, a given device may be used as a subroutine. Its tapes are
   pairs of stacks, with the current cell on the right stack. -/
abbrev Tape (a : ℕ) := List (Sym a) × List (Sym a)
def atCell (l : List (Sym a)) (n : ℕ) := l[n]?.getD 0
def front (l : List (Sym a)) := l.head?.getD 0
lemma front_eq (l : List (Sym a)) : front l = atCell l 0 := by cases l <;> rfl
lemma tail_eq (l : List (Sym a)) (k : ℕ) : atCell l.tail k = atCell l (k+1) := by
  cases l <;> simp [atCell]

def Models (t : Tape a) (p : ℤ) (r : ℤ → Sym a) :=
  (∀ k : ℕ, atCell t.1 k = r (p-1-k)) ∧ (∀ k : ℕ, atCell t.2 k = r (p+k))

def updateTape (t : Tape a) (w : Sym a × Fin 3) : Tape a :=
  if w.2 = 0 then (t.1.tail,front t.1 :: w.1 :: t.2.tail)
  else if w.2 = 1 then (t.1,w.1 :: t.2.tail)
  else (w.1 :: t.1,t.2.tail)

lemma Models.update {t : Tape a} {p r} (h : Models t p r) (w : Sym a × Fin 3) :
    Models (updateTape t w) (p+w.2.val-1) (fun j => if j = p then w.1 else r j) := by
  rcases w with ⟨v,d⟩
  fin_cases d
  · constructor
    · intro k
      change atCell t.1.tail k = _
      rw [tail_eq,h.1]; simp; ring_nf; rw [if_neg (by omega)]
    · intro k
      change atCell (front t.1 :: v :: t.2.tail) k = _
      match k with
      | 0 => simp [atCell,front,List.head?_eq_getElem?]; exact h.1 0 |>.trans (by simp)
      | 1 => simp [atCell]
      | k+2 =>
        change atCell t.2.tail k = _
        rw [tail_eq,h.2]; simp; rw [if_neg (by omega)]; congr 1; omega
  · constructor
    · intro k
      change atCell t.1 k = _
      rw [h.1]; simp; omega
    · intro k
      change atCell (v :: t.2.tail) k = _
      cases k with
      | zero => simp [atCell]
      | succ k =>
        change atCell t.2.tail k = _
        rw [tail_eq,h.2]; simp; omega
  · constructor
    · intro k
      change atCell (v :: t.1) k = _
      cases k with
      | zero => simp [atCell]; ring_nf; simp
      | succ k =>
        change atCell t.1 k = _
        rw [h.1]; simp; rw [if_neg (by omega)]; congr 1; omega
    · intro k
      change atCell t.2.tail k = _
      rw [tail_eq,h.2]; simp; rw [if_neg (by omega)]; congr 1; omega

def remCmd (w : Sym a × Fin 3) : Cmd (Tape a) :=
  (if w.2 = 0 then Edit.pop else Edit.stay,Edit.pop)
def putCmd (w : Sym a × Fin 3) : Cmd (Tape a) :=
  if w.2 = 2 then (Edit.push w.1,Edit.stay) else (Edit.stay,Edit.push w.1)
def fixCmd (w : Sym a × Fin 3) (c : Sym a) : Cmd (Tape a) :=
  (Edit.stay,if w.2 = 0 then Edit.push c else Edit.stay)
lemma tape_eq (t : Tape a) (w : Sym a × Fin 3) :
    act (fixCmd w (front t.1)) (act (putCmd w) (act (remCmd w) t)) = updateTape t w := by
  rcases w with ⟨v,d⟩; fin_cases d <;> rfl

variable (D : Device)
abbrev Tapes := Fin (D.t+1) → Tape D.a
abbrev Job := Fin (D.q+1) × (Fin (D.t+1) → Sym D.a × Fin 3) × (Fin (D.t+1) → Sym D.a)
abbrev Stage := Option (Fin (D.q+1)) ⊕ Bool × Job D
abbrev Box := Bits × Tapes D

def simulate : Prog (Box D) where
  Q := Stage D
  finite := inferInstance
  start := .inl (some 0)
  next
    | .inl none, v =>
      if v.2 = see (blank : Tapes D) then none
      else some (.inl none,(Edit.stay,fun _ => (Edit.pop,Edit.pop)))
    | .inl (some q),v =>
      match D.transition q (fun i => ((v.2 i).2 : Option (Sym D.a)).getD 0) with
      | none => some (.inl none,idle)
      | some (s,w,b) =>
        some (.inr (false,s,w,fun i => ((v.2 i).1 : Option (Sym D.a)).getD 0),
          (match b with | none => Edit.stay | some u => Edit.push u,fun i => remCmd (w i)))
    | .inr (false,j),_ => some (.inr (true,j),(Edit.stay,fun i => putCmd (j.2.1 i)))
    | .inr (true,j),_ =>
      some (.inl (some j.1),(Edit.stay,fun i => fixCmd (j.2.1 i) (j.2.2 i)))

def Short (l : Tapes D) (k : ℕ) :=
  ∀ i, (l i).1.length ≤ k ∧ (l i).2.length ≤ k

lemma clean (o : Bits) (k : ℕ) (l : Tapes D) (h : Short D l k) :
    Run (simulate D) (Sum.inl none) (o,l) k (o,blank) := by
  induction k generalizing l with
  | zero =>
    have e : l = blank := by
      funext i
      have s := h i
      simp only [Nat.le_zero,List.length_eq_zero_iff] at s
      exact Prod.ext s.1 s.2
    subst l
    exact .done (by simp [simulate]; rfl) _
  | succ k ih =>
    by_cases e : see l = see (blank : Tapes D)
    · have d : l = blank := by
        funext i
        have E : ((l i).1.head?,(l i).2.head?) = (none,none) := congrFun e i
        simp at E
        exact Prod.ext E.1 E.2
      subst l
      exact .done (by simp [simulate]; rfl) _
    · refine Run.more (p := simulate D) (q' := Sum.inl none)
        (a := (Edit.stay,fun _ => (Edit.pop,Edit.pop))) ?_ ?_
      · change (if see l = see (blank : Tapes D) then _ else _) = _
        exact if_neg e
      · apply ih (fun i => ((l i).1.tail,(l i).2.tail))
        intro i
        have s := h i
        simp only [List.length_tail]
        omega

set_option maxHeartbeats 1500000 in
lemma simulateRun {n q p r o z} (h : compute D n q p r o = some z)
    (k : ℕ) (l : Tapes D) (hl : Short D l k)
    (hr : ∀ i, Models (l i) (p i) (r i)) :
    z.length ≤ o.length + n ∧
    Run (simulate D) (Sum.inl (some q)) (o.reverse,l) (k+5*n) (z.reverse,blank) := by
  induction n generalizing q p r o k l with
  | zero => simp [compute] at h
  | succ n ih =>
    have obs : (fun i => (((see (o.reverse,l)).2 i).2 : Option (Sym D.a)).getD 0) =
        fun i => r i (p i) := by
      funext i
      change front (l i).2 = _
      rw [front_eq,(hr i).2]; simp
    simp only [compute] at h
    split at h
    · rename_i e
      cases h
      refine ⟨by omega,Run.weaken (n := k+1) ?_ (by omega)⟩
      refine Run.more (p := simulate D) (q' := Sum.inl none) (a := idle) ?_ ?_
      · simp only [simulate,obs,e]
      · rw [skip]; exact clean D _ _ _ hl
    · rename_i s w b e
      let l' := fun i => updateTape (l i) (w i)
      have hl' : Short D l' (k+2) := by
        intro i
        have v := hl i
        simp only [l',updateTape]
        split_ifs <;> simp only [List.length_cons,List.length_tail] <;> omega
      obtain ⟨sz,run⟩ := ih h (k+2) l' hl' (fun i => (hr i).update (w i))
      constructor
      · rw [List.length_append] at sz
        cases b <;> simp at sz <;> omega
      rw [show k+5*(n+1) = k+2+5*n+1+1+1 by omega]
      let j : Job D := (s,w,fun i => front (l i).1)
      let a : Edit Bool := match b with | none => .stay | some v => .push v
      refine Run.more (p := simulate D) (q' := Sum.inr (false,j)) (a := (a,fun i => remCmd (w i))) ?_ ?_
      · simp only [simulate,obs,e]
        cases b <;> rfl
      refine Run.more (p := simulate D) (q' := Sum.inr (true,j))
        (a := (Edit.stay,fun i => putCmd (w i))) rfl ?_
      refine Run.more (p := simulate D) (q' := Sum.inl (some s))
        (a := (Edit.stay,fun i => fixCmd (w i) (front (l i).1))) rfl ?_
      have el : (fun i => act (fixCmd (w i) (front (l i).1))
          (act (putCmd (w i)) (act (remCmd (w i)) (l i)))) = l' :=
        funext fun i => tape_eq _ _
      rw [← el,List.reverse_append] at run
      cases b <;> exact run

def symbols (b : Bool) : Sym D.a := if b then 2 else 1
def loaded (w : Bits) : Tapes D :=
  fun i => ([],if i = 0 then w.map (symbols D) else [])

lemma loadRun (w : Bits) (n : ℕ) (z : Bits)
    (h : let r : Fin (D.t+1) → ℤ → Sym D.a := fun i j =>
           if i = 0 ∧ 0 ≤ j then
             match w[j.toNat]? with
             | some true => 2
             | some false => 1
             | none => 0
           else 0
         compute D n 0 (fun _ => 0) r [] = some z) :
    z.length ≤ n ∧ Run (simulate D) (simulate D).start ([],loaded D w)
      (w.length+5*n) (z.reverse,blank) := by
  dsimp only at h
  have hs : Short D (loaded D w) w.length := by
    intro i; simp [loaded]; split <;> simp
  have H := simulateRun D h _ _ hs
  rw [List.length_nil,zero_add] at H
  apply H
  intro i
  constructor
  · intro k; simp [loaded,atCell]; intro _; omega
  · intro k
    by_cases e : i = 0
    · simp [loaded,atCell,e]
      cases w[k]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [loaded,atCell,e]

/- Streaming operations on words. -/
def drain (a : Bool → Obs X → Cmd X) : Prog (Bits × X) where
  Q := Unit
  finite := inferInstance
  start := ()
  next _ v := (v.1 : Option Bool).map fun b => ((),Edit.pop,a b v.2)

lemma drainRun (a : Bool → Obs X → Cmd X) (f : Bits → X → X)
    (e : ∀ x, f [] x = x) (d : ∀ b l x, f (b::l) x = f l (act (a b (see x)) x))
    (l : Bits) (x : X) :
    Run (drain a) () (l,x) l.length ([],f l x) := by
  induction l generalizing x with
  | nil => rw [e]; exact .done rfl _
  | cons b l ih =>
    rw [d]
    exact Run.more (p := drain a) (q' := ()) (a := (Edit.pop,a b (see x))) rfl (ih _)

variable {m : U → ℕ} {x : U → X} {y : U → Y} {z : U → Z} {f g : U → Bits}
abbrev Size (m : U → ℕ) (f : U → Bits) := Bound m (fun i => (f i).length)
lemma stream (h : Size m f) (x : U → X) (a : Bool → Obs X → Cmd X) (F : Bits → X → X)
    (e : ∀ u, F [] u = u) (d : ∀ b l u, F (b::l) u = F l (act (a b (see u)) u)) :
    Works m (fun i => (f i,x i)) (fun i => ([],F (f i) (x i))) :=
  Works.raw (drain a) h fun i => drainRun a F e d (f i) (x i)

lemma revPush (h : Size m f) (g : U → Bits) :
    Works m (fun i => (f i,g i)) (fun i => ([],(f i).reverse ++ g i)) :=
  stream h g (fun b _ => Edit.push b) (fun l u => l.reverse ++ u)
    (fun _ => rfl) (by intros; simp; rfl)

lemma revMove (h : Size m f) :
    Works m (fun i => (f i,([] : Bits))) (fun i => ([],(f i).reverse)) := by
  simpa only [List.append_nil] using revPush h (fun _ => [])

lemma discard (h : Size m f) : Works m f (fun _ => ([] : Bits)) :=
  Works.hide (Y := Bits) (stream h (fun _ => ([] : Bits)) (fun _ _ => Edit.stay)
    (fun _ u => u) (fun _ => rfl) (fun _ _ _ => rfl))

lemma revSize (h : Size m f) : Size m (fun i => (f i).reverse) :=
  h.le fun _ => by simp

lemma duplicate (h : Size m f) :
    Works m (fun i => (f i,([] : Bits))) (fun i => (f i,f i)) := by
  have r := (revMove h).left (fun _ => ([] : Bits))
  have s := stream (revSize h) (fun _ => (([] : Bits),([] : Bits)))
    (fun b _ => (Edit.push b,Edit.push b))
    (fun l u => (l.reverse ++ u.1,l.reverse ++ u.2))
    (by intros; rfl) (by intros; simp; exact ⟨rfl,rfl⟩)
  have t := s.perm (fun v => ((v.2.1,v.1),v.2.2))
    (fun v => (v.1.2,v.1.1,v.2)) (fun a => ((a.2.1,a.1),a.2.2))
  simp only [List.reverse_reverse,List.append_nil] at t
  exact Works.hide (Y := Bits) ((r.seq t).perm (fun v => ((v.1.1,v.2),v.1.2))
    (fun v => ((v.1.1,v.2),v.1.2)) (fun a => ((a.1.1,a.2),a.1.2)))

def Makes (m : U → ℕ) (x : U → X) (y : U → Y) :=
  Works m (fun i => (x i,(blank : Y))) (fun i => (x i,y i))

structure Expr (m : U → ℕ) (x : U → X) (f : U → Bits) : Prop where
  size : Size m f
  make : Makes m x f

lemma Makes.pair (b : Makes m x y) (c : Makes m x z) : Makes m x (fun i => (y i,z i)) := by
  unfold Makes at *
  have a := (b.left (fun _ => (blank : Z))).perm (fun v => (v.1.1,v.1.2,v.2))
    (fun v => ((v.1,v.2.1),v.2.2)) (fun u => (u.1.1,u.1.2,u.2))
  have d := (c.left y).perm (fun v => (v.1.1,v.2,v.1.2))
    (fun v => ((v.1,v.2.2),v.2.1)) (fun u => (u.1.1,u.2,u.1.2))
  exact a.seq d

lemma Makes.use (b : Makes m x y) (z : U → Z)
    (c : Works m (fun i => (y i,(blank : Z))) (fun i => (blank,z i))) :
    Makes m x z := by
  unfold Makes at *
  have a := b.left (fun _ => (blank : Z))
  have d := (c.right x).perm (fun v => ((v.1,v.2.1),v.2.2))
    (fun v => (v.1.1,v.1.2,v.2)) (fun u => ((u.1,u.2.1),u.2.2))
  exact Works.hide (Y := Y) ((a.seq d).perm (fun v => ((v.1.1,v.2),v.1.2))
    (fun v => ((v.1.1,v.2),v.1.2)) (fun u => ((u.1.1,u.2),u.1.2)))

lemma Makes.transform (b : Makes m x (fun i => (y i,z i))) (g : U → Z)
    (c : Works m (fun i => (y i,z i)) (fun i => (blank,g i))) : Makes m x g := by
  unfold Makes at *
  exact Works.hide (Y := Y) ((b.seq (c.right x)).perm (fun v => ((v.1,v.2.2),v.2.1))
    (fun v => (v.1.1,v.2,v.1.2)) (fun u => ((u.1,u.2.2),u.2.1)))

lemma Makes.map (b : Makes m x y) {u : U → Y} (c : Works m y u) : Makes m x u :=
  Works.seq b (c.right x)

namespace Expr
lemma arg (h : Size m f) : Expr m f f := ⟨h,duplicate h⟩
lemma nil (m : U → ℕ) (x : U → X) : Expr m x (fun _ => []) :=
  ⟨.const m 0,Works.refl _ _⟩
lemma cons (h : Expr m x f) (b : Bool) : Expr m x (fun i => b :: f i) :=
  ⟨h.size.add (.const m 1), h.make.map (Works.one (fun _ => Edit.push b) (fun _ => rfl))⟩
lemma lit (m : U → ℕ) (x : U → X) (l : Bits) : Expr m x (fun _ => l) := by
  induction l with
  | nil => exact nil m x
  | cons b _ ih => exact ih.cons b
lemma rev (h : Expr m x f) : Expr m x (fun i => (f i).reverse) :=
  ⟨revSize h.size,h.make.use _ (revMove h.size)⟩
lemma append (h : Expr m x f) (k : Expr m x g) : Expr m x (fun i => f i ++ g i) := by
  refine ⟨(h.size.add k.size).le (by simp), (h.rev.make.pair k.make).transform _ ?_⟩
  simpa only [List.reverse_reverse] using! revPush h.rev.size g
lemma congr (h : Expr m x f) (e : ∀ i, f i = g i) : Expr m x g := funext e ▸ h
lemma tail (h : Expr m x f) : Expr m x (fun i => (f i).tail) :=
  ⟨h.size.le (by simp),h.make.map (Works.one (fun _ => Edit.pop) fun _ => rfl)⟩
lemma unary (h : Expr m x f) : Expr m x (fun i => marks (f i).length) := by
  refine ⟨h.size.le (by simp [marks]),h.make.use _ ?_⟩
  have a := stream h.size (fun _ => ([] : Bits)) (fun _ _ => Edit.push true)
    (fun l u => marks l.length ++ u) (fun _ => rfl) (by
      intro b l u
      change marks (l.length+1) ++ u = marks l.length ++ (true :: u)
      rw [marks,List.replicate_succ',List.append_assoc]; rfl)
  simpa only [List.append_nil] using! a
lemma drop (h : Expr m x f) {n : U → ℕ} (b : Expr m x (fun i => marks (n i))) :
    Expr m x (fun i => (f i).drop (n i)) := by
  refine ⟨h.size.le (by simp),(b.make.pair h.make).transform _ ?_⟩
  have a := stream b.size f (fun _ _ => Edit.pop)
    (fun l u => u.drop l.length) (by simp) (by
      intro b l u
      change u.drop (l.length+1) = u.tail.drop l.length
      rw [← List.drop_one,List.drop_drop,Nat.add_comm])
  simpa only [marks,List.length_replicate] using! a
lemma take (h : Expr m x f) {n : U → ℕ} (b : Expr m x (fun i => marks (n i))) :
    Expr m x (fun i => (f i).take (n i)) := by
  apply (h.rev.drop (h.drop b).unary).rev.congr
  intro i
  rw [List.drop_reverse,List.reverse_reverse,List.length_drop]
  simp [Nat.sub_sub_eq_min,min_comm]
end Expr

lemma fast_size {F : MapBits} (h : fast F) {m : U → ℕ} {f : U → Bits} (b : Size m f) :
    Size m (fun i => F (f i)) := by
  obtain ⟨d,c,k,H⟩ := h
  exact (b.bd c k).le fun i => (loadRun d _ _ _ (H (f i))).1

lemma loading (h : Size m f) :
    Works m (fun i => ((f i).reverse,(blank : Tapes D))) (fun i => ([],loaded D (f i))) := by
  have b := stream (revSize h) (fun _ => (blank : Tapes D))
    (fun b _ i => (Edit.stay,if i = 0 then Edit.push (symbols D b) else Edit.stay))
    (fun l u i => ((u i).1,if i = 0 then l.reverse.map (symbols D) ++ (u i).2 else (u i).2))
    (by intro u; funext i; simp) (by
      intro b l u; funext i
      by_cases hi : i = 0
      · subst i
        simp
        exact ⟨rfl,rfl⟩
      · simp [hi]; change _ = act (Edit.stay,if i = 0 then Edit.push (symbols D b) else Edit.stay) (u i)
        rw [if_neg hi]; rfl)
  have e : ∀ i, (blank : Tapes D) i = ([],[]) := fun _ => rfl
  simpa only [List.reverse_reverse,e,List.append_nil,loaded] using! b

lemma callWorks {F : MapBits} (h : fast F) (b : Size m f) :
    Works m (fun i => (f i,([] : Bits))) (fun i => ([],F (f i))) := by
  have sz := fast_size h b
  obtain ⟨d,c,k,H⟩ := h
  have s := Works.raw (simulate d) (b.add ((Bound.const _ 5).mul (b.bd c k)))
    (f := fun i => ([],loaded d (f i))) (g := fun i => ((F (f i)).reverse,blank))
    (fun i => (loadRun d _ _ _ (H (f i))).2)
  have v := Works.hide ((loading d b).seq s)
  have u := (revMove b).seq (v.right (fun _ => ([] : Bits)))
  have r := (revMove (revSize sz)).perm Prod.swap Prod.swap Prod.swap
  simp only [Prod.swap_prod_mk,List.reverse_reverse] at r
  exact (u.seq r).seq (by
    have p := (duplicate sz).seq ((discard sz).left (fun i => F (f i)))
    exact p)

namespace Expr
lemma call (b : Expr m x f) {F : MapBits} (h : fast F) :
    Expr m x (fun i => F (f i)) := ⟨fast_size h b.size,b.make.use _ (callWorks h b.size)⟩
lemma finish {F : MapBits} (h : Expr List.length (id : Bits → Bits) F) : fast F := by
  have w := Works.seq h.make ((discard (Bound.self (List.length (α := Bool)))).left F)
  exact implement h.size (w.perm Prod.swap Prod.swap Prod.swap)

lemma pull (h : Expr m x f) (v : W → U) {n : W → ℕ} (b : Bound n (m ∘ v)) :
    Expr n (x ∘ v) (f ∘ v) := by
  obtain ⟨c,d,H⟩ := h.size
  exact ⟨(b.bd c d).le fun i => H (v i),Works.pull h.make v b⟩
lemma extra (h : Expr m x f) (y : U → Y) : Expr m (fun i => (x i,y i)) f :=
  ⟨h.size, ((Works.left h.make y).perm (fun v => ((v.1.1,v.2),v.1.2))
    (fun v => ((v.1.1,v.2),v.1.2)) (fun u => ((u.1.1,u.2),u.1.2)))⟩
lemma last (x : U → X) (h : Size m f) : Expr m (fun i => (x i,f i)) f :=
  ⟨h, ((duplicate h).right x).perm (fun v => ((v.1,v.2.1),v.2.2))
    (fun v => (v.1.1,v.1.2,v.2)) (fun u => ((u.1,u.2.1),u.2.2))⟩

lemma replace (h : Expr m (fun i => (x i,f i)) g) (b : Size m f) :
    Works m (fun i => (x i,f i)) (fun i => (x i,g i)) := by
  have a := Works.seq h.make (((discard b).right x).left g)
  have r := ((duplicate h.size).seq ((discard h.size).left g)).perm Prod.swap Prod.swap Prod.swap
  have t := (r.right x).perm (fun v => ((v.1,v.2.1),v.2.2))
    (fun v => (v.1.1,v.1.2,v.2)) (fun u => ((u.1,u.2.1),u.2.2))
  exact Works.hide (Y := Bits) (a.seq t)

lemma iter {l : U → ℕ} (count : Expr m x (fun i => marks (l i))) (s : U → ℕ → Bits)
    (base : Expr m x (fun i => s i 0))
    (size : Bound (fun j : Σ i, Fin (l i+1) => m j.1) (fun j => (s j.1 j.2).length))
    (body : Expr (fun j : Tick l => m j.1) (fun j => (x j.1,s j.1 j.2))
      (fun j => s j.1 (j.2.val+1))) :
    Expr m x (fun i => s i (l i)) := by
  obtain ⟨c,d,H⟩ := size
  have hl : Bound m l := count.size.le (by simp [marks])
  have a : Size (fun j : Tick l => m j.1) (fun j => s j.1 j.2) :=
    ⟨c,d,fun j => H ⟨j.1,j.2.castSucc⟩⟩
  let v := fun i k => (marks (l i - k),(x i,s i k))
  have loop : Works m (fun i => v i 0) (fun i => v i (l i)) := by
    refine Works.loop hl v (fun v => (v.1 : Option Bool).isSome) ?_ ?_ ?_
    · intro i k h
      have e : l i - k = l i - (k+1) + 1 := by omega
      change (marks (l i-k)).head?.isSome = _
      rw [e,marks,List.replicate_succ]; rfl
    · intro i; simp only [v,Nat.sub_self]; rfl
    · have u := (body.replace a).right (fun j : Tick l => marks (l j.1 - j.2.val))
      apply u.seq
      apply Works.one (fun _ => (Edit.pop,idle))
      rintro ⟨i,k,hk⟩
      change ((marks (l i-k)).tail,act idle (x i,s i (k+1))) = _
      rw [skip,show l i - k = l i - (k+1)+1 by omega,marks,List.replicate_succ]; rfl
  have w := loop.perm (fun v => (v.2.1,v.1,v.2.2))
    (fun v => (v.2.1,v.1,v.2.2)) (fun a => (a.2.1,a.1,a.2.2))
  simp only [v,Nat.sub_zero,Nat.sub_self] at w
  refine ⟨⟨c,d,fun i => H ⟨i,Fin.last _⟩⟩,?_⟩
  have q := Works.seq (count.make.pair base.make) w
  exact Works.hide (Y := Bits) (q.perm (fun v => ((v.1,v.2.2),v.2.1))
    (fun v => (v.1.1,v.2,v.1.2)) (fun u => ((u.1,u.2.2),u.2.1)))
end Expr

def flag (p : Prop) : Bits := if p then [true] else []
@[simp] lemma flag_yes {p : Prop} (h : p) : flag p = [true] := if_pos h
@[simp] lemma flag_no {p : Prop} (h : ¬p) : flag p = [] := if_neg h

def cmpStep (b : Bool) (v : Option Bool × Option Bool) : Edit Bool × Edit Bool :=
  (Edit.pop,if (v.1 : Option Bool) = some b then Edit.stay else Edit.push true)
def cmp : Bits → Bits × Bits → Bits × Bits
  | [],v => v
  | b::l,v => cmp l (act (cmpStep b (see v)) v)
lemma cmpSpec (l y z : Bits) :
    let r := cmp l (y,z)
    (r.1 = [] ∧ r.2 = [] ↔ l = y ∧ z = []) ∧
      r.1.length ≤ y.length ∧ r.2.length ≤ z.length + l.length := by
  induction l generalizing y z with
  | nil => simp [cmp,eq_comm]
  | cons b l ih =>
    have e : cmp (b::l) (y,z) = cmp l (y.tail,if y.head? = some b then z else true :: z) := by
      rw [cmp]
      congr 1
      cases y with
      | nil => rfl
      | cons a l => cases a <;> cases b <;> rfl
    rw [e]
    cases y with
    | nil =>
      simp only [List.head?_nil,reduceCtorEq,if_false,List.tail_nil]
      have H := ih [] (true::z)
      simp only [List.length_cons] at H ⊢
      exact ⟨by simpa using H.1,H.2.1,by omega⟩
    | cons a y =>
      by_cases h : a = b
      · subst a
        simp only [List.head?_cons,if_true,List.tail_cons,List.length_cons]
        have H := ih y z
        exact ⟨by simpa using H.1,by omega,by omega⟩
      · simp only [List.head?_cons,Option.some.injEq,h,if_false,List.tail_cons,List.length_cons]
        have H := ih y (true::z)
        simp only [List.length_cons] at H
        exact ⟨by simpa [Ne.symm h] using H.1,by omega,by omega⟩

namespace Expr
lemma probe (b : Expr m x f) (c : Expr m x g) (P : Option Bool → Option Bool → Prop) :
    Expr m x (fun i => flag (P (f i).head? (g i).head?)) := by
  refine ⟨(Bound.const _ 1).le (by intro i; dsimp only [flag]; split <;> simp),
    (b.make.pair c.make).use _ ?_⟩
  have w := ((discard b.size).left g).seq ((discard c.size).right (fun _ => ([] : Bits)))
  let u := fun i => flag (P (f i).head? (g i).head?)
  refine Works.seq ?_ (w.left u)
  refine Works.one (fun v => (idle,if P v.1.1 v.1.2 then Edit.push true else Edit.stay)) ?_
  intro i
  change ((f i,g i),changeStack (if P (f i).head? (g i).head? then .push true else .stay)
    ([] : Bits)) = _
  unfold u flag
  split <;> rfl

lemma eq (b : Expr m x f) (c : Expr m x g) : Expr m x (fun i => flag (f i = g i)) := by
  let r := fun i => cmp (f i) (g i,[])
  have H (i) := cmpSpec (f i) (g i) []
  have s : Size m (fun i => (r i).1) := c.size.le fun i => (H i).2.1
  have t : Size m (fun i => (r i).2) := b.size.le fun i => by simpa using (H i).2.2
  have w : Makes m x r := by
    have e := stream b.size (fun i => (g i,([] : Bits))) cmpStep cmp (fun _ => rfl) (fun _ _ _ => rfl)
    exact (b.make.pair (c.make.pair (nil m x).make)).transform _ e
  have p : Expr m x (fun i => (r i).1) := by
    refine ⟨s,?_⟩
    have u := w.map ((discard t).right (fun i => (r i).1))
    exact Works.hide (Y := Bits) ((show Works m (fun i => (x i,(blank : Bits × Bits)))
      (fun i => (x i,(r i).1,[])) from u).perm (fun v => ((v.1,v.2.1),v.2.2))
        (fun v => (v.1.1,v.1.2,v.2)) (fun v => ((v.1,v.2.1),v.2.2)))
  have q : Expr m x (fun i => (r i).2) := ⟨t,w.transform _ ((discard s).left _)⟩
  apply (p.probe q (fun a b => a = none ∧ b = none)).congr
  intro i
  simp only [List.head?_eq_none_iff,r,(H i).1,and_true]

lemma gate (b : Expr m x f) (c : Expr m x g) (P : Option Bool → Prop) :
    Expr m x (fun i => if P (g i).head? then f i else []) := by
  have a := stream b.rev.size (fun i => (g i,([] : Bits)))
    (fun v u => (Edit.stay,if P u.1 then Edit.push v else Edit.stay))
    (fun l u => (u.1,if P u.1.head? then l.reverse ++ u.2 else u.2))
    (by intro u; simp) (by
      intro v l u
      change _ = (u.1,if P u.1.head? then l.reverse ++
        changeStack (if P u.1.head? then .push v else .stay) u.2 else
        changeStack (if P u.1.head? then .push v else .stay) u.2)
      by_cases h : P u.1.head? <;> simp [h,changeStack])
  simp only [List.reverse_reverse,List.append_nil] at a
  refine ⟨b.size.le (by intro i; dsimp only; split <;> simp),?_⟩
  have w := (b.rev.make.pair (c.make.pair (nil m x).make)).transform _ a
  exact w.transform _ ((discard c.size).left _)

lemma cond {p : U → Prop} [∀ i, Decidable (p i)] (a : Expr m x (fun i => flag (p i)))
    (b : Expr m x f) (c : Expr m x g) : Expr m x (fun i => if p i then f i else g i) := by
  apply ((b.gate a (· ≠ none)).append (c.gate a (· = none))).congr
  intro i; by_cases h : p i <;> simp [h]
end Expr

def leading : Bits → ℕ
  | true::l => leading l + 1
  | _ => 0
def field (w : Bits) := (w.drop (leading w)).tail.take (leading w)
def rest (w : Bits) := (w.drop (leading w)).tail.drop (leading w)

lemma leading_le (w : Bits) : leading w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => cases b <;> simp [leading,ih]
lemma lead_marks (n : ℕ) (w : Bits) : leading (marks n ++ false::w) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [marks,List.replicate_succ,List.cons_append,leading]; exact congrArg Nat.succ ih
lemma unpack (x : Bits) (l : List Bits) :
    (pack (x::l)).drop (leading (pack (x::l))) = false :: (x ++ pack l) ∧
      leading (pack (x::l)) = x.length := by
  rw [show pack (x::l) = marks x.length ++ false :: (x ++ pack l) by simp [pack],lead_marks]
  exact ⟨by simp [marks],rfl⟩
@[simp] lemma field_pack (x : Bits) (l : List Bits) : field (pack (x::l)) = x := by
  rw [field,(unpack x l).1,(unpack x l).2,List.tail_cons,List.take_left]
@[simp] lemma rest_pack (x : Bits) (l : List Bits) : rest (pack (x::l)) = pack l := by
  rw [rest,(unpack x l).1,(unpack x l).2,List.tail_cons,List.drop_left]
@[simp] lemma marks_len (n : ℕ) : (marks n).length = n := List.length_replicate
lemma marks_add (n k : ℕ) : marks (n+k) = marks n ++ marks k := List.replicate_add ..
lemma pack_app (l k : List Bits) : pack (l++k) = pack l ++ pack k := List.flatMap_append
lemma pack_cons (w : Bits) (l : List Bits) :
    pack (w::l) = marks w.length ++ (false :: w) ++ pack l := rfl
lemma pack_len (w : Bits) (l : List Bits) :
    (pack (w::l)).length = 2*w.length+1+(pack l).length := by
  rw [pack_cons,List.length_append,List.length_append,marks_len,List.length_cons]; omega
@[simp] lemma pack_nil : pack [] = [] := rfl

def leadP : Prog (Bits × Bits) where
  Q := Bool
  finite := inferInstance
  start := true
  next q v := (v.1 : Option Bool).map fun b =>
    (q && b,Edit.pop,if q && b then Edit.push true else Edit.stay)

lemma leadRun (l z : Bits) (q : Bool) :
    Run leadP q (l,z) l.length ([],marks (if q then leading l else 0) ++ z) := by
  induction l generalizing q z with
  | nil => cases q <;> exact .done rfl _
  | cons b l ih =>
    refine Run.more (p := leadP) (q' := q && b)
      (a := (Edit.pop,if q && b then Edit.push true else Edit.stay)) rfl ?_
    cases q <;> cases b
    · exact ih z false
    · exact ih z false
    · exact ih z false
    · simp only [if_true,leading,marks_add,List.append_assoc]
      exact ih (true::z) true

namespace Expr
lemma lead (h : Expr m x f) : Expr m x (fun i => marks (leading (f i))) := by
  refine ⟨h.size.le (fun i => by simpa using leading_le (f i)),h.make.use _ ?_⟩
  apply Works.raw leadP h.size
  intro i
  simpa only [if_true,List.append_nil] using! leadRun (f i) [] true
lemma fst (h : Expr m x f) : Expr m x (fun i => field (f i)) :=
  (h.drop h.lead).tail.take h.lead
lemma snd (h : Expr m x f) : Expr m x (fun i => rest (f i)) :=
  (h.drop h.lead).tail.drop h.lead
lemma packMore {l : U → List Bits} (h : Expr m x f) (b : Expr m x (fun i => pack (l i))) :
    Expr m x (fun i => pack (f i :: l i)) :=
  (h.unary.append (h.cons false)).append b
lemma pack1 (h : Expr m x f) : Expr m x (fun i => pack [f i]) :=
  h.packMore (l := fun _ => []) (nil m x)
lemma pack2 (h : Expr m x f) (k : Expr m x g) : Expr m x (fun i => pack [f i,g i]) :=
  h.packMore k.pack1
lemma pack3 {r : U → Bits} (h : Expr m x f) (k : Expr m x g) (j : Expr m x r) :
    Expr m x (fun i => pack [f i,g i,r i]) := h.packMore (k.pack2 j)
lemma pack4 {r s : U → Bits} (h : Expr m x f) (k : Expr m x g) (j : Expr m x r) (w : Expr m x s) :
    Expr m x (fun i => pack [f i,g i,r i,s i]) := h.packMore (k.pack3 j w)
lemma mul {n k : U → ℕ} (h : Expr m x (fun i => marks (n i))) (b : Expr m x (fun i => marks (k i))) :
    Expr m x (fun i => marks (n i * k i)) := by
  have hn : Bound m n := h.size.le (by simp)
  have hk : Bound m k := b.size.le (by simp)
  refine iter b (fun i j => marks (n i*j)) (nil m x) ?_ ?_
  · obtain ⟨c,d,H⟩ := hn.mul hk
    refine ⟨c,d,fun j => ?_⟩
    simp only [marks_len]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ j.2.isLt)).trans (H j.1)
  · let v := fun j : Tick k => j.1
    have P := h.pull v (Bound.self (m ∘ v))
    let s := fun j : Tick k => marks (n j.1*j.2.val)
    have sz : Size (m ∘ v) s := ((hn.mul hk).pull v).le fun j => by
      simp only [s,marks_len,Function.comp_apply,v]
      exact Nat.mul_le_mul_left _ j.2.isLt.le
    exact ((last (x ∘ v) sz).append (P.extra s)).congr
      fun i => by simp [v,s,Nat.mul_succ,marks_add]
lemma bd {n : U → ℕ} (h : Expr m x (fun i => marks (n i))) (c d : ℕ) :
    Expr m x (fun i => marks (budget c d (n i))) := by
  induction d with
  | zero => simpa [budget] using lit m x (marks c)
  | succ d ih =>
    have a : Expr m x (fun i => marks (n i+1)) :=
      (h.cons true).congr fun _ => (List.replicate_succ ..).symm
    exact (ih.mul a).congr fun _ => by simp [budget,pow_succ,mul_assoc]
end Expr

abbrev Test (m : U → ℕ) (x : U → X) (p : U → Prop) := Expr m x (fun i => flag (p i))
namespace Expr
variable {p q : U → Prop}
lemma neg (h : Test m x p) : Test m x (fun i => ¬ p i) := by
  apply (h.cond (nil m x) (lit m x [true])).congr
  intro i; by_cases e : p i <;> simp [e]
lemma both (h : Test m x p) (b : Test m x q) : Test m x (fun i => p i ∧ q i) := by
  apply (h.cond b (nil m x)).congr
  intro i; by_cases e : p i <;> simp [e]
lemma either (h : Test m x p) (b : Test m x q) : Test m x (fun i => p i ∨ q i) := by
  apply (h.cond (lit m x [true]) b).congr
  intro i; by_cases e : p i <;> simp [e]
lemma lenEq {n : U → ℕ} (h : Expr m x f) (k : Expr m x (fun i => marks (n i))) :
    Test m x (fun i => (f i).length = n i) := by
  apply (h.unary.eq k).congr
  intro i
  have e : ∀ a b, marks a = marks b ↔ a = b := fun a b =>
    ⟨fun t => by simpa using congrArg List.length t,congrArg marks⟩
  rw [e]
lemma starts (h : Expr m x f) : Test m x (fun i => (f i).head? = some true) :=
  h.probe h (fun a _ => a = some true)
lemma liftTick {l : U → ℕ} (h : Expr m x f) (s : Tick l → Bits) :
    Expr (fun j : Tick l => m j.1) (fun j => (x j.1,s j)) (fun j => f j.1) :=
  (h.pull Sigma.fst (Bound.self _)).extra s
end Expr

def testAll (p : Bits → Prop) (h : Logbook) := ∀ q ∈ h.map Prod.fst, p q
def peel (p : Bits → Prop) (h : Logbook) : ℕ → Logbook
  | 0 => h
  | k+1 =>
    let l := peel p h k
    if p (field (field (encoded l))) then l.tail else l

lemma enc_cons (q y : Bits) (h : Logbook) :
    encoded ((q,y)::h) = pack (pack [q,y] :: h.map pairCode) := rfl
lemma enc_drop (h : Logbook) : rest (encoded h) = encoded h.tail := by
  cases h with
  | nil => rfl
  | cons a h => exact rest_pack _ _
lemma enc_size (h : Logbook) : h.length ≤ (encoded h).length := by
  induction h with
  | nil => simp
  | cons a h ih =>
    simp only [encoded,List.map_cons,pack_len,List.length_cons] at *
    omega
lemma enc_tail (h : Logbook) : (encoded h.tail).length ≤ (encoded h).length := by
  cases h with
  | nil => exact le_rfl
  | cons a h => simp [encoded,pack_len]
lemma peelSize (p : Bits → Prop) (h : Logbook) (k : ℕ) :
    (encoded (peel p h k)).length ≤ (encoded h).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [peel]; split; exact (enc_tail _).trans ih; exact ih
lemma peelSpec (p : Bits → Prop) (h : Logbook) (k : ℕ) :
    testAll p (peel p h k) ↔ testAll p h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih,peel]
    generalize peel p h k = l
    rcases l with _|⟨⟨q,b⟩,l⟩
    · simp [testAll]
    · by_cases e : p q <;> simp [enc_cons,e,testAll]
lemma peelDone (p : Bits → Prop) (h : Logbook) (hp : testAll p h) (k : ℕ) :
    (peel p h k).length = h.length - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := (peelSpec p h k).mpr hp
    rw [peel]
    generalize peel p h k = l at *
    rcases l with _|⟨⟨q,b⟩,l⟩
    · simp at ih; simp; omega
    · have e : p q := hs q (by simp)
      simp [enc_cons,e]
      simp at ih; omega

def allowed (pre : Bool) (M : MapBits) (u x q : Bits) :=
  (pre = true → q ≠ x) ∧ (q = x ∨ M (pack [u,q]) ≠ [true])

lemma checkLog {M : MapBits} (hM : fast M) (pre : Bool) {h : U → Logbook}
    (a : Expr m x f) (b : Expr m x g) (c : Expr m x (fun i => encoded (h i))) :
    Test m x (fun i => testAll (allowed pre M (f i) (g i)) (h i)) := by
  let p i := allowed pre M (f i) (g i)
  let n i := (encoded (h i)).length
  let s i k := encoded (peel (p i) (h i) k)
  have r : Expr m x (fun i => s i (n i)) := by
    refine Expr.iter c.unary s c ?_ ?_
    · exact (c.size.pull Sigma.fst).le (fun j => peelSize _ _ _)
    · let t := fun j : Tick n => s j.1 j.2
      have z := Expr.last (fun j : Tick n => x j.1)
        (show Size (fun j => m j.1) t from (c.size.pull Sigma.fst).le fun j => peelSize _ _ _)
      have q := z.fst.fst
      have e := q.eq (b.liftTick t)
      have d := (((a.liftTick t).pack2 q).call hM).eq (.lit _ _ [true])
      have ok : Test (fun j : Tick n => m j.1) (fun j => (x j.1,t j))
          (fun j => p j.1 (field (field (t j)))) := by
        cases pre
        · simpa [p,allowed] using e.either d.neg
        · simpa [p,allowed] using e.neg.both (e.either d.neg)
      apply (ok.cond z.snd z).congr
      intro j
      simp only [t,s,peel,enc_drop]
      split <;> rfl
  apply (r.eq (.nil m x)).congr
  intro i
  have eq : s i (n i) = [] ↔ testAll (p i) (h i) := by
    constructor
    · intro e
      have sz := enc_size (peel (p i) (h i) (n i))
      change _ ≤ (s i (n i)).length at sz
      rw [e] at sz
      have z : peel (p i) (h i) (n i) = [] := List.length_eq_zero_iff.mp (by simpa using sz)
      refine (peelSpec (p i) (h i) (n i)).mp ?_
      simp [z,testAll]
    · intro hp
      have z := peelDone (p i) (h i) hp (n i)
      rw [Nat.sub_eq_zero_of_le (enc_size _)] at z
      unfold s
      rw [List.length_eq_zero_iff.mp z]; rfl
  rw [eq]

/- A deterministic phase consumes one block of proof coins on every
   query. The block size depends only on n and the secret key. -/
structure Engine where
  prove : MapBits
  value : MapBits
  c : ℕ
  d : ℕ
structure Scene where
  n : ℕ
  key : Bits
  info : Bits
  tape : Bits
  cap : ℕ
  target : Bits

def secret (s : Scene) (q : Bits) := pack [marks s.n,s.key,q]
def block (e : Engine) (s : Scene) := budget e.c e.d (secret s (marks s.n)).length
def answer (e : Engine) (pre : Bool) (s : Scene) (q r : Bits) :=
  let t := secret s q
  if q.length = s.n ∧ (pre = true ∨ q ≠ s.target) then
    pack [e.value t,e.prove (pack [t,r.take (block e s)])] else []
abbrev Snap := Logbook × Bits
def snapCode (v : Snap) := pack [encoded v.1,v.2]
def ask (N : MapBits) (s : Scene) (h : Logbook) := N (pack [s.info,s.tape,encoded h])
def turn (e : Engine) (pre : Bool) (N : MapBits) (s : Scene) (v : Snap) : Snap :=
  let a := ask N s v.1
  let q := a.tail.take s.cap
  if a.head? = some true then
    (v.1 ++ [(q,answer e pre s q v.2)],v.2.drop (block e s)) else v
def play (e : Engine) (pre : Bool) (N : MapBits) (s : Scene) (v : Snap) : ℕ → Snap
  | 0 => v
  | k+1 => turn e pre N s (play e pre N s v k)
def logOf (e : Engine) (pre : Bool) (N : MapBits) (s : Scene) (r : Bits) :=
  (play e pre N s ([],r) s.cap).1

structure Ready (m : U → ℕ) (x : U → X) (s : U → Scene) : Prop where
  n : Expr m x (fun i => marks (s i).n)
  key : Expr m x (fun i => (s i).key)
  info : Expr m x (fun i => (s i).info)
  tape : Expr m x (fun i => (s i).tape)
  cap : Expr m x (fun i => marks (s i).cap)
  target : Expr m x (fun i => (s i).target)
variable {e : Engine} {N : MapBits} {s : U → Scene}
lemma Ready.blockE (a : Ready m x s) (e : Engine) :
    Expr m x (fun i => marks (block e (s i))) :=
  (a.n.pack3 a.key a.n).unary.bd e.c e.d

lemma Ready.answerE (a : Ready m x s) (hp : fast e.prove) (hv : fast e.value) (pre : Bool)
    (q : Expr m x f) (r : Expr m x g) :
    Expr m x (fun i => answer e pre (s i) (f i) (g i)) := by
  have t := a.n.pack3 a.key q
  have v := (t.call hv).pack2 ((t.pack2 (r.take (a.blockE e))).call hp)
  have b : Test m x (fun i => pre = true ∨ f i ≠ (s i).target) := by
    cases pre
    · simpa using (q.eq a.target).neg
    · simpa [Test,flag] using Expr.lit m x [true]
  exact ((q.lenEq a.n).both b).cond v (.nil _ _)

lemma enc_more (l : Logbook) (q y : Bits) :
    encoded (l ++ [(q,y)]) = encoded l ++ pack [pack [q,y]] := by
  rw [encoded,List.map_append,pack_app]; rfl

lemma Ready.turnE (a : Ready m x s) (hp : fast e.prove) (hv : fast e.value)
    (hn : fast N) (pre : Bool) {v : U → Snap} (z : Expr m x (fun i => snapCode (v i))) :
    Expr m x (fun i => snapCode (turn e pre N (s i) (v i))) := by
  have h : Expr m x (fun i => encoded (v i).1) := z.fst.congr fun i => by simp [snapCode]
  have r : Expr m x (fun i => (v i).2) := z.snd.fst.congr fun i => by simp [snapCode]
  have w := (a.info.pack3 a.tape h).call hn
  have q := w.tail.take a.cap
  have y := a.answerE hp hv pre q r
  apply (w.starts.cond ((h.append (q.pack2 y).pack1).pack2 (r.drop (a.blockE e))) z).congr
  intro i
  simp only [turn,ask]
  split <;> rename_i H <;> simp [snapCode,enc_more,H]

lemma Ready.liftTick (a : Ready m x s) {l : U → ℕ} (z : Tick l → Bits) :
    Ready (fun j : Tick l => m j.1) (fun j => (x j.1,z j)) (fun j => s j.1) :=
  ⟨a.n.liftTick z,a.key.liftTick z,a.info.liftTick z,a.tape.liftTick z,
    a.cap.liftTick z,a.target.liftTick z⟩

lemma sizePack {l : U → List Bits} (b : Size m f) (c : Size m (fun i => pack (l i))) :
    Size m (fun i => pack (f i :: l i)) := by
  apply ((((Bound.const m 2).mul b).add (.const m 1)).add c).le
  intro i; simp [pack_len]

lemma sizeTwo (b : Size m f) (c : Size m g) : Size m (fun i => pack [f i,g i]) :=
  sizePack b (sizePack c (l := fun _ => []) (.const m 0))

lemma Ready.growth (a : Ready m x s) (hp : fast e.prove) (hv : fast e.value)
    (pre : Bool) : ∃ c d, ∀ i (q r : Bits), q.length ≤ (s i).cap →
    (pack [pack [q,answer e pre (s i) q r]]).length ≤ budget c d (m i) := by
  let J := Σ i, {q : Bits // q.length ≤ (s i).cap} × Bits
  let v : J → U := Sigma.fst
  let q : J → Bits := fun j => j.2.1.val
  let r : J → Bits := fun j => j.2.2
  have b : Size (m ∘ v) q := (a.cap.size.pull v).le fun j => by
    simp only [Function.comp_apply,marks_len]; exact j.2.1.property
  have t : Size (m ∘ v) (fun j => secret (s (v j)) (q j)) :=
    sizePack (a.n.size.pull v) (sizeTwo (a.key.size.pull v) b)
  have R : Size (m ∘ v) (fun j => (r j).take (block e (s (v j)))) :=
    ((a.blockE e).size.pull v).le (by simp)
  have A : Size (m ∘ v) (fun j => answer e pre (s (v j)) (q j) (r j)) := by
    apply (sizeTwo (fast_size hv t) (fast_size hp (sizeTwo t R))).le
    intro j; dsimp only [answer]; split <;> simp
  obtain ⟨c,d,H⟩ := sizePack (sizeTwo b A) (l := fun _ => []) (.const _ 0)
  exact ⟨c,d,fun i u w h => H ⟨i,⟨u,h⟩,w⟩⟩

lemma playSize (e : Engine) (N : MapBits) (s : Scene) (pre : Bool)
    (r : Bits) (L : ℕ) (b : ∀ q w : Bits, q.length ≤ s.cap →
      (pack [pack [q,answer e pre s q w]]).length ≤ L) (k : ℕ) :
    let z := play e pre N s ([],r) k
    (encoded z.1).length ≤ k*L ∧ z.2.length ≤ r.length := by
  induction k with
  | zero => simp [play,encoded]
  | succ k ih =>
    rw [play,turn]
    generalize play e pre N s ([],r) k = z at *
    simp only [Nat.succ_mul] at *
    split
    · rw [enc_more,List.length_append,List.length_drop]
      exact ⟨Nat.add_le_add ih.1 (b _ _ (by simp)),(Nat.sub_le ..).trans ih.2⟩
    · exact ⟨ih.1.trans (Nat.le_add_right ..),ih.2⟩

set_option maxHeartbeats 1000000 in
lemma Ready.logE (a : Ready m x s) (hp : fast e.prove) (hv : fast e.value)
    (hn : fast N) (pre : Bool) (r : Expr m x f) :
    Expr m x (fun i => encoded (logOf e pre N (s i) (f i))) := by
  let z i k := play e pre N (s i) ([],f i) k
  let l i := (s i).cap
  obtain ⟨c,d,H⟩ := a.growth hp hv pre
  have L : Bound m l := a.cap.size.le (by simp [l])
  obtain ⟨b,j,B⟩ := sizeTwo
    (show Size m (fun i => marks (l i*budget c d (m i))) from
      (L.mul ((Bound.self m).bd c d)).le (by simp)) r.size
  have sz (i k) (hk : k ≤ l i) : (snapCode (z i k)).length ≤ budget b j (m i) := by
    have t := playSize e N (s i) pre (f i) _ (H i) k
    have u : (encoded (z i k).1).length ≤ l i*budget c d (m i) :=
      t.1.trans (Nat.mul_le_mul_right _ hk)
    have v : (z i k).2.length ≤ (f i).length := t.2
    specialize B i
    simp only [snapCode,pack_len,marks_len] at B ⊢
    omega
  have w : Expr m x (fun i => snapCode (z i (l i))) := by
    refine Expr.iter a.cap (fun i k => snapCode (z i k)) ((Expr.nil m x).pack2 r)
      ⟨b,j,fun i => sz _ _ (Nat.le_of_lt_succ i.2.isLt)⟩ ?_
    let v := fun i : Tick l => z i.1 i.2.val
    exact (a.liftTick (snapCode ∘ v)).turnE hp hv hn pre (v := v)
      (Expr.last _ ⟨b,j,fun i => sz _ _ i.2.isLt.le⟩)
  exact w.fst.congr (fun i => by rw [snapCode,field_pack]; rfl)

/- Exact laws. Splitting the remaining random tape at a known length
   leaves a fresh uniform suffix, even after any particular history. -/
lemma splitAvg {a b : ℕ} (h : a ≤ b) (F : Bits → Bits → ℝ) :
    (average b fun r => F ((List.ofFn r).take a) ((List.ofFn r).drop a)) =
    average a fun i => average (b-a) fun j => F (List.ofFn i) (List.ofFn j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [av_append a k (fun r => F (r.take a) (r.drop a)),Nat.add_sub_cancel_left]
  apply congrArg (average a)
  funext i
  apply congrArg (average k)
  funext j
  have A := @List.take_left Bool (List.ofFn i) (List.ofFn j)
  have B := @List.drop_left Bool (List.ofFn i) (List.ofFn j)
  rw [List.length_ofFn] at A B
  rw [A,B]

lemma playFirst (e : Engine) (pre : Bool) (N : MapBits) (s : Scene) (v : Snap) (k : ℕ) :
    play e pre N s v (k+1) = play e pre N s (turn e pre N s v) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [play,ih]; rfl

lemma stopped (e : Engine) (pre : Bool) (N : MapBits) (s : Scene) (h : Logbook)
    (w : (ask N s h).head? ≠ some true) (r : Bits) (k : ℕ) :
    play e pre N s (h,r) k = (h,r) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [play,ih]; simp [turn,w]

def oracle (P : Coins Bits Bits) (V : MapBits) (n : ℕ) (key : Bits) : Reply :=
  fun q use => if q.length = n then
    let t := pack [marks n,key,q]
    toss P id t fun c => use (pack [V t,c])
  else use []

def rule (P : Coins Bits Bits) (V : MapBits) (pre : Bool) (s : Scene) : Reply :=
  fun q use => if pre = true ∨ q ≠ s.target then oracle P V s.n s.key q use else use []

structure Correct (e : Engine) (P : Coins Bits Bits) : Prop where
  c : e.c = P.c
  d : e.d = P.d
  eq : ∀ t r, List.length r = width P id t → e.prove (pack [t,r]) = P.run t r

variable {P : Coins Bits Bits}
lemma Correct.reply (H : Correct e P) (s : Scene) (pre : Bool) (q : Bits) (F : Bits → ℝ) :
    (average (block e s) fun i => F (answer e pre s q (List.ofFn i))) =
      rule P e.value pre s q F := by
  by_cases ok : q.length = s.n ∧ (pre = true ∨ q ≠ s.target)
  · have len : block e s = width P id (secret s q) := by
      simp only [block,width,id_eq,secret,pack_len,marks_len,ok.1,H.c,H.d]
    rw [len]
    simp only [answer,if_pos ok,rule,if_pos ok.2,oracle,if_pos ok.1,toss,len]
    apply congrArg (average (width P id (secret s q)))
    funext i
    have w : (List.ofFn i).take (width P id (secret s q)) = List.ofFn i :=
      List.take_of_length_le (by simp)
    rw [w,H.eq _ _ List.length_ofFn]; rfl
  · simp only [answer,if_neg ok,av_const,rule,oracle]
    split_ifs <;> first | rfl | tauto

set_option maxHeartbeats 1000000 in
lemma Correct.law (H : Correct e P) (s : Scene) (pre : Bool) (N : MapBits)
    (F : Logbook → ℝ) (k b : ℕ) (hb : k*block e s ≤ b) (h : Logbook) :
    (average b fun i => F (play e pre N s (h,List.ofFn i) k).1) =
      conversation N (rule P e.value pre s) s.info s.tape s.cap F k h := by
  induction k generalizing b h with
  | zero => exact av_const b (F h)
  | succ k ih =>
    by_cases ok : (ask N s h).head? = some true
    · obtain ⟨l,hl⟩ : ∃ l, ask N s h = true::l := by
        cases eq : ask N s h with
        | nil => simp [eq] at ok
        | cons a l => simp [eq] at ok; exact ⟨l,by rw [ok]⟩
      let q := l.take s.cap
      let go := fun y => conversation N (rule P e.value pre s) s.info s.tape s.cap F k
        (h ++ [(q,y)])
      have rhs : conversation N (rule P e.value pre s) s.info s.tape s.cap F (k+1) h =
          rule P e.value pre s q go := by
        unfold ask at hl; rw [conversation,hl]
      rw [rhs,← H.reply]
      rw [Nat.succ_mul] at hb
      let G := fun r w => F (play e pre N s (h ++ [(q,answer e pre s q r)],w) k).1
      calc
        _ = average b (fun i => G ((List.ofFn i).take (block e s))
            ((List.ofFn i).drop (block e s))) := by
              apply congrArg (average b)
              funext i
              rw [playFirst]
              simp only [turn,hl,List.head?_cons,if_true,List.tail_cons,G,q,answer,List.take_take,min_self]
        _ = _ := by
          rw [splitAvg (show block e s ≤ b by omega) G]
          apply congrArg (average (block e s))
          funext i
          exact ih _ (by omega) _
    · simp only [stopped e pre N s h ok,av_const]
      unfold ask at ok
      rw [conversation]
      split
      · rename_i _ eq; simp [eq] at ok
      · rfl

lemma Correct.logLaw (H : Correct e P) (s : Scene) (pre : Bool) (N : MapBits)
    (F : Logbook → ℝ) (b : ℕ) (hb : s.cap*block e s ≤ b) :
    (average b fun i => F (logOf e pre N s (List.ofFn i))) =
      conversation N (rule P e.value pre s) s.info s.tape s.cap F s.cap [] :=
  H.law s pre N F _ _ hb []

/- The first sampler saves the checks on the first log as a validity
   bit. The second sampler also checks this bit for an empty challenge. -/
structure Setup where
  e : Engine
  a : Strategy
  M : MapBits
  gen : MapBits
  c : ℕ
  d : ℕ

structure Efficient (p : Setup) : Prop where
  gen : fast p.gen
  prove : fast p.e.prove
  value : fast p.e.value
  mask : fast p.M
  first : fast p.a.first
  select : fast p.a.selectInput
  second : fast p.a.second
  final : fast p.a.finalBit

namespace Setup
variable (p : Setup)
def time (n : ℕ) := budget p.a.c p.a.d n
def firstScene (n : ℕ) (ad : Bits) (z : Bits × Bits) (w : Bits) : Scene :=
  ⟨n,z.2,pack [marks n,z.1,ad],w,p.time n,[]⟩
def secondScene (n : ℕ) (key w l x y : Bits) : Scene :=
  ⟨n,key,pack [l,x,y],w,p.time n,x⟩
def save (ok : Bits) (n : ℕ) (u k w l x : Bits) :=
  pack [ok,pack [marks n,u,k],pack [w,l,x]]
def select (u : Bits) (s : Scene) (h : Logbook) : Bits × Bits :=
  let l := pack [s.info,s.tape,encoded h]
  let x := p.a.selectInput l
  let ok := x.length = s.n ∧ testAll (allowed true p.M u x) h
  (x,save (flag ok) s.n u s.key s.tape l x)
def accept (ok u : Bits) (s : Scene) (g : Logbook) :=
  flag (ok = [true] ∧ testAll (allowed false p.M u s.target) g ∧
    p.a.finalBit (pack [s.info,encoded g]) = [true])

def argC (w : Bits) := pack [marks (field w).length,field (rest (rest w))]
def costC (w : Bits) := budget p.c p.d (argC w).length
def keys (w r : Bits) : Bits × Bits :=
  let v := p.gen (pack [argC w,r])
  (field v,field (rest v))
def stageA (w : Bits) (z : Bits × Bits) (t : Bits) :=
  p.firstScene (field w).length (field (rest (rest (rest w)))) z t
def workA (w : Bits) (z : Bits × Bits) (t r : Bits) :=
  let s := p.stageA w z t
  p.select (field (rest w)) s (logOf p.e true p.a.first s r)
def runA (w r : Bits) :=
  let t := p.time (field w).length
  let k := p.costC w
  p.workA w (p.keys w (r.take k)) ((r.drop k).take t) ((r.drop k).drop t)

def prev (w : Bits) := field (rest (field w))
def dataW (w : Bits) := field (rest (rest (field w)))
def stageD (w : Bits) :=
  let y := field (rest w)
  let z := prev w
  let v := dataW w
  p.secondScene (field z).length (field (rest (rest z))) (field v)
    (field (rest v)) (field (rest (rest v))) y
def runD (w r : Bits) :=
  let s := p.stageD w
  p.accept (field (field w)) (field (rest (prev w))) s (logOf p.e false p.a.second s r)

def reserveA (w r : Bits) :=
  let s := p.stageA w (p.keys w (r.take (p.costC w))) []
  p.costC w + p.time (field w).length + s.cap * block p.e s
def reserveD (w : Bits) := (p.stageD w).cap * block p.e (p.stageD w)
def samplerA (c d : ℕ) : Coins Bits (Bits × Bits) := ⟨c,d,p.runA⟩
def samplerD (c d : ℕ) : Coins Bits Bits := ⟨c,d,p.runD⟩

@[simp] lemma loadSaved (ok : Bits) (n : ℕ) (u k w l x y : Bits) :
    p.stageD (pack [save ok n u k w l x,y]) = p.secondScene n k w l x y := by
  simp [stageD,prev,dataW,save]

end Setup
open Setup
variable {p : Setup}

lemma Efficient.selectE (a : Efficient p) (b : Ready m x s)
    {h : U → Logbook} (u : Expr m x f) (z : Expr m x (fun i => encoded (h i))) :
    Expr m x (fun i => pairCode (p.select (f i) (s i) (h i))) := by
  have l := b.info.pack3 b.tape z
  have q := l.call a.select
  have v := (q.lenEq b.n).both (checkLog a.mask true u q z)
  exact q.pack2 (v.pack3 (b.n.pack3 u b.key) (b.tape.pack3 l q))

lemma Efficient.acceptE (a : Efficient p) (b : Ready m x s)
    {h : U → Logbook} (ok : Expr m x f) (u : Expr m x g) (z : Expr m x (fun i => encoded (h i))) :
    Expr m x (fun i => p.accept (f i) (g i) (s i) (h i)) :=
  (ok.eq (.lit _ _ [true])).both ((checkLog a.mask false u b.target z).both
    (((b.info.pack2 z).call a.final).eq (.lit _ _ [true])))

lemma stageDE (p : Setup) (w : Expr m x f) : Ready m x (p.stageD ∘ f) := by
  have z := w.fst.snd.fst
  have v := w.fst.snd.snd.fst
  exact ⟨z.fst.unary,z.snd.snd.fst,v.snd.fst.pack3 v.snd.snd.fst w.snd.fst,v.fst,
    z.fst.unary.bd p.a.c p.a.d,v.snd.snd.fst⟩

lemma Efficient.runDE (a : Efficient p) (w : Expr m x f) (r : Expr m x g) :
    Expr m x (fun i => p.runD (f i) (g i)) := by
  have b := stageDE p w
  exact a.acceptE b w.fst.fst w.fst.snd.fst.snd.fst (b.logE a.prove a.value a.second false r)

lemma argCE (w : Expr m x f) : Expr m x (argC ∘ f) :=
  w.fst.unary.pack2 w.snd.snd.fst
lemma costCE (p : Setup) (w : Expr m x f) :
    Expr m x (fun i => marks (p.costC (f i))) := (argCE w).unary.bd p.c p.d

set_option maxHeartbeats 1000000 in
lemma Efficient.runAE (a : Efficient p) (w : Expr m x f) (r : Expr m x g) :
    Expr m x (fun i => pairCode (p.runA (f i) (g i))) := by
  let k i := p.costC (f i)
  let t i := p.time (field (f i)).length
  let b i := p.stageA (f i) (p.keys (f i) ((g i).take (k i))) (((g i).drop (k i)).take (t i))
  have c := costCE p w
  have h := w.fst.unary.bd p.a.c p.a.d
  have y := ((argCE w).pack2 (r.take c)).call a.gen
  have B : Ready m x b :=
    ⟨w.fst.unary,y.snd.fst,w.fst.unary.pack3 y.fst w.snd.snd.snd.fst,
      (r.drop c).take h,h,.nil _ _⟩
  exact a.selectE B w.snd.fst (B.logE a.prove a.value a.first true ((r.drop c).drop h))

lemma makeFeasible {Y : Type} (F : Bits → Bits → Y) (enc : Y → Bits) (c d : ℕ)
    (h : Expr List.length (id : Bits → Bits) (fun w => enc (F (field w) (field (rest w))))) :
    feasible (⟨c,d,F⟩ : Coins Bits Y) id enc := by
  refine ⟨_,h.finish,?_⟩
  intro w r _
  simp

lemma Efficient.feasA (a : Efficient p) (c d : ℕ) : feasible (p.samplerA c d) id pairCode := by
  have w := Expr.arg (Bound.self (List.length (α := Bool))) (f := id)
  exact makeFeasible _ _ _ _ (a.runAE w.fst w.snd.fst)
lemma Efficient.feasD (a : Efficient p) (c d : ℕ) : feasible (p.samplerD c d) id id := by
  have w := Expr.arg (Bound.self (List.length (α := Bool))) (f := id)
  exact makeFeasible _ _ _ _ (a.runDE w.fst w.snd.fst)

lemma reserveDBound (p : Setup) : Bound List.length p.reserveD := by
  have w := Expr.arg (Bound.self (List.length (α := Bool))) (f := id)
  have b := stageDE p w
  exact (b.cap.size.mul (b.blockE p.e).size).le (by simp [reserveD])

lemma Efficient.reserveABound (a : Efficient p) :
    Bound (fun j : Bits × Bits => j.1.length) (fun j => p.reserveA j.1 j.2) := by
  let m := fun j : Bits × Bits => j.1.length
  let f := Prod.fst (α := Bits) (β := Bits)
  have w : Expr m f f := .arg (.self m)
  have n := w.fst.unary
  have k : Bound m (fun j => p.costC j.1) := (costCE p w).size.le (by simp [f])
  have b : Size m (fun j => j.2.take (p.costC j.1)) := k.le (by simp)
  have sz := fast_size a.gen (sizeTwo (argCE w).size b)
  have key := (Expr.arg sz).snd.fst.size
  have t : Bound m (fun j => p.time (field j.1).length) :=
    (n.bd p.a.c p.a.d).size.le (by simp [f,time])
  have bl := (sizePack n.size (sizeTwo key n.size)).bd p.e.c p.e.d
  exact (k.add t).add (t.mul bl)

variable {ca da cd dd : ℕ}
def EnoughA (p : Setup) (ca da : ℕ) :=
  ∀ w r, p.reserveA w r ≤ budget ca da w.length
def EnoughD (p : Setup) (cd dd : ℕ) :=
  ∀ w, p.reserveD w ≤ budget cd dd w.length

lemma phaseA (he : Correct p.e P) (hb : EnoughA p ca da)
    (w : Bits) (F : Bits × Bits → ℝ) :
    (toss (p.samplerA ca da) id w F) =
      average (p.costC w) fun i => average (p.time (field w).length) fun j =>
        let s := p.stageA w (p.keys w (List.ofFn i)) (List.ofFn j)
        conversation p.a.first (rule P p.e.value true s) s.info s.tape s.cap
          (fun h => F (p.select (field (rest w)) s h)) s.cap [] := by
  let k := p.costC w
  let t := p.time (field w).length
  let b := budget ca da w.length
  have h (r : Bits) : k+t+(p.stageA w (p.keys w (r.take k)) []).cap *
      block p.e (p.stageA w (p.keys w (r.take k)) []) ≤ b := hb w r
  have hk : k+t ≤ b := (Nat.le_add_right ..).trans (h [])
  let f := fun v (r : Bits) => F (p.workA w (p.keys w v) (r.take t) (r.drop t))
  change (average b fun i => f ((List.ofFn i).take k) ((List.ofFn i).drop k)) = _
  rw [splitAvg (show k ≤ b by omega) f]
  apply congrArg (average k)
  funext i
  let z := p.keys w (List.ofFn i)
  let g := fun v r => F (p.workA w z v r)
  change (average (b-k) fun j => g ((List.ofFn j).take t) ((List.ofFn j).drop t)) = _
  rw [splitAvg (show t ≤ b-k by omega) g]
  apply congrArg (average t)
  funext j
  let s := p.stageA w z (List.ofFn j)
  have hs : s.cap * block p.e s ≤ b-k-t := by
    have u := h (List.ofFn i)
    rw [List.take_of_length_le (show (List.ofFn i).length ≤ k by simp)] at u
    change k+t+s.cap*block p.e s ≤ b at u
    omega
  exact he.logLaw s true p.a.first (fun h => F (p.select (field (rest w)) s h)) _ hs

lemma phaseD (he : Correct p.e P) (hb : EnoughD p cd dd)
    (ok : Bits) (n : ℕ) (u k w l x y : Bits) :
    let s := p.secondScene n k w l x y
    (toss (p.samplerD cd dd) id (pack [save ok n u k w l x,y]) fun b =>
      if b = [true] then (1:ℝ) else 0) =
    conversation p.a.second (rule P p.e.value false s) s.info w s.cap
      (fun g => if ok = [true] ∧ testAll (allowed false p.M u x) g ∧
        p.a.finalBit (pack [s.info,encoded g]) = [true] then 1 else 0) s.cap [] := by
  intro s
  let v := pack [save ok n u k w l x,y]
  have bound : s.cap * block p.e s ≤ budget cd dd v.length := by
    have H := hb v
    unfold reserveD at H
    rw [show p.stageD v = s from p.loadSaved ..] at H
    exact H
  let F := fun g => if ok = [true] ∧ testAll (allowed false p.M u x) g ∧
      p.a.finalBit (pack [s.info,encoded g]) = [true] then (1:ℝ) else 0
  refine Eq.trans ?_ (he.logLaw s false p.a.second F _ bound)
  apply congrArg (average (budget cd dd v.length))
  funext i
  change (if p.runD v (List.ofFn i) = [true] then (1:ℝ) else 0) = _
  have a : field (field v) = ok := by simp [v,save]
  have b : field (rest (prev v)) = u := by simp [prev,v,save]
  rw [runD,show p.stageD v = s from p.loadSaved ..,a,b]
  change (if flag _ = [true] then (1:ℝ) else 0) = F _
  have eq (P : Prop) : flag P = [true] ↔ P := by by_cases e : P <;> simp [e]
  simp only [eq,F]; rfl

lemma phaseD_zero (he : Correct p.e P) (s : Scene) :
    conversation p.a.second (rule P p.e.value false s) s.info s.tape s.cap
      (fun _ => 0) s.cap [] = 0 := by
  rw [← he.logLaw s false p.a.second (fun _ => 0) _ (le_refl _),av_const]

lemma pre_rule (P : Coins Bits Bits) (V : MapBits) (s : Scene) :
    rule P V true s = oracle P V s.n s.key := by
  funext q use
  simp [rule]
lemma post_rule (P : Coins Bits Bits) (V : MapBits) (s : Scene) :
    rule P V false s = (fun q use => if q = s.target then use [] else oracle P V s.n s.key q use) := by
  funext q use
  by_cases h : q = s.target <;> simp [rule,h]

lemma all_pre (M : MapBits) (u x : Bits) (h : Logbook) :
    testAll (allowed true M u x) h ↔
      x ∉ h.map Prod.fst ∧ (∀ q ∈ h.map Prod.fst, q = x ∨ M (pack [u,q]) ≠ [true]) := by
  constructor
  · intro H
    exact ⟨fun hx => (H x hx).1 rfl rfl,fun q hq => (H q hq).2⟩
  · rintro ⟨fresh,H⟩ q hq
    exact ⟨fun _ eq => fresh (eq ▸ hq),H q hq⟩
lemma all_post (M : MapBits) (u x : Bits) (g : Logbook) :
    testAll (allowed false M u x) g ↔
      ∀ q ∈ g.map Prod.fst, q = x ∨ M (pack [u,q]) ≠ [true] := by
  simp [testAll,allowed]

def trial (D : Coins Bits Bits) (M : MapBits) (n : ℕ) (u : Bits)
    (Y : Bits → Draw n → Bits) (z : Bits × Bits) :=
  if z.1.length = n ∧ M (pack [u,z.1]) = [true] then
    average n fun r => toss D id (pack [z.2,Y z.1 r]) fun b => if b = [true] then 1 else 0
  else 0

def score (p : Setup) (u x v : Bits) (h g : Logbook) : ℝ :=
  if p.M (pack [u,x]) = [true] ∧
    (∀ q ∈ (h++g).map Prod.fst, q = x ∨ ¬ p.M (pack [u,q]) = [true]) ∧
    p.a.finalBit (pack [v,encoded g]) = [true] then 1 else 0

def result (p : Setup) (P : Coins Bits Bits) (n : ℕ) (u k w l x : Bits)
    (h : Logbook) (Y : Bits → Draw n → Bits) :=
  if x.length ≠ n ∨ x ∈ h.map Prod.fst then 0 else
  average n fun r =>
    let s := p.secondScene n k w l x (Y x r)
    conversation p.a.second (rule P p.e.value false s) s.info w s.cap
      (score p u x s.info h) s.cap []

lemma score_eq (p : Setup) (n : ℕ) (u x v : Bits) (h g : Logbook)
    (len : x.length = n) (fresh : x ∉ h.map Prod.fst) (mask : p.M (pack [u,x]) = [true]) :
    (if flag (x.length = n ∧ testAll (allowed true p.M u x) h) = [true] ∧
        testAll (allowed false p.M u x) g ∧ p.a.finalBit (pack [v,encoded g]) = [true]
      then (1:ℝ) else 0) = score p u x v h g := by
  have eq (P : Prop) : flag P = [true] ↔ P := by by_cases e : P <;> simp [e]
  simp only [score,eq,all_pre,all_post,List.map_append,List.forall_mem_append,
    mask,len,fresh,not_false_eq_true,true_and,and_assoc]

set_option maxHeartbeats 1200000 in
lemma savedTrial (he : Correct p.e P) (hb : EnoughD p cd dd)
    (n : ℕ) (u k w l x : Bits) (h : Logbook) (Y : Bits → Draw n → Bits) :
    trial (p.samplerD cd dd) p.M n u Y
      (x,save (flag (x.length = n ∧ testAll (allowed true p.M u x) h)) n u k w l x) =
    result p P n u k w l x h Y := by
  simp only [trial,result]
  by_cases len : x.length = n
  · by_cases fresh : x ∈ h.map Prod.fst
    · rw [if_pos (Or.inr fresh)]
      split
      · refine Eq.trans ?_ (av_const n 0)
        apply congrArg (average n)
        funext i
        rw [phaseD he hb]
        simp only [all_pre,fresh,not_true_eq_false,false_and,and_false,flag_no,not_false_eq_true,
          reduceCtorEq,ite_false]
        exact phaseD_zero he (p.secondScene n k w l x (Y x i))
      · rfl
    · rw [if_neg (show ¬(x.length ≠ n ∨ x ∈ h.map Prod.fst) by tauto)]
      by_cases mask : p.M (pack [u,x]) = [true]
      · rw [if_pos ⟨len,mask⟩]
        apply congrArg (average n)
        funext i
        rw [phaseD he hb]
        simp only [score_eq p n u x _ h _ len fresh mask]
      · rw [if_neg (show ¬(x.length = n ∧ p.M (pack [u,x]) = [true]) by tauto)]
        symm
        refine Eq.trans ?_ (av_const n 0)
        apply congrArg (average n)
        funext i
        unfold score
        simp only [mask,false_and,ite_false]
        exact phaseD_zero he (p.secondScene n k w l x (Y x i))
  · simp [len]

variable {C : Coins Bits (Bits × Bits)}
structure KeysOk (p : Setup) (C : Coins Bits (Bits × Bits)) : Prop where
  c : p.c = C.c
  d : p.d = C.d
  eval : ∀ w r, List.length r = width C id w →
    p.gen (pack [w,r]) = pairCode (C.run w r)

lemma firstLaw (he : Correct p.e P) (hb : EnoughA p ca da)
    (hc : KeysOk p C) (n : ℕ) (u j ad : Bits) (F : Bits × Bits → ℝ) :
    (toss (p.samplerA ca da) id (pack [marks n,u,j,ad]) F) =
      toss C id (pack [marks n,j]) fun z => average (p.time n) fun r =>
        let s := p.firstScene n ad z (List.ofFn r)
        conversation p.a.first (oracle P p.e.value n z.2) s.info s.tape s.cap
          (fun h => F (p.select u s h)) s.cap [] := by
  let w := pack [marks n,u,j,ad]
  have a : argC w = pack [marks n,j] := by simp [argC,w]
  have c : p.costC w = width C id (pack [marks n,j]) := by
    rw [costC,a,hc.c,hc.d]; rfl
  have k (i : Draw (width C id (pack [marks n,j]))) :
      p.keys w (List.ofFn i) = C.run (pack [marks n,j]) (List.ofFn i) := by
    simp only [keys,a,hc.eval _ _ List.length_ofFn,pairCode,field_pack,rest_pack]
  change toss _ _ w _ = _
  rw [phaseA he hb,c]
  unfold toss
  apply congrArg (average _)
  funext i
  rw [k,show (field w).length = n by simp [w]]
  simp only [w,stageA,field_pack,rest_pack,marks_len,pre_rule,firstScene]

end
end BoundedPlay

open BoundedPlay

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_tcs500_7455_verifiable_random_functions_from_one_way_R1.H4 := by
  intro C V P M a hC hV hP hM hf hs hg hb
  obtain ⟨G,hG,eG⟩ := hC
  obtain ⟨T,hT,eT⟩ := hP
  let p : Setup := ⟨⟨T,V,P.c,P.d⟩,a,M,G,C.c,C.d⟩
  have eff : Efficient p := ⟨hG,hT,hV,hM,hf,hs,hg,hb⟩
  have he : Correct p.e P := ⟨rfl,rfl,eT⟩
  have hc : KeysOk p C := ⟨rfl,rfl,eG⟩
  obtain ⟨ca,da,H⟩ := eff.reserveABound
  obtain ⟨cd,dd,K⟩ := reserveDBound p
  have ha : EnoughA p ca da := fun w r => H (w,r)
  have hd : EnoughD p cd dd := K
  refine ⟨p.samplerA ca da,p.samplerD cd dd,eff.feasA _ _,eff.feasD _ _,?_⟩
  intro ad n u j Y
  refine Eq.trans (firstLaw he ha hc n u j (ad n) (trial (p.samplerD cd dd) p.M n u Y)) ?_
  simp only [Setup.firstScene,Setup.select,savedTrial he hd,result,post_rule,Setup.secondScene]
  unfold score oracle
  rfl
