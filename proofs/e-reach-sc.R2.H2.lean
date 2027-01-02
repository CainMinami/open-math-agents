import OMAReductions.R_e_reach_sc_R2
-- Credit: @Zac0dev

open OMA.S_e_reach_sc

namespace UnarySearch

noncomputable section

def adv (u : Bits) (i : ℤ) (d : Direction) :=
  max 0 (min ((u.length + 1 : ℕ) : ℤ) (moved i d))

lemma valid (u : Bits) (i : ℤ) (d : Direction) :
    0 ≤ adv u i d ∧ adv u i d ≤ (u.length : ℤ) + 1 := by
  unfold adv
  omega

lemma still {u : Bits} {i : ℤ} (h : 0 ≤ i ∧ i ≤ (u.length : ℤ) + 1) :
    adv u i .stay = i := by
  simp only [adv, moved]
  omega

/- Each stack occupies the positive cells of one tape. The top is under
the head. A popped cell can be ignored until the next push overwrites it. -/
inductive Op (A : Type) where
  | hold
  | push (a : A)
  | pop
  deriving Fintype

variable {A J Q : Type}

def edit : Op A → List A → List A
  | .hold, l => l
  | .push a, l => a :: l
  | .pop, l => l.tail

def motion : Op A → Option A → Direction
  | .push _, _ => .forward
  | .pop, some _ => .back
  | _, _ => .stay

def tops (s : J → List A) (j : J) := (s j).head?

def small (L : ℕ) (s : J → List A) := ∀ j, (s j).length ≤ L

abbrev Prog (Q J A : Type) :=
  Q → InputSymbol → (J → Option A) → Bool ⊕ (Q × Direction × (J → Op A))

inductive Runs (f : Prog Q J A) (u : Bits) (L : ℕ) (b : Bool) :
    Q → ℤ → (J → List A) → ℕ → Prop
  | halt {q i s t} (sz : small L s) (ht : 1 ≤ t)
      (h : f q (readInput u i) (tops s) = .inl b) : Runs f u L b q i s t
  | step {q i s t q' d op t'} (sz : small L s) (ht : t' + 1 ≤ t)
      (h : f q (readInput u i) (tops s) = .inr (q',d,op))
      (next : Runs f u L b q' (adv u i d) (fun j => edit (op j) (s j)) t') :
      Runs f u L b q i s t

lemma Runs.bound {f : Prog Q J A} {u L b q i s t} (r : Runs f u L b q i s t) :
    small L s := by cases r <;> assumption

section Compile

variable [Fintype Q] [Fintype J] [DecidableEq J] [Fintype A]

def enc (x : Option A) : Fin (Fintype.card A + 1) :=
  x.elim 0 fun a => ((Fintype.equivFin A) a).succ

def dec (x : Fin (Fintype.card A + 1)) : Option A :=
  Fin.cases none (fun i => some ((Fintype.equivFin A).symm i)) x

@[simp] lemma decode (x : Option A) : dec (enc x) = x := by
  cases x <;> simp [enc, dec]

abbrev Phase (Q J A : Type) := Q ⊕ (Q × (J → Op A))

def compile (f : Prog Q J A) (q₀ : Q) : Machine where
  s := Fintype.card (Phase Q J A)
  a := Fintype.card A
  k := Fintype.card J
  table q x y :=
    let e := Fintype.equivFin J
    let v := fun j => dec (A := A) (y (e j))
    match (dec (A := Phase Q J A) q).getD (.inl q₀) with
    | .inl p =>
      match f p x v with
      | .inl b => .finish b
      | .inr (p',d,o) => .proceed (enc (some (.inr (p',o) : Phase Q J A))) d y
          fun k => motion (o (e.symm k)) (v (e.symm k))
    | .inr (p',o) =>
      .proceed (enc (some (.inl p' : Phase Q J A))) .stay
        (fun k => match o (e.symm k) with
          | .push a => enc (some a)
          | _ => y k) (fun _ => .stay)

def Tape (l : List A) (p : ℤ) (c : ℤ → Fin (Fintype.card A + 1)) : Prop :=
  p = l.length ∧ ∀ n : ℕ, n ≤ l.length → c (p - n) = enc l[n]?

lemma Tape.read {l : List A} {p c} (h : Tape l p c) : c p = enc l.head? := by
  simpa [List.head?_eq_getElem?] using h.2 0 (Nat.zero_le _)

lemma Tape.move {l : List A} {p c} (h : Tape l p c) (o : Op A) :
    let r := moved p (motion o l.head?)
    Tape (edit o l) r (fun i => if i = r then
      (match o with | .push a => enc (some a) | _ => c r) else c i) := by
  obtain ⟨rfl,h⟩ := h
  cases o with
  | push a =>
    simp only [motion, moved, edit, Tape, List.length_cons, Nat.cast_add, Nat.cast_one, true_and]
    intro n hn
    cases n with
    | zero => simp
    | succ n =>
      erw [if_neg (show (l.length : ℤ) + 1 - ↑(n+1) ≠ ↑l.length + 1 by omega), show (l.length : ℤ) + 1 - ↑(n+1) = l.length - (n:ℤ) by omega]
      exact h n (by omega)
  | hold =>
    simp only [motion, moved, edit, Tape, true_and]
    intro n hn
    by_cases e : (l.length : ℤ) - ↑n = ↑l.length
    · erw [if_pos e]; rw [← h n hn, e]
    · erw [if_neg e]; exact h n hn
  | pop =>
    cases l with
    | nil => simpa [motion, moved, edit, Tape, Tape] using h
    | cons a l =>
      simp only [List.head?_cons, motion, moved, edit, Tape, List.tail_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right, true_and]
      intro n hn
      have e := h (n+1) (by simp [hn])
      rw [show (↑(a :: l).length : ℤ) - ↑(n+1) = l.length - (n:ℤ) by
        simp only [List.length_cons]; omega] at e
      split
      · rename_i eq; rw [← eq]; exact e
      · exact e

def box (M : Machine) (z : Position M) (L : ℕ) :=
  ∀ j, 0 ≤ z.low j ∧ z.high j ≤ (L : ℤ)

def cost (M : Machine) := (M.a.log2 + 1) * M.k

lemma box_cost {M : Machine} {z : Position M} {L} (h : box M z L) :
    workBits M z ≤ cost M * (L+1) := by
  rw [workBits, cost, mul_assoc, List.sum_ofFn]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _j : Fin M.k, (L+1) := Finset.sum_le_sum fun j _ => by have := h j; omega
    _ = _ := by simp

def advance {M : Machine} (u : Bits) (z : Position M) (q : Fin (M.s+1)) (d : Direction)
    (w : Fin M.k → Fin (M.a+1)) (m : Fin M.k → Direction) : Position M :=
  let p := fun j => moved (z.heads j) (m j)
  ⟨q, adv u z.inputPos d, p, fun j i => if i = z.heads j then w j else z.cells j i,
    fun j => min (z.low j) (p j), fun j => max (z.high j) (p j)⟩

lemma advance_box {M : Machine} {u z q d w m L} (h : box M z L)
    (g : ∀ j, 0 ≤ moved (z.heads j) (m j) ∧ moved (z.heads j) (m j) ≤ (L:ℤ)) :
    box M (advance u z q d w m) L := by
  intro j
  simp only [advance]
  have := h j
  have := g j
  omega


def view (M : Machine) (z : Position M) := fun j => z.cells j (z.heads j)

def act (M : Machine) (u : Bits) (z : Position M) :=
  M.table z.state (readInput u z.inputPos) (view M z)

lemma one {M : Machine} {u z q d w m t}
    (h : act M u z = .proceed q d w m) :
    runFor M u (t+1) z = runFor M u t (advance u z q d w m) := by
  rw [runFor]
  unfold act view at h
  rw [h]
  rfl

lemma unchanged {M : Machine} (u : Bits) (z : Position M) q d m :
    (advance u z q d (view M z) m).cells = z.cells := by
  funext j i
  simp only [advance, view]
  split <;> simp_all

set_option maxHeartbeats 1200000 in
lemma realize (f : Prog Q J A) (q₀ : Q) {u L b q i s t}
    (r : Runs f u L b q i s t) (z : Position (compile f q₀))
    (state : (dec (A := Phase Q J A) z.state).getD (.inl q₀) = .inl q)
    (ip : z.inputPos = i)
    (tapes : ∀ j, Tape (s ((Fintype.equivFin J).symm j)) (z.heads j) (z.cells j))
    (sz : box _ z L) (N : ℕ) (ht : 2*t ≤ N) :
    ∃ w, runFor (compile f q₀) u N z = some (b,w) ∧ w ≤ cost (compile f q₀) * (L+1) := by
  let e := Fintype.equivFin J
  let M := compile f q₀
  induction r generalizing z N with
  | @halt q i s t _ ht' h =>
    have read : (fun j => dec (A := A) (view M z (e j))) = tops s := by
      funext j
      unfold view
      erw [(tapes (e j)).read, decode]
      simp [tops,e]
    have ha : act M u z = .finish b := by
      unfold act
      have rd := fun j => congrFun read j
      simp only [M, compile, e] at rd
      simp only [M, compile, ip, state, rd, h]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    refine ⟨_,?_,box_cost sz⟩
    rw [runFor]
    unfold act view at ha
    rw [ha]
  | @step q i s t q' d o t' _ time h tail ih =>
    have read : (fun j => dec (A := A) (view M z (e j))) = tops s := by
      funext j
      unfold view
      erw [(tapes (e j)).read, decode]
      simp [tops,e]
    let m := fun j => motion (o (e.symm j)) (tops s (e.symm j))
    let mid := enc (some (.inr (q',o) : Phase Q J A))
    have ha : act M u z = .proceed mid d (view M z) m := by
      unfold act
      have rd := fun j => congrFun read j
      simp only [M, compile, e] at rd
      simp only [M, compile, ip, state, rd, h]
      rfl
    let y := advance (M := M) u z mid d (view M z) m
    let w := fun j => match o (e.symm j) with
      | .push a => enc (some a)
      | _ => view M y j
    let fin := enc (some (.inl q' : Phase Q J A))
    have hb : act M u y = .proceed fin .stay w (fun _ => .stay) := by
      simp only [act, y, advance, mid, M, compile, decode, Option.getD_some]
      rfl
    let x := advance (M := M) u y fin .stay w (fun _ => .stay)
    have tx : ∀ j, Tape (edit (o (e.symm j)) (s (e.symm j))) (x.heads j) (x.cells j) := by
      intro j
      have cy : y.cells = z.cells := unchanged _ _ _ _ _
      simp only [x, advance, w, view, cy, moved]
      exact (tapes j).move (o (e.symm j))
    have g (j) : 0 ≤ y.heads j ∧ y.heads j ≤ (L:ℤ) := by
      change 0 ≤ x.heads j ∧ x.heads j ≤ (L:ℤ)
      rw [(tx j).1]
      have := tail.bound (e.symm j)
      omega
    have by' : box M y L := advance_box sz g
    have bx : box M x L := advance_box by' g
    obtain ⟨n,hn⟩ : ∃ n, N = n+1+1 := ⟨N-2,by omega⟩
    rw [hn, one ha, one hb]
    apply ih x _ _ tx bx n (by omega)
    · change (dec (A := Phase Q J A) fin).getD _ = _
      rw [show fin = enc (some (.inl q' : Phase Q J A)) from rfl, decode]
      rfl
    · change adv u (adv u z.inputPos d) .stay = _
      rw [still (valid ..), ip]

lemma compiled (f : Prog Q J A) (q₀ : Q) {u L b t}
    (r : Runs f u L b q₀ 0 (fun _ => []) t) {N} (ht : 2*t ≤ N) :
    ∃ w, run (compile f q₀) u N = some (b,w) ∧ w ≤ cost (compile f q₀) * (L+1) := by
  unfold run
  apply realize f q₀ r _ _ rfl _ _ N ht
  · rfl
  · intro j
    exact ⟨rfl, fun n hn => by have : n = 0 := by simpa using hn
                               subst n; rfl⟩
  · intro j; simp

end Compile


/- The three binary counters are stored together, low bits first. A missing
digit says that the entire remaining suffix of that counter is zero. -/
abbrev R := Fin 3
abbrev V := R → ℕ
abbrev Col := R → Option Bool

inductive Delta where
  | inc | dec | keep | clear
  deriving DecidableEq

instance : Fintype Delta := ⟨{.inc,.dec,.keep,.clear}, by intro i; cases i <;> simp⟩

def val : Delta → ℕ → ℕ
  | .inc, n => n+1
  | .dec, n => n-1
  | .keep, n => n
  | .clear, _ => 0

def digit (n : ℕ) : Option Bool :=
  if n = 0 then none else some (decide (n%2 = 1))

def carry : Delta → Option Bool → Delta
  | .inc, some true => .inc
  | .dec, some false => .dec
  | .clear, _ => .clear
  | _, _ => .keep

def bit (o : Delta) (x : Option Bool) : Option Bool :=
  some (decide (val o (match x with
    | none => 0 | some false => 2 | some true => 1) % 2 = 1))

def glue (x y : Option Bool) : Option Bool :=
  if x = some true then some true else if y = none then none else some false

lemma arith (o : Delta) (n : ℕ) :
    val (carry o (digit n)) (n/2) = val o n / 2 ∧
    glue (bit o (digit n)) (digit (val o n / 2)) = digit (val o n) := by
  by_cases hn : n = 0
  · subst n; cases o <;> decide
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> cases o <;>
    simp [digit, hn, h, val, carry, glue, bit] <;>
    (try split_ifs) <;> (try simp_all) <;> (try omega) <;>
    constructor <;> first | omega | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)

abbrev Change := R → Delta

def half (v : V) : V := fun j => v j / 2
def col (v : V) : Col := fun j => digit (v j)
def update (o : Change) (v : V) : V := fun j => val (o j) (v j)
def fits (D : ℕ) (v : V) := ∀ j, v j < 2^D

def cols : ℕ → V → List Col
  | 0, _ => []
  | d+1, v => col v :: cols d (half v)

@[simp] lemma clen (d v) : (cols d v).length = d := by
  induction d generalizing v <;> simp_all [cols]

lemma half_fits {d v} (h : fits (d+1) v) : fits d (half v) := by
  intro j
  have := h j
  rw [pow_succ] at this
  unfold half
  omega

lemma trivial_vec {v} (h : fits 0 v) : v = 0 := by
  funext j
  have := h j
  simpa using this

def peek (l : List Col) : Col := l.head?.getD (fun _ => none)

lemma peek_cols {d v} (h : fits d v) : peek (cols d v) = col v := by
  cases d with
  | zero => rw [trivial_vec h]; rfl
  | succ => rfl

abbrev Control (Q J A : Type) :=
  Q → InputSymbol → (J → Option A) → (R → Bool) →
    Bool ⊕ (Q × Direction × (J → Op A) × Change)

inductive Stage (Q : Type) where
  | main (q : Q)
  | down (q : Q) (o : Change)
  | up (q : Q)
  deriving Fintype

abbrev Sym (A : Type) := A ⊕ Col

def pack (s : J → List A) (l r : List Col) : J ⊕ Bool → List (Sym A)
  | .inl j => (s j).map Sum.inl
  | .inr false => l.map Sum.inr
  | .inr true => r.map Sum.inr

def emb {B C : Type} (f : B → C) : Op B → Op C
  | .pop => .pop
  | .push a => .push (f a)
  | .hold => .hold

def ops (o : J → Op A) (a b : Op Col) : J ⊕ Bool → Op (Sym A)
  | .inl j => emb Sum.inl (o j)
  | .inr false => emb Sum.inr a
  | .inr true => emb Sum.inr b

def idle : J → Op A := fun _ => .hold

def readCol (x : Option (Sym A)) := x.bind Sum.getRight?

def column (x : Option (Sym A)) : Col := (readCol x).getD (fun _ => none)

def zeros (v : V) (j : R) : Bool := decide (v j = 0)

def extra (o : Change) : Op Col :=
  if update o 0 = 0 then .hold else .push (col (update o 0))

def lower (f : Control Q J A) : Prog (Stage Q) (J ⊕ Bool) (Sym A) :=
  fun p x y =>
  let l := y (.inr false)
  let r := y (.inr true)
  match p with
  | .main q =>
    match f q x (fun j => (y (.inl j)).bind Sum.getLeft?)
        (fun j => (column l j).isNone) with
    | .inl b => .inl b
    | .inr (q',d,o,c) => .inr (.down q' c,d,ops o .hold .hold)
  | .down q o =>
    match readCol l with
    | none => .inr (.up q,.stay,ops idle (extra o) .hold)
    | some a => .inr (.down q (fun j => carry (o j) (a j)),.stay,
        ops idle .pop (.push (fun j => bit (o j) (a j))))
  | .up q =>
    match readCol r with
    | none => .inr (.main q,.stay,ops idle .hold .hold)
    | some a => .inr (.up q,.stay,ops idle (.push (fun j => glue (a j) (column l j))) .pop)

lemma packed {L : ℕ} {s : J → List A} {l r}
    (h : small L s) (hl : List.length l ≤ L) (hr : List.length r ≤ L) :
    small L (pack s l r) := by
  rintro (j | (_|_)) <;> simp [pack,hl,hr]
  exact h j

lemma edited (s : J → List A) (l r) (o : J → Op A) (a b) :
    (fun j => edit (ops o a b j) (pack s l r j)) =
      pack (fun j => edit (o j) (s j)) (edit a l) (edit b r) := by
  funext j
  rcases j with j | (_|_)
  · cases h : o j <;> simp [ops, pack, h, emb, edit]
  · cases a <;> simp [ops,pack,emb,edit]
  · cases b <;> simp [ops,pack,emb,edit]

@[simp] lemma leftCol (s : J → List A) l r :
    readCol (tops (pack s l r) (.inr false)) = l.head? := by cases l <;> rfl
@[simp] lemma rightCol (s : J → List A) l r :
    readCol (tops (pack s l r) (.inr true)) = r.head? := by cases r <;> rfl
@[simp] lemma workTop (s : J → List A) l r j :
    (tops (pack s l r) (.inl j)).bind Sum.getLeft? = tops s j := by
  simp only [tops,pack]
  cases s j <;> rfl

lemma col_eq {s : J → List A} {d v} (h : fits d v) (r) :
    column (tops (pack s (cols d v) r) (.inr false)) = col v := by
  rw [column,leftCol]; exact peek_cols h

lemma zero_eq (v) : (fun j => (col v j).isNone) = zeros v := by
  funext j; simp [col,digit,zeros]; split <;> simp_all


variable {f : Control Q J A} {u : Bits} {L : ℕ} {b : Bool}

lemma lastCarry {D : ℕ} {o : Change} (h : fits D (update o 0)) :
    ∃ e ≤ D, fits e (update o 0) ∧ edit (extra o) [] = cols e (update o 0) := by
  by_cases eq : update o 0 = 0
  · exact ⟨0,Nat.zero_le _,by simp [fits,eq],by simp [extra,eq,edit,cols]⟩
  have pos : D ≠ 0 := by
    intro he; subst D; exact eq (trivial_vec h)
  refine ⟨1,by omega,?_,by simp [extra,eq,edit,cols]⟩
  intro j
  unfold update
  cases o j <;> decide +revert

/- After the outward sweep the return sweep annotates each bit with
whether there are any more significant nonzero bits. -/
set_option maxHeartbeats 600000 in
lemma sweep {q : Q} {i : ℤ} {s : J → List A} {r : List Col} {d D t : ℕ}
    {v : V} {o : Change}
    (ip : 0 ≤ i ∧ i ≤ (u.length:ℤ)+1) (sz : small L s)
    (dl : d ≤ D) (bd : D ≤ L) (hr : r.length + d ≤ L)
    (hv : fits d v) (ho : fits D (update o v))
    (k : ∀ e ≤ D, fits e (update o v) →
      Runs (lower f) u L b (.up q) i (pack s (cols e (update o v)) r) t) :
    Runs (lower f) u L b (.down q o) i (pack s (cols d v) r) (t + 2*d + 1) := by
  induction d generalizing D t r v o with
  | zero =>
    rw [trivial_vec hv] at *
    obtain ⟨e,he,hf,eq⟩ := lastCarry ho
    refine .step (packed sz (by simp) (by omega)) (t' := t) (by omega)
      (q' := .up q) (d := .stay) (op := ops idle (extra o) .hold) ?_ ?_
    · rfl
    · rw [still ip, edited, show cols 0 (0:V) = [] by rfl, eq]
      exact k e he hf
  | succ d ih =>
    obtain _|D := D
    · omega
    let a : Col := fun j => bit (o j) (col v j)
    let c : Change := fun j => carry (o j) (col v j)
    have he : update c (half v) = half (update o v) :=
      funext fun j => (arith (o j) (v j)).1
    have hh : fits D (update c (half v)) := he.symm ▸ half_fits ho
    refine .step (packed sz (by simp; omega) (by omega))
      (t' := t+1+2*d+1) (by omega) (q' := .down q c) (d := .stay)
      (op := ops idle .pop (.push a)) ?_ ?_
    · simp only [lower,leftCol,cols,List.head?_cons]; rfl
    rw [still ip, edited]
    refine ih (t := t+1) (r := a :: r) (by omega) (by omega) (by simp; omega)
      (half_fits hv) hh ?_
    intro e h1 h2
    rw [he] at h2 ⊢
    refine .step (packed sz (by simp; omega) (by simp; omega))
      (t' := t) le_rfl (q' := .up q) (d := .stay)
      (op := ops idle (.push (col (update o v))) .pop) ?_ ?_
    · simp only [lower, rightCol, List.head?_cons, col_eq h2]
      have eq : (fun j => glue (a j) (col (half (update o v)) j)) = col (update o v) :=
        funext fun j => (arith (o j) (v j)).2
      rw [eq]
    · rw [still ip, edited]
      apply k (e+1) (by omega)
      intro j
      have := h2 j
      rw [pow_succ]
      unfold half at this
      omega

/- A step of the counter program costs at most two traversals and
three control transitions. -/
inductive Exec (g : Control Q J A) (x : Bits) (D : ℕ) (ans : Bool) :
    Q → ℤ → (J → List A) → V → ℕ → Prop
  | halt {q i s v t} (sz : small D s) (hv : fits D v) (ht : 1 ≤ t)
      (h : g q (readInput x i) (tops s) (zeros v) = .inl ans) :
      Exec g x D ans q i s v t
  | step {q i s v t q' d o c t'} (sz : small D s) (hv : fits D v) (ht : t'+1 ≤ t)
      (h : g q (readInput x i) (tops s) (zeros v) = .inr (q',d,o,c))
      (next : Exec g x D ans q' (adv x i d) (fun j => edit (o j) (s j)) (update c v) t') :
      Exec g x D ans q i s v t

lemma Exec.bounds {q i s v t} (h : Exec f u L b q i s v t) :
    small L s ∧ fits L v := by cases h <;> exact ⟨by assumption, by assumption⟩

set_option maxHeartbeats 600000 in
lemma Exec.lowered {q i s v t} (h : Exec f u L b q i s v t)
    (d : ℕ) (hd : d ≤ L) (hv : fits d v) :
    Runs (lower f) u L b (.main q) i (pack s (cols d v) []) ((2*L+3)*t) := by
  induction h generalizing d with
  | halt sz _ ht eq =>
    refine .halt (packed sz (by simpa) (by simp)) (by nlinarith) ?_
    simp only [lower, workTop, col_eq hv, zero_eq, eq]
  | @step q i s v t q' dir o c t' sz _ time eq next ih =>
    have bound := next.bounds
    have ip := valid u i dir
    refine .step (packed sz (by simpa) (by simp))
      (t' := (2*L+3)*t'+1+2*d+1) (by nlinarith)
      (q' := .down q' c) (d := dir) (op := ops o .hold .hold) ?_ ?_
    · simp only [lower, workTop, col_eq hv, zero_eq, eq]
    rw [edited]
    refine sweep (d := d) (r := []) ip bound.1 hd le_rfl (by simpa) hv bound.2 ?_
    intro e he hf
    refine .step (packed bound.1 (by simpa) (by simp))
      (t' := (2*L+3)*t') le_rfl (q' := .main q') (d := .stay)
      (op := ops idle .hold .hold) ?_ ?_
    · rfl
    · rw [still ip,edited]
      exact ih e he hf

end


noncomputable section

variable {M : Machine} {u : Bits} {L : ℕ} {b : Bool}

abbrev Letter (M : Machine) := Fin (M.a+1)
abbrev Idx (M : Machine) := Fin M.k × Bool
abbrev Work (M : Machine) := Idx M → List (Letter M)
abbrev Cur (M : Machine) := Fin M.k → Letter M

def nth {α : Type} [Zero α] (l : List α) (n : ℕ) := l[n]?.getD 0

lemma nth_tail {α : Type} [Zero α] (l : List α) (n : ℕ) :
    nth l.tail n = nth l (n+1) := by simp [nth]

lemma nth_zero {α : Type} [Zero α] (l : List α) :
    nth l 0 = l.head?.getD 0 := by cases l <;> rfl

def pairOp {α : Type} (w : α) : Direction → Bool → Op α
  | .stay, _ => .hold
  | .back, false | .forward, true => .pop
  | _, _ => .push w

def pairRead {α : Type} [Zero α] (w : α) (a b : Option α) : Direction → α
  | .stay => w
  | .back => a.getD 0
  | .forward => b.getD 0

def Accurate {α : Type} [Zero α] (p lo hi : ℤ) (cells : ℤ → α) (a b : List α) :=
  lo ≤ p - a.length ∧ p + b.length ≤ hi ∧
  (∀ n : ℕ, nth a n = cells (p - n - 1)) ∧
  (∀ n : ℕ, nth b n = cells (p + n + 1))

lemma move_pair {α : Type} [Zero α] {p lo hi : ℤ} {cells : ℤ → α} {a b}
    (h : Accurate p lo hi cells a b) (w : α) (d : Direction) :
    let p' := moved p d
    let cells' := fun i => if i = p then w else cells i
    pairRead w a.head? b.head? d = cells' p' ∧
    Accurate p' (min lo p') (max hi p') cells'
      (edit (pairOp w d false) a) (edit (pairOp w d true) b) := by
  obtain ⟨l,r,ha,hb⟩ := h
  cases d <;> dsimp only [moved] <;> simp only [pairRead, pairOp, edit, Accurate, List.length_tail,
    List.length_cons, ← nth_zero]
  · refine ⟨?_,by omega,by omega,?_,?_⟩
    · rw [if_neg (by omega)]; simpa using ha 0
    · intro n
      rw [nth_tail, ha, if_neg (by omega)]
      congr 1; omega
    · rintro (_|n)
      · simp [nth]
      · rw [if_neg (by omega)]
        change nth b n = _
        rw [hb]; congr 1; omega
  · refine ⟨by simp,by omega,by omega,?_,?_⟩
    · intro n; rw [if_neg (by omega), ha]
    · intro n; rw [if_neg (by omega), hb]
  · refine ⟨?_,by omega,by omega,?_,?_⟩
    · rw [if_neg (by omega)]; simpa using hb 0
    · rintro (_|n)
      · simp [nth]
      · rw [if_neg (by omega)]
        change nth a n = _
        rw [ha]; congr 1; omega
    · intro n
      rw [nth_tail, hb, if_neg (by omega)]
      congr 1; omega

def faithful (z : Position M) (s : Work M) :=
  ∀ j, Accurate (z.heads j) (z.low j) (z.high j) (z.cells j) (s (j,false)) (s (j,true))

def actions (w : Cur M) (m : Fin M.k → Direction) (j : Idx M) :=
  pairOp (w j.1) (m j.1) j.2

def reads (w : Cur M) (m : Fin M.k → Direction) (a : Idx M → Option (Letter M)) : Cur M :=
  fun j => pairRead (w j) (a (j,false)) (a (j,true)) (m j)

lemma move_work {z : Position M} {s : Work M} (h : faithful z s) (x q d w m) :
    reads (M := M) w m (tops s) = view M (advance x z q d w m) ∧
    faithful (advance x z q d w m) (fun j => edit (actions (M := M) w m j) (s j)) :=
  ⟨funext fun j => (move_pair (h j) (w j) (m j)).1,
    fun j => (move_pair (h j) (w j) (m j)).2⟩

lemma work_small {z : Position M} {s : Work M} (h : faithful z s)
    (hw : workBits M z ≤ L) : small L s := by
  rintro ⟨j,t⟩
  rw [workBits,List.sum_ofFn] at hw
  have e : (z.high j - z.low j + 1).toNat ≤ L :=
    le_trans (Finset.single_le_sum (f := fun j => (z.high j - z.low j + 1).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < M.a.log2+1)) hw)
  obtain ⟨l,r,_⟩ := h j
  cases t <;> omega

lemma work_mono (z : Position M) (x q d w m) :
    workBits M z ≤ workBits M (advance x z q d w m) := by
  simp only [workBits,List.sum_ofFn,advance]
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun _ _ => by omega

lemma work_final {x n z ans w} (h : runFor M x n z = some (ans,w)) :
    workBits M z ≤ w := by
  induction n generalizing z with
  | zero => simp [runFor] at h
  | succ n ih =>
    cases e : act M x z with
    | finish a =>
      unfold act view at e
      rw [runFor,e] at h
      simp at h
      exact h.2.le
    | proceed q d ws m =>
      rw [one e] at h
      exact (work_mono ..).trans (ih h)

/- The simulated position is the sum of the left counter and the
physical input position. The latter can advance only at the separator. -/
def query (u : Bits) (z : ℕ) := List.replicate z true ++ [false] ++ u

@[simp] lemma qlen (u : Bits) (z : ℕ) : (query u z).length = z + 1 + u.length := by
  simp only [query,List.length_append,List.length_replicate]; rfl

def first : InputSymbol → Bool
  | .beforeInput => true
  | _ => false

def last : InputSymbol → Bool
  | .afterInput => true
  | _ => false

@[simp] lemma isFirst (i : ℤ) : first (readInput u i) = true ↔ i ≤ 0 := by
  unfold readInput
  split
  · simp [first, *]
  · split <;> simp [first, *]

@[simp] lemma isLast (i : ℤ) : last (readInput u i) = true ↔ (u.length:ℤ) < i := by
  unfold readInput
  split
  · simp [last]; omega
  · split
    · rename_i h; have := List.getElem?_eq_none_iff.mp h
      simp [last]; omega
    · rename_i h
      have := (List.getElem?_eq_some_iff.mp h).choose
      simp [last]; omega

def virtualRead (x : InputSymbol) (e : R → Bool) :=
  if first x then
    if e 0 then InputSymbol.beforeInput else .digit (!e 1)
  else x

def vec (l r t : ℕ) : V := ![l,r,t]

lemma virtual_eq {i : ℤ} {l r t z : ℕ} (sum : l+r = z+1)
    (pos : 0 ≤ i) (lock : 0 < i → r = 0) :
    virtualRead (readInput u i) (zeros (vec l r t)) = readInput (query u z) (l+i) := by
  simp only [virtualRead,isFirst,zeros,vec,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases h : i ≤ 0
  · have : i = 0 := by omega
    subst i
    simp only [add_zero, le_refl, if_true, readInput, query, List.append_assoc]
    by_cases hl : l = 0
    · simp [hl]
    by_cases hr : r = 0
    · rw [List.getElem?_append_right (by simp; omega)]
      have hz : l - 1 - z = 0 := by omega
      simp [hl,hr,hz]
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [hl,hr,show l-1 < z by omega]
  · have hr := lock (by omega)
    rw [if_neg h, readInput, if_neg h, readInput, if_neg (by omega)]
    unfold query
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_replicate,List.length_singleton]
    rw [show ((l:ℤ)+i).toNat - 1 - (z+1) = i.toNat-1 by omega]


def change (a b c : Delta) : Change := ![a,b,c]

lemma upd (a b c l r t) :
    update (change a b c) (vec l r t) = vec (val a l) (val b r) (val c t) := by
  funext j; fin_cases j <;> rfl

lemma vfits {l r t D} (a : l < 2^D) (b : r < 2^D) (c : t < 2^D) :
    fits D (vec l r t) := by
  intro j; fin_cases j
  · exact a
  · exact b
  · exact c

def walk (x : InputSymbol) (e : R → Bool) : Direction → Direction × Change
  | .back => if first x && !e 0 then (.stay, change .dec .inc .keep)
      else (.back,change .keep .keep .keep)
  | .forward => if e 1 then (.forward,change .keep .keep .keep)
      else (.stay,change .inc .dec .keep)
  | .stay => (.stay,change .keep .keep .keep)

def Located (u : Bits) (z : ℕ) (p i : ℤ) (l r : ℕ) :=
  0 ≤ i ∧ i ≤ (u.length:ℤ)+1 ∧ l+r = z+1 ∧ (0 < i → r = 0) ∧ p = l+i

lemma move_input {i p : ℤ} {z l r} (h : Located u z p i l r) (t) (d : Direction) :
    let y := walk (readInput u i) (zeros (vec l r t)) d
    ∃ a b, update y.2 (vec l r t) = vec a b t ∧
      Located u z (adv (query u z) p d) (adv u i y.1) a b := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e0 : zeros (vec l r t) 0 = decide (l=0) := rfl
  have e1 : zeros (vec l r t) 1 = decide (r=0) := rfl
  cases d <;> simp only [walk, e0, e1, Bool.and_eq_true, isFirst,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] <;>
    (try split_ifs) <;> simp only [upd, val] <;>
    refine ⟨_,_,rfl,?_⟩ <;> simp only [Located, adv, moved, qlen] <;> omega

/- Initialization multiplies the accumulator by twice the number of
intervals between the two endmarkers. Each round trip adds that many
units to the temporary counter. -/
inductive State (M : Machine) where
  | start
  | loop (n : Fin 109)
  | out (n : Fin 109)
  | ret (n : Fin 109)
  | transfer (n : Fin 109)
  | sim (p : Fin (M.s+1)) (a : Cur M)
  | wipe
  deriving Fintype

def search (M : Machine) : Control (State M) (Idx M) (Letter M) :=
  fun q x y e =>
  match q with
  | .start => .inr (.loop 108,.stay,idle,change .keep .keep .inc)
  | .loop n =>
    if n.val = 0 then .inr (.sim 0 0,.stay,idle,change .keep .inc .keep)
    else if e 2 then .inr (.transfer (n-1),.stay,idle,change .keep .keep .keep)
    else .inr (.out n,.stay,idle,change .keep .keep .dec)
  | .out n =>
    if last x then .inr (.ret n,.stay,idle,change .keep .keep .keep)
    else .inr (.out n,.forward,idle,change .inc .keep .keep)
  | .ret n =>
    if first x then .inr (.loop n,.stay,idle,change .keep .keep .keep)
    else .inr (.ret n,.back,idle,change .inc .keep .keep)
  | .transfer n =>
    if e 0 then .inr (.loop n,.stay,idle,change .keep .keep .keep)
    else .inr (.transfer n,.stay,idle,change .dec .keep .inc)
  | .sim p a =>
    match M.table p (virtualRead x e) a with
    | .finish true => .inl true
    | .finish false => if e 2 then .inl false
      else .inr (.wipe,.stay,idle,change .keep .keep .keep)
    | .proceed p' d w m =>
      let h := walk x e d
      .inr (.sim p' (reads (M := M) w m y), h.1, actions (M := M) w m, h.2)
  | .wipe =>
    if first x = true ∧ e 0 = true ∧ ∀ j, y j = none then
      .inr (.sim 0 0,.stay,idle,change .keep .inc .dec)
    else .inr (.wipe,.back,(fun _ => .pop),
      if e 0 then change .keep .keep .keep else change .dec .inc .keep)

abbrev E (M : Machine) := Exec (search M)

def blank (M : Machine) : Work M := fun _ => []

lemma blank_size : small L (blank M) := fun _ => Nat.zero_le _

lemma zeros0 (l r t) : zeros (vec l r t) 0 = decide (l=0) := rfl
lemma zeros2 (l r t) : zeros (vec l r t) 2 = decide (t=0) := rfl

lemma wipe_ok {i : ℤ} {l r z t T n : ℕ} {s : Work M}
    (i0 : 0 ≤ i) (i1 : i ≤ (u.length:ℤ)+1)
    (sum : l+r=z+1) (hz : z+2 < 2^L) (ht : t+1 < 2^L)
    (h : small L s) (hn : small n s) (hi : i ≤ (n:ℤ)) (hl : l ≤ n)
    (k : E M u L b (.sim 0 0) 0 (blank M) (vec 0 (z+2) t) T) :
    E M u L b .wipe i s (vec l r (t+1)) (T+n+1) := by
  induction n using Nat.strong_induction_on generalizing i l r s with
  | h n ih =>
    have hv := vfits (by omega : l < 2^L) (by omega : r < 2^L) ht
    by_cases done : i ≤ 0 ∧ l = 0 ∧ ∀ j, tops s j = none
    · obtain ⟨a,rfl,c⟩ := done
      have is : s = blank M := by
        funext j
        exact List.head?_eq_none_iff.mp (c j)
      have he : i = 0 := by omega
      have hr : r = z+1 := by omega
      subst i r s
      refine .step h hv (t' := T) (by omega)
        (q' := .sim 0 0) (d := .stay) (o := idle) (c := change .keep .inc .dec) ?_ ?_
      · simp [search,zeros0,blank,tops]
      · rw [upd,still ⟨i0,i1⟩]; exact k
    obtain _|n := n
    · exfalso
      apply done
      refine ⟨by omega,by omega,fun j => List.head?_eq_none_iff.mpr ?_⟩
      have := hn j
      simpa using this
    let c := if zeros (vec l r (t+1)) 0 then change .keep .keep .keep else change .dec .inc .keep
    refine .step h hv (t' := T+n+1) (by omega)
      (q' := .wipe) (d := .back) (o := fun _ => .pop) (c := c) ?_ ?_
    · simp only [search,isFirst,zeros0,decide_eq_true_eq,if_neg done,c]
    have eq : update c (vec l r (t+1)) = vec (l-1) (r + min 1 l) (t+1) := by
      unfold c
      simp only [zeros0,decide_eq_true_eq]
      split <;> rw [upd] <;> simp only [val] <;> congr 1 <;> omega
    rw [eq]
    have g := valid u i .back
    refine ih n (by omega) g.1 g.2 (by omega) (fun j => ?_) (fun j => ?_) ?_ (by omega)
    · simp only [edit,List.length_tail]; have := h j; omega
    · simp only [edit,List.length_tail]; have := hn j; omega
    · simp only [adv,moved]; omega


lemma extend {q i s v t T} (h : E M u L b q i s v t) (le : t ≤ T) :
    E M u L b q i s v T := by
  cases h with
  | halt a c d e => exact .halt a c (d.trans le) e
  | step a c d e r => exact .step a c (d.trans le) e r

set_option maxHeartbeats 800000 in
lemma simulate {z t T n : ℕ} {p : Position M} {s : Work M} {i l r w ans}
    (h : runFor M (query u z) n p = some (ans,w)) (hw : w ≤ L)
    (hs : faithful p s) (loc : Located u z p.inputPos i l r)
    (hz : z+t+2 < 2^L) (yes : ans = true → b = true)
    (no : ans = false → t = 0 → b = false)
    (more : ans = false → 0 < t →
      E M u L b (.sim 0 0) 0 (blank M) (vec 0 (z+2) (t-1)) T) :
    E M u L b (.sim p.state (view M p)) i s (vec l r t)
      (T + L + u.length + z + 4 + n) := by
  induction n generalizing p s i l r with
  | zero => simp [runFor] at h
  | succ n ih =>
    have sz := work_small hs ((work_final h).trans hw)
    have sum := loc.2.2.1
    have hv := vfits (by omega : l < 2^L) (by omega : r < 2^L) (by omega : t < 2^L)
    have read : virtualRead (readInput u i) (zeros (vec l r t)) =
        readInput (query u z) p.inputPos := by
      rw [loc.2.2.2.2]; exact virtual_eq sum loc.1 loc.2.2.2.1
    cases e : act M (query u z) p with
    | finish a =>
      unfold act at e
      rw [runFor] at h
      change (match M.table p.state _ (view M p) with
        | .finish a => some (a, workBits M p)
        | .proceed q d w m => runFor M (query u z) n (advance (query u z) p q d w m)) = _ at h
      rw [e] at h
      have eq : a = ans := by simpa using (congrArg (Option.map Prod.fst) h)
      subst a
      cases ans with
      | true =>
        rw [yes rfl]
        exact .halt sz hv (by omega) (by simp only [search,read,e])
      | false =>
        cases t with
        | zero =>
          rw [no rfl rfl]
          exact .halt sz hv (by omega) (by simp [search,read,e,zeros2])
        | succ t =>
          have ip := loc.2.1
          have next := more rfl (by omega)
          refine .step sz hv (t' := T + (L+u.length+z+2) + 1) (by omega)
            (q' := .wipe) (d := .stay) (o := idle) (c := change .keep .keep .keep) ?_ ?_
          · simp [search,read,e,zeros2]
          rw [still ⟨loc.1,ip⟩,upd]
          exact wipe_ok (l := l) (r := r) (s := s) loc.1 ip sum (by omega) (by omega) sz
            (fun j => by have := sz j; omega) (by omega) (by omega) next
    | proceed q d w m =>
      rw [one e] at h
      obtain ⟨a,c,eq,loc'⟩ := move_input loc t d
      obtain ⟨eq',hs'⟩ := move_work hs (query u z) q d w m
      let y := walk (readInput u i) (zeros (vec l r t)) d
      refine .step sz hv (t' := T + L + u.length + z + 4 + n) le_rfl
        (q' := .sim q (reads (M := M) w m (tops s))) (d := y.1)
        (o := actions (M := M) w m) (c := y.2) ?_ ?_
      · unfold act at e
        simp only [search, read, e, y]
      · rw [eq',show update y.2 (vec l r t) = _ from eq]
        exact ih h hs' loc'

def initPos (M : Machine) : Position M :=
  ⟨0,0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0⟩

lemma fresh (M : Machine) : faithful (initPos M) (blank M) := by
  intro j
  simp [Accurate,initPos,blank,nth]

def limit (u : Bits) := (2*(u.length+1))^108

def clockCost (u : Bits) (L H : ℕ) := L + u.length + limit u + 5 + H

set_option maxHeartbeats 800000 in
lemma enumerate {P : Bits → Prop} {H : ℕ}
    (alg : ∀ z ≤ limit u, ∃ a w n, run M (query u z) n = some (a,w) ∧
      n ≤ H ∧ w ≤ L ∧ (a = true ↔ P (query u z)))
    (hz : limit u + 2 < 2^L) (t z : ℕ) (sum : z+t = limit u) :
    ∃ ans, E M u L ans (.sim 0 0) 0 (blank M) (vec 0 (z+1) t)
      (clockCost u L H * (t+1)) ∧
      (ans = true ↔ ∃ y, z ≤ y ∧ y ≤ limit u ∧ P (query u y)) := by
  induction t using Nat.strong_induction_on generalizing z with
  | h t ih =>
    obtain ⟨a,w,n,runOk,hn,hw,iffP⟩ := alg z (by omega)
    have loc : Located u z (initPos M).inputPos 0 0 (z+1) := by
      simp [Located,initPos]; omega
    cases a with
    | true =>
      refine ⟨true,?_,iff_of_true rfl ⟨z,le_rfl,by omega,iffP.mp rfl⟩⟩
      apply extend (simulate (T := 0) (p := initPos M) runOk hw (fresh M) loc
        (by omega) (fun _ => rfl) (by simp) (by simp))
      unfold clockCost
      nlinarith
    | false =>
      have bad : ¬P (query u z) := by simpa using iffP
      cases t with
        | succ t =>
          obtain ⟨b,k,spec⟩ := ih t (by omega) (z+1) (by omega)
          refine ⟨b,?_,?_⟩
          · apply extend (simulate (p := initPos M) (T := clockCost u L H * (t+1)) runOk hw
              (fresh M) loc (by omega) (by simp) (by simp) (fun _ _ => k))
            rw [Nat.mul_succ (clockCost ..) (t+1)]
            unfold clockCost
            omega
          · rw [spec]
            constructor
            · rintro ⟨y,h,g,e⟩; exact ⟨y,by omega,g,e⟩
            · rintro ⟨y,h,g,e⟩
              have : y ≠ z := by intro eq; exact bad (eq ▸ e)
              exact ⟨y,by omega,g,e⟩
        | zero =>
          refine ⟨false,?_,?_⟩
          · apply extend (simulate (T := 0) (p := initPos M) runOk hw (fresh M) loc
              (by omega) (by simp) (by simp) (by simp))
            rw [Nat.mul_one]; unfold clockCost; omega
          · simp only [Bool.false_eq_true,false_iff]
            rintro ⟨y,h,g,e⟩
            have : y = z := by omega
            exact bad (this ▸ e)


/- Each of the following loops has a continuation with a fixed budget T.
No simulated work tape is touched during initialization. -/
abbrev Plain (M : Machine) (u : Bits) (L : ℕ) (b : Bool)
    (q : State M) (i : ℤ) (a t T : ℕ) :=
  E M u L b q i (blank M) (vec a 0 t) T

lemma baseStep {q q' : State M} {i : ℤ} {a t T N : ℕ}
    (d : Direction) (c e : Delta) (ha : a < 2^L) (ht : t < 2^L) (time : T+1 ≤ N)
    (eq : search M q (readInput u i) (tops (blank M)) (zeros (vec a 0 t)) =
      .inr (q',d,idle,change c .keep e))
    (k : Plain M u L b q' (adv u i d) (val c a) (val e t) T) :
    Plain M u L b q i a t N := by
  refine .step blank_size (vfits ha (by positivity) ht) time eq ?_
  rw [upd]; exact k

lemma at0 (u : Bits) : adv u 0 .stay = 0 := still (by omega)

lemma returning {j : Fin 109} {a t T : ℕ} (i : ℕ)
    (hi : i ≤ u.length+1) (ha : a+i < 2^L) (ht : t < 2^L)
    (k : Plain M u L b (.loop j) 0 (a+i) t T) :
    Plain M u L b (.ret j) i a t (T+i+1) := by
  induction i generalizing a with
  | zero =>
    refine baseStep (q' := .loop j) .stay .keep .keep (by omega) ht (T := T)
      (by omega) (by simp [search]) ?_
    rw [Nat.cast_zero,at0]; exact k
  | succ i ih =>
    refine baseStep (q' := .ret j) .back .inc .keep (by omega) ht (T := T+i+1)
      (by omega) (by simp [search]) ?_
    rw [show adv u (↑(i+1)) .back = (i:ℤ) by simp only [adv,moved]; omega]
    apply ih (by omega) (by simp only [val]; omega)
    rw [val,show a+1+i = a+(i+1) by omega]
    exact k

lemma outbound {j : Fin 109} {a t T i : ℕ} (r : ℕ)
    (hi : i+r = u.length+1) (ha : a+r < 2^L) (ht : t < 2^L)
    (k : Plain M u L b (.ret j) (↑(u.length+1)) (a+r) t T) :
    Plain M u L b (.out j) i a t (T+r+1) := by
  induction r generalizing a i with
  | zero =>
    refine baseStep (q' := .ret j) .stay .keep .keep (by omega) ht (T := T)
      (by omega) (by simp [search,show i = u.length+1 by omega]) ?_
    rw [still (by omega),show i = u.length+1 by omega]
    exact k
  | succ r ih =>
    refine baseStep (q' := .out j) .forward .inc .keep (by omega) ht (T := T+r+1)
      (by omega) (by simp [search,show ¬(u.length:ℤ) < i by omega]) ?_
    rw [show adv u i .forward = (↑(i+1):ℤ) by simp only [adv,moved]; omega]
    apply ih (by omega) (by simp only [val]; omega)
    rw [val,show a+1+r = a+(r+1) by omega]
    exact k

def base (u : Bits) := 2*(u.length+1)

lemma multiply {j : Fin 109} (hj : j.val ≠ 0) {a T : ℕ} (t : ℕ)
    (ha : a + base u * t < 2^L) (ht : t < 2^L)
    (k : Plain M u L b (.loop j) 0 (a + base u * t) 0 T) :
    Plain M u L b (.loop j) 0 a t (T+(base u+3)*t) := by
  induction t generalizing a with
  | zero => simpa using k
  | succ t ih =>
    rw [Nat.mul_succ, ← add_assoc, add_right_comm] at ha k
    have h := ih ha (by omega) k
    unfold base at h ha ⊢
    rw [show a+2*(u.length+1) = a+(u.length+1)+(u.length+1) by omega] at h
    have ret := returning (u.length+1) le_rfl (by omega) (by omega) h
    have out := outbound (i := 0) (u.length+1) (by omega) (by omega) (by omega) ret
    refine baseStep (q' := .out j) .stay .keep .dec (by omega) (by omega) ?_
      (by simp [search,hj,zeros2]) (by rw [at0]; exact out)
    exact le_of_eq (by ring)


lemma transfer_ok {j : Fin 109} {t T : ℕ} (a : ℕ) (ha : a+t < 2^L)
    (k : Plain M u L b (.loop j) 0 0 (a+t) T) :
    Plain M u L b (.transfer j) 0 a t (T+a+1) := by
  induction a generalizing t with
  | zero =>
    refine baseStep (q' := .loop j) .stay .keep .keep (by omega) (by omega) (T := T)
      (by omega) (by simp [search,zeros0]) ?_
    rw [at0]; simpa [val] using k
  | succ a ih =>
    refine baseStep (q' := .transfer j) .stay .dec .inc (by omega) (by omega)
      (T := T+a+1) (by omega) (by simp [search,zeros0]) ?_
    rw [at0]
    apply ih (by simp only [val]; omega)
    rw [val,show a+(t+1) = a+1+t by omega]
    exact k

def roundCost (u : Bits) := limit u + 2 + (base u+3)*limit u

lemma pow_bound (u : Bits) {p : ℕ} (hp : p ≤ 108) : base u ^ p ≤ limit u :=
  Nat.pow_le_pow_right (by unfold base; omega) hp

set_option maxHeartbeats 500000 in
lemma power_ok {T : ℕ} (hz : limit u + 2 < 2^L)
    (k : Plain M u L b (.loop 0) 0 0 (limit u) T)
    (n p : ℕ) (j : Fin 109) (hj : j.val = n) (hp : p+n = 108) :
    Plain M u L b (.loop j) 0 0 (base u ^ p) (T+roundCost u*n) := by
  induction n generalizing p j with
  | zero =>
    have : p = 108 := by omega
    have e : j = 0 := Fin.ext hj
    rw [this,e,Nat.mul_zero,Nat.add_zero]; exact k
  | succ n ih =>
    have hj' : (j-1).val = n := by
      rw [Fin.sub_val_of_le (show (1:Fin 109) ≤ j by omega)]
      simp [hj]
    have next := ih (p+1) (j-1) hj' (by omega)
    have lt := pow_bound u (show p+1 ≤ 108 by omega)
    have le := pow_bound u (show p ≤ 108 by omega)
    have tr := transfer_ok (t := 0) (base u ^ (p+1)) (by omega) next
    have loop0 : Plain M u L b (.loop j) 0 (base u ^ (p+1)) 0
        (T+roundCost u*n+base u^(p+1)+2) := by
      refine baseStep (q' := .transfer (j-1)) .stay .keep .keep (by omega) (by omega)
        (T := T+roundCost u*n+base u^(p+1)+1) (by omega)
        (by simp [search,hj,zeros2]) ?_
      rw [at0]; exact tr
    rw [pow_succ'] at loop0
    have start := multiply (L := L) (u := u) (a := 0) (j := j) (by omega) (base u ^ p)
      (by rw [zero_add,← pow_succ']; omega) (by omega) (by rw [zero_add]; exact loop0)
      (T := T+roundCost u*n+base u*base u^p+2)
    apply extend start
    have h := Nat.mul_le_mul_left (base u+3) le
    rw [← pow_succ',Nat.mul_succ (roundCost u)]
    unfold roundCost
    omega

def total (u : Bits) (L H : ℕ) :=
  clockCost u L H * (limit u+1) + 1 + roundCost u * 108 + 1

lemma initialize_ok {H : ℕ} (hz : limit u + 2 < 2^L)
    (k : E M u L b (.sim 0 0) 0 (blank M) (vec 0 1 (limit u))
      (clockCost u L H * (limit u+1))) :
    E M u L b .start 0 (blank M) 0 (total u L H) := by
  let T := clockCost u L H * (limit u+1)
  have h : Plain M u L b (.loop 0) 0 0 (limit u) (T+1) := by
    refine .step blank_size (vfits (by omega) (by omega) (by omega)) (t' := T) le_rfl
      (q' := .sim 0 0) (d := .stay) (o := idle) (c := change .keep .inc .keep)
      (by simp [search]) ?_
    rw [at0,upd]; exact k
  have p := power_ok hz h 108 0 108 rfl rfl
  rw [pow_zero] at p
  have eq : (0:V) = vec 0 0 0 := by funext j; fin_cases j <;> rfl
  rw [eq]
  refine baseStep (q' := .loop 108) .stay .keep .inc (by omega) (by omega)
    (T := T+1+roundCost u*108) le_rfl rfl ?_
  rw [at0]; exact p

def machine (M : Machine) := compile (lower (search M)) (.main .start)

def timeBound (u : Bits) (L H : ℕ) := 2*((2*L+3)*total u L H)

lemma execute {H N : ℕ} (hz : limit u + 2 < 2^L)
    (k : E M u L b (.sim 0 0) 0 (blank M) (vec 0 1 (limit u))
      (clockCost u L H * (limit u+1)))
    (ht : timeBound u L H ≤ N) :
    ∃ w, run (machine M) u N = some (b,w) ∧ w ≤ cost (machine M) * (L+1) := by
  have r := Exec.lowered (initialize_ok hz k) 0 (Nat.zero_le _) (by simp [fits])
  have eq : pack (blank M) (cols 0 0) [] = fun _ => [] := by
    funext j; rcases j with j | (_ | _) <;> rfl
  rw [eq] at r
  exact compiled _ _ r ht


/- Uniform bounds for all the queries on a given input. -/
def width (u : Bits) := (u.length+1).log2+1
def depth (k c : ℕ) (u : Bits) := (c+1)*(220*width u)^(k+1)
def duration (a c : ℕ) (u : Bits) := (c+1)*(limit u + u.length + 3)^(a+1)

lemma width_pos (u : Bits) : 0 < width u := Nat.succ_pos _

lemma query_bound (u : Bits) :
    limit u + u.length + 2 < 2^(220*width u) := by
  have h := width_pos u
  have l : u.length+1 < 2^width u := Nat.lt_log2_self
  have hb : base u ≤ 2^(2*width u) := by
    calc
      _ ≤ 2*2^width u := Nat.mul_le_mul_left 2 l.le
      _ = 2^(width u+1) := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : limit u ≤ 2^(216*width u) := by
    have z := Nat.pow_le_pow_left hb 108
    rw [← pow_mul,show 2*width u*108 = 216*width u by omega] at z
    exact z
  have lo : u.length+1 ≤ limit u := by
    have := pow_bound u (p := 1) (by decide)
    rw [pow_one,base] at this
    omega
  calc
    _ < 4*limit u := by omega
    _ ≤ 4*2^(216*width u) := Nat.mul_le_mul_left 4 hl
    _ = 2^(2+216*width u) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma room (k c : ℕ) (u : Bits) : limit u + 2 < 2^depth k c u := by
  have e : 220*width u ≤ depth k c u := by
    unfold depth
    have h := width_pos u
    have v := Nat.pow_le_pow_right (by positivity : 0 < 220*width u)
      (by omega : 1 ≤ k+1)
    rw [pow_one] at v
    exact v.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact lt_of_lt_of_le (by have := query_bound u; omega)
    (Nat.pow_le_pow_right (by decide) e)

lemma query_width {z : ℕ} (hz : z ≤ limit u) :
    width (query u z) ≤ 220*width u := by
  unfold width
  apply (Nat.log2_lt (by omega : (query u z).length+1 ≠ 0)).mpr
  rw [qlen]
  have h := query_bound u
  unfold width at h
  omega

def factor (M : Machine) (k c : ℕ) :=
  cost (machine M) * ((c+1)*220^(k+1)+1)

lemma space_cost (M : Machine) (k c : ℕ) (u : Bits) :
    cost (machine M) * (depth k c u + 1) ≤ factor M k c * width u ^ (k+1) := by
  unfold factor depth
  rw [mul_assoc (cost _),add_mul ((c+1)*220^(k+1)) 1,one_mul,mul_pow,← mul_assoc (c+1)]
  have h := width_pos u
  exact Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl
    (Nat.one_le_iff_ne_zero.mpr (by positivity : width u^(k+1) ≠ 0)))

def Poly (f : Bits → ℕ) :=
  ∃ C d : ℕ, ∀ u : Bits, f u ≤ C*(u.length+2)^d

namespace Poly

variable {f g : Bits → ℕ}

lemma const (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩
lemma len : Poly (fun u => u.length) := ⟨1,1,by simp⟩
lemma bits : Poly width := by
  refine ⟨1,1,fun u => ?_⟩
  rw [one_mul,pow_one]
  exact Nat.succ_le_succ (Nat.log2_le_self _)

lemma add (hf : Poly f) (hg : Poly g) : Poly (fun u => f u + g u) := by
  obtain ⟨a,d,h⟩ := hf
  obtain ⟨b,e,k⟩ := hg
  refine ⟨a+b,d+e,fun u => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega)))) ((k u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by omega))))

lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun u => f u * g u) := by
  obtain ⟨a,d,h⟩ := hf
  obtain ⟨b,e,k⟩ := hg
  refine ⟨a*b,d+e,fun u => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h u) (k u)

lemma pow (hf : Poly f) (n : ℕ) : Poly (fun u => f u ^ n) := by
  obtain ⟨a,d,h⟩ := hf
  refine ⟨a^n,d*n,fun u => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h u) _

lemma running (a k c : ℕ) :
    Poly (fun u => timeBound u (depth k c u) (duration a c u)) := by
  have ba : Poly base := (const 2).mul (len.add (const 1))
  have lim : Poly limit := ba.pow 108
  have dep : Poly (depth k c) := (const (c+1)).mul (((const 220).mul bits).pow (k+1))
  have dur : Poly (duration a c) :=
    (const (c+1)).mul (((lim.add len).add (const 3)).pow (a+1))
  have cc := (((dep.add len).add lim).add (const 5)).add dur
  have rc := (lim.add (const 2)).add ((ba.add (const 3)).mul lim)
  have totalCost := (((cc.mul (lim.add (const 1))).add (const 1)).add
    (rc.mul (const 108))).add (const 1)
  exact (const 2).mul ((((const 2).mul dep).add (const 3)).mul totalCost)

end Poly

end

end UnarySearch

open UnarySearch

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_e_reach_sc_R2.H2 := by
  rintro P ⟨M,a,k,c,alg⟩
  obtain ⟨C,d,hC⟩ := Poly.running a k c
  let D := factor M k c
  refine ⟨machine M,d,k,C+D,?_⟩
  intro u
  have bounded : ∀ z ≤ limit u, ∃ ans w n, run M (query u z) n = some (ans,w) ∧
      n ≤ duration a c u ∧ w ≤ depth k c u ∧ (ans = true ↔ P (query u z)) := by
    intro z hz
    obtain ⟨ans,w,h,hw,e⟩ := alg (query u z)
    refine ⟨ans,w,_,h,?_,hw.trans ?_,e⟩
    · unfold duration
      rw [qlen]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (query_width hz) _)
  have hz := room k c u
  obtain ⟨ans,h,spec⟩ := enumerate bounded hz (limit u) 0 (by simp)
  have ht := (hC u).trans (Nat.mul_le_mul (by omega : C ≤ C+D+1)
    (Nat.pow_le_pow_right (by omega : 0 < u.length+2) (by omega : d ≤ d+1)))
  obtain ⟨w,hr,hw⟩ := execute hz h ht
  refine ⟨ans,w,hr,hw.trans ((space_cost M k c u).trans ?_),?_⟩
  · exact Nat.mul_le_mul_right _ (by omega : D ≤ C+D+1)
  · simpa only [Nat.zero_le, true_and, limit, query] using spec

