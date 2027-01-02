import OMAStatements.S_minc_greenstein_permanent_spectrum_cubic_zero_one
-- Credit: @Omar3xf
/-!
# Greenstein's permanent spectrum of 3-regular zero-one matrices of order 13

The set of permanents of the `13 x 13` zero-one matrices with all row and column sums `3` is the listed
set of 335 values.

**No other value occurs.**  The rows are handled one at a time.  A state records, for the columns already met and
not yet full, how many ones they still need (`Ent.c`), the number of columns not met (`Ent.u`), and a binary tree
(`Ent.t`) that gives, for each set `S` of these columns, the number of ways to choose distinct columns in the rows
read so far that use `S` and all full columns.  The next row may always be taken through the first listed column, so
the children (`kids`) of a state cover all matrices (`kids_ok`).  For the first six rows equal states are listed once
up to the order of the columns (`L0`, ..., `L6`, with the certificates `C1`, ..., `C6`).  After that all states of the
same shape are packed into one tree whose leaves are big numbers with 22 bits per state (`regroup_ok`), and at the
end all lanes of a big number are compared with the list at once (`chkL_ok`).  The counts stay below
`3 ^ 13 < 2 ^ 21`, so the lanes never overlap.

**Every listed value occurs.**  `wits` holds one matrix for each value; `runR` computes its permanent.

All computations are done by the kernel (`decide +kernel`), on definitions written with recursors.
-/
namespace G13

inductive Tr where
  | o : Tr
  | l : Nat → Tr
  | n : Tr → Tr → Tr
inductive Act where
  | sat : Act
  | mk : Nat → Act
  | un : Nat → Act

noncomputable def nd (a b : Tr) : Tr :=
  Tr.rec (Tr.rec Tr.o (fun _ => Tr.n a b) (fun _ _ _ _ => Tr.n a b) b)
    (fun _ => Tr.n a b) (fun _ _ _ _ => Tr.n a b) a

noncomputable def addv (v : Nat) (t : Tr) : Tr :=
  Tr.rec (Tr.l v) (fun w => Tr.l (Nat.add v w)) (fun _ r ihl _ => Tr.n ihl r) t

noncomputable def add (a : Tr) : Tr → Tr :=
  Tr.rec (fun b => b) (fun v b => addv v b)
    (fun l r ihl ihr b => Tr.rec (Tr.n l r) (fun w => Tr.n (addv w l) r)
      (fun l' r' _ _ => Tr.n (ihl l') (ihr r')) b) a

noncomputable def lf (t : Tr) : Tr := Tr.rec Tr.o (fun v => Tr.l v) (fun l _ _ _ => l) t
noncomputable def rt (t : Tr) : Tr := Tr.rec Tr.o (fun _ => Tr.o) (fun _ r _ _ => r) t
noncomputable def base (t : Tr) : Nat := Tr.rec 0 (fun v => v) (fun _ _ ih _ => ih) t

noncomputable def noSat (as : List Act) : Bool :=
  List.rec true (fun a _ ih => Act.rec false (fun _ => ih) (fun _ => ih) a) as

noncomputable def drp (as : List Act) : Tr → Tr :=
  List.rec (fun t => t) (fun a as ih t => Bool.rec
    (Act.rec (ih (rt t)) (fun _ => nd (ih (lf t)) (ih (rt t))) (fun _ => nd (ih (lf t)) (ih (rt t))) a)
    t (noSat (a :: as))) as

noncomputable def row (as : List Act) : Tr → Tr :=
  List.rec (fun _ => Tr.o) (fun a as ih t =>
    Tr.rec Tr.o
      (fun v => Act.rec (drp as (Tr.l v)) (fun _ => nd (ih (Tr.l v)) (drp as (Tr.l v))) (fun _ => nd (ih (Tr.l v)) Tr.o) a)
      (fun l r _ _ => Act.rec (add (ih r) (drp as l)) (fun _ => nd (ih l) (add (ih r) (drp as l)))
        (fun _ => nd (ih l) (ih r)) a) t) as

noncomputable def res0 (i : Nat) : Tr → Tr :=
  Nat.rec (fun t => lf t)
    (fun _ ih t => Tr.rec Tr.o (fun v => Tr.l v) (fun l r _ _ => nd (ih l) (ih r)) t) i
noncomputable def res1 (i : Nat) : Tr → Tr :=
  Nat.rec (fun t => rt t)
    (fun _ ih t => Tr.rec Tr.o (fun _ => Tr.o) (fun l r _ _ => nd (ih l) (ih r)) t) i
noncomputable def pull (i : Nat) (t : Tr) : Tr := nd (res0 i t) (res1 i t)

noncomputable def shl (k : Nat) (t : Tr) : Tr :=
  Tr.rec Tr.o (fun v => Tr.l (Nat.shiftLeft v k)) (fun _ _ a b => Tr.n a b) t

noncomputable def len (c : List Nat) : Nat := List.rec 0 (fun _ _ ih => Nat.succ ih) c
noncomputable def getN (c : List Nat) : Nat → Nat :=
  List.rec (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) c
noncomputable def delN (c : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun x xs ih i => Nat.rec xs (fun j _ => x :: ih j) i) c

structure Ent where
  c : List Nat
  u : Nat
  N : Nat
  t : Tr

noncomputable def pullE (i : Nat) (e : Ent) : Ent :=
  Bool.rec e ⟨getN e.c i :: delN e.c i, e.u, e.N, pull i e.t⟩ (Nat.ble (Nat.succ i) (len e.c))
noncomputable def pullsE (is : List Nat) : Ent → Ent :=
  List.rec (fun e => e) (fun i _ ih e => ih (pullE i e)) is

/-- positions of the ones, in increasing order -/
noncomputable def ones1 (c : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun k _ ih i => Bool.rec (ih (Nat.succ i)) (i :: ih (Nat.succ i)) (Nat.beq k 1)) c
noncomputable def fst1 (c : List Nat) : Nat → List Nat :=
  List.rec (fun _ => []) (fun k _ ih i => Bool.rec (ih (Nat.succ i)) [i] (Nat.beq k 1)) c

noncomputable def markA (c : Nat) : Act := Nat.rec Act.sat (fun k _ => Act.mk (Nat.succ k)) (Nat.pred c)
noncomputable def mark (c : Nat) (as : List Act) : List Act := markA c :: as

noncomputable def app {α : Type} (a b : List α) : List α := List.rec b (fun x _ ih => x :: ih) a
noncomputable def mapp {α β : Type} (f : α → β) (a : List α) (b : List β) : List β :=
  List.rec b (fun x _ ih => f x :: ih) a

/-- all ways to mark `m` columns -/
noncomputable def choose (c : List Nat) : Nat → List (List Act) :=
  List.rec (fun m => Nat.rec [[]] (fun _ _ => []) m)
    (fun k _ ih m => Nat.rec (mapp (List.cons (Act.un k)) (ih 0) [])
      (fun m' _ => mapp (mark k) (ih m') (mapp (List.cons (Act.un k)) (ih (Nat.succ m')) [])) m) c

noncomputable def newC (as : List Act) : List Nat :=
  List.rec [] (fun a _ ih => Act.rec ih (fun k => k :: ih) (fun k => k :: ih) a) as

noncomputable def rowE (e : Ent) (as : List Act) : Ent := ⟨newC as, e.u, e.N, row as e.t⟩
noncomputable def touch (e : Ent) : Ent := ⟨3 :: e.c, Nat.pred e.u, e.N, nd e.t Tr.o⟩

/-- all children; the pivot is the head `k` of the active list `k :: cs` -/
noncomputable def kidsP (e : Ent) (k : Nat) (cs : List Nat) : List Ent :=
  mapp (fun p => rowE e (mark k p)) (choose cs 2)
   (Nat.rec [] (fun u' _ => mapp (fun p => rowE (touch e) (Act.mk 2 :: mark k p)) (choose cs 1)
     (Nat.rec [] (fun _ _ => mapp (fun p => rowE (touch (touch e)) (Act.mk 2 :: Act.mk 2 :: mark k p)) (choose cs 0) []) u')) e.u)

noncomputable def kids (e : Ent) : List Ent :=
  List.rec (Nat.rec [] (fun _ _ => kidsP (touch e) 3 []) e.u) (fun k cs _ => kidsP e k cs) e.c

noncomputable def beqL (a : List Nat) : List Nat → Bool :=
  List.rec (fun b => List.rec true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec false (fun y b' _ => Bool.rec false (ih b') (Nat.beq x y)) b) a

noncomputable def beqT (a : Tr) : Tr → Bool :=
  Tr.rec (fun b => Tr.rec true (fun _ => false) (fun _ _ _ _ => false) b)
    (fun v b => Tr.rec false (fun w => Nat.beq v w) (fun _ _ _ _ => false) b)
    (fun _ _ ihl ihr b => Tr.rec false (fun _ => false) (fun l' r' _ _ => Bool.rec false (ihr r') (ihl l')) b) a

noncomputable def beqE (a b : Ent) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (beqT a.t b.t) (Nat.beq a.N b.N)) (Nat.beq a.u b.u)) (beqL a.c b.c)

noncomputable def nthE (L : List Ent) : Nat → Ent :=
  List.rec (fun _ => ⟨[], 0, 0, Tr.o⟩) (fun e _ ih i => Nat.rec e (fun j _ => ih j) i) L

/-- a certificate `(i, pulls)` says that a child is the `i`-th listed state after the pulls -/
noncomputable def matchE (L' : List Ent) (K : List Ent) : List (Nat × List Nat) → Bool :=
  List.rec (fun _ => true) (fun k _ ih cs => List.rec false
    (fun c cs' _ => Bool.rec false (ih cs') (beqE (pullsE c.2 k) (nthE L' c.1))) cs) K
noncomputable def stepOK (L' : List Ent) (L : List Ent) : List (List (Nat × List Nat)) → Bool :=
  List.rec (fun _ => true) (fun e _ ih cs => List.rec false
    (fun c cs' _ => Bool.rec false (ih cs') (matchE L' (kids e) c)) cs) L

noncomputable def kidsL (L : List Ent) : List Ent := List.rec [] (fun e _ ih => app (kids e) ih) L

noncomputable def ins (e : Ent) (L : List Ent) : List Ent :=
  List.rec [e] (fun d l ih => Bool.rec (d :: ih)
     (Bool.rec (d :: ih) (⟨d.c, d.u, Nat.add d.N e.N, add d.t (shl (Nat.mul 22 d.N) e.t)⟩ :: l) (Nat.beq d.u e.u))
     (beqL d.c e.c)) L
noncomputable def regroup (L : List Ent) : List Ent := List.rec [] (fun e _ ih => ins e ih) L
noncomputable def sortE (e : Ent) : Ent := pullsE (ones1 e.c 0) e
noncomputable def nextD (D : List Ent) : List Ent := regroup (mapp sortE (kidsL D) [])

noncomputable def onesB (N : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 22 N)) 1) 4194303
def specMask : Nat := 1593351416465458475814111484716420452687365569411769295579188089364794741187817286665966818199483376215017056186356390575574624947162515513945828743667472695276915289138046083482047320770692079175813823805666988930618492065849183868910213669028945388941878442377654742170211611101755004680741700255608903788436877352000781207129929713685850148302189028107029859490604790933712484665806426257441478902534081040611572910216298536907686184824090180573734503134227195502834248356778171861003501542016632664222635733999096330339591987391823080327177431699568968145239262297771147523476422656

noncomputable def ge (O X a : Nat) : Nat := Nat.add X (Nat.mul O (Nat.sub 2097152 a))
/-- flags (bit 21 of every lane) of the lanes whose value is outside `[153, 337)` -/
noncomputable def flg (O H X : Nat) : Nat := Nat.xor H (Nat.land (Nat.xor (ge O X 153) (ge O X 337)) H)

/-- the value in the lowest lane flagged in `F` (`2 ^ 22 ≡ 1` modulo `4194303`) -/
noncomputable def pick0 (X F : Nat) : Nat :=
  (fun L => Nat.mod (Nat.land X (Nat.sub L (Nat.shiftRight L 21))) 4194303) (Nat.xor F (Nat.land F (Nat.sub F 1)))
noncomputable def lowM (k : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.mul 22 k)) 1
/-- a value to test next: any choice is sound -/
noncomputable def pick (X F : Nat) : Nat :=
  (fun F' => Bool.rec (pick0 X F') (pick0 X F) (Nat.beq F' 0)) (Nat.land F (lowM 512))

noncomputable def eqF (X F u : Nat) : Nat :=
  Nat.land F (Nat.add (Nat.xor X (Nat.mul (onesB 4096) u)) (Nat.mul (onesB 4096) 2097151))

noncomputable def loopC (X fuel : Nat) : Nat → Bool :=
  Nat.rec (fun _ => false) (fun _ ih F =>
    Bool.rec
      ((fun u => Bool.rec false (ih (eqF X F u)) (Nat.beq (Nat.mod (Nat.shiftRight specMask u) 2) 1)) (pick X F))
      true (Nat.beq F 0)) fuel

noncomputable def spl (d : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun X F => loopC X 200 F) (fun d ih X F =>
    Bool.rec
      ((fun k => Bool.rec false (ih (Nat.shiftRight X (Nat.mul 22 k)) (Nat.shiftRight F (Nat.mul 22 k)))
        (ih (Nat.land X (lowM k)) (Nat.land F (lowM k)))) (Nat.mul 4096 (Nat.pow 2 d)))
      true (Nat.beq F 0)) d

noncomputable def chkL (N X : Nat) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false
      (spl 6 X (flg (onesB N) (Nat.mul (onesB N) 2097152) X))
    (Nat.ble N 262144))
    (Nat.beq (Nat.shiftRight X (Nat.mul 22 N)) 0))
  (Nat.beq (Nat.land X (Nat.mul (onesB N) 2097152)) 0)

noncomputable def allE (f : Ent → Bool) (L : List Ent) : Bool := List.rec true (fun e _ ih => Bool.rec false ih (f e)) L
noncomputable def pull1 (e : Ent) : Ent := pullsE (fst1 e.c 0) e
noncomputable def chkD (fuel : Nat) : Ent → Bool :=
  Nat.rec (fun _ => false) (fun _ ih e =>
    List.rec (Nat.rec (chkL e.N (base e.t)) (fun _ _ => allE (fun k => ih (pull1 k)) (kids e)) e.u)
      (fun _ _ _ => allE (fun k => ih (pull1 k)) (kids e)) e.c) fuel

noncomputable def takeE (n : Nat) : List Ent → List Ent :=
  Nat.rec (fun _ => []) (fun _ ih L => List.rec [] (fun e l _ => e :: ih l) L) n
noncomputable def dropE (n : Nat) : List Ent → List Ent :=
  Nat.rec (fun L => L) (fun _ ih L => List.rec [] (fun _ l _ => ih l) L) n
/-- the children number `i, …, i + n - 1` of `e` pass -/
noncomputable def chkP (i n : Nat) (e : Ent) : Bool :=
  allE (fun k => chkD 4 (pull1 k)) (takeE n (dropE i (kids e)))

section PartGTrie
open Finset

abbrev Col := Fin 13

/-- the function on column sets that a trie stands for -/
noncomputable def tv : List Col → Tr → Finset Col → ℕ
  | [], t, S => if S = ∅ then base t else 0
  | c :: cs, t, S => if c ∈ S then tv cs (rt t) (S.erase c) else tv cs (lf t) S

theorem lf_nd (a b : Tr) : lf (nd a b) = a := by cases a <;> cases b <;> rfl
theorem rt_nd (a b : Tr) : rt (nd a b) = b := by cases a <;> cases b <;> rfl
theorem base_nd (a b : Tr) : base (nd a b) = base a := by cases a <;> cases b <;> rfl

theorem tv_o (cs : List Col) (S : Finset Col) : tv cs Tr.o S = 0 := by
  induction cs generalizing S with
  | nil => simp only [tv]; split <;> rfl
  | cons c cs ih =>
    have h1 : lf Tr.o = Tr.o := rfl
    have h2 : rt Tr.o = Tr.o := rfl
    simp only [tv, h1, h2, ih]; split <;> rfl

theorem tv_nd (c : Col) (cs : List Col) (a b : Tr) (S : Finset Col) :
    tv (c :: cs) (nd a b) S = if c ∈ S then tv cs b (S.erase c) else tv cs a S := by
  simp only [tv, lf_nd, rt_nd]

theorem add_o (a : Tr) : add a Tr.o = a := by cases a <;> rfl
theorem o_add (a : Tr) : add Tr.o a = a := rfl
theorem add_l (a : Tr) (w : ℕ) : add a (Tr.l w) = addv w a := by
  cases a with
  | o => rfl
  | l v => exact congrArg Tr.l (Nat.add_comm v w)
  | n a b => rfl
theorem lf_add (a b : Tr) : lf (add a b) = add (lf a) (lf b) := by
  cases a <;> cases b <;> first | rfl | exact (add_o _).symm | exact (add_l _ _).symm
theorem rt_add (a b : Tr) : rt (add a b) = add (rt a) (rt b) := by
  cases a <;> cases b <;> first | rfl | exact (add_o _).symm

theorem base_addv (v : ℕ) (b : Tr) : base (addv v b) = v + base b := by
  induction b with
  | o => rfl
  | l w => rfl
  | n l r ihl ihr => exact ihl
theorem base_add (a b : Tr) : base (add a b) = base a + base b := by
  induction a generalizing b with
  | o => exact (Nat.zero_add _).symm
  | l v => exact base_addv v b
  | n l r ihl ihr =>
    cases b with
    | o => rfl
    | l w => exact (base_addv w l).trans (Nat.add_comm _ _)
    | n l' r' => exact ihl l'

theorem tv_add (cs : List Col) (a b : Tr) (S : Finset Col) :
    tv cs (add a b) S = tv cs a S + tv cs b S := by
  induction cs generalizing a b S with
  | nil => simp only [tv, base_add]; split <;> simp
  | cons c cs ih => simp only [tv, lf_add, rt_add, ih]; split <;> rfl

theorem lf_shl (k : ℕ) (t : Tr) : lf (shl k t) = shl k (lf t) := by cases t <;> rfl
theorem rt_shl (k : ℕ) (t : Tr) : rt (shl k t) = shl k (rt t) := by cases t <;> rfl
theorem base_shl (k : ℕ) (t : Tr) : base (shl k t) = 2 ^ k * base t := by
  induction t with
  | o => exact (Nat.mul_zero _).symm
  | l v => exact (Nat.shiftLeft_eq v k).trans (Nat.mul_comm _ _)
  | n l r ihl ihr => exact ihl
theorem tv_shl (cs : List Col) (k : ℕ) (t : Tr) (S : Finset Col) :
    tv cs (shl k t) S = 2 ^ k * tv cs t S := by
  induction cs generalizing t S with
  | nil => simp only [tv, base_shl]; split <;> simp
  | cons c cs ih => simp only [tv, lf_shl, rt_shl, ih]; split <;> rfl

theorem tv_out (cs : List Col) (t : Tr) (S : Finset Col) (x : Col) (hx : x ∈ S) (hc : x ∉ cs) :
    tv cs t S = 0 := by
  induction cs generalizing t S with
  | nil => simp only [tv]; rw [if_neg (Finset.ne_empty_of_mem hx)]
  | cons c cs ih =>
    have h1 : x ≠ c := fun h => hc (h ▸ List.mem_cons_self)
    have h2 : x ∉ cs := fun h => hc (List.mem_cons_of_mem _ h)
    simp only [tv]; split
    · exact ih _ _ (Finset.mem_erase.2 ⟨h1, hx⟩) h2
    · exact ih _ _ hx h2

/-! bounds on the leaves -/
def Bd (m : ℕ) : Tr → Prop
  | .o => True
  | .l v => v ≤ m
  | .n a b => Bd m a ∧ Bd m b

theorem Bd_lf {m t} (h : Bd m t) : Bd m (lf t) := by
  cases t with
  | o => trivial
  | l v => exact h
  | n a b => exact h.1
theorem Bd_rt {m t} (h : Bd m t) : Bd m (rt t) := by
  cases t with
  | o => trivial
  | l v => trivial
  | n a b => exact h.2
theorem Bd_nd {m a b} (ha : Bd m a) (hb : Bd m b) : Bd m (nd a b) := by
  cases a <;> cases b <;> trivial
theorem Bd_mono {m m' t} (h : m ≤ m') (ht : Bd m t) : Bd m' t := by
  induction t with
  | o => trivial
  | l v => exact le_trans ht h
  | n a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
theorem Bd_addv {m m' v t} (hv : v ≤ m) (ht : Bd m' t) : Bd (m + m') (addv v t) := by
  induction t with
  | o => exact le_trans hv (Nat.le_add_right _ _)
  | l w => exact Nat.add_le_add hv ht
  | n a b iha ihb => exact ⟨iha ht.1, Bd_mono (Nat.le_add_left _ _) ht.2⟩
theorem Bd_add {m m' a b} (ha : Bd m a) (hb : Bd m' b) : Bd (m + m') (add a b) := by
  induction a generalizing b with
  | o => exact Bd_mono (Nat.le_add_left _ _) hb
  | l v => exact Bd_addv ha hb
  | n l r ihl ihr =>
    cases b with
    | o => exact ⟨Bd_mono (Nat.le_add_right _ _) ha.1, Bd_mono (Nat.le_add_right _ _) ha.2⟩
    | l w => exact ⟨by rw [Nat.add_comm]; exact Bd_addv hb ha.1, Bd_mono (Nat.le_add_right _ _) ha.2⟩
    | n l' r' => exact ⟨ihl ha.1 hb.1, ihr ha.2 hb.2⟩
theorem Bd_shl {m t} (k : ℕ) (ht : Bd m t) : Bd (2 ^ k * m) (shl k t) := by
  induction t with
  | o => trivial
  | l v =>
    show Nat.shiftLeft v k ≤ _
    rw [show Nat.shiftLeft v k = 2 ^ k * v from (Nat.shiftLeft_eq v k).trans (Nat.mul_comm _ _)]
    exact Nat.mul_le_mul_left _ ht
  | n a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
theorem Bd_base {m t} (ht : Bd m t) : base t ≤ m := by
  induction t with
  | o => exact Nat.zero_le _
  | l v => exact ht
  | n a b iha ihb => exact iha ht.1
theorem Bd_tv {m t} (cs : List Col) (S : Finset Col) (ht : Bd m t) : tv cs t S ≤ m := by
  induction cs generalizing t S with
  | nil => simp only [tv]; split; exacts [Bd_base ht, Nat.zero_le _]
  | cons c cs ih => simp only [tv]; split; exacts [ih _ (Bd_rt ht), ih _ (Bd_lf ht)]

end PartGTrie

section PartGM
open Finset

/-- choose distinct columns of `A` for the rows; the unused columns are weighed by `F` -/
def M (F : Finset Col → ℕ) : Finset Col → List (Finset Col) → ℕ
  | A, [] => F A
  | A, r :: rs => ∑ j ∈ r ∩ A, M F (A.erase j) rs

/-- add one row to a partial count -/
def stp (r : Finset Col) (F : Finset Col → ℕ) (S : Finset Col) : ℕ := ∑ j ∈ r ∩ S, F (S.erase j)

theorem M_perm (F : Finset Col → ℕ) {rs rs' : List (Finset Col)} (h : rs.Perm rs') :
    ∀ A, M F A rs = M F A rs' := by
  induction h with
  | nil => intro A; rfl
  | cons r _ ih => intro A; simp only [M, ih]
  | swap r s l =>
    intro A
    simp only [M]
    rw [Finset.sum_comm' (t' := r ∩ A) (s' := fun j => s ∩ A.erase j)]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.erase_right_comm]
    · intro x y
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨⟨h1, Ne.symm h4, h2⟩, h3, h5⟩
      · rintro ⟨⟨h1, h4, h2⟩, h3, h5⟩; exact ⟨⟨h1, h2⟩, h3, Ne.symm h4, h5⟩
  | trans _ _ ih1 ih2 => intro A; rw [ih1, ih2]

theorem M_snoc (F : Finset Col → ℕ) (r : Finset Col) (rs : List (Finset Col)) (A : Finset Col) :
    M F A (rs ++ [r]) = M (stp r F) A rs := by
  induction rs generalizing A with
  | nil => rfl
  | cons s rs ih => simp only [List.cons_append, M, ih]

theorem M_cons (F : Finset Col → ℕ) (r : Finset Col) (rs : List (Finset Col)) (A : Finset Col) :
    M F A (r :: rs) = M (stp r F) A rs := by
  rw [← M_snoc]; exact M_perm F (List.perm_append_singleton r rs).symm A

theorem M_congr {F G : Finset Col → ℕ} (rs : List (Finset Col)) (A : Finset Col)
    (h : ∀ S ⊆ A, F S = G S) : M F A rs = M G A rs := by
  induction rs generalizing A with
  | nil => exact h A (Finset.Subset.refl _)
  | cons r rs ih =>
    exact Finset.sum_congr rfl fun j _ => ih _ fun S hS => h S (hS.trans (Finset.erase_subset _ _))

theorem M_add (F G : Finset Col → ℕ) (rs : List (Finset Col)) (A : Finset Col) :
    M (fun S => F S + G S) A rs = M F A rs + M G A rs := by
  induction rs generalizing A with
  | nil => rfl
  | cons r rs ih => simp only [M, ih, Finset.sum_add_distrib]

theorem M_mul (k : ℕ) (F : Finset Col → ℕ) (rs : List (Finset Col)) (A : Finset Col) :
    M (fun S => k * F S) A rs = k * M F A rs := by
  induction rs generalizing A with
  | nil => rfl
  | cons r rs ih => simp only [M, ih, Finset.mul_sum]

theorem M_le {F : Finset Col → ℕ} {m : ℕ} (hF : ∀ S, F S ≤ m) (rs : List (Finset Col))
    (h3 : ∀ r ∈ rs, r.card = 3) (A : Finset Col) : M F A rs ≤ 3 ^ rs.length * m := by
  induction rs generalizing A with
  | nil => simpa [M] using hF A
  | cons r rs ih =>
    have h := Finset.sum_le_card_nsmul (r ∩ A) (fun j => M F (A.erase j) rs) (3 ^ rs.length * m)
      (fun j _ => ih (fun r hr => h3 r (List.mem_cons_of_mem _ hr)) _)
    have h2 : (r ∩ A).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans
      (h3 r List.mem_cons_self).le
    calc M F A (r :: rs) ≤ (r ∩ A).card * (3 ^ rs.length * m) := h
      _ ≤ 3 * (3 ^ rs.length * m) := Nat.mul_le_mul_right _ h2
      _ = 3 ^ (r :: rs).length * m := by rw [List.length_cons, pow_succ]; ring

/-- columns `D` that no later row meets have to be used already -/
theorem M_sat (F : Finset Col → ℕ) (D : Finset Col) (rs : List (Finset Col)) (A : Finset Col)
    (hD : D ⊆ A) (h : ∀ r ∈ rs, ∀ x ∈ D, x ∉ r) :
    M F A rs = M (fun S => F (S ∪ D)) (A \ D) rs := by
  induction rs generalizing A with
  | nil => simp only [M]; rw [Finset.sdiff_union_of_subset hD]
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    simp only [M]
    refine Finset.sum_congr ?_ fun j hj => ?_
    · ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun hx => ⟨hx.1, hx.2, fun hd => hr x hd hx.1⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
    · have hj' : j ∉ D := fun hd => hr j hd (Finset.mem_inter.1 hj).1
      rw [ih (A.erase j) (fun x hx => Finset.mem_erase.2 ⟨fun e => hj' (e ▸ hx), hD hx⟩)
        (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      congr 1
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto

end PartGM

section PartGRow
open Finset

abbrev AL := List (Col × Act)
/-- the columns that stay active -/
def K : AL → List Col
  | [] => []
  | (_, .sat) :: l => K l
  | (c, .mk _) :: l => c :: K l
  | (c, .un _) :: l => c :: K l
/-- the columns that become saturated -/
def satS : AL → Finset Col
  | [] => ∅
  | (c, .sat) :: l => insert c (satS l)
  | (_, .mk _) :: l => satS l
  | (_, .un _) :: l => satS l
/-- the columns met by the row -/
def mrk : AL → Finset Col
  | [] => ∅
  | (c, .sat) :: l => insert c (mrk l)
  | (c, .mk _) :: l => insert c (mrk l)
  | (_, .un _) :: l => mrk l

theorem satS_sub (l : AL) : ∀ x ∈ satS l, x ∈ l.map Prod.fst := by
  induction l with
  | nil => intro x hx; simp [satS] at hx
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    intro x hx
    cases a <;> simp only [satS, Finset.mem_insert] at hx <;> simp only [List.map_cons, List.mem_cons]
    · exact hx.imp id (ih x)
    · exact Or.inr (ih x hx)
    · exact Or.inr (ih x hx)
theorem mrk_sub (l : AL) : ∀ x ∈ mrk l, x ∈ l.map Prod.fst := by
  induction l with
  | nil => intro x hx; simp [mrk] at hx
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    intro x hx
    cases a <;> simp only [mrk, Finset.mem_insert] at hx <;> simp only [List.map_cons, List.mem_cons]
    · exact hx.imp id (ih x)
    · exact hx.imp id (ih x)
    · exact Or.inr (ih x hx)

theorem drp_o (as : List Act) : drp as Tr.o = Tr.o := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h : drp (a :: as) Tr.o = Bool.rec (Act.rec (drp as (rt Tr.o))
      (fun _ => nd (drp as (lf Tr.o)) (drp as (rt Tr.o)))
      (fun _ => nd (drp as (lf Tr.o)) (drp as (rt Tr.o))) a) Tr.o (noSat (a :: as)) := rfl
    have h1 : lf Tr.o = Tr.o := rfl
    have h2 : rt Tr.o = Tr.o := rfl
    rw [h, h1, h2, ih]
    cases noSat (a :: as) <;> cases a <;> rfl
theorem drp_t (a : Act) (as : List Act) (t : Tr) (h : noSat (a :: as) = true) : drp (a :: as) t = t := by
  have e : drp (a :: as) t = Bool.rec (motive := fun _ => Tr) (Act.rec (motive := fun _ => Tr) (drp as (rt t))
      (fun _ => nd (drp as (lf t)) (drp as (rt t)))
      (fun _ => nd (drp as (lf t)) (drp as (rt t))) a) t (noSat (a :: as)) := rfl
  rw [e, h]
theorem drp_f (a : Act) (as : List Act) (t : Tr) (h : noSat (a :: as) = false) :
    drp (a :: as) t = Act.rec (motive := fun _ => Tr) (drp as (rt t))
      (fun _ => nd (drp as (lf t)) (drp as (rt t)))
      (fun _ => nd (drp as (lf t)) (drp as (rt t))) a := by
  have e : drp (a :: as) t = Bool.rec (motive := fun _ => Tr) (Act.rec (motive := fun _ => Tr) (drp as (rt t))
      (fun _ => nd (drp as (lf t)) (drp as (rt t)))
      (fun _ => nd (drp as (lf t)) (drp as (rt t))) a) t (noSat (a :: as)) := rfl
  rw [e, h]
theorem row_o (as : List Act) : row as Tr.o = Tr.o := by cases as <;> rfl

theorem row_sat (as : List Act) (t : Tr) :
    row (Act.sat :: as) t = add (row as (rt t)) (drp as (lf t)) := by
  cases t with
  | o => exact (congrArg₂ add (row_o as) (drp_o as)).symm
  | l v => exact (congrArg (fun z => add z (drp as (Tr.l v))) (row_o as)).symm
  | n a b => rfl
theorem row_mk (k : ℕ) (as : List Act) (t : Tr) :
    row (Act.mk k :: as) t = nd (row as (lf t)) (add (row as (rt t)) (drp as (lf t))) := by
  cases t with
  | o => exact (congrArg₂ nd (row_o as) (congrArg₂ add (row_o as) (drp_o as))).symm
  | l v => exact (congrArg (fun z => nd (row as (Tr.l v)) (add z (drp as (Tr.l v)))) (row_o as)).symm
  | n a b => rfl
theorem row_un (k : ℕ) (as : List Act) (t : Tr) :
    row (Act.un k :: as) t = nd (row as (lf t)) (row as (rt t)) := by
  cases t with
  | o => exact (congrArg₂ nd (row_o as) (row_o as)).symm
  | l v => exact (congrArg (fun z => nd (row as (Tr.l v)) z) (row_o as)).symm
  | n a b => rfl

theorem noSat_spec (l : AL) (h : noSat (l.map Prod.snd) = true) :
    K l = l.map Prod.fst ∧ satS l = ∅ := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    cases a with
    | sat => exact absurd h (by intro h; cases h)
    | mk k => exact ⟨congrArg (c :: ·) (ih h).1, (ih h).2⟩
    | un k => exact ⟨congrArg (c :: ·) (ih h).1, (ih h).2⟩

theorem tv_drp (l : AL) (t : Tr) (S : Finset Col) (hn : (l.map Prod.fst).Nodup)
    (hS : ∀ x ∈ S, x ∉ satS l) :
    tv (K l) (drp (l.map Prod.snd) t) S = tv (l.map Prod.fst) t (S ∪ satS l) := by
  induction l generalizing t S with
  | nil => simp [K, satS, drp]
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    have hc : c ∉ satS l := fun h => hn.1 (satS_sub l c h)
    cases hs : noSat ((((c, a) :: l : AL)).map Prod.snd) with
    | true =>
      have h1 : drp ((((c, a) :: l : AL)).map Prod.snd) t = t := drp_t _ _ _ hs
      rw [h1, (noSat_spec _ hs).1, (noSat_spec _ hs).2, Finset.union_empty]
    | false =>
      cases a with
      | sat =>
        have h1 : drp ((((c, Act.sat) :: l : AL)).map Prod.snd) t = drp (l.map Prod.snd) (rt t) := drp_f _ _ _ hs
        have hcS : c ∉ S := fun h => hS c h (Finset.mem_insert_self _ _)
        rw [h1]
        show tv (K l) _ S = tv (c :: l.map Prod.fst) t (S ∪ insert c (satS l))
        rw [ih _ _ hn.2 fun x hx h => hS x hx (Finset.mem_insert_of_mem h)]
        simp only [tv]
        rw [if_pos (Finset.mem_union_right _ (Finset.mem_insert_self _ _)), Finset.union_insert,
          Finset.erase_insert]
        simp [hcS, hc]
      | mk k =>
        have h1 : drp ((((c, Act.mk k) :: l : AL)).map Prod.snd) t =
            nd (drp (l.map Prod.snd) (lf t)) (drp (l.map Prod.snd) (rt t)) := drp_f _ _ _ hs
        rw [h1]
        show tv (c :: K l) _ S = tv (c :: l.map Prod.fst) t (S ∪ satS l)
        rw [tv_nd]
        simp only [tv, Finset.mem_union, hc, or_false]
        split
        · rw [ih _ _ hn.2 fun x hx h => hS x (Finset.mem_of_mem_erase hx) h,
            Finset.erase_union_distrib, Finset.erase_eq_of_notMem hc]
        · exact ih _ _ hn.2 hS
      | un k =>
        have h1 : drp ((((c, Act.un k) :: l : AL)).map Prod.snd) t =
            nd (drp (l.map Prod.snd) (lf t)) (drp (l.map Prod.snd) (rt t)) := drp_f _ _ _ hs
        rw [h1]
        show tv (c :: K l) _ S = tv (c :: l.map Prod.fst) t (S ∪ satS l)
        rw [tv_nd]
        simp only [tv, Finset.mem_union, hc, or_false]
        split
        · rw [ih _ _ hn.2 fun x hx h => hS x (Finset.mem_of_mem_erase hx) h,
            Finset.erase_union_distrib, Finset.erase_eq_of_notMem hc]
        · exact ih _ _ hn.2 hS

theorem sum_in (R : Finset Col) (c : Col) (cs : List Col) (t : Tr) (X : Finset Col)
    (hR : c ∉ R) (hX : c ∈ X) :
    ∑ j ∈ R ∩ X, tv (c :: cs) t (X.erase j) =
      ∑ j ∈ R ∩ X.erase c, tv cs (rt t) ((X.erase c).erase j) := by
  refine Finset.sum_congr ?_ fun j hj => ?_
  · ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1, fun e => hR (e ▸ h.1), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · have hj' : c ≠ j := (Finset.ne_of_mem_erase (Finset.mem_inter.1 hj).2).symm
    simp only [tv]
    rw [if_pos (Finset.mem_erase.2 ⟨hj', hX⟩), Finset.erase_right_comm]
theorem sum_out (R : Finset Col) (c : Col) (cs : List Col) (t : Tr) (X : Finset Col) (hX : c ∉ X) :
    ∑ j ∈ R ∩ X, tv (c :: cs) t (X.erase j) = ∑ j ∈ R ∩ X, tv cs (lf t) (X.erase j) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tv]
  rw [if_neg fun h => hX (Finset.mem_of_mem_erase h)]
theorem sum_in' (R : Finset Col) (c : Col) (cs : List Col) (t : Tr) (X : Finset Col)
    (hR : c ∉ R) (hX : c ∈ X) :
    ∑ j ∈ insert c R ∩ X, tv (c :: cs) t (X.erase j) =
      ∑ j ∈ R ∩ X.erase c, tv cs (rt t) ((X.erase c).erase j) + tv cs (lf t) (X.erase c) := by
  rw [Finset.insert_inter_of_mem hX, Finset.sum_insert (fun h => hR (Finset.mem_inter.1 h).1),
    sum_in R c cs t X hR hX, Nat.add_comm]
  simp only [tv]
  rw [if_neg (Finset.notMem_erase c X)]

theorem tv_row (l : AL) (t : Tr) (S : Finset Col) (hn : (l.map Prod.fst).Nodup)
    (hS : ∀ x ∈ S, x ∉ satS l) :
    tv (K l) (row (l.map Prod.snd) t) S =
      ∑ j ∈ mrk l ∩ (S ∪ satS l), tv (l.map Prod.fst) t ((S ∪ satS l).erase j) := by
  induction l generalizing t S with
  | nil => simp only [mrk, Finset.empty_inter, Finset.sum_empty]; exact tv_o _ _
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    have hc : c ∉ satS l := fun h => hn.1 (satS_sub l c h)
    have hm : c ∉ mrk l := fun h => hn.1 (mrk_sub l c h)
    cases a with
    | sat =>
      have hcS : c ∉ S := fun h => hS c h (Finset.mem_insert_self _ _)
      have hS' : ∀ x ∈ S, x ∉ satS l := fun x hx h => hS x hx (Finset.mem_insert_of_mem h)
      have he : (S ∪ insert c (satS l)).erase c = S ∪ satS l := by
        rw [Finset.union_insert, Finset.erase_insert]; simp [hcS, hc]
      show tv (K l) (row (Act.sat :: l.map Prod.snd) t) S =
        ∑ j ∈ insert c (mrk l) ∩ (S ∪ insert c (satS l)),
          tv (c :: l.map Prod.fst) t ((S ∪ insert c (satS l)).erase j)
      rw [sum_in' _ _ _ _ _ hm (Finset.mem_union_right _ (Finset.mem_insert_self _ _)), he, row_sat,
        tv_add, ih _ _ hn.2 hS', tv_drp _ _ _ hn.2 hS']
    | mk k =>
      show tv (c :: K l) (row (Act.mk k :: l.map Prod.snd) t) S =
        ∑ j ∈ insert c (mrk l) ∩ (S ∪ satS l), tv (c :: l.map Prod.fst) t ((S ∪ satS l).erase j)
      have hS0 : ∀ x ∈ S, x ∉ satS l := hS
      by_cases hcS : c ∈ S
      · have hS' : ∀ x ∈ S.erase c, x ∉ satS l := fun x hx => hS x (Finset.mem_of_mem_erase hx)
        have he : (S ∪ satS l).erase c = S.erase c ∪ satS l := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hc]
        rw [sum_in' _ _ _ _ _ hm (Finset.mem_union_left _ hcS), he, row_mk, tv_nd, if_pos hcS,
          tv_add, ih _ _ hn.2 hS', tv_drp _ _ _ hn.2 hS']
      · have hX : c ∉ S ∪ satS l := by simp [hcS, hc]
        rw [Finset.insert_inter_of_notMem hX, sum_out _ _ _ _ _ hX, row_mk, tv_nd, if_neg hcS,
          ih _ _ hn.2 hS0]
    | un k =>
      show tv (c :: K l) (row (Act.un k :: l.map Prod.snd) t) S =
        ∑ j ∈ mrk l ∩ (S ∪ satS l), tv (c :: l.map Prod.fst) t ((S ∪ satS l).erase j)
      have hS0 : ∀ x ∈ S, x ∉ satS l := hS
      by_cases hcS : c ∈ S
      · have hS' : ∀ x ∈ S.erase c, x ∉ satS l := fun x hx => hS x (Finset.mem_of_mem_erase hx)
        have he : (S ∪ satS l).erase c = S.erase c ∪ satS l := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hc]
        rw [sum_in _ _ _ _ _ hm (Finset.mem_union_left _ hcS), he, row_un, tv_nd, if_pos hcS,
          ih _ _ hn.2 hS']
      · have hX : c ∉ S ∪ satS l := by simp [hcS, hc]
        rw [sum_out _ _ _ _ _ hX, row_un, tv_nd, if_neg hcS, ih _ _ hn.2 hS0]

end PartGRow

section PartGQ
open Finset

/-- number of rows through a column -/
def cnt (x : Col) (rs : List (Finset Col)) : ℕ := rs.countP (fun r => decide (x ∈ r))

theorem cnt_cons_in {x : Col} {r : Finset Col} (rs) (h : x ∈ r) : cnt x (r :: rs) = cnt x rs + 1 := by
  simp [cnt, h]
theorem cnt_cons_out {x : Col} {r : Finset Col} (rs) (h : x ∉ r) : cnt x (r :: rs) = cnt x rs := by
  simp [cnt, h]
theorem cnt_perm {x : Col} {rs rs' : List (Finset Col)} (h : rs.Perm rs') : cnt x rs = cnt x rs' :=
  h.countP_eq _
theorem cnt_zero {x : Col} {rs : List (Finset Col)} (h : cnt x rs = 0) : ∀ r ∈ rs, x ∉ r := by
  intro r hr hx
  have := (List.countP_eq_zero.1 h) r hr
  simp [hx] at this
theorem cnt_pos {x : Col} {rs : List (Finset Col)} (h : 1 ≤ cnt x rs) : ∃ r ∈ rs, x ∈ r := by
  obtain ⟨r, hr, hx⟩ := List.countP_pos_iff.1 (show 0 < _ from h)
  exact ⟨r, hr, by simpa using hx⟩

/-- `rs` are the missing rows of a partial matrix with active columns `cs` (missing `caps`) and
untouched columns `U` -/
structure Comp (cs : List Col) (caps : List ℕ) (U : Finset Col) (rs : List (Finset Col)) : Prop where
  nd : cs.Nodup
  len : cs.length = caps.length
  dj : ∀ x ∈ U, x ∉ cs
  c3 : ∀ r ∈ rs, r.card = 3
  sub : ∀ r ∈ rs, ∀ x ∈ r, x ∈ cs ∨ x ∈ U
  cc : ∀ p ∈ cs.zip caps, cnt p.1 rs = p.2
  cu : ∀ x ∈ U, cnt x rs = 3

theorem Comp.perm {cs caps U rs rs'} (h : Comp cs caps U rs) (p : rs.Perm rs') : Comp cs caps U rs' :=
  ⟨h.nd, h.len, h.dj, fun r hr => h.c3 r (p.mem_iff.2 hr), fun r hr => h.sub r (p.mem_iff.2 hr),
    fun q hq => (cnt_perm p).symm.trans (h.cc q hq), fun x hx => (cnt_perm p).symm.trans (h.cu x hx)⟩

theorem mrk_iff (l : AL) (x : Col) : x ∈ mrk l ↔ (x, Act.sat) ∈ l ∨ ∃ k, (x, Act.mk k) ∈ l := by
  induction l with
  | nil => simp [mrk]
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    cases a <;> simp only [mrk, Finset.mem_insert, ih, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
      and_false, false_or, and_true, Act.mk.injEq, exists_or, exists_and_left, exists_eq] <;> tauto
theorem satS_iff (l : AL) (x : Col) : x ∈ satS l ↔ (x, Act.sat) ∈ l := by
  induction l with
  | nil => simp [satS]
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    cases a <;> simp [satS, ih]
theorem K_iff (l : AL) (x : Col) : x ∈ K l ↔ ∃ k, (x, Act.mk k) ∈ l ∨ (x, Act.un k) ∈ l := by
  induction l with
  | nil => simp [K]
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    cases a with
    | sat => simp [K, ih]
    | mk k =>
      simp only [K, List.mem_cons, ih, Prod.mk.injEq, Act.mk.injEq, reduceCtorEq, and_false, false_or]
      constructor
      · rintro (h | ⟨k', h | h⟩)
        exacts [⟨k, Or.inl (Or.inl ⟨h, rfl⟩)⟩, ⟨k', Or.inl (Or.inr h)⟩, ⟨k', Or.inr h⟩]
      · rintro ⟨k', (h | h) | h⟩
        exacts [Or.inl h.1, Or.inr ⟨k', Or.inl h⟩, Or.inr ⟨k', Or.inr h⟩]
    | un k =>
      simp only [K, List.mem_cons, ih, Prod.mk.injEq, Act.un.injEq, reduceCtorEq, and_false, false_or]
      constructor
      · rintro (h | ⟨k', h | h⟩)
        exacts [⟨k, Or.inr (Or.inl ⟨h, rfl⟩)⟩, ⟨k', Or.inl h⟩, ⟨k', Or.inr (Or.inr h)⟩]
      · rintro ⟨k', h | (h | h)⟩
        exacts [Or.inr ⟨k', Or.inl h⟩, Or.inl h.1, Or.inr ⟨k', Or.inr h⟩]

theorem newC_sat (as) : newC (Act.sat :: as) = newC as := rfl
theorem newC_mk (k as) : newC (Act.mk k :: as) = k :: newC as := rfl
theorem newC_un (k as) : newC (Act.un k :: as) = k :: newC as := rfl

theorem K_len (l : AL) : (K l).length = (newC (l.map Prod.snd)).length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    cases a with
    | sat => exact ih
    | mk k => exact congrArg Nat.succ ih
    | un k => exact congrArg Nat.succ ih
theorem K_zip (l : AL) : ∀ p ∈ (K l).zip (newC (l.map Prod.snd)),
    (p.1, Act.mk p.2) ∈ l ∨ (p.1, Act.un p.2) ∈ l := by
  induction l with
  | nil => intro p hp; simp [K] at hp
  | cons q l ih =>
    obtain ⟨c, a⟩ := q
    intro p hp
    cases a with
    | sat => exact (ih p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | mk k =>
      change p ∈ (c :: K l).zip (k :: newC (l.map Prod.snd)) at hp
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inl List.mem_cons_self
      · exact (ih p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | un k =>
      change p ∈ (c :: K l).zip (k :: newC (l.map Prod.snd)) at hp
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr List.mem_cons_self
      · exact (ih p hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
theorem K_sublist (l : AL) : (K l).Sublist (l.map Prod.fst) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons q l ih =>
    obtain ⟨c, a⟩ := q
    cases a with
    | sat => exact ih.cons _
    | mk k => exact ih.cons_cons _
    | un k => exact ih.cons_cons _

/-- how a row acts on a column -/
def okA (r : Finset Col) (rs : List (Finset Col)) (p : Col × Act) : Prop :=
  match p.2 with
  | .sat => p.1 ∈ r ∧ cnt p.1 rs = 0
  | .mk k => p.1 ∈ r ∧ cnt p.1 rs = k
  | .un k => p.1 ∉ r ∧ cnt p.1 rs = k

theorem fst_mem {l : AL} {x : Col} {a : Act} (h : (x, a) ∈ l) : x ∈ l.map Prod.fst :=
  List.mem_map.2 ⟨_, h, rfl⟩

theorem M_row (l : AL) (caps : List ℕ) (U r : Finset Col) (rs : List (Finset Col)) (t : Tr)
    (hC : Comp (l.map Prod.fst) caps U (r :: rs)) (hr : ∀ x ∈ r, x ∉ U)
    (hl : ∀ p ∈ l, okA r rs p) :
    M (tv (l.map Prod.fst) t) ((l.map Prod.fst).toFinset ∪ U) (r :: rs) =
      M (tv (K l) (row (l.map Prod.snd) t)) ((K l).toFinset ∪ U) rs ∧
    Comp (K l) (newC (l.map Prod.snd)) U rs := by
  have hr' : ∀ x ∈ r, x ∈ l.map Prod.fst := fun x hx =>
    (hC.sub r List.mem_cons_self x hx).resolve_right (hr x hx)
  have hmr : mrk l = r := by
    ext x
    rw [mrk_iff]
    constructor
    · rintro (h | ⟨k, h⟩)
      exacts [(hl _ h).1, (hl _ h).1]
    · intro hx
      obtain ⟨⟨y, a⟩, hp, rfl⟩ := List.mem_map.1 (hr' x hx)
      cases a with
      | sat => exact Or.inl hp
      | mk k => exact Or.inr ⟨k, hp⟩
      | un k => exact absurd hx (hl _ hp).1
  have hs0 : ∀ x ∈ satS l, cnt x rs = 0 := fun x hx => (hl _ ((satS_iff l x).1 hx)).2
  have hsr : ∀ x ∈ satS l, x ∈ r := fun x hx => (hl _ ((satS_iff l x).1 hx)).1
  have hKs : ∀ x ∈ K l, x ∉ satS l := by
    intro x hx hs
    obtain ⟨k, h | h⟩ := (K_iff l x).1 hx
    · have h1 := (satS_iff l x).1 hs
      have := List.inj_on_of_nodup_map hC.nd h h1 rfl
      simp at this
    · exact (hl _ h).1 (hsr x hs)
  have hcs : ∀ x ∈ l.map Prod.fst, x ∉ satS l → x ∈ K l := by
    intro x hx hs
    obtain ⟨⟨y, a⟩, hp, rfl⟩ := List.mem_map.1 hx
    cases a with
    | sat => exact absurd ((satS_iff l _).2 hp) hs
    | mk k => exact (K_iff l _).2 ⟨k, Or.inl hp⟩
    | un k => exact (K_iff l _).2 ⟨k, Or.inr hp⟩
  have hKc : ∀ x ∈ K l, x ∈ l.map Prod.fst := fun x hx => (K_sublist l).subset hx
  constructor
  · rw [M_cons, M_sat _ (satS l) rs]
    · have hA : ((l.map Prod.fst).toFinset ∪ U) \ satS l = (K l).toFinset ∪ U := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨h | h, hs⟩
          exacts [Or.inl (hcs x h hs), Or.inr h]
        · rintro (h | h)
          exacts [⟨Or.inl (hKc x h), hKs x h⟩, ⟨Or.inr h, fun hs => hr x (hsr x hs) h⟩]
      rw [hA]
      refine M_congr rs _ fun S hS => ?_
      rw [tv_row l t S hC.nd, hmr]
      · rfl
      · intro x hx hs
        rcases Finset.mem_union.1 (hS hx) with h | h
        · exact hKs x (List.mem_toFinset.1 h) hs
        · exact hr x (hsr x hs) h
    · intro x hx
      exact Finset.mem_union_left _ (List.mem_toFinset.2 (satS_sub l x hx))
    · intro r' hr' x hx
      exact cnt_zero (hs0 x hx) r' hr'
  · refine ⟨hC.nd.sublist (K_sublist l), K_len l, fun x hx h => hC.dj x hx (hKc x h),
      fun r' h => hC.c3 r' (List.mem_cons_of_mem _ h), fun r' h x hx => ?_, fun p hp => ?_,
      fun x hx => ?_⟩
    · rcases hC.sub r' (List.mem_cons_of_mem _ h) x hx with h1 | h1
      · exact Or.inl (hcs x h1 fun hs => cnt_zero (hs0 x hs) r' h hx)
      · exact Or.inr h1
    · rcases K_zip l p hp with h | h
      exacts [(hl _ h).2, (hl _ h).2]
    · rw [← hC.cu x hx, cnt_cons_out rs fun h => hr x h hx]

/-- all completions have a good value -/
def Q (P : ℕ → Prop) (k : ℕ) (caps : List ℕ) (u : ℕ) (t : Tr) : Prop :=
  ∀ cs U rs, Comp cs caps U rs → U.card = u → rs.length = k → P (M (tv cs t) (cs.toFinset ∪ U) rs)

/-- the actions of the row `r` -/
noncomputable def acts (r : Finset Col) : List Col → List ℕ → List Act
  | c :: cs, k :: ks => (if c ∈ r then markA k else Act.un k) :: acts r cs ks
  | _, _ => []

theorem markA_ok {r rs} {x : Col} {k : ℕ} (hx : x ∈ r) (hk : cnt x (r :: rs) = k) :
    okA r rs (x, markA k) := by
  rw [cnt_cons_in rs hx] at hk
  subst hk
  cases h : cnt x rs with
  | zero => exact ⟨hx, h⟩
  | succ n => exact ⟨hx, h⟩

theorem acts_al (r : Finset Col) (rs) (cs : List Col) (ks : List ℕ) (hl : cs.length = ks.length)
    (h : ∀ p ∈ cs.zip ks, cnt p.1 (r :: rs) = p.2) :
    ∃ l : AL, l.map Prod.fst = cs ∧ l.map Prod.snd = acts r cs ks ∧ ∀ p ∈ l, okA r rs p := by
  induction cs generalizing ks with
  | nil => exact ⟨[], rfl, by cases ks <;> rfl, by simp⟩
  | cons c cs ih =>
    cases ks with
    | nil => simp at hl
    | cons k ks =>
      obtain ⟨l, h1, h2, h3⟩ := ih ks (by simpa using hl) fun p hp => h p (by simp [hp])
      have hc := h (c, k) (by simp)
      refine ⟨(c, if c ∈ r then markA k else Act.un k) :: l, by simp [h1], by simp [acts, h2], ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · by_cases hcr : c ∈ r
        · rw [if_pos hcr]; exact markA_ok hcr hc
        · rw [if_neg hcr]; exact ⟨hcr, (cnt_cons_out rs hcr).symm.trans hc⟩
      · exact h3 p hp

theorem kid_row {P : ℕ → Prop} {k u : ℕ} {cs caps U r rs t} (hC : Comp cs caps U (r :: rs))
    (hr : ∀ x ∈ r, x ∉ U) (hu : U.card = u) (hk : rs.length = k)
    (hQ : Q P k (newC (acts r cs caps)) u (row (acts r cs caps) t)) :
    P (M (tv cs t) (cs.toFinset ∪ U) (r :: rs)) := by
  obtain ⟨l, h1, h2, h3⟩ := acts_al r rs cs caps hC.len hC.cc
  subst h1
  obtain ⟨h4, h5⟩ := M_row l caps U r rs t hC hr h3
  rw [h2] at h4 h5
  rw [h4]
  exact hQ _ _ _ h5 hu hk

theorem touch_ok {cs caps U rs} (t : Tr) (hC : Comp cs caps U rs) (x : Col) (hx : x ∈ U) :
    Comp (x :: cs) (3 :: caps) (U.erase x) rs ∧
    M (tv cs t) (cs.toFinset ∪ U) rs = M (tv (x :: cs) (nd t Tr.o)) ((x :: cs).toFinset ∪ U.erase x) rs := by
  constructor
  · refine ⟨List.nodup_cons.2 ⟨hC.dj x hx, hC.nd⟩, by simp [hC.len], ?_, hC.c3, ?_, ?_, ?_⟩
    · intro y hy h
      rcases List.mem_cons.1 h with rfl | h
      · exact Finset.notMem_erase _ _ hy
      · exact hC.dj y (Finset.mem_of_mem_erase hy) h
    · intro r hr y hy
      by_cases hxy : y = x
      · exact Or.inl (hxy ▸ List.mem_cons_self)
      · exact (hC.sub r hr y hy).imp (List.mem_cons_of_mem _) fun h => Finset.mem_erase.2 ⟨hxy, h⟩
    · intro p hp
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hC.cu x hx
      · exact hC.cc p hp
    · intro y hy; exact hC.cu y (Finset.mem_of_mem_erase hy)
  · have hA : (x :: cs).toFinset ∪ U.erase x = cs.toFinset ∪ U := by
      ext y
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
        Finset.mem_erase]
      by_cases hxy : y = x
      · subst hxy; simp [hx]
      · simp [hxy]
    rw [hA]
    refine M_congr rs _ fun S _ => ?_
    rw [tv_nd]
    split
    · rename_i h; rw [tv_o, tv_out cs t S x h (hC.dj x hx)]
    · rfl

end PartGQ

section PartGK
open Finset

theorem mem_mapp {α β : Type} (f : α → β) (a : List α) (b : List β) (y : β) :
    y ∈ mapp f a b ↔ (∃ x ∈ a, f x = y) ∨ y ∈ b := by
  induction a with
  | nil => simp [mapp]
  | cons x a ih =>
    have h : mapp f (x :: a) b = f x :: mapp f a b := rfl
    rw [h, List.mem_cons, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h); exacts [Or.inl (Or.inl h.symm), Or.inl (Or.inr h), Or.inr h]
    · rintro ((h | h) | h); exacts [Or.inl h.symm, Or.inr (Or.inl h), Or.inr (Or.inr h)]
theorem mem_app {α : Type} (a b : List α) (y : α) : y ∈ app a b ↔ y ∈ a ∨ y ∈ b := by
  induction a with
  | nil => simp [app]
  | cons x a ih =>
    have h : app (x :: a) b = x :: app a b := rfl
    rw [h, List.mem_cons, ih, List.mem_cons, or_assoc]

theorem choose_z (k c) : choose (k :: c) 0 = mapp (List.cons (Act.un k)) (choose c 0) [] := rfl
theorem choose_s (k c m) : choose (k :: c) (m + 1) =
    mapp (mark k) (choose c m) (mapp (List.cons (Act.un k)) (choose c (m + 1)) []) := rfl

theorem acts_mem (r : Finset Col) (cs : List Col) (ks : List ℕ) (hl : cs.length = ks.length) :
    acts r cs ks ∈ choose ks (cs.countP (fun x => decide (x ∈ r))) := by
  induction cs generalizing ks with
  | nil => cases ks with
    | nil => exact List.mem_singleton.2 rfl
    | cons k ks => simp at hl
  | cons c cs ih =>
    cases ks with
    | nil => simp at hl
    | cons k ks =>
      have h := ih ks (by simpa using hl)
      by_cases hc : c ∈ r
      · rw [List.countP_cons_of_pos (by simpa using hc), choose_s, mem_mapp]
        exact Or.inl ⟨_, h, by simp [acts, hc, mark]⟩
      · rw [List.countP_cons_of_neg (by simpa using hc)]
        have h2 : Act.un k :: acts r cs ks = acts r (c :: cs) (k :: ks) := by simp [acts, hc]
        generalize cs.countP (fun x => decide (x ∈ r)) = m at h
        cases m with
        | zero => rw [choose_z, mem_mapp]; exact Or.inl ⟨_, h, h2⟩
        | succ m => rw [choose_s, mem_mapp, mem_mapp]; exact Or.inr (Or.inl ⟨_, h, h2⟩)

theorem card_split (r : Finset Col) (cs : List Col) (U : Finset Col) (hn : cs.Nodup)
    (hd : ∀ x ∈ U, x ∉ cs) (hs : ∀ x ∈ r, x ∈ cs ∨ x ∈ U) :
    r.card = cs.countP (fun x => decide (x ∈ r)) + (r ∩ U).card := by
  have h1 : cs.countP (fun x => decide (x ∈ r)) = (r \ U).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _)]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.2, fun hu => hd x hu h.1⟩, fun h => ⟨(hs x h.1).resolve_right h.2, h.1⟩⟩
  rw [h1, Finset.card_sdiff_add_card_inter]

/-- lanes: `X` is made of `N` values, all in the list -/
def extra : List ℕ := [338, 339, 340, 342, 343, 344, 345, 346, 348, 349, 350, 351, 352, 354, 355, 356, 357,
      358, 360, 362, 363, 364, 366, 367, 368, 369, 370, 371, 372, 374, 375, 376, 377, 378,
      380, 381, 382, 384, 386, 387, 388, 390, 391, 392, 396, 398, 399, 400, 402, 403, 404,
      405, 406, 408, 411, 414, 415, 416, 418, 420, 423, 424, 425, 426, 429, 430, 432, 434,
      438, 440, 441, 442, 444, 447, 450, 452, 455, 456, 459, 460, 462, 464, 466, 468, 472,
      474, 477, 480, 481, 482, 486, 492, 494, 495, 498, 500, 504, 507, 510, 513, 516, 520,
      522, 523, 527, 528, 531, 533, 534, 540, 544, 546, 552, 558, 564, 567, 572, 576, 582,
      585, 588, 594, 600, 606, 612, 620, 624, 630, 636, 637, 640, 648, 660, 672, 676, 684,
      702, 750, 756, 816, 864, 900, 918, 936, 972, 1014, 1053, 1080, 1116, 1152, 1944]
def Sp (u : ℕ) : Prop := (153 ≤ u ∧ u ≤ 336) ∨ u ∈ extra
def Ok (N X : ℕ) : Prop := X < 2 ^ (22 * N) ∧ ∀ i < N, Sp (X / 2 ^ (22 * i) % 2 ^ 22)

/-- every completion of (every lane of) the entry has its value in the list; `k` rows are missing -/
def G (k : ℕ) (e : Ent) : Prop := Q (Ok e.N) k e.c e.u e.t
def Pos (e : Ent) : Prop := ∀ x ∈ e.c, 1 ≤ x

theorem kidsP_mem0 (e : Ent) (k cs p) (h : p ∈ choose cs 2) : rowE e (mark k p) ∈ kidsP e k cs :=
  (mem_mapp _ _ _ _).2 (Or.inl ⟨p, h, rfl⟩)
theorem kidsP_mem1 (e : Ent) (k cs p) (hu : 1 ≤ e.u) (h : p ∈ choose cs 1) :
    rowE (touch e) (Act.mk 2 :: mark k p) ∈ kidsP e k cs := by
  obtain ⟨c, u, N, t⟩ := e
  cases u with
  | zero => simp at hu
  | succ u =>
    refine (mem_mapp _ _ _ _).2 (Or.inr ?_)
    exact (mem_mapp _ _ _ _).2 (Or.inl ⟨p, h, rfl⟩)
theorem kidsP_mem2 (e : Ent) (k cs p) (hu : 2 ≤ e.u) (h : p ∈ choose cs 0) :
    rowE (touch (touch e)) (Act.mk 2 :: Act.mk 2 :: mark k p) ∈ kidsP e k cs := by
  obtain ⟨c, u, N, t⟩ := e
  cases u with
  | zero => simp at hu
  | succ u =>
    cases u with
    | zero => simp at hu
    | succ u =>
      refine (mem_mapp _ _ _ _).2 (Or.inr ?_)
      refine (mem_mapp _ _ _ _).2 (Or.inr ?_)
      exact (mem_mapp _ _ _ _).2 (Or.inl ⟨p, h, rfl⟩)

theorem acts_cons_in {r : Finset Col} {c cs k ks} (h : c ∈ r) :
    acts r (c :: cs) (k :: ks) = mark k (acts r cs ks) := by simp [acts, h, mark]

theorem kidsP_ok (e : Ent) (k0 : ℕ) (cs0 : List ℕ) (he : e.c = k0 :: cs0) (hp : 1 ≤ k0) (k : ℕ)
    (h : ∀ e' ∈ kidsP e k0 cs0, G k e') : G (k + 1) e := by
  intro cs U rs hC hu hk
  rw [he] at hC
  cases cs with
  | nil => simpa using hC.len
  | cons c cs =>
  have hc : cnt c rs = k0 := hC.cc (c, k0) (by simp)
  obtain ⟨r, hr, hcr⟩ := cnt_pos (hc ▸ hp : 1 ≤ cnt c rs)
  have hperm := List.perm_cons_erase hr
  have hC' := hC.perm hperm
  have hk' : (rs.erase r).length = k := by rw [List.length_erase_of_mem hr, hk]; rfl
  rw [M_perm _ hperm]
  generalize rs.erase r = rs1 at hC' hk'
  have h3 := hC'.c3 r List.mem_cons_self
  have hsub := hC'.sub r List.mem_cons_self
  have hsp := card_split r (c :: cs) U hC'.nd hC'.dj hsub
  rw [h3, List.countP_cons_of_pos (by simpa using hcr)] at hsp
  have hm := acts_mem r cs cs0 (by simpa using hC.len)
  generalize cs.countP (fun x => decide (x ∈ r)) = m at hsp hm
  have hle : (r ∩ U).card ≤ e.u := hu ▸ Finset.card_le_card Finset.inter_subset_right
  have hcases : (r ∩ U).card = 0 ∨ (r ∩ U).card = 1 ∨ (r ∩ U).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hrU : ∀ x ∈ r, x ∉ U := fun x hx hxU => by
      have := Finset.card_eq_zero.1 h0
      exact Finset.notMem_empty x (this ▸ Finset.mem_inter.2 ⟨hx, hxU⟩)
    refine kid_row (u := e.u) (k := k) hC' hrU hu hk' ?_
    rw [acts_cons_in hcr]
    have : m = 2 := by omega
    subst this
    exact h _ (kidsP_mem0 e k0 cs0 _ hm)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    have hx' := Finset.mem_inter.1 (hx ▸ Finset.mem_singleton_self x : x ∈ r ∩ U)
    obtain ⟨hD, hM⟩ := touch_ok e.t hC' x hx'.2
    rw [hM]
    have hrU : ∀ y ∈ r, y ∉ U.erase x := fun y hy hyU => by
      have h4 := Finset.mem_erase.1 hyU
      exact h4.1 (Finset.mem_singleton.1 (hx ▸ Finset.mem_inter.2 ⟨hy, h4.2⟩))
    refine kid_row (u := e.u - 1) (k := k) hD hrU (by rw [Finset.card_erase_of_mem hx'.2, hu]) hk' ?_
    rw [acts_cons_in hx'.1, acts_cons_in hcr]
    have : m = 1 := by omega
    subst this
    exact h _ (kidsP_mem1 e k0 cs0 _ (by omega) hm)
  · obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.1 h2
    have hx' := Finset.mem_inter.1 (hx ▸ Finset.mem_insert_self x _ : x ∈ r ∩ U)
    have hy' := Finset.mem_inter.1
      (hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y) : y ∈ r ∩ U)
    obtain ⟨hD, hM⟩ := touch_ok e.t hC' x hx'.2
    have hy2 : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy'.2⟩
    obtain ⟨hD2, hM2⟩ := touch_ok (nd e.t Tr.o) hD y hy2
    rw [hM, hM2]
    have hrU : ∀ z ∈ r, z ∉ (U.erase x).erase y := fun z hz hzU => by
      have h4 := Finset.mem_erase.1 hzU
      have h5 := Finset.mem_erase.1 h4.2
      have h6 : z ∈ ({x, y} : Finset Col) := hx ▸ Finset.mem_inter.2 ⟨hz, h5.2⟩
      rcases Finset.mem_insert.1 h6 with h7 | h7
      exacts [h5.1 h7, h4.1 (Finset.mem_singleton.1 h7)]
    refine kid_row (u := e.u - 1 - 1) (k := k) hD2 hrU
      (by rw [Finset.card_erase_of_mem hy2, Finset.card_erase_of_mem hx'.2, hu]) hk' ?_
    rw [acts_cons_in hy'.1, acts_cons_in hx'.1, acts_cons_in hcr]
    have : m = 0 := by omega
    subst this
    exact h _ (kidsP_mem2 e k0 cs0 _ (by omega) hm)

/-- an entry with work left -/
theorem kids_ok (e : Ent) (hp : Pos e) (k : ℕ)
    (h : ∀ e' ∈ kids e, G k e') : G (k + 1) e := by
  obtain ⟨c, u, N, t⟩ := e
  cases c with
  | cons k0 c => exact kidsP_ok _ k0 c rfl (hp k0 List.mem_cons_self) k h
  | nil =>
    cases u with
    | zero =>
      intro cs U rs hC hu hk
      have h1 : cs = [] := List.length_eq_zero_iff.1 hC.len
      have h2 : U = ∅ := Finset.card_eq_zero.1 hu
      subst h1 h2
      cases rs with
      | nil => simp at hk
      | cons r rs =>
        exfalso
        have h3 := hC.c3 r List.mem_cons_self
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (h3 ▸ (by norm_num) : 0 < r.card)
        rcases hC.sub r List.mem_cons_self x hx with h | h <;> simp at h
    | succ u =>
      have h1 : G (k + 1) (touch ⟨[], u + 1, N, t⟩) := kidsP_ok _ 3 [] rfl (by norm_num) k h
      intro cs U rs hC hu hk
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (hu ▸ Nat.succ_pos u : 0 < U.card)
      obtain ⟨hD, hM⟩ := touch_ok t hC x hx
      show Ok N (M (tv cs t) _ rs)
      rw [hM]
      exact h1 _ _ _ hD (by rw [Finset.card_erase_of_mem hx, hu]; rfl) hk

theorem G_zero (e : Ent) (hp : Pos e) (hne : e.c ≠ [] ∨ e.u ≠ 0) : G 0 e := by
  intro cs U rs hC hu hk
  have : rs = [] := List.length_eq_zero_iff.1 hk
  subst this
  exfalso
  rcases hne with h | h
  · obtain ⟨c, u, N, t⟩ := e
    cases c with
    | nil => exact h rfl
    | cons k0 c =>
      cases cs with
      | nil => simpa using hC.len
      | cons c0 cs =>
        have h1 : cnt c0 [] = k0 := hC.cc (c0, k0) (by simp)
        have h2 := hp k0 List.mem_cons_self
        simp [cnt] at h1; omega
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 (hu ▸ Nat.pos_of_ne_zero h : 0 < U.card)
    have := hC.cu x hx
    simp [cnt] at this

theorem G_end (N X : ℕ) (t : Tr) (h : base t = X) (hX : Ok N X) (k : ℕ) : G k ⟨[], 0, N, t⟩ := by
  intro cs U rs hC hu hk
  have h1 : cs = [] := List.length_eq_zero_iff.1 hC.len
  have h2 : U = ∅ := Finset.card_eq_zero.1 hu
  subst h1 h2
  cases rs with
  | nil => simpa [M, tv, h] using hX
  | cons r rs =>
    exfalso
    have h3 := hC.c3 r List.mem_cons_self
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (h3 ▸ (by norm_num) : 0 < r.card)
    rcases hC.sub r List.mem_cons_self x hx with h | h <;> simp at h

end PartGK

section PartGL
/-! ### lanes of 22 bits -/
def dg (X i : ℕ) : ℕ := X / 2 ^ (22 * i) % 2 ^ 22
def tb (X i : ℕ) : Bool := X.testBit (22 * i + 21)

theorem onesB_spec (N : ℕ) : onesB N * 4194303 + 1 = 2 ^ (22 * N) := by
  have h : ∃ q, 2 ^ (22 * N) = q * 4194303 + 1 := by
    induction N with
    | zero => exact ⟨0, rfl⟩
    | succ N ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q * 4194304 + 1, ?_⟩
      rw [Nat.mul_succ, pow_add, hq]; norm_num; ring
  obtain ⟨q, hq⟩ := h
  have h1 : onesB N = (2 ^ (22 * N) - 1) / 4194303 := rfl
  rw [h1, hq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by norm_num)]
theorem onesB_add (a b : ℕ) : onesB (a + b) = onesB a + 2 ^ (22 * a) * onesB b := by
  have h1 := onesB_spec (a + b)
  have h2 := onesB_spec a
  have h3 := onesB_spec b
  rw [Nat.mul_add, pow_add, ← h3] at h1
  have : onesB (a + b) * 4194303 = (onesB a + 2 ^ (22 * a) * onesB b) * 4194303 := by
    have h4 : 2 ^ (22 * a) * (onesB b * 4194303 + 1) =
      2 ^ (22 * a) * onesB b * 4194303 + 2 ^ (22 * a) := by ring
    rw [h4, ← h2] at h1
    rw [← h2]
    linarith
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
theorem onesB_one : onesB 1 = 1 := by
  have h : onesB 1 * 4194303 + 1 = 1 * 4194303 + 1 := (onesB_spec 1).trans (by norm_num)
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) (Nat.add_right_cancel h)
theorem onesB_succ (N : ℕ) : onesB (N + 1) = 1 + 2 ^ 22 * onesB N := by
  rw [Nat.add_comm, onesB_add, onesB_one]

theorem dg_succ (X i : ℕ) : dg X (i + 1) = dg (X / 2 ^ 22) i := by
  unfold dg
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, Nat.add_comm]
theorem dg_lt (X i : ℕ) : dg X i < 2 ^ 22 := Nat.mod_lt _ (by norm_num)

theorem dg_add (c : ℕ) (hc : c ≤ 2 ^ 21) (i N : ℕ) (hi : i < N) (X : ℕ)
    (hX : ∀ j < N, dg X j < 2 ^ 21) : dg (X + onesB N * c) i = dg X i + c := by
  induction i generalizing N X with
  | zero =>
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h0 := hX 0 hi
    rw [onesB_succ]
    simp only [dg, Nat.mul_zero, pow_zero, Nat.div_one] at h0 ⊢
    have : X + (1 + 2 ^ 22 * onesB N) * c = X + c + 2 ^ 22 * (onesB N * c) := by ring
    rw [this, Nat.add_mul_mod_self_left]
    omega
  | succ i ih =>
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h0 := hX 0 (by omega)
    simp only [dg, Nat.mul_zero, pow_zero, Nat.div_one] at h0
    rw [dg_succ, dg_succ, onesB_succ]
    have h1 : X + (1 + 2 ^ 22 * onesB N) * c = X + c + 2 ^ 22 * (onesB N * c) := by ring
    have h2 : (X + (1 + 2 ^ 22 * onesB N) * c) / 2 ^ 22 = X / 2 ^ 22 + onesB N * c := by
      rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
      congr 1
      omega
    rw [h2]
    exact ih N (by omega) _ fun j hj => by rw [← dg_succ]; exact hX _ (by omega)

theorem tb_dg (X i : ℕ) : tb X i = decide (2 ^ 21 ≤ dg X i) := by
  have h1 : tb X i = (dg X i).testBit 21 := by
    unfold tb dg
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [Nat.add_comm]
  have h2 := dg_lt X i
  rw [h1, Nat.testBit_eq_decide_div_mod_eq]
  generalize dg X i = d at h2
  rw [decide_eq_decide]
  omega

theorem dg_zero (i : ℕ) : dg 0 i = 0 := by simp [dg]
theorem dg_ones (c : ℕ) (hc : c ≤ 2 ^ 21) (i N : ℕ) (hi : i < N) : dg (onesB N * c) i = c := by
  have := dg_add c hc i N hi 0 (fun j _ => by rw [dg_zero]; norm_num)
  simpa [dg_zero] using this

theorem tb_ge (N X a i : ℕ) (hi : i < N) (hX : ∀ j < N, dg X j < 2 ^ 21) (ha : a ≤ 2 ^ 21) :
    tb (ge (onesB N) X a) i = decide (a ≤ dg X i) := by
  have h1 : ge (onesB N) X a = X + onesB N * (2 ^ 21 - a) := rfl
  rw [h1, tb_dg, dg_add _ (Nat.sub_le _ _) i N hi X hX, decide_eq_decide]
  omega

theorem tb_and (X Y i) : tb (Nat.land X Y) i = (tb X i && tb Y i) := Nat.testBit_and X Y _
theorem tb_xor (X Y i) : tb (Nat.xor X Y) i = (tb X i ^^ tb Y i) := Nat.testBit_xor X Y _
theorem dg_xor (X Y i) : dg (Nat.xor X Y) i = dg X i ^^^ dg Y i := by
  show (X ^^^ Y) / _ % _ = _
  unfold dg
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem tb_H (N i : ℕ) (hi : i < N) : tb (Nat.mul (onesB N) 2097152) i = true := by
  have h1 : Nat.mul (onesB N) 2097152 = onesB N * 2 ^ 21 := rfl
  rw [h1, tb_dg, dg_ones _ le_rfl i N hi]; simp

theorem tb_flg (N X i : ℕ) (hi : i < N) (hX : ∀ j < N, dg X j < 2 ^ 21)
    (h : tb (flg (onesB N) (Nat.mul (onesB N) 2097152) X) i = false) : Sp (dg X i) := by
  unfold flg at h
  rw [tb_xor, tb_and, tb_xor, tb_H N i hi, tb_ge N X _ i hi hX (by norm_num),
    tb_ge N X _ i hi hX (by norm_num)] at h
  left
  by_cases h1 : 153 ≤ dg X i <;> by_cases h2 : 337 ≤ dg X i <;> simp [h1, h2] at h ⊢ <;> omega

theorem spec_small : ∀ u < 1945, Nat.beq (Nat.mod (Nat.shiftRight specMask u) 2) 1 = true →
    (153 ≤ u ∧ u ≤ 336) ∨ u ∈ extra := by decide +kernel
theorem lt_pow_of_ble (a b : ℕ) (h : Nat.ble (Nat.succ a) (Nat.pow 2 b) = true) : a < 2 ^ b :=
  Nat.le_of_ble_eq_true h
theorem mask_lt : specMask < 2 ^ 1945 := lt_pow_of_ble _ _ (by decide +kernel)
theorem spec_ok (u : ℕ) (h : Nat.beq (Nat.mod (Nat.shiftRight specMask u) 2) 1 = true) :
    Sp u ∧ u < 1945 := by
  have h1 : u < 1945 := by
    by_contra hu
    have h2 : Nat.shiftRight specMask u = 0 := by
      have h3 : Nat.shiftRight specMask u = specMask / 2 ^ u := Nat.shiftRight_eq_div_pow _ _
      rw [h3]
      refine Nat.div_eq_of_lt (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hu)))
      exact mask_lt
    rw [h2] at h
    exact absurd h (by decide)
  exact ⟨spec_small u h1 h, h1⟩

theorem eqF_def (X F u : ℕ) :
    eqF X F u = Nat.land F (Nat.xor X (onesB 4096 * u) + onesB 4096 * 2097151) := by
  unfold eqF; generalize onesB 4096 = O; rfl
theorem loopC_ok (X fuel : ℕ) (hX : ∀ j < 4096, dg X j < 2 ^ 21) (F : ℕ) (h : loopC X fuel F = true) :
    ∀ i < 4096, tb F i = true → Sp (dg X i) := by
  induction fuel generalizing F with
  | zero => exact absurd h (by intro h; cases h)
  | succ n ih =>
    have e : loopC X (n + 1) F = Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (loopC X n (eqF X F (pick X F)))
        (Nat.beq (Nat.mod (Nat.shiftRight specMask (pick X F)) 2) 1)) true (Nat.beq F 0) := rfl
    rw [e] at h
    intro i hi hF
    cases h0 : Nat.beq F 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true h0] at hF
      simp [tb] at hF
    | false =>
      rw [h0] at h
      generalize pick X F = u at h
      cases h1 : Nat.beq (Nat.mod (Nat.shiftRight specMask u) 2) 1 with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        obtain ⟨hs, hu⟩ := spec_ok u h1
        by_cases hd : dg X i = u
        · rw [hd]; exact hs
        · refine ih _ h i hi ?_
          have e2 : eqF X F u = Nat.land F (Nat.xor X (onesB 4096 * u) + onesB 4096 * 2097151) := eqF_def X F u
          have hu2 : u ≤ 2 ^ 21 := hu.le.trans (by norm_num)
          have hu3 : u < 2 ^ 21 := hu.trans (by norm_num)
          have hY : ∀ j < 4096, dg (Nat.xor X (onesB 4096 * u)) j = dg X j ^^^ u := fun j hj => by
            rw [dg_xor, dg_ones _ hu2 j _ hj]
          rw [e2, tb_and, hF, tb_dg, dg_add _ (by norm_num) i _ hi, hY i hi]
          · have : dg X i ^^^ u ≠ 0 := fun h => hd (Nat.xor_eq_zero_iff.1 h)
            simp; omega
          · intro j hj
            rw [hY j hj]
            exact Nat.xor_lt_two_pow (hX j hj) hu3

theorem lowM_eq (X k : ℕ) : Nat.land X (lowM k) = X % 2 ^ (22 * k) :=
  Nat.and_two_pow_sub_one_eq_mod X (22 * k)
theorem dg_low (X k i : ℕ) (hi : i < k) : dg (X % 2 ^ (22 * k)) i = dg X i := by
  unfold dg
  obtain ⟨m, rfl⟩ : ∃ m, k = i + 1 + m := ⟨k - (i + 1), by omega⟩
  rw [show 22 * (i + 1 + m) = 22 * i + (22 + 22 * m) by ring, pow_add, Nat.mod_mul_right_div_self,
    pow_add 2 22, Nat.mod_mul_right_mod]
theorem dg_high (X k i : ℕ) : dg (Nat.shiftRight X (Nat.mul 22 k)) i = dg X (k + i) := by
  have h : Nat.shiftRight X (Nat.mul 22 k) = X / 2 ^ (22 * k) := Nat.shiftRight_eq_div_pow _ _
  unfold dg
  rw [h, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]

theorem spl_ok (d : ℕ) (X F : ℕ) (hX : ∀ j < 4096 * 2 ^ d, dg X j < 2 ^ 21) (h : spl d X F = true) :
    ∀ i < 4096 * 2 ^ d, tb F i = true → Sp (dg X i) := by
  induction d generalizing X F with
  | zero => simpa using loopC_ok X 200 (by simpa using hX) F h
  | succ d ih =>
    have e : spl (d + 1) X F = Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (spl d (Nat.shiftRight X (Nat.mul 22 (4096 * 2 ^ d))) (Nat.shiftRight F (Nat.mul 22 (4096 * 2 ^ d))))
        (spl d (Nat.land X (lowM (4096 * 2 ^ d))) (Nat.land F (lowM (4096 * 2 ^ d))))) true
        (Nat.beq F 0) := rfl
    rw [e] at h
    intro i hi hF
    cases h0 : Nat.beq F 0 with
    | true =>
      rw [Nat.eq_of_beq_eq_true h0] at hF
      simp [tb] at hF
    | false =>
      rw [h0] at h
      have hk : 4096 * 2 ^ (d + 1) = 4096 * 2 ^ d + 4096 * 2 ^ d := by ring
      rw [hk] at hX hi
      generalize 4096 * 2 ^ d = k at h ih hX hi
      cases h1 : spl d (Nat.land X (lowM k)) (Nat.land F (lowM k)) with
      | false => rw [h1] at h; cases h
      | true =>
        rw [h1] at h
        rw [tb_dg] at hF
        by_cases hik : i < k
        · have := ih _ _ (fun j hj => by rw [lowM_eq, dg_low _ _ _ hj]; exact hX j (by omega)) h1 i hik
            (by rw [tb_dg, lowM_eq, dg_low _ _ _ hik]; exact hF)
          rwa [lowM_eq, dg_low _ _ _ hik] at this
        · obtain ⟨m, rfl⟩ : ∃ m, i = k + m := ⟨i - k, by omega⟩
          have := ih _ _ (fun j hj => by rw [dg_high]; exact hX _ (by omega)) h m (by omega)
            (by rw [tb_dg, dg_high]; exact hF)
          rwa [dg_high] at this

theorem chkL_ok (N X : ℕ) (h : chkL N X = true) : Ok N X := by
  have e : chkL N X = Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (spl 6 X (flg (onesB N) (Nat.mul (onesB N) 2097152) X)) (Nat.ble N 262144))
      (Nat.beq (Nat.shiftRight X (Nat.mul 22 N)) 0))
    (Nat.beq (Nat.land X (Nat.mul (onesB N) 2097152)) 0) := rfl
  rw [e] at h
  cases h1 : Nat.beq (Nat.land X (Nat.mul (onesB N) 2097152)) 0 with
  | false => rw [h1] at h; cases h
  | true =>
  rw [h1] at h
  cases h2 : Nat.beq (Nat.shiftRight X (Nat.mul 22 N)) 0 with
  | false => rw [h2] at h; cases h
  | true =>
  rw [h2] at h
  cases h3 : Nat.ble N 262144 with
  | false => rw [h3] at h; cases h
  | true =>
  rw [h3] at h
  have h1' := Nat.eq_of_beq_eq_true h1
  have h2' : X / 2 ^ (22 * N) = 0 :=
    (Nat.shiftRight_eq_div_pow _ _).symm.trans (Nat.eq_of_beq_eq_true h2)
  have hN := Nat.le_of_ble_eq_true h3
  have hlt : X < 2 ^ (22 * N) := by
    rcases (Nat.div_eq_zero_iff).1 h2' with h | h
    · exact absurd h (by positivity)
    · exact h
  have hX : ∀ j < N, dg X j < 2 ^ 21 := by
    intro j hj
    have h4 := tb_and X (Nat.mul (onesB N) 2097152) j
    rw [h1', tb_H N j hj, tb_dg X, Bool.and_true] at h4
    have h5 : tb 0 j = false := by simp [tb]
    rw [h5] at h4
    simpa using h4.symm
  have hX' : ∀ j < 4096 * 2 ^ 6, dg X j < 2 ^ 21 := by
    intro j _
    by_cases hj : j < N
    · exact hX j hj
    · have : X < 2 ^ (22 * j) :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
      unfold dg
      rw [Nat.div_eq_of_lt this]; norm_num
  refine ⟨hlt, fun i hi => ?_⟩
  cases h6 : tb (flg (onesB N) (Nat.mul (onesB N) 2097152) X) i with
  | false => exact tb_flg N X i hi hX h6
  | true => exact spl_ok 6 X _ hX' h i (by norm_num; omega) h6

theorem Ok_split (a b x y : ℕ) (hx : x < 2 ^ (22 * a)) (h : Ok (a + b) (x + 2 ^ (22 * a) * y)) :
    Ok a x ∧ Ok b y := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨hx, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩⟩
  · have h3 : dg (x + 2 ^ (22 * a) * y) i = dg x i := by
      rw [← dg_low _ a i hi, Nat.add_mul_mod_self_left, dg_low _ a i hi]
    have h4 := h2 i (by omega)
    change Sp (dg _ i) at h4
    rw [h3] at h4; exact h4
  · rw [Nat.mul_add, pow_add] at h1
    by_contra hy
    have : 2 ^ (22 * a) * 2 ^ (22 * b) ≤ 2 ^ (22 * a) * y := Nat.mul_le_mul_left _ (not_lt.1 hy)
    omega
  · have h4 := h2 (a + i) (by omega)
    change Sp (dg _ (a + i)) at h4
    have h5 : Nat.shiftRight (x + 2 ^ (22 * a) * y) (Nat.mul 22 a) = y := by
      refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
      show (x + 2 ^ (22 * a) * y) / 2 ^ (22 * a) = y
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [← dg_high, h5] at h4; exact h4

end PartGL

section PartGF
open Finset

/-! ### moving a column to the front -/
theorem getN_eq (c : List ℕ) (i : ℕ) : getN c i = c.getD i 0 := by
  induction c generalizing i with
  | nil => rfl
  | cons x c ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)
theorem delN_eq (c : List ℕ) (i : ℕ) : delN c i = c.eraseIdx i := by
  induction c generalizing i with
  | nil => rfl
  | cons x c ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (x :: ·) (ih i)
theorem len_eq (c : List ℕ) : len c = c.length := by
  induction c with
  | nil => rfl
  | cons x c ih => exact congrArg Nat.succ ih

theorem res0_l (i v) : res0 i (Tr.l v) = Tr.l v := by cases i <;> rfl
theorem res0_o (i) : res0 i Tr.o = Tr.o := by cases i <;> rfl
theorem res1_l (i v) : res1 i (Tr.l v) = Tr.o := by cases i <;> rfl
theorem res1_o (i) : res1 i Tr.o = Tr.o := by cases i <;> rfl
theorem lf_res0 (i t) : lf (res0 (i + 1) t) = res0 i (lf t) := by
  cases t with
  | o => exact (res0_o i).symm
  | l v => exact (res0_l i v).symm
  | n a b => exact lf_nd _ _
theorem rt_res0 (i t) : rt (res0 (i + 1) t) = res0 i (rt t) := by
  cases t with
  | o => exact (res0_o i).symm
  | l v => exact (res0_o i).symm
  | n a b => exact rt_nd _ _
theorem lf_res1 (i t) : lf (res1 (i + 1) t) = res1 i (lf t) := by
  cases t with
  | o => exact (res1_o i).symm
  | l v => exact (res1_l i v).symm
  | n a b => exact lf_nd _ _
theorem rt_res1 (i t) : rt (res1 (i + 1) t) = res1 i (rt t) := by
  cases t with
  | o => exact (res1_o i).symm
  | l v => exact (res1_o i).symm
  | n a b => exact rt_nd _ _

theorem tv_pull (i : ℕ) (cs : List Col) (hn : cs.Nodup) (hi : i < cs.length) (t : Tr)
    (S : Finset Col) : tv (cs[i] :: cs.eraseIdx i) (pull i t) S = tv cs t S := by
  unfold pull
  rw [tv_nd]
  induction i generalizing cs t S with
  | zero =>
    cases cs with
    | nil => simp at hi
    | cons c cs => rfl
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons c cs =>
      rw [List.nodup_cons] at hn
      have hi' : i < cs.length := by simpa using hi
      have hx : cs[i] ∈ cs := List.getElem_mem hi'
      have hne : cs[i] ≠ c := fun h => hn.1 (h ▸ hx)
      have h1 := ih cs hn.2 hi' (lf t) S
      have h2 := ih cs hn.2 hi' (rt t) (S.erase c)
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, tv, lf_res0, lf_res1, rt_res0,
        rt_res1, Finset.mem_erase, hne, hne.symm, ne_eq, not_false_eq_true, true_and] at h1 h2 ⊢
      rw [Finset.erase_right_comm] at h2
      by_cases hc : c ∈ S <;> by_cases hy : cs[i] ∈ S <;> simp only [hc, hy, if_true, if_false] at h1 h2 ⊢
      exacts [h2, h2, h1, h1]

theorem zip_pull {α : Type} (i : ℕ) (cs : List α) (ks : List ℕ) (hi : i < cs.length) (hk : i < ks.length)
    (p : α × ℕ) (hp : p ∈ (cs[i] :: cs.eraseIdx i).zip (ks[i] :: ks.eraseIdx i)) : p ∈ cs.zip ks := by
  induction i generalizing cs ks with
  | zero =>
    cases cs with
    | nil => simp at hi
    | cons c cs => cases ks with
      | nil => simp at hk
      | cons k ks => exact hp
  | succ i ih =>
    cases cs with
    | nil => simp at hi
    | cons c cs => cases ks with
      | nil => simp at hk
      | cons k ks =>
        have h := ih cs ks (by simpa using hi) (by simpa using hk)
        simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.zip_cons_cons,
          List.mem_cons] at hp h ⊢
        rcases hp with hp | hp | hp
        exacts [Or.inr (h (Or.inl hp)), Or.inl hp, Or.inr (h (Or.inr hp))]

theorem pullE_ok (k i : ℕ) (e : Ent) (h : G k (pullE i e)) : G k e := by
  have e1 : pullE i e = Bool.rec (motive := fun _ => Ent) e
    ⟨getN e.c i :: delN e.c i, e.u, e.N, pull i e.t⟩ (Nat.ble (Nat.succ i) (len e.c)) := rfl
  rw [e1] at h
  cases hb : Nat.ble (Nat.succ i) (len e.c) with
  | false => rw [hb] at h; exact h
  | true =>
    rw [hb] at h
    have hi : i < e.c.length := by rw [← len_eq]; exact Nat.le_of_ble_eq_true hb
    intro cs U rs hC hu hk
    have hi' : i < cs.length := hC.len ▸ hi
    have hperm : (cs[i] :: cs.eraseIdx i).Perm cs := List.getElem_cons_eraseIdx_perm hi'
    have hset : (cs[i] :: cs.eraseIdx i).toFinset = cs.toFinset := List.toFinset_eq_of_perm _ _ hperm
    have h1 := h (cs[i] :: cs.eraseIdx i) U rs
      ⟨hperm.nodup_iff.2 hC.nd, by
        show _ = (getN e.c i :: delN e.c i).length
        rw [getN_eq, delN_eq, List.length_cons, List.length_cons, List.length_eraseIdx_of_lt hi',
          List.length_eraseIdx_of_lt hi, hC.len],
        fun x hx h => hC.dj x hx (hperm.mem_iff.1 h), hC.c3,
        fun r hr x hx => (hC.sub r hr x hx).imp hperm.mem_iff.2 id, fun p hp => by
          refine hC.cc p (zip_pull i cs e.c hi' hi p ?_)
          have h2 : getN e.c i = e.c[i] := by rw [getN_eq, List.getD_eq_getElem _ _ hi]
          rw [← h2, ← delN_eq]; exact hp, hC.cu⟩ hu hk
    rw [hset] at h1
    rwa [M_congr rs _ fun S _ => tv_pull i cs hC.nd hi' e.t S] at h1

theorem pullsE_ok (k : ℕ) (is : List ℕ) (e : Ent) (h : G k (pullsE is e)) : G k e := by
  induction is generalizing e with
  | nil => exact h
  | cons i is ih => exact pullE_ok k i e (ih _ h)

/-! ### invariants -/
def Inv (j : ℕ) (e : Ent) : Prop := Pos e ∧ Bd (3 ^ j * onesB e.N) e.t

theorem Bd_res0 {m t} (i) (h : Bd m t) : Bd m (res0 i t) := by
  induction i generalizing t with
  | zero => exact Bd_lf h
  | succ i ih => cases t with
    | o => trivial
    | l v => exact h
    | n a b => exact Bd_nd (ih h.1) (ih h.2)
theorem Bd_res1 {m t} (i) (h : Bd m t) : Bd m (res1 i t) := by
  induction i generalizing t with
  | zero => exact Bd_rt h
  | succ i ih => cases t with
    | o => trivial
    | l v => trivial
    | n a b => exact Bd_nd (ih h.1) (ih h.2)

theorem pullE_inv (j i : ℕ) (e : Ent) (h : Inv j e) : Inv j (pullE i e) := by
  have e1 : pullE i e = Bool.rec (motive := fun _ => Ent) e
    ⟨getN e.c i :: delN e.c i, e.u, e.N, pull i e.t⟩ (Nat.ble (Nat.succ i) (len e.c)) := rfl
  rw [e1]
  cases hb : Nat.ble (Nat.succ i) (len e.c) with
  | false => exact h
  | true =>
    have hi : i < e.c.length := by rw [← len_eq]; exact Nat.le_of_ble_eq_true hb
    refine ⟨fun x hx => ?_, Bd_nd (Bd_res0 i h.2) (Bd_res1 i h.2)⟩
    change x ∈ getN e.c i :: delN e.c i at hx
    rw [getN_eq, delN_eq, List.getD_eq_getElem _ _ hi] at hx
    exact h.1 x ((List.getElem_cons_eraseIdx_perm hi).mem_iff.1 hx)
theorem pullsE_inv (j : ℕ) (is : List ℕ) (e : Ent) (h : Inv j e) : Inv j (pullsE is e) := by
  induction is generalizing e with
  | nil => exact h
  | cons i is ih => exact ih _ (pullE_inv j i e h)

/-- number of marked columns -/
def mkc : List Act → ℕ
  | [] => 0
  | .un _ :: as => mkc as
  | _ :: as => mkc as + 1

theorem Bd_drp {m} (as t) (h : Bd m t) : Bd m (drp as t) := by
  induction as generalizing t with
  | nil => exact h
  | cons a as ih =>
    cases hs : noSat (a :: as) with
    | true => rw [drp_t _ _ _ hs]; exact h
    | false =>
      rw [drp_f _ _ _ hs]
      cases a with
      | sat => exact ih _ (Bd_rt h)
      | mk k => exact Bd_nd (ih _ (Bd_lf h)) (ih _ (Bd_rt h))
      | un k => exact Bd_nd (ih _ (Bd_lf h)) (ih _ (Bd_rt h))
theorem Bd_row {m} (as t) (h : Bd m t) : Bd (mkc as * m) (row as t) := by
  induction as generalizing t with
  | nil => trivial
  | cons a as ih =>
    cases a with
    | sat =>
      rw [row_sat, show mkc (Act.sat :: as) = mkc as + 1 from rfl, Nat.succ_mul]
      exact Bd_add (ih _ (Bd_rt h)) (Bd_drp _ _ (Bd_lf h))
    | mk k =>
      rw [row_mk, show mkc (Act.mk k :: as) = mkc as + 1 from rfl, Nat.succ_mul]
      exact Bd_nd (Bd_mono (Nat.le_add_right _ _) (ih _ (Bd_lf h)))
        (Bd_add (ih _ (Bd_rt h)) (Bd_drp _ _ (Bd_lf h)))
    | un k => rw [row_un]; exact Bd_nd (ih _ (Bd_lf h)) (ih _ (Bd_rt h))

theorem mark_mkc (k as) : mkc (mark k as) = mkc as + 1 := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl
theorem mark_newC (k as) (h : ∀ x ∈ newC as, 1 ≤ x) : ∀ x ∈ newC (mark k as), 1 ≤ x := by
  cases k with
  | zero => exact h
  | succ k => cases k with
    | zero => exact h
    | succ k =>
      intro x hx
      rcases List.mem_cons.1 (hx : x ∈ (k + 1) :: newC as) with rfl | hx
      exacts [Nat.succ_le_succ (Nat.zero_le _), h x hx]

theorem choose_spec (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) (m : ℕ) (as) (h : as ∈ choose c m) :
    mkc as = m ∧ ∀ x ∈ newC as, 1 ≤ x := by
  induction c generalizing m as with
  | nil =>
    cases m with
    | zero => rw [List.mem_singleton.1 h]; exact ⟨rfl, fun x hx => absurd hx (List.not_mem_nil)⟩
    | succ m => exact absurd h (List.not_mem_nil)
  | cons k c ih =>
    have hc' : ∀ x ∈ c, 1 ≤ x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hun : ∀ m as, as ∈ choose c m → mkc (Act.un k :: as) = m ∧ ∀ x ∈ newC (Act.un k :: as), 1 ≤ x := by
      intro m as h
      obtain ⟨h1, h2⟩ := ih hc' m as h
      refine ⟨h1, fun x hx => ?_⟩
      rcases List.mem_cons.1 (hx : x ∈ k :: newC as) with rfl | hx
      exacts [hc _ List.mem_cons_self, h2 x hx]
    cases m with
    | zero =>
      rw [choose_z, mem_mapp] at h
      rcases h with ⟨as', h, rfl⟩ | h
      · exact hun 0 as' h
      · exact absurd h List.not_mem_nil
    | succ m =>
      rw [choose_s, mem_mapp, mem_mapp] at h
      rcases h with ⟨as', h, rfl⟩ | ⟨as', h, rfl⟩ | h
      · obtain ⟨h1, h2⟩ := ih hc' m as' h
        exact ⟨by rw [mark_mkc, h1], mark_newC k as' h2⟩
      · exact hun _ as' h
      · exact absurd h List.not_mem_nil

theorem rowE_inv (j : ℕ) (e : Ent) (as) (h : Inv j e) (h3 : mkc as = 3) (hp : ∀ x ∈ newC as, 1 ≤ x) :
    Inv (j + 1) (rowE e as) := by
  refine ⟨hp, ?_⟩
  have := Bd_row as e.t h.2
  rw [h3] at this
  show Bd (3 ^ (j + 1) * onesB e.N) _
  rw [pow_succ, Nat.mul_comm (3 ^ j) 3, Nat.mul_assoc]; exact this
theorem touch_inv (j : ℕ) (e : Ent) (h : Inv j e) : Inv j (touch e) := by
  refine ⟨fun x hx => ?_, Bd_nd h.2 (show Bd _ Tr.o from trivial)⟩
  rcases List.mem_cons.1 (hx : x ∈ 3 :: e.c) with rfl | hx
  exacts [by norm_num, h.1 x hx]

theorem kidsP_inv (j : ℕ) (e : Ent) (h : Inv j e) (k cs) (hcs : ∀ x ∈ cs, 1 ≤ x) :
    ∀ e' ∈ kidsP e k cs, Inv (j + 1) e' := by
  intro e' he'
  obtain ⟨c, u, N, t⟩ := e
  have h2 : ∀ p as, (∀ x ∈ newC as, 1 ≤ x) → p = Act.mk 2 → ∀ x ∈ newC (p :: as), 1 ≤ x := by
    rintro p as h rfl x hx
    rcases List.mem_cons.1 (hx : x ∈ 2 :: newC as) with rfl | hx
    exacts [by norm_num, h x hx]
  rcases (mem_mapp _ _ _ _).1 he' with ⟨p, hp, rfl⟩ | he'
  · obtain ⟨h3, h4⟩ := choose_spec cs hcs 2 p hp
    exact rowE_inv j _ _ h (by rw [mark_mkc, h3]) (mark_newC k p h4)
  cases u with
  | zero => exact absurd he' List.not_mem_nil
  | succ u =>
    rcases (mem_mapp _ _ _ _).1 he' with ⟨p, hp, rfl⟩ | he'
    · obtain ⟨h3, h4⟩ := choose_spec cs hcs 1 p hp
      exact rowE_inv j _ _ (touch_inv j _ h) (by show mkc (mark k p) + 1 = 3; rw [mark_mkc, h3])
        (h2 _ _ (mark_newC k p h4) rfl)
    cases u with
    | zero => exact absurd he' List.not_mem_nil
    | succ u =>
      rcases (mem_mapp _ _ _ _).1 he' with ⟨p, hp, rfl⟩ | he'
      · obtain ⟨h3, h4⟩ := choose_spec cs hcs 0 p hp
        exact rowE_inv j _ _ (touch_inv j _ (touch_inv j _ h))
          (by show mkc (mark k p) + 1 + 1 = 3; rw [mark_mkc, h3])
          (h2 _ _ (h2 _ _ (mark_newC k p h4) rfl) rfl)
      · exact absurd he' List.not_mem_nil

theorem kids_inv (j : ℕ) (e : Ent) (h : Inv j e) : ∀ e' ∈ kids e, Inv (j + 1) e' := by
  obtain ⟨c, u, N, t⟩ := e
  cases c with
  | cons k c => exact kidsP_inv j _ h k c fun x hx => h.1 x (List.mem_cons_of_mem _ hx)
  | nil => cases u with
    | zero => intro e' he'; exact absurd he' List.not_mem_nil
    | succ u => exact kidsP_inv j _ (touch_inv j _ h) 3 [] fun x hx => absurd hx List.not_mem_nil

end PartGF

section PartGP
open Finset

theorem G_def (k : ℕ) : G k ⟨[], 0, 0, Tr.o⟩ :=
  G_end 0 0 Tr.o rfl ⟨by norm_num, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ k

theorem beqL_ok (a b : List ℕ) (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y b => exact absurd h (by simp [beqL])
  | cons x a ih => cases b with
    | nil => exact absurd h (by simp [beqL])
    | cons y b =>
      have e : beqL (x :: a) (y :: b) =
        Bool.rec (motive := fun _ => Bool) false (beqL a b) (Nat.beq x y) := rfl
      rw [e] at h
      cases h1 : Nat.beq x y with
      | false => rw [h1] at h; exact absurd h (by simp)
      | true => rw [h1] at h; rw [Nat.eq_of_beq_eq_true h1, ih b h]

theorem beqT_ok (a b : Tr) (h : beqT a b = true) : a = b := by
  induction a generalizing b with
  | o => cases b with
    | o => rfl
    | l v => exact absurd h (by simp [beqT])
    | n l r => exact absurd h (by simp [beqT])
  | l v => cases b with
    | o => exact absurd h (by simp [beqT])
    | l w => exact congrArg Tr.l (Nat.eq_of_beq_eq_true h)
    | n l r => exact absurd h (by simp [beqT])
  | n l r ihl ihr => cases b with
    | o => exact absurd h (by simp [beqT])
    | l w => exact absurd h (by simp [beqT])
    | n l' r' =>
      have e : beqT (Tr.n l r) (Tr.n l' r') =
        Bool.rec (motive := fun _ => Bool) false (beqT r r') (beqT l l') := rfl
      rw [e] at h
      cases h1 : beqT l l' with
      | false => rw [h1] at h; exact absurd h (by simp)
      | true => rw [h1] at h; rw [ihl _ h1, ihr _ h]

/-- `Bool.rec false b a` is `a && b` -/
theorem band {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b a = true) :
    a = true ∧ b = true := by
  cases a with
  | false => exact absurd h (by simp)
  | true => exact ⟨rfl, h⟩

theorem beqE_ok (a b : Ent) (h : beqE a b = true) : a = b := by
  obtain ⟨c, u, N, t⟩ := a
  obtain ⟨c', u', N', t'⟩ := b
  have e : beqE ⟨c, u, N, t⟩ ⟨c', u', N', t'⟩ = Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
      (beqT t t') (Nat.beq N N')) (Nat.beq u u')) (beqL c c') := rfl
  rw [e] at h
  obtain ⟨h1, h⟩ := band h
  obtain ⟨h2, h⟩ := band h
  obtain ⟨h3, h⟩ := band h
  rw [beqL_ok _ _ h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, beqT_ok _ _ h]

theorem nthE_mem (L : List Ent) (i : ℕ) : nthE L i ∈ L ∨ nthE L i = ⟨[], 0, 0, Tr.o⟩ := by
  induction L generalizing i with
  | nil => exact Or.inr rfl
  | cons e L ih => cases i with
    | zero => exact Or.inl List.mem_cons_self
    | succ i => exact (ih i).imp (List.mem_cons_of_mem _) id

theorem matchE_ok (k : ℕ) (L' K : List Ent) (cs) (h : matchE L' K cs = true)
    (hL : ∀ e ∈ L', G k e) : ∀ e ∈ K, G k e := by
  induction K generalizing cs with
  | nil => intro e he; exact absurd he List.not_mem_nil
  | cons e K ih => cases cs with
    | nil => exact absurd h (by simp [matchE])
    | cons c cs =>
      have e1 : matchE L' (e :: K) (c :: cs) = Bool.rec (motive := fun _ => Bool) false
        (matchE L' K cs) (beqE (pullsE c.2 e) (nthE L' c.1)) := rfl
      rw [e1] at h
      obtain ⟨h1, h2⟩ := band h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · apply pullsE_ok k c.2
        rw [beqE_ok _ _ h1]
        rcases nthE_mem L' c.1 with h | h
        · exact hL _ h
        · rw [h]; exact G_def k
      · exact ih cs h2 x hx

theorem stepOK_ok (k : ℕ) (L' L : List Ent) (cs) (h : stepOK L' L cs = true)
    (hp : ∀ e ∈ L, Pos e) (hL : ∀ e ∈ L', G k e) : ∀ e ∈ L, G (k + 1) e := by
  induction L generalizing cs with
  | nil => intro e he; exact absurd he List.not_mem_nil
  | cons e L ih => cases cs with
    | nil => exact absurd h (by simp [stepOK])
    | cons c cs =>
      have e1 : stepOK L' (e :: L) (c :: cs) = Bool.rec (motive := fun _ => Bool) false
        (stepOK L' L cs) (matchE L' (kids e) c) := rfl
      rw [e1] at h
      obtain ⟨h1, h2⟩ := band h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact kids_ok x (hp x List.mem_cons_self) k (matchE_ok k L' _ c h1 hL)
      · exact ih cs h2 (fun e he => hp e (List.mem_cons_of_mem _ he)) x hx

/-! ### the packed states -/
theorem lane_lt (N : ℕ) : 3 ^ 13 * onesB N < 2 ^ (22 * N) := by
  have h := onesB_spec N
  have : 0 < 2 ^ (22 * N) := by positivity
  norm_num at h ⊢
  omega

theorem merge_ok {k j : ℕ} (hkj : k + j = 13) (c : List ℕ) (u N₁ N₂ : ℕ) (t₁ t₂ : Tr)
    (hb : Bd (3 ^ j * onesB N₁) t₁)
    (h : G k ⟨c, u, Nat.add N₁ N₂, add t₁ (shl (Nat.mul 22 N₁) t₂)⟩) :
    G k ⟨c, u, N₁, t₁⟩ ∧ G k ⟨c, u, N₂, t₂⟩ := by
  have key : ∀ cs U rs, Comp cs c U rs → U.card = u → rs.length = k →
      Ok N₁ (M (tv cs t₁) (cs.toFinset ∪ U) rs) ∧ Ok N₂ (M (tv cs t₂) (cs.toFinset ∪ U) rs) := by
    intro cs U rs hC hu hk
    have h1 := h cs U rs hC hu hk
    have h2 : M (tv cs (add t₁ (shl (Nat.mul 22 N₁) t₂))) (cs.toFinset ∪ U) rs =
        M (tv cs t₁) (cs.toFinset ∪ U) rs + 2 ^ (22 * N₁) * M (tv cs t₂) (cs.toFinset ∪ U) rs := by
      rw [← M_mul, ← M_add]
      exact M_congr _ _ fun S _ => by rw [tv_add, tv_shl]; rfl
    change Ok (N₁ + N₂) (M (tv cs (add t₁ (shl (Nat.mul 22 N₁) t₂))) (cs.toFinset ∪ U) rs) at h1
    rw [h2] at h1
    refine Ok_split _ _ _ _ (lt_of_le_of_lt ?_ (lane_lt N₁)) h1
    refine (M_le (fun S => Bd_tv cs S hb) rs hC.c3 _).trans (le_of_eq ?_)
    rw [hk, ← Nat.mul_assoc, ← pow_add, hkj]
  exact ⟨fun cs U rs hC hu hk => (key cs U rs hC hu hk).1,
    fun cs U rs hC hu hk => (key cs U rs hC hu hk).2⟩

theorem merge_inv {j : ℕ} (N₁ N₂ : ℕ) (t₁ t₂ : Tr)
    (h1 : Bd (3 ^ j * onesB N₁) t₁) (h2 : Bd (3 ^ j * onesB N₂) t₂) :
    Bd (3 ^ j * onesB (Nat.add N₁ N₂)) (add t₁ (shl (Nat.mul 22 N₁) t₂)) := by
  have h := Bd_add h1 (Bd_shl (Nat.mul 22 N₁) h2)
  have e : 3 ^ j * onesB N₁ + 2 ^ (Nat.mul 22 N₁) * (3 ^ j * onesB N₂) =
      3 ^ j * onesB (Nat.add N₁ N₂) := by
    show _ = 3 ^ j * onesB (N₁ + N₂)
    rw [onesB_add]
    show 3 ^ j * onesB N₁ + 2 ^ (22 * N₁) * (3 ^ j * onesB N₂) = _
    ring
  rw [e] at h; exact h

theorem ins_ok {k j : ℕ} (hkj : k + j = 13) (e : Ent) (L : List Ent) (he : Inv j e)
    (hL : ∀ d ∈ L, Inv j d) :
    (∀ x ∈ ins e L, Inv j x) ∧ ((∀ x ∈ ins e L, G k x) → G k e ∧ ∀ x ∈ L, G k x) := by
  induction L with
  | nil =>
    refine ⟨fun x hx => ?_, fun h => ⟨h e List.mem_cons_self, fun x hx => absurd hx List.not_mem_nil⟩⟩
    rw [List.mem_singleton.1 (hx : x ∈ [e])]; exact he
  | cons d L ih =>
    have hd := hL d List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih fun d hd => hL d (List.mem_cons_of_mem _ hd)
    have skip : (∀ x ∈ d :: ins e L, Inv j x) ∧
        ((∀ x ∈ d :: ins e L, G k x) → G k e ∧ ∀ x ∈ d :: L, G k x) := by
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        exacts [hd, i1 x hx]
      · obtain ⟨h1, h2⟩ := i2 fun x hx => h x (List.mem_cons_of_mem _ hx)
        refine ⟨h1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [h _ List.mem_cons_self, h2 x hx]
    have e1 : ins e (d :: L) = Bool.rec (motive := fun _ => List Ent) (d :: ins e L)
      (Bool.rec (motive := fun _ => List Ent) (d :: ins e L)
        (⟨d.c, d.u, Nat.add d.N e.N, add d.t (shl (Nat.mul 22 d.N) e.t)⟩ :: L) (Nat.beq d.u e.u))
      (beqL d.c e.c) := rfl
    rw [e1]
    cases h1 : beqL d.c e.c with
    | false => exact skip
    | true => cases h2 : Nat.beq d.u e.u with
      | false => exact skip
      | true =>
        have h3 := beqL_ok _ _ h1
        have h4 := Nat.eq_of_beq_eq_true h2
        clear h1 h2 skip e1
        obtain ⟨c, u, N₁, t₁⟩ := d
        obtain ⟨c', u', N₂, t₂⟩ := e
        change c = c' at h3
        change u = u' at h4
        subst h3
        subst h4
        refine ⟨fun x hx => ?_, fun h => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨hd.1, merge_inv _ _ _ _ hd.2 he.2⟩
          · exact hL x (List.mem_cons_of_mem _ hx)
        · obtain ⟨h3, h4⟩ := merge_ok hkj c u N₁ N₂ t₁ t₂ hd.2 (h _ List.mem_cons_self)
          refine ⟨h4, fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [h3, h x (List.mem_cons_of_mem _ hx)]

theorem regroup_ok {k j : ℕ} (hkj : k + j = 13) (L : List Ent) (hL : ∀ d ∈ L, Inv j d) :
    (∀ x ∈ regroup L, Inv j x) ∧ ((∀ x ∈ regroup L, G k x) → ∀ x ∈ L, G k x) := by
  induction L with
  | nil => exact ⟨fun x hx => absurd hx List.not_mem_nil, fun _ x hx => absurd hx List.not_mem_nil⟩
  | cons e L ih =>
    obtain ⟨i1, i2⟩ := ih fun d hd => hL d (List.mem_cons_of_mem _ hd)
    obtain ⟨j1, j2⟩ := ins_ok hkj e (regroup L) (hL e List.mem_cons_self) i1
    refine ⟨j1, fun h x hx => ?_⟩
    obtain ⟨h1, h2⟩ := j2 h
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h1, i2 h2 x hx]

theorem sorts_ok {k j : ℕ} (hkj : k + j = 13) (L : List Ent) (hL : ∀ d ∈ L, Inv j d) :
    (∀ x ∈ regroup (mapp sortE L []), Inv j x) ∧
      ((∀ x ∈ regroup (mapp sortE L []), G k x) → ∀ x ∈ L, G k x) := by
  obtain ⟨h1, h2⟩ := regroup_ok hkj (mapp sortE L []) fun d hd => by
    rcases (mem_mapp _ _ _ _).1 hd with ⟨x, hx, rfl⟩ | hd
    · exact pullsE_inv j _ _ (hL x hx)
    · exact absurd hd List.not_mem_nil
  exact ⟨h1, fun h x hx => pullsE_ok k _ x (h2 h _ ((mem_mapp _ _ _ _).2 (Or.inl ⟨x, hx, rfl⟩)))⟩

theorem mem_kidsL (L : List Ent) (x : Ent) : x ∈ kidsL L ↔ ∃ e ∈ L, x ∈ kids e := by
  induction L with
  | nil => simp [kidsL]
  | cons e L ih =>
    have h : kidsL (e :: L) = app (kids e) (kidsL L) := rfl
    rw [h, mem_app, ih]; simp

theorem nextD_ok {k j : ℕ} (hkj : k + (j + 1) = 13) (D : List Ent) (hD : ∀ d ∈ D, Inv j d) :
    (∀ x ∈ nextD D, Inv (j + 1) x) ∧ ((∀ x ∈ nextD D, G k x) → ∀ x ∈ D, G (k + 1) x) := by
  obtain ⟨h1, h2⟩ := sorts_ok hkj (kidsL D) fun d hd => by
    obtain ⟨e, he, hd⟩ := (mem_kidsL D d).1 hd
    exact kids_inv j e (hD e he) d hd
  exact ⟨h1, fun h x hx => kids_ok x (hD x hx).1 k fun y hy => h2 h y ((mem_kidsL D y).2 ⟨x, hx, hy⟩)⟩

/-! ### the last rows -/
theorem allE_ok (f : Ent → Bool) (L : List Ent) (h : allE f L = true) : ∀ e ∈ L, f e = true := by
  induction L with
  | nil => intro e he; exact absurd he List.not_mem_nil
  | cons e L ih =>
    have e1 : allE f (e :: L) = Bool.rec (motive := fun _ => Bool) false (allE f L) (f e) := rfl
    rw [e1] at h
    obtain ⟨h1, h2⟩ := band h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h1, ih h2 x hx]

theorem pull1_inv {j e} (h : Inv j e) : Inv j (pull1 e) := pullsE_inv j _ e h
theorem Inv.mono {j j' : ℕ} {e : Ent} (hj : j ≤ j') (h : Inv j e) : Inv j' e :=
  ⟨h.1, Bd_mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj)) h.2⟩

theorem chkD_ok (fuel : ℕ) (e : Ent) (j : ℕ) (hp : Inv j e) (h : chkD fuel e = true) (k : ℕ) : G k e := by
  induction fuel generalizing e j k with
  | zero => exact absurd h (by simp [chkD])
  | succ fuel ih =>
    have step : allE (fun k => chkD fuel (pull1 k)) (kids e) = true → ∀ k, G (k + 1) e := by
      intro h k
      exact kids_ok e hp.1 k fun x hx =>
        pullsE_ok k _ x (ih _ (j + 1) (pull1_inv (kids_inv j e hp x hx)) (allE_ok _ _ h x hx) k)
    obtain ⟨c, u, N, t⟩ := e
    cases c with
    | cons c cs => cases k with
      | zero => exact G_zero _ hp.1 (Or.inl (List.cons_ne_nil _ _))
      | succ k => exact step h k
    | nil => cases u with
      | zero => exact G_end N _ t rfl (chkL_ok _ _ h) k
      | succ u => cases k with
        | zero => exact G_zero _ hp.1 (Or.inr (Nat.succ_ne_zero _))
        | succ k => exact step h k

theorem split_mem (n : ℕ) (L : List Ent) (x : Ent) (hx : x ∈ L) : x ∈ takeE n L ∨ x ∈ dropE n L := by
  induction n generalizing L with
  | zero => exact Or.inr hx
  | succ n ih => cases L with
    | nil => exact absurd hx List.not_mem_nil
    | cons e L =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · exact (ih L hx).imp (List.mem_cons_of_mem _) id
theorem drop_add (m n : ℕ) (L : List Ent) : dropE m (dropE n L) = dropE (n + m) L := by
  induction n generalizing L with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; cases L with
    | nil => cases m <;> rfl
    | cons e L => exact ih L

/-- some of the children pass -/
def Prt (i : ℕ) (e : Ent) : Prop := ∀ x ∈ dropE i (kids e), chkD 4 (pull1 x) = true
theorem Prt_end (i : ℕ) (e : Ent)
    (h : allE (fun k => chkD 4 (pull1 k)) (dropE i (kids e)) = true) : Prt i e :=
  allE_ok _ _ h
theorem Prt_step (i n : ℕ) (e : Ent) (h : chkP i n e = true) (h' : Prt (i + n) e) : Prt i e := by
  intro x hx
  rcases split_mem n _ x hx with hx | hx
  · exact allE_ok _ _ h x hx
  · rw [drop_add] at hx; exact h' x hx
theorem Prt_ok (e : Ent) (j : ℕ) (hp : Inv j e) (h : Prt 0 e) (k : ℕ) : G (k + 1) e :=
  kids_ok e hp.1 k fun x hx =>
    pullsE_ok k _ x (chkD_ok 4 _ (j + 1) (pull1_inv (kids_inv j e hp x hx)) (h x hx) k)

/-! ### checks on the listed states -/
noncomputable def posB (c : List Nat) : Bool :=
  List.rec true (fun x _ ih => Bool.rec false ih (Nat.ble 1 x)) c
noncomputable def bdB (m : Nat) (t : Tr) : Bool :=
  Tr.rec true (fun v => Nat.ble v m) (fun _ _ a b => Bool.rec false b a) t
noncomputable def invB (e : Ent) : Bool :=
  Bool.rec false (Bool.rec false (bdB 729 e.t) (Nat.beq e.N 1)) (posB e.c)

theorem posB_ok (c : List ℕ) (h : posB c = true) : ∀ x ∈ c, 1 ≤ x := by
  induction c with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons y c ih =>
    have e : posB (y :: c) = Bool.rec (motive := fun _ => Bool) false (posB c) (Nat.ble 1 y) := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := band h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [Nat.le_of_ble_eq_true h1, ih h2 x hx]
theorem bdB_ok (m : ℕ) (t : Tr) (h : bdB m t = true) : Bd m t := by
  induction t with
  | o => trivial
  | l v => exact Nat.le_of_ble_eq_true h
  | n a b iha ihb =>
    have e : bdB m (Tr.n a b) = Bool.rec (motive := fun _ => Bool) false (bdB m b) (bdB m a) := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := band h
    exact ⟨iha h1, ihb h2⟩
theorem invB_ok (e : Ent) (h : invB e = true) : Inv 6 e := by
  have e1 : invB e = Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (bdB 729 e.t) (Nat.beq e.N 1)) (posB e.c) := rfl
  rw [e1] at h
  obtain ⟨h1, h⟩ := band h
  obtain ⟨h2, h⟩ := band h
  refine ⟨posB_ok _ h1, ?_⟩
  rw [Nat.eq_of_beq_eq_true h2, onesB_one]
  exact bdB_ok _ _ h
theorem posL_ok (L : List Ent) (h : allE (fun e => posB e.c) L = true) : ∀ e ∈ L, Pos e :=
  fun e he => posB_ok _ (allE_ok _ _ h e he)

/-- the states after nine rows, from those after six -/
noncomputable def D9of (L : List Ent) : List Ent := nextD (nextD (nextD (regroup (mapp sortE L []))))
theorem D9of_ok (L : List Ent) (hL : ∀ e ∈ L, Inv 6 e) :
    (∀ e ∈ D9of L, Inv 9 e) ∧ ((∀ e ∈ D9of L, G 4 e) → ∀ e ∈ L, G 7 e) := by
  obtain ⟨a1, a2⟩ := sorts_ok (k := 7) (j := 6) rfl L hL
  obtain ⟨b1, b2⟩ := nextD_ok (k := 6) (j := 6) rfl _ a1
  obtain ⟨c1, c2⟩ := nextD_ok (k := 5) (j := 7) rfl _ b1
  obtain ⟨d1, d2⟩ := nextD_ok (k := 4) (j := 8) rfl _ c1
  exact ⟨d1, fun h => a2 (b2 (c2 (d2 h)))⟩

theorem nth_or_drop (L : List Ent) (n : ℕ) (e : Ent) (he : e ∈ L) :
    (∃ i < n, nthE L i = e) ∨ e ∈ dropE n L := by
  induction n generalizing L with
  | zero => exact Or.inr he
  | succ n ih => cases L with
    | nil => exact absurd he List.not_mem_nil
    | cons d L =>
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl ⟨0, Nat.succ_pos n, rfl⟩
      · rcases ih L he with ⟨i, hi, h⟩ | h
        exacts [Or.inl ⟨i + 1, Nat.succ_lt_succ hi, h⟩, Or.inr h]

end PartGP

section PartGW
open Finset

/-! ### explicit matrices: the rows are read off from a number -/
noncomputable def actB (ks : List Nat) : Nat → List Act :=
  List.rec (fun _ => []) (fun k _ ih m => Bool.rec (Act.un k :: ih (Nat.div m 2))
    (markA k :: ih (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1)) ks
noncomputable def mkB (as : List Act) : Nat :=
  List.rec 0 (fun a _ ih => Act.rec (Nat.succ ih) (fun _ => Nat.succ ih) (fun _ => ih) a) as
/-- `n` rows are read, each one relative to the columns still active; the count must be `v` -/
noncomputable def runR (v n : Nat) : Nat → List Nat → Tr → Bool :=
  Nat.rec (fun _ ks t => List.rec (Nat.beq (base t) v) (fun _ _ _ => false) ks)
    (fun _ ih w ks t => (fun as => Bool.rec false (ih (Nat.div w 8192) (newC as) (row as t))
      (Nat.beq (mkB as) 3)) (actB ks (Nat.mod w 8192))) n
noncomputable def allW (vs : List Nat) : List Nat → Bool :=
  List.rec (fun _ => true) (fun v _ ih ws => List.rec false (fun w ws' _ =>
    Bool.rec false (ih ws') (runR v 13 w [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (Tr.l 1))) ws) vs

theorem mkB_eq (as) : mkB as = mkc as := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> first | exact congrArg Nat.succ ih | exact ih

/-- `a` is a legal action for a column of capacity `k` -/
def leg (k : ℕ) (a : Act) : Prop := a = markA k ∨ a = Act.un k

theorem actB_leg (ks : List ℕ) (m : ℕ) : List.Forall₂ leg ks (actB ks m) := by
  induction ks generalizing m with
  | nil => exact List.Forall₂.nil
  | cons k ks ih =>
    have e : actB (k :: ks) m = Bool.rec (motive := fun _ => List Act) (Act.un k :: actB ks (Nat.div m 2))
      (markA k :: actB ks (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 1) := rfl
    rw [e]
    cases Nat.beq (Nat.mod m 2) 1
    exacts [List.Forall₂.cons (Or.inr rfl) (ih _), List.Forall₂.cons (Or.inl rfl) (ih _)]

theorem newC_pos (ks : List ℕ) (as) (h : List.Forall₂ leg ks as) (hk : ∀ k ∈ ks, 1 ≤ k) :
    ∀ x ∈ newC as, 1 ≤ x := by
  induction h with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | @cons k a ks as h1 h2 ih =>
    have h3 := ih fun k hk' => hk k (List.mem_cons_of_mem _ hk')
    rcases h1 with rfl | rfl
    · exact mark_newC k as h3
    · intro x hx
      rcases List.mem_cons.1 (hx : x ∈ k :: newC as) with rfl | hx
      exacts [hk _ List.mem_cons_self, h3 x hx]

theorem K_zip' (l : AL) (x : Col) (k : ℕ) (h : (x, Act.mk k) ∈ l ∨ (x, Act.un k) ∈ l) :
    (x, k) ∈ (K l).zip (newC (l.map Prod.snd)) := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨y, a⟩ := p
    cases a with
    | sat => exact ih (by simpa using h)
    | mk k' =>
      show (x, k) ∈ (y, k') :: (K l).zip (newC (l.map Prod.snd))
      simp only [List.mem_cons, Prod.mk.injEq, Act.mk.injEq, reduceCtorEq, and_false, false_or] at h ⊢
      rcases h with (h | h) | h
      exacts [Or.inl h, Or.inr (ih (Or.inl h)), Or.inr (ih (Or.inr h))]
    | un k' =>
      show (x, k) ∈ (y, k') :: (K l).zip (newC (l.map Prod.snd))
      simp only [List.mem_cons, Prod.mk.injEq, Act.un.injEq, reduceCtorEq, and_false, false_or] at h ⊢
      rcases h with h | h | h
      exacts [Or.inr (ih (Or.inl h)), Or.inl h, Or.inr (ih (Or.inr h))]

theorem mrk_card (l : AL) (h : (l.map Prod.fst).Nodup) : (mrk l).card = mkc (l.map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, a⟩ := p
    rw [List.map_cons, List.nodup_cons] at h
    have h1 : y ∉ mrk l := fun h' => h.1 (mrk_sub l y h')
    cases a with
    | sat => exact (Finset.card_insert_of_notMem h1).trans (congrArg Nat.succ (ih h.2))
    | mk k => exact (Finset.card_insert_of_notMem h1).trans (congrArg Nat.succ (ih h.2))
    | un k => exact ih h.2

theorem zip_act (cs : List Col) (ks : List ℕ) (as : List Act) (h : List.Forall₂ leg ks as)
    (p : Col × ℕ) (hp : p ∈ cs.zip ks) : ∃ a, leg p.2 a ∧ (p.1, a) ∈ cs.zip as := by
  induction h generalizing cs with
  | nil => simp at hp
  | @cons k a ks as h1 h2 ih =>
    cases cs with
    | nil => simp at hp
    | cons c cs =>
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨a, h1, List.mem_cons_self⟩
      · obtain ⟨b, h3, h4⟩ := ih cs hp
        exact ⟨b, h3, List.mem_cons_of_mem _ h4⟩

theorem runR_ok (v n w : ℕ) (ks : List ℕ) (t : Tr) (h : runR v n w ks t = true)
    (hk : ∀ k ∈ ks, 1 ≤ k) (cs : List Col) (hn : cs.Nodup) (hl : cs.length = ks.length) :
    ∃ rs, rs.length = n ∧ Comp cs ks ∅ rs ∧ M (tv cs t) (cs.toFinset ∪ ∅) rs = v := by
  induction n generalizing w ks t cs with
  | zero =>
    cases ks with
    | cons k ks => exact absurd h (by simp [runR])
    | nil =>
      have h1 : cs = [] := List.length_eq_zero_iff.1 hl
      subst h1
      refine ⟨[], rfl, ⟨hn, hl, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
      have : base t = v := Nat.eq_of_beq_eq_true h
      simpa [M, tv] using this
  | succ n ih =>
    have e : runR v (n + 1) w ks t = Bool.rec (motive := fun _ => Bool) false
      (runR v n (Nat.div w 8192) (newC (actB ks (Nat.mod w 8192))) (row (actB ks (Nat.mod w 8192)) t))
      (Nat.beq (mkB (actB ks (Nat.mod w 8192))) 3) := rfl
    rw [e] at h
    obtain ⟨h3, h⟩ := band h
    have hleg := actB_leg ks (Nat.mod w 8192)
    generalize actB ks (Nat.mod w 8192) = as at h h3 hleg
    have h3 := Nat.eq_of_beq_eq_true h3
    rw [mkB_eq] at h3
    have hla : cs.length = as.length := hl.trans hleg.length_eq
    have hm1 : (cs.zip as).map Prod.fst = cs := List.map_fst_zip (le_of_eq hla)
    have hm2 : (cs.zip as).map Prod.snd = as := List.map_snd_zip (le_of_eq hla.symm)
    have hza := zip_act cs ks as hleg
    generalize hL : cs.zip as = l at hm1 hm2 hza
    have hn' : (l.map Prod.fst).Nodup := by rw [hm1]; exact hn
    obtain ⟨rs, hr1, hr2, hr3⟩ := ih _ _ _ h (newC_pos ks as hleg hk) (K l) (hn'.sublist (K_sublist l))
      (by rw [← hm2]; exact K_len l)
    have hok : ∀ p ∈ l, okA (mrk l) rs p := by
      rintro ⟨x, a⟩ hp
      cases a with
      | sat =>
        refine ⟨(mrk_iff l x).2 (Or.inl hp), ?_⟩
        refine List.countP_eq_zero.2 fun r hr => ?_
        rw [decide_eq_true_eq]
        intro hx
        have h4 := (hr2.sub r hr x hx).resolve_right (Finset.notMem_empty x)
        obtain ⟨k, h5 | h5⟩ := (K_iff l x).1 h4
        all_goals
          have := List.inj_on_of_nodup_map hn' hp h5 rfl
          simp at this
      | mk k =>
        refine ⟨(mrk_iff l x).2 (Or.inr ⟨k, hp⟩), ?_⟩
        exact hr2.cc (x, k) (by rw [← hm2]; exact K_zip' l x k (Or.inl hp))
      | un k =>
        refine ⟨fun hx => ?_, hr2.cc (x, k) (by rw [← hm2]; exact K_zip' l x k (Or.inr hp))⟩
        rcases (mrk_iff l x).1 hx with h5 | ⟨k', h5⟩
        all_goals
          have := List.inj_on_of_nodup_map hn' hp h5 rfl
          simp at this
    have hC : Comp cs ks ∅ (mrk l :: rs) := by
      refine ⟨hn, hl, by simp, fun r hr => ?_, fun r hr x hx => Or.inl ?_, fun p hp => ?_, by simp⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · rw [mrk_card l hn', hm2, h3]
        · exact hr2.c3 r hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · rw [← hm1]; exact mrk_sub l x hx
        · have h4 := (hr2.sub r hr x hx).resolve_right (Finset.notMem_empty x)
          rw [← hm1]; exact (K_sublist l).subset h4
      · obtain ⟨a, h4 | h4, h5⟩ := hza p hp
        · have hp1 : 1 ≤ p.2 := hk _ (List.of_mem_zip hp).2
          obtain ⟨x, k⟩ := p
          cases k with
          | zero => simp at hp1
          | succ k => cases k with
            | zero =>
              have h6 := hok _ h5
              rw [h4] at h6
              have h6 : x ∈ mrk l ∧ cnt x rs = 0 := h6
              show cnt x (mrk l :: rs) = 1
              rw [cnt_cons_in rs h6.1, h6.2]
            | succ k =>
              have h6 := hok _ h5
              rw [h4] at h6
              have h6 : x ∈ mrk l ∧ cnt x rs = k + 1 := h6
              show cnt x (mrk l :: rs) = k + 2
              rw [cnt_cons_in rs h6.1, h6.2]
        · have h6 := hok _ h5
          rw [h4] at h6
          have h6 : p.1 ∉ mrk l ∧ cnt p.1 rs = p.2 := h6
          rw [cnt_cons_out rs h6.1, h6.2]
    refine ⟨mrk l :: rs, by rw [List.length_cons, hr1], hC, ?_⟩
    have := (M_row l ks ∅ (mrk l) rs t (by rw [hm1]; exact hC) (by simp) hok).1
    rw [hm1, hm2] at this
    rw [this]; exact hr3

theorem allW_ok (vs ws : List ℕ) (h : allW vs ws = true) (v : ℕ) (hv : v ∈ vs) :
    ∃ rs, rs.length = 13 ∧
      Comp (List.finRange 13) [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ∅ rs ∧
      M (tv (List.finRange 13) (Tr.l 1)) ((List.finRange 13).toFinset ∪ ∅) rs = v := by
  induction vs generalizing ws with
  | nil => exact absurd hv List.not_mem_nil
  | cons v' vs ih => cases ws with
    | nil => exact absurd h (by simp [allW])
    | cons w ws =>
      have e : allW (v' :: vs) (w :: ws) = Bool.rec (motive := fun _ => Bool) false (allW vs ws)
        (runR v' 13 w [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (Tr.l 1)) := rfl
      rw [e] at h
      obtain ⟨h1, h2⟩ := band h
      rcases List.mem_cons.1 hv with rfl | hv
      · exact runR_ok _ _ _ _ _ h1 (by simp) _ (List.nodup_finRange 13) (by simp)
      · exact ih ws h2 hv

end PartGW

section PartGR
open Finset

/-- a selection of one column in each row, all distinct, using exactly `A` -/
def Sel (n : ℕ) (r : Fin n → Finset Col) (A : Finset Col) (f : Fin n → Col) : Prop :=
  Function.Injective f ∧ (∀ i, f i ∈ r i) ∧ univ.image f = A

theorem Sel_cons (n : ℕ) (r : Fin (n + 1) → Finset Col) (A : Finset Col) (x : Col) (f : Fin n → Col) :
    Sel (n + 1) r A (Fin.cons x f : Fin (n + 1) → Col) ↔
      x ∈ r 0 ∩ A ∧ Sel n (fun i => r i.succ) (A.erase x) f := by
  have himg : univ.image (Fin.cons x f : Fin (n + 1) → Col) = insert x (univ.image f) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro (h | h); exacts [Or.inl h.symm, Or.inr h]
    · rintro (h | h); exacts [Or.inl h.symm, Or.inr h]
  unfold Sel
  rw [himg, Fin.cons_injective_iff, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mem_inter]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩
    refine ⟨⟨h3, mem_insert_self _ _⟩, h2, h4, ?_⟩
    rw [erase_insert]
    simpa using h1
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨⟨?_, h3⟩, ⟨h1, h4⟩, ?_⟩
    · rintro ⟨i, hi⟩
      have : x ∈ A.erase x := h5 ▸ mem_image.2 ⟨i, mem_univ _, hi⟩
      simp at this
    · rw [h5, insert_erase h2]

open Classical in
theorem M_sel (F : Finset Col → ℕ) (hF : ∀ S, F S = if S = ∅ then 1 else 0) (n : ℕ)
    (r : Fin n → Finset Col) (A : Finset Col) :
    M F A (List.ofFn r) = ∑ f : Fin n → Col, if Sel n r A f then 1 else 0 := by
  induction n generalizing A with
  | zero =>
    rw [List.ofFn_zero, Fintype.sum_unique]
    show F A = _
    rw [hF]
    refine if_congr ⟨fun h => ⟨Function.injective_of_subsingleton _, fun i => i.elim0, by simp [h]⟩,
      fun h => ?_⟩ rfl rfl
    rw [← h.2.2]; simp
  | succ n ih =>
    rw [List.ofFn_succ]
    show ∑ j ∈ r 0 ∩ A, M F (A.erase j) (List.ofFn fun i => r i.succ) = _
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Col)).sum_comp, Fintype.sum_prod_type]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ r 0 ∩ A)]
    rw [Finset.sum_eq_zero (s := univ.filter fun j => ¬ j ∈ r 0 ∩ A), add_zero]
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih]
      refine Finset.sum_congr rfl fun f _ => ?_
      refine if_congr ?_ rfl rfl
      rw [show (Fin.consEquiv (fun _ : Fin (n + 1) => Col)) (j, f) = Fin.cons j f from rfl, Sel_cons]
      exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
    · intro j hj
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [show (Fin.consEquiv (fun _ : Fin (n + 1) => Col)) (j, f) = Fin.cons j f from rfl, Sel_cons]
      exact if_neg fun h => (Finset.mem_filter.1 hj).2 h.1

theorem tv_nil (S : Finset Col) : tv [] (Tr.l 1) S = if S = ∅ then 1 else 0 := rfl

open Classical in
theorem perm_eq (A : Matrix (Fin 13) (Fin 13) ℤ) (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∑ σ : Equiv.Perm (Fin 13), ∏ i, A i (σ i) =
      ((M (tv [] (Tr.l 1)) univ (List.ofFn fun i => univ.filter fun j => A i j = 1) : ℕ) : ℤ) := by
  rw [M_sel _ tv_nil, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun f : Fin 13 → Col => Function.Bijective f)]
  rw [Finset.sum_eq_zero (s := univ.filter fun f : Fin 13 → Col => ¬ Function.Bijective f), add_zero]
  · refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩)
      (fun σ _ τ _ h => DFunLike.coe_injective h)
      (fun f hf => ⟨Equiv.ofBijective f (mem_filter.1 hf).2, mem_univ _, rfl⟩) fun σ _ => ?_
    by_cases h : ∀ i, A i (σ i) = 1
    · rw [Finset.prod_eq_one fun i _ => h i, if_pos, Nat.cast_one]
      exact ⟨σ.injective, fun i => mem_filter.2 ⟨mem_univ _, h i⟩, image_univ_of_surjective σ.surjective⟩
    · rw [if_neg fun hs => h fun i => (Finset.mem_filter.1 (show σ i ∈ univ.filter (fun j => A i j = 1) from
        hs.2.1 i)).2, Nat.cast_zero]
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Finset.prod_eq_zero (mem_univ i) ((h01 i _).resolve_right hi)
  · intro f hf
    rw [if_neg, Nat.cast_zero]
    exact fun h => (mem_filter.1 hf).2 (Finite.injective_iff_bijective.1 h.1)

theorem sum_card (s : Fin 13 → ℤ) (h : ∀ i, s i = 0 ∨ s i = 1) :
    ∑ i, s i = ((univ.filter fun i => s i = 1).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h | h <;> simp [h]

theorem countP_ofFn {α : Type} (p : α → Bool) (n : ℕ) (f : Fin n → α) :
    (List.ofFn f).countP p = (univ.filter fun i => p (f i) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ,
      Nat.add_comm]

/-- every matrix gives a completion of the empty state -/
theorem root_ok (hG : G 13 ⟨[], 13, 1, Tr.l 1⟩) (A : Matrix (Fin 13) (Fin 13) ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (hr : ∀ i, ∑ j, A i j = 3) (hc : ∀ j, ∑ i, A i j = 3) :
    ∃ v : ℕ, Sp v ∧ ∑ σ : Equiv.Perm (Fin 13), ∏ i, A i (σ i) = (v : ℤ) := by
  refine ⟨_, ?_, perm_eq A h01⟩
  have hC : Comp [] [] univ (List.ofFn fun i => univ.filter fun j => A i j = 1) := by
    refine ⟨List.nodup_nil, rfl, fun _ _ => List.not_mem_nil, fun r h => ?_, fun _ _ x _ => Or.inr (mem_univ x),
      fun p hp => absurd hp List.not_mem_nil, fun x _ => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      have := (sum_card _ (h01 i)).symm.trans (hr i)
      exact_mod_cast this
    · have := (sum_card (fun i => A i x) fun i => h01 i x).symm.trans (hc x)
      rw [cnt, countP_ofFn]
      simp only [decide_eq_true_eq, mem_filter, mem_univ, true_and]
      exact_mod_cast this
  have h := hG [] univ _ hC (by simp) (by simp)
  rw [show ([] : List Col).toFinset ∪ univ = univ by simp] at h
  have h2 := h.2 0 (by norm_num)
  have h3 := h.1
  norm_num at h2 h3
  rwa [Nat.mod_eq_of_lt h3] at h2

theorem of_len {α : Type} (n : ℕ) (l : List α) (h : l.length = n) : ∃ r : Fin n → α, l = List.ofFn r := by
  subst h; exact ⟨l.get, (List.ofFn_get l).symm⟩

/-- a list of rows gives a matrix -/
theorem mat_ok (rs : List (Finset Col)) (v : ℕ) (hl : rs.length = 13)
    (hC : Comp (List.finRange 13) [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ∅ rs)
    (hM : M (tv (List.finRange 13) (Tr.l 1)) ((List.finRange 13).toFinset ∪ ∅) rs = v) :
    ∃ A : Matrix (Fin 13) (Fin 13) ℤ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∑ j, A i j = 3) ∧
      (∀ j, ∑ i, A i j = 3) ∧ (v : ℤ) = ∑ σ : Equiv.Perm (Fin 13), ∏ i, A i (σ i) := by
  obtain ⟨r, rfl⟩ : ∃ r : Fin 13 → Finset Col, rs = List.ofFn r := of_len 13 rs hl
  let A : Matrix (Fin 13) (Fin 13) ℤ := fun i j => if j ∈ r i then 1 else 0
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j => by
    by_cases h : j ∈ r i
    exacts [Or.inr (if_pos h), Or.inl (if_neg h)]
  have hA : ∀ i j, A i j = 1 ↔ j ∈ r i := fun i j => by
    by_cases h : j ∈ r i
    · exact ⟨fun _ => h, fun _ => if_pos h⟩
    · refine ⟨fun h' => ?_, fun h' => absurd h' h⟩
      rw [show A i j = 0 from if_neg h] at h'; simp at h'
  have hrow : (fun i => univ.filter fun j => A i j = 1) = r := by
    funext i; ext j; simp [hA]
  refine ⟨A, h01, fun i => ?_, fun j => ?_, ?_⟩
  · rw [sum_card _ (h01 i), show (univ.filter fun j => A i j = 1) = r i from congrFun hrow i,
      hC.c3 _ (List.mem_ofFn.2 ⟨i, rfl⟩)]; rfl
  · rw [sum_card (fun i => A i j) fun i => h01 i j]
    have h := hC.cc (j, 3) (by
      revert j; decide)
    change cnt j _ = 3 at h
    rw [cnt, countP_ofFn] at h
    simp only [decide_eq_true_eq] at h
    simp only [hA, h]; rfl
  · rw [perm_eq A h01, hrow, ← hM]
    refine congrArg (Nat.cast : ℕ → ℤ) ?_
    have h1 : (List.finRange 13).toFinset ∪ ∅ = (univ : Finset Col) := by ext x; simp
    rw [h1]
    refine M_congr _ _ fun S _ => ?_
    have h2 : ∀ (cs : List Col) (S : Finset Col), cs.Nodup → tv cs (Tr.l 1) S = tv [] (Tr.l 1) S := by
      intro cs
      induction cs with
      | nil => intro S _; rfl
      | cons c cs ih =>
        intro S hn
        rw [List.nodup_cons] at hn
        show (if c ∈ S then tv cs Tr.o (S.erase c) else tv cs (Tr.l 1) S) = _
        split
        · next h => rw [tv_o, tv_nil, if_neg (Finset.ne_empty_of_mem h)]
        · exact ih S hn.2
    exact h2 _ S (List.nodup_finRange 13)

end PartGR

section PartGZ
/-! ### the two forms of the list of values -/
def mkS : ℤ → List ℤ → Set ℤ
  | a, [] => {a}
  | a, b :: l => insert a (mkS b l)
theorem mem_mkS (a : ℤ) (l : List ℤ) (x : ℤ) : x ∈ mkS a l ↔ x ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [mkS]
  | cons b l ih =>
    show x ∈ insert a (mkS b l) ↔ _
    rw [Set.mem_insert_iff, ih, List.mem_cons (b := a)]

end PartGZ

/-! ### the states after `i` rows (`L i`), up to the order of the columns, and the certificates `C i` -/
section
open Tr
noncomputable def L0 : List Ent := [⟨[],13,1,(l 1)⟩]
noncomputable def L1 : List Ent := [⟨[2,2,2],10,1,(n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))⟩]
noncomputable def L2 : List Ent := [⟨[1,1,1],10,1,(n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))⟩,
 ⟨[1,1,2,2],9,1,(n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)))⟩,
 ⟨[1,2,2,2,2],8,1,(n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))⟩]
noncomputable def L3 : List Ent := [⟨[],10,1,(l 6)⟩,
 ⟨[1,2],9,1,(n (n o (l 2)) (n (l 4) o))⟩,
 ⟨[1,1,2,2],8,1,(n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)))⟩,
 ⟨[1,1,1],9,1,(n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o)))⟩,
 ⟨[2,2,2],8,1,(n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))⟩,
 ⟨[1,1,2,2],8,1,(n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 3) o) o)))⟩,
 ⟨[1,2,2,2,2],7,1,(n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],6,1,(n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩]
noncomputable def L4 : List Ent := [⟨[2,2,2],7,1,(n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o))⟩,
 ⟨[1,2],8,1,(n (n o (l 4)) (n (l 6) o))⟩,
 ⟨[2,2,2],7,1,(n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o))⟩,
 ⟨[1,1,1],8,1,(n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o)))⟩,
 ⟨[1,1,2,2],7,1,(n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))⟩,
 ⟨[1,2,2,2,2],6,1,(n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[],9,1,(l 9)⟩,
 ⟨[1,2],8,1,(n (n o (l 3)) (n (l 6) o))⟩,
 ⟨[1,1,2,2],7,1,(n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)))⟩,
 ⟨[1,1,1],8,1,(n (n o (n o (l 5))) (n (n o (l 4)) (n (l 4) o)))⟩,
 ⟨[2,2,2],7,1,(n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))⟩,
 ⟨[1,1,2,2],7,1,(n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 5) o) o)))⟩,
 ⟨[1,1,2,2],7,1,(n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))⟩,
 ⟨[1,2,2,2,2],6,1,(n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[1,1,2,2],7,1,(n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))⟩,
 ⟨[1,2,2,2,2],6,1,(n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],5,1,(n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],6,1,(n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],6,1,(n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],5,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) o)) (n (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],5,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],4,1,(n (n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o))) o)) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) o) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩]
noncomputable def L5 : List Ent := [⟨[1,1,1],7,1,(n (n o (n o (l 12))) (n (n o (l 12)) (n (l 12) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 6))) (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 12) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 6))) (n (n o (l 6)) o)) (n (n o (n (l 6) o)) (n (n (l 6) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o)))⟩,
 ⟨[1,2],7,1,(n (n o (l 6)) (n (l 10) o))⟩,
 ⟨[2,2,2],6,1,(n (n (n o (l 6)) (n (l 6) o)) (n (n (l 4) o) o))⟩,
 ⟨[1,1,1],7,1,(n (n o (n o (l 8))) (n (n o (l 6)) (n (l 6) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) o)) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[],8,1,(l 12)⟩,
 ⟨[1,2],7,1,(n (n o (l 4)) (n (l 8) o))⟩,
 ⟨[1,1,2,2],6,1,(n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)))⟩,
 ⟨[1,1,1],7,1,(n (n o (n o (l 6))) (n (n o (l 6)) (n (l 6) o)))⟩,
 ⟨[2,2,2],6,1,(n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[2,2,2],6,1,(n (n (n o (l 9)) (n (l 9) o)) (n (n (l 9) o) o))⟩,
 ⟨[1,2],7,1,(n (n o (l 6)) (n (l 9) o))⟩,
 ⟨[2,2,2],6,1,(n (n (n o (l 6)) (n (l 6) o)) (n (n (l 3) o) o))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n o (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[],8,1,(l 13)⟩,
 ⟨[1,2],7,1,(n (n o (l 4)) (n (l 9) o))⟩,
 ⟨[1,1,2,2],6,1,(n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 5) o) o)))⟩,
 ⟨[2,2,2],6,1,(n (n (n o (l 5)) (n (l 4) o)) (n (n (l 4) o) o))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 1) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 1))) (n (n o (l 5)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,2],7,1,(n (n o (l 5)) (n (l 8) o))⟩,
 ⟨[1,1,1],7,1,(n (n o (n o (l 7))) (n (n o (l 6)) (n (l 5) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 2))) (n (n o (l 4)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 3) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n o (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 2))) (n (n o (l 4)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],4,1,(n (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,1,1],7,1,(n (n o (n o (l 6))) (n (n o (l 6)) (n (l 5) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 2))) (n (n o (l 4)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 5) o) o)))⟩,
 ⟨[1,1,2,2],6,1,(n (n (n o (n o (l 1))) (n (n o (l 4)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 5) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n o (n (l 1) o)) o))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],3,1,(n (n (n (n o (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) o)) (n (n o (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o))) (n (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],6,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 5) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))))⟩,
 ⟨[1,1,1,1,2],6,1,(n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 4) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 4) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o)))) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],6,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 4) o)))) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 4) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 2) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],5,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 1)) o) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n o (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 1)))) (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],3,1,(n (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) o) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2],5,1,(n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],3,1,(n (n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) o)) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) o) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) o) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) o)) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],4,1,(n (n o (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],3,1,(n (n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n o (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n o (n (l 1) o)) (n (n (l 1) o) o))) o)) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)) o)) (n (n (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[2,2,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) o) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n o (n (l 1) o))) (n (n o (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n o (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n o (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o)))) (n (n (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) o) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) o) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) o)) (n (n (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) o) o) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o))))⟩]
noncomputable def L6 : List Ent := [⟨[],7,1,(l 36)⟩,
 ⟨[1,2],6,1,(n (n o (l 12)) (n (l 24) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 12)) (n (l 12) o))) (n (n (n o (l 12)) (n (l 12) o)) (n (n (l 12) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 18))) (n (n o (l 18)) (n (l 18) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 12)) (n (l 12) o)) (n (n (l 12) o) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 6))) (n (n o (l 12)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 12) o)) (n (n (l 18) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o))) (n (n (n (n o (l 12)) (n (l 12) o)) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (l 6))) (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) o)) (n (n (n (n o (l 6)) o) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o))) (n (n (n (n o (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o)) (n (n (n (n (l 6) o) o) o) o)))⟩,
 ⟨[1,2],6,1,(n (n o (l 10)) (n (l 16) o))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 10)) (n (l 10) o)) (n (n (l 6) o) o))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 12))) (n (n o (l 10)) (n (l 10) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 6))) (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 4) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) o)) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[],7,1,(l 20)⟩,
 ⟨[1,2],6,1,(n (n o (l 6)) (n (l 14) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2],6,1,(n (n o (l 8)) (n (l 12) o))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 10))) (n (n o (l 10)) (n (l 10) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 8)) (n (l 6) o)) (n (n (l 6) o) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 6) o))) (n (n (n o (l 8)) (n (l 2) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 4)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 4) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 2) o))) (n (n (n o (l 4)) (n (l 2) o)) o)) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 8)) (n (l 8) o))) (n (n (n o (l 8)) (n (l 8) o)) (n (n (l 4) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 8)) (n (l 8) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 4)) (n (l 4) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 8)) (n (l 8) o)) (n (n (l 4) o) o))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 8))) (n (n o (l 8)) (n (l 8) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[],7,1,(l 18)⟩,
 ⟨[1,2],6,1,(n (n o (l 6)) (n (l 12) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 10))) (n (n o (l 8)) (n (l 8) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 2)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 2) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 6)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o)) (n (n (n (n o (n o (l 2))) (n o (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) o)) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o) (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) o)) (n (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 9))) (n (n o (l 9)) (n (l 9) o))) (n (n (n o (l 9)) (n (l 9) o)) (n (n (l 18) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 9))) (n (n o (l 9)) o)) (n (n o (n (l 9) o)) (n (n (l 9) o) o))) (n (n (n (n o (l 9)) (n (l 9) o)) (n (n (l 9) o) o)) (n (n (n (l 9) o) o) o)))⟩,
 ⟨[1,2],6,1,(n (n o (l 9)) (n (l 15) o))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 9)) (n (l 9) o)) (n (n (l 6) o) o))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 12))) (n (n o (l 9)) (n (l 9) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 6))) (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 3) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) o)) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 9))) (n (n o (l 9)) (n (l 9) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 3) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 3)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n o (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 13)) (n (l 13) o)) (n (n (l 13) o) o))⟩,
 ⟨[1,2],6,1,(n (n o (l 9)) (n (l 13) o))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 9)) (n (l 9) o)) (n (n (l 4) o) o))⟩,
 ⟨[1,2],6,1,(n (n o (l 8)) (n (l 13) o))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 9))) (n (n o (l 9)) (n (l 8) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 8)) (n (l 8) o)) (n (n (l 5) o) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) o)) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 5))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 5))) (n (n o (l 5)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 13))) (n (n o (l 9)) (n (l 9) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 5))) (n (n o (l 1)) (n (l 8) o))) (n (n (n o (l 8)) (n (l 1) o)) (n (n (l 13) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 8)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 8)) (n (l 8) o)) (n (n (l 1) o) o)) (n (n (n (l 5) o) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 11))) (n (n o (l 9)) (n (l 7) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 6)) (n (l 5) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 6)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 11) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 5) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 6)) (n (l 3) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 8)) (n (l 8) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 5))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 5) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[1,2],6,1,(n (n o (l 5)) (n (l 13) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 10))) (n (n o (l 9)) (n (l 7) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 5)) (n (l 2) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 6)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 7)) (n (l 6) o)) (n (n (l 5) o) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 7)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 7)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 5) o)) (n (n (l 11) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 7)) (n (l 7) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 6)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 5) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 6)) (n (l 3) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 5) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) o)) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,2],6,1,(n (n o (l 7)) (n (l 11) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 6)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 5) o))) (n (n (n o (l 6)) (n (l 2) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 4) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 9))) (n (n o (l 9)) (n (l 7) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 6)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 6)) (n (l 3) o))) (n (n (n o (l 4)) (n (l 5) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 7)) (n (l 7) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 5) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 7)) (n (l 3) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 7)) (n (l 7) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 4)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 6)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 4)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 5)) (n (l 3) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 6)) (n (l 3) o)) (n (n (l 5) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 4) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o)) (n (n (n (l 2) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) o)) (n (n o (n (n o (l 3)) o)) (n (n (n o (l 3)) o) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) o)) (n (n (n o (n o (l 2))) (n o (n (l 1) o))) (n (n o (n (l 1) o)) o))) (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) o)) (n (n (n o (n o (l 1))) (n o (n (l 2) o))) (n (n o (n (l 2) o)) o))) (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n o (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o))) (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) o)) (n (n o (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o))) (n (n (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) o)) (n (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[],7,1,(l 17)⟩,
 ⟨[1,2],6,1,(n (n o (l 5)) (n (l 12) o))⟩,
 ⟨[1,2],6,1,(n (n o (l 6)) (n (l 11) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 10))) (n (n o (l 8)) (n (l 7) o)))⟩,
 ⟨[2,2,2],5,1,(n (n (n o (l 6)) (n (l 6) o)) (n (n (l 5) o) o))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 6)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 6)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 5) o)) (n (n (l 10) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 6)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 5) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 6)) (n (l 3) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 3) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o)))⟩,
 ⟨[1,1,1],6,1,(n (n o (n o (l 9))) (n (n o (l 8)) (n (l 7) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 3))) (n (n o (l 5)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 4) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 2) o) o)) (n (n (n (l 5) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 2))) (n (n o (l 5)) (n (l 4) o))) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 7) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 1))) (n (n o (l 5)) (n (l 5) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o)) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) o)) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n o (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n o (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) o))) (n (n (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 2)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 2) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 5) o))) (n (n (n o (l 5)) (n (l 3) o)) (n (n (l 8) o) o)))⟩,
 ⟨[1,1,2,2],5,1,(n (n o (n (n o (l 7)) (n (l 7) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 6) o) o)))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 1)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 5)))) (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 4) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n o (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 3) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o)) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) o))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 5)))) (n (n o (n o (l 4))) (n (n o (l 1)) (n (l 7) o)))) (n (n (n o (n o (l 3))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 5) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 5) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 7) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 5)) (n (l 1) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 7) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n o (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 3) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 4))) (n (n o (l 4)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) o))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n o (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 1) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n o (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) o)) (n (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 4))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 1) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o)) (n (n (n (l 2) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 3) o))) (n (n o (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n o (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) o)) o)) (n (n (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n o (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o))) (n (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n o (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n o (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n o (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[2,2,2,2,2,2,2,2,2],1,1,(n (n (n (n (n o (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) o)) (n (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) o) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o) o))) (n (n (n (n o (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) o)) (n (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 5) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 5) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 6) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 5)))) (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 8) o)))) (n (n (n o (n o (l 3))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 5)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 5) o) o)) (n (n (n (l 8) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 5)))) (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 4) o)))) (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 7) o))) (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 5) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 5) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 7) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 2) o)))) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 1) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 7) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 5) o)) (n (n (l 5) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 2) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 3) o) o)))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 6) o))) (n (n (n o (l 1)) (n (l 7) o)) (n (n (l 7) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 6) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 2)) (n (l 5) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) o)) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 5)))) (n (n o (n o (l 5))) (n (n o (l 2)) (n (l 6) o)))) (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o))) (n (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 2)) (n (l 2) o))) o)) (n (n o (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 2) o)) o) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 7) o))) (n (n (n o (l 2)) (n (l 6) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 4) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 5) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 7) o))) (n (n (n o (l 2)) (n (l 5) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 1) o) o)))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 7) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 4)))) (n (n o (n o (l 4))) (n (n o (l 2)) (n (l 6) o)))) (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 7) o))) (n (n (n o (l 3)) (n (l 5) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 5)))) (n (n o (n o (l 5))) (n (n o (l 2)) (n (l 5) o)))) (n (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 7) o))) (n (n (n o (l 3)) (n (l 6) o)) (n (n (l 5) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 5)) (n (l 1) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 7) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2],5,1,(n (n (n o (n o (l 4))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 6)) (n (l 2) o)) (n (n (l 9) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 4)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 3) o)) (n (n (l 2) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,1,1,2],5,1,(n (n (n o (n o (n o (l 3)))) (n (n o (n o (l 5))) (n (n o (l 4)) (n (l 6) o)))) (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 6) o))) (n (n (n o (l 1)) (n (l 6) o)) (n (n (l 6) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 2) o)))) (n (n (n o (n o (l 3))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n o (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n o (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n o (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o)))) (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) o) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 3))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 3) o)))) (n (n (n o (n o (l 2))) (n o (n (l 1) o))) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 4)) (n (l 5) o)) (n (n (l 5) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 3) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) (n o (n (l 2) o))) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) (n o (n (l 2) o))) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 4) o) o)) (n (n (n (l 5) o) o) o)) (n (n (n (n (l 5) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o)) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) o) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) o)) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 3)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) o)) (n (n (n o (l 5)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 2)) (n (l 5) o)) (n (n (l 5) o) o)))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 5) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) o)) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[2,2,2,2,2,2,2,2,2],1,1,(n (n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n o (n o (n (l 2) o))) (n (n o (n (l 2) o)) o)) (n (n o (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o)))) (n (n (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o) (n (n (n (n (n (l 1) o) o) o) o) o))) (n (n (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) o) (n (n (n (n (n (n (l 1) o) o) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 3))) (n (n o (l 3)) o)) (n (n o (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o)))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 2)) (n (l 2) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 3) o) o)) (n (n (n (l 7) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 6) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 5)) (n (l 5) o)) (n (n (l 5) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 3)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 1)) (n (l 3) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n o (n (l 5) o)) (n (n (l 5) o) o)) (n (n (n (l 5) o) o) o)) (n (n (n (n (l 5) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 2)) (n (l 2) o))) o)) (n (n o (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) (n (l 2) o)) o) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 3)) (n (l 3) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n o (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n o (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 2) o) o)) o))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 2) o))) (n (n (n o (l 3)) (n (l 2) o)) o)) (n (n (n (n o (l 3)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) o)) (n (n (n (n (n o (n o (l 2))) (n (n o (l 1)) (n (l 1) o))) o) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) o)) (n (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n o (n o (n (n o (l 2)) (n (l 2) o)))) (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) o)) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) o) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)) o)) (n (n (n (n (n (n o (l 3)) (n (l 3) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 4) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2],4,1,(n (n (n o (n (n o (n o (l 3))) (n (n o (l 3)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 4)) (n (l 3) o)) (n (n (l 3) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 5) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o)) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 3) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 4)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 2) o) o) o)))⟩,
 ⟨[1,2,2,2,2],4,1,(n (n (n (n o (n o (l 4))) (n (n o (l 4)) o)) (n (n o (n (l 4) o)) (n (n (l 4) o) o))) (n (n (n (n o (l 6)) (n (l 6) o)) (n (n (l 6) o) o)) (n (n (n (l 6) o) o) o)))⟩,
 ⟨[2,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (l 4))) (n (n o (l 4)) (n (l 4) o))) (n (n (n o (l 4)) (n (l 4) o)) o)) (n (n (n (n o (l 4)) o) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o))) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 4) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n o (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 4)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n o (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 3) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n o (n (n o (n o (l 1))) (n (n o (l 1)) o))) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n o (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 3)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))) (n (n (n (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o))) (n (n (n o (l 3)) (n (l 3) o)) o)) (n (n (n (n o (l 3)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n o (n (l 3) o)) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))))⟩,
 ⟨[1,1,2,2,2,2,2],3,1,(n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n o (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 3) o))) (n (n (n o (l 2)) (n (l 3) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)))) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 4) o)) (n (n (l 4) o) o)) (n (n (n (l 4) o) o) o)) (n (n (n (n (l 4) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o)) (n (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o))) (n (n (n (n (n o (n o (l 1))) (n o (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n o (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) (n o (n (l 2) o)))) (n (n (n o (n o (l 2))) (n o (n (l 2) o))) o)) (n (n (n (n o (n o (l 2))) o) (n (n o (n (l 2) o)) o)) (n (n (n o (n (l 2) o)) o) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 3)) (n (l 1) o))) (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 1) o)) (n (n (l 3) o) o)) o)) (n (n (n (n (n o (l 3)) (n (l 1) o)) o) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o))) (n (n (n (n o (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o))))⟩,
 ⟨[1,2,2,2,2,2,2,2],2,1,(n (n (n (n (n (n o (n o (n o (l 2)))) (n (n o (n o (l 2))) o)) (n (n o (n (n o (l 2)) o)) (n (n (n o (l 2)) o) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) o) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) o)) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) o)))⟩,
 ⟨[2,2,2,2,2,2,2,2,2],1,1,(n (n (n (n (n (n o (n (n o (n o (l 2))) (n (n o (l 2)) o))) (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) (n (n o (n (l 2) o)) (n (n (l 2) o) o))) o)) (n (n (n (n (n o (n o (l 2))) (n (n o (l 2)) o)) o) (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n o (n (l 2) o)) (n (n (l 2) o) o)) o) o))) (n (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o)))) (n (n (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o))) (n (n (n (n o (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o))))⟩,
 ⟨[1,1,1,2,2,2,2,2,2],2,1,(n (n (n o (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o)))) (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 2)) o) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) o) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))) (n (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n (n o (n o (l 1))) (n o (n (l 2) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) o)) (n (n (n (n o (n (l 2) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o)))))⟩,
 ⟨[1,1,1,2,2,2,2,2,2],2,1,(n (n (n o (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o)))) (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))) (n (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o)))) (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n (n o (n o (l 1))) o) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n o (n (n o (l 1)) (n (l 2) o))) (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 2) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 2) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 2)) (n (l 1) o))) (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 1) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n o (n (n (l 3) o) o)) (n (n (n (l 3) o) o) o)) (n (n (n (n (l 3) o) o) o) o)) (n (n (n (n (n (l 3) o) o) o) o) o)))))⟩,
 ⟨[1,1,1,2,2,2,2,2,2],2,1,(n (n (n o (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o)))) (n (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 2) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) o) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o))))) (n (n (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))) (n (n (n (n (n o (n (n o (l 2)) (n (l 2) o))) (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 2)) (n (l 2) o)) o) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n o (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 2) o) o) o) o) o)))))⟩,
 ⟨[1,1,2,2,2,2,2,2,2,2],1,1,(n (n (n (n (n (n o (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o))) (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o)))) (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o))) o)) (n (n (n (n (n o (n o (n o (l 1)))) (n (n o (n o (l 1))) o)) o) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o)) o)) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) o)) (n (n (n o (l 1)) o) o)) o) o))) (n (n (n (n o (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) o)) (n (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) o) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o) o)))) (n (n (n (n (n o (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) o)) (n (n (n (n (n (n o (n o (l 1))) (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) o) (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n o (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o) o))) (n (n (n (n o (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o))) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) o)) (n (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 2) o) o)) (n (n (n (l 2) o) o) o)) o) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o)))))⟩,
 ⟨[1,2,2,2,2,2,2,2,2,2,2],0,1,(n (n (n (n (n (n (n o (n o (n o (n (n o (l 1)) (n (l 1) o))))) (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)))) (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o))) o)) (n (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) o) (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) o)) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n (n (n o (l 1)) (n (l 1) o)) o)) o) o))) (n (n (n (n o (n (n o (n (n o (l 1)) (n (l 1) o))) o)) (n (n (n o (n (n o (l 1)) (n (l 1) o))) o) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) o) (n (n (n (n o (l 1)) (n (l 1) o)) o) o)) o)) (n (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) o) o) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o) o)))) (n (n (n (n (n o (n o (n (n (n o (l 1)) (n (l 1) o)) o))) (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o))) (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) o)) o)) (n (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) o) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o) o))) (n (n (n (n o (n (n (n (n o (l 1)) (n (l 1) o)) o) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o) o)) (n (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) o) o) o)))) (n (n (n (n (n (n (n o (n o (n (n o (l 1)) (n (l 1) o)))) (n (n o (n (n o (l 1)) (n (l 1) o))) (n o (n (n (l 1) o) o)))) (n (n o (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)))) (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o))) (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o))) o)) (n (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) (n o (n (n (l 1) o) o))) o) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o)) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o) o) o)) o) o))) (n (n (n (n (n (n o (n (n o (l 1)) (n (l 1) o))) o) (n (n o (n (n (l 1) o) o)) o)) (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n (l 1) o) o)) o) (n (n (n (n (l 1) o) o) o) o)) o)) (n (n (n (n (n o (n (n (l 1) o) o)) o) o) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o)))) (n (n (n (n (n (n o (n (n (n o (l 1)) (n (l 1) o)) o)) (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 1) o) o) o))) (n (n o (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n o (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) o)) (n (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) (n (n (n (l 1) o) o) o)) o) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o))) (n (n (n (n (n (n (n (n o (l 1)) (n (l 1) o)) o) o) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o) o) o) o) o)) (n (n (n (n (n (n (l 1) o) o) o) o) o) o)) (n (n (n (n (n (n (n (l 1) o) o) o) o) o) o) o)))))⟩]
noncomputable def C1 : List (List (Nat × List Nat)) := [[(0,[])]]
noncomputable def C2 : List (List (Nat × List Nat)) := [[(0,[]),(1,[2,2]),(1,[3,2]),(2,[3,3])]]
noncomputable def C3 : List (List (Nat × List Nat)) := [[(0,[]),(1,[1]),(1,[1]),(2,[3,3])],
 [(1,[]),(1,[1]),(3,[]),(4,[]),(5,[1,2]),(5,[1,3]),(6,[2])],
 [(5,[1]),(5,[2]),(2,[3]),(2,[2,2]),(5,[1,3]),(5,[2,3]),(6,[3,3,3]),(6,[4,2,3]),(6,[4,2,4]),(6,[3,3,4]),(7,[3,3])]]
noncomputable def C4 : List (List (Nat × List Nat)) := [[(0,[])],
 [(1,[1]),(2,[2])],
 [(1,[]),(1,[1]),(3,[]),(2,[]),(4,[2,2]),(4,[3,2]),(5,[3,3])],
 [(6,[]),(7,[1]),(7,[1]),(8,[3,3])],
 [(3,[]),(4,[2,2]),(4,[3,2]),(5,[3,3])],
 [(7,[]),(7,[1]),(9,[2]),(10,[]),(11,[1,2]),(12,[2,2,3]),(13,[4,4,4])],
 [(14,[]),(12,[3,3,2]),(12,[2,3,2]),(12,[3,3,3]),(12,[2,3,3]),(8,[3,3]),(15,[4,4,3]),(15,[4,4,4]),(13,[4,4]),(13,[3,4]),(16,[2,5,5])],
 [(17,[1,2]),(17,[1,3]),(18,[4,1]),(18,[5,2]),(18,[3,3,2]),(17,[2,4]),(18,[4,5,2,4]),(17,[3,4]),(18,[4,5,2,5]),(18,[3,3,5,3,5]),(19,[6,6,6,6,6,6]),(19,[6,5,6,5,6,6]),(19,[6,4,6,5,6,6]),(19,[6,3,5,5,6,6]),(20,[5,5,5,5,6,6]),(21,[6,6,6,6,6])]]
noncomputable def C5 : List (List (Nat × List Nat)) := [[(0,[]),(1,[2,2]),(1,[3,2]),(2,[3,3])],
 [(3,[1]),(4,[2])],
 [(5,[]),(6,[2,2]),(6,[3,2]),(7,[2])],
 [(8,[]),(9,[1]),(9,[1]),(10,[3,3])],
 [(9,[]),(9,[1]),(11,[]),(12,[]),(13,[1,2]),(13,[1,3]),(14,[4,4,4])],
 [(13,[1]),(13,[2]),(10,[3]),(10,[2,2]),(13,[1,3]),(13,[2,3]),(14,[4,2]),(14,[3,3]),(14,[2,3]),(14,[4]),(15,[3,3])],
 [(16,[])],
 [(17,[1]),(18,[2])],
 [(17,[]),(17,[1]),(11,[]),(18,[]),(19,[2,2]),(19,[3,2]),(20,[3,3])],
 [(21,[]),(22,[1]),(22,[1]),(23,[3,3])],
 [(11,[]),(19,[2,2]),(19,[3,2]),(20,[3,3])],
 [(22,[]),(22,[1]),(5,[2]),(24,[2,2]),(25,[1,2]),(26,[2,2,3]),(27,[3,3])],
 [(28,[]),(22,[1]),(29,[2,2]),(24,[]),(30,[1,2]),(31,[2,2,3]),(32,[4,4,4])],
 [(33,[]),(34,[2]),(34,[3]),(26,[1,2]),(26,[1,3]),(35,[3,3]),(36,[4,4,4,4]),(27,[4,4,3,4]),(37,[1,2,3]),(37,[1,2,4]),(38,[2,3])],
 [(9,[]),(9,[1]),(39,[2,2]),(12,[]),(40,[3,2,3]),(40,[2,2,3]),(41,[4,4,4])],
 [(42,[]),(43,[2,1]),(43,[3,1]),(43,[2,2]),(43,[3,2]),(35,[3,3]),(44,[2,2]),(44,[1,2]),(45,[4,3,3,4]),(45,[3,3,3,4]),(46,[3,3])],
 [(47,[]),(47,[5,4,3,3]),(47,[5,5,3,3]),(47,[4,4,5,4,4]),(48,[2,3]),(48,[2,4]),(49,[5,3,2]),(49,[4,4,2]),(48,[3,5]),(48,[4,5]),(50,[6,6,6,6,6,6]),(51,[5,5,4,5,5]),(51,[6,4,4,5,5]),(51,[6,4,4,6,5]),(51,[5,5,4,6,5]),(52,[3,3])],
 [(12,[]),(30,[3,2,2]),(30,[3,3,2]),(42,[3]),(30,[]),(42,[2]),(30,[2,3,2]),(53,[2,2,3]),(53,[2,1,4]),(54,[4,4]),(44,[4,1,2]),(44,[3,1,2]),(55,[2,2,3]),(56,[3,2,3,4]),(56,[3,3,3,5]),(57,[4,4,4])],
 [(4,[2]),(30,[1]),(30,[2]),(23,[3]),(30,[1]),(30,[2]),(23,[3]),(54,[]),(58,[4,2,2,3]),(58,[4,2,2,4]),(32,[4,1,2]),(32,[4,1,2]),(59,[5,3,3,4]),(59,[5,3,3,5]),(60,[4,4,4,4,5]),(61,[4,4,4])],
 [(44,[4,1]),(44,[4,2]),(32,[3,4,4]),(32,[2,4,4]),(14,[3,3,4]),(59,[4,3,3,3]),(56,[4,4,2,3]),(62,[3,4,2,3]),(63,[5,1,2]),(56,[4,4,2,4]),(62,[3,4,2,4]),(63,[5,1,3]),(64,[4,1,4]),(65,[5,4,2]),(66,[5,5,2]),(46,[5]),(67,[4,1,5,4,4]),(67,[4,1,5,5,4]),(57,[3,3,5,4,5]),(68,[4,4,4,5,5]),(69,[5,1,4,4,6,5]),(70,[3,6,4])],
 [(14,[4,4,2]),(14,[4,3,3]),(14,[4,2,3]),(14,[4,4]),(71,[4]),(55,[5,2,3,3]),(55,[5,2,4,3]),(60,[4,1]),(66,[5,1,2]),(60,[3,3,2]),(55,[5,3,5,3]),(66,[4,5,2,4]),(55,[5,4,5,3]),(66,[4,5,2,5]),(66,[3,3,5,3,5]),(15,[]),(68,[6,6,6,6,5,6]),(68,[6,5,6,5,5,6]),(68,[6,4,6,5,5,6]),(68,[6,3,5,5,5,6]),(72,[5,5,5,5,5,6]),(73,[6,6,6,6,6])],
 [(57,[5,5,6,3,4]),(57,[5,5,6,3,5]),(61,[4,4,2]),(69,[6,6,4,4,6,5]),(69,[6,5,4,4,6,5]),(74,[5,5,4,4,6,5]),(61,[4,3,3]),(57,[5,5,6,4,6]),(69,[6,6,5,3,6,5]),(69,[6,5,5,3,6,5]),(74,[5,5,5,3,6,5]),(57,[5,5,6,5,6]),(69,[6,6,5,3,6,6]),(69,[6,5,5,3,6,6]),(74,[5,5,5,3,6,6]),(69,[6,6,4,4,6,6]),(69,[6,5,4,4,6,6]),(74,[5,5,4,4,6,6]),(75,[5,5]),(72,[6,5]),(72,[6,6]),(70,[6,4,4,6,7,6]),(70,[6,5,3,6,7,6]),(70,[6,5,3,6,7,7]),(70,[6,4,4,6,7,7]),(76,[4,4,4,4,5]),(76,[4,4,4,4,6]),(73,[6,6,6,6,6,6,7]),(77,[5,5,7,7,7,7,6,8])]]
noncomputable def C6 : List (List (Nat × List Nat)) := [[(0,[]),(1,[1]),(1,[1]),(2,[3,3])],
 [(1,[]),(1,[1]),(3,[]),(4,[]),(5,[2,2]),(5,[3,2]),(6,[4,4,4])],
 [(5,[]),(5,[2,1]),(2,[3]),(2,[2,2]),(5,[3,2]),(5,[3,3]),(6,[4,2]),(6,[3,3]),(6,[2,3]),(6,[4]),(7,[3,3])],
 [(8,[1]),(9,[2])],
 [(10,[]),(11,[2,2]),(11,[3,2]),(12,[2])],
 [(13,[]),(14,[1]),(14,[1]),(15,[3,3])],
 [(16,[]),(14,[1]),(17,[]),(18,[]),(19,[1,2]),(20,[1,3]),(21,[2])],
 [(22,[]),(19,[2,1]),(19,[3,1]),(19,[2,2]),(19,[3,2]),(15,[3,3]),(23,[1]),(23,[2]),(21,[2,2,3]),(21,[2,2,4]),(24,[2])],
 [(4,[])],
 [(16,[1]),(25,[2])],
 [(16,[]),(16,[1]),(26,[]),(25,[]),(27,[2,2]),(27,[3,2]),(28,[3,3])],
 [(29,[]),(30,[1]),(30,[1]),(31,[3,3])],
 [(26,[]),(27,[2,2]),(27,[3,2]),(28,[3,3])],
 [(30,[]),(30,[1]),(32,[2]),(33,[]),(34,[1,2]),(35,[2,2,3]),(36,[3,3])],
 [(31,[]),(35,[2]),(35,[3]),(35,[1,2]),(35,[1,3]),(37,[3,3]),(36,[4,4,4,4]),(36,[4,4,3,4]),(38,[2,2,3]),(38,[2,2,4]),(39,[4,4,4])],
 [(40,[1,2]),(40,[1,3]),(41,[4,1]),(41,[5,2]),(41,[3,3,2]),(40,[2,4]),(41,[4,5,2,4]),(40,[3,4]),(41,[4,5,2,5]),(41,[3,3,5,3,5]),(42,[6,6,6,6,6,6]),(42,[6,5,6,5,6,6]),(42,[6,4,6,5,6,6]),(42,[6,3,5,5,6,6]),(43,[5,5,5,5,6,6]),(44,[6,6,6,6,6])],
 [(3,[]),(45,[2,2]),(45,[3,2]),(46,[3,3])],
 [(47,[1]),(48,[2])],
 [(49,[]),(50,[2,2]),(50,[3,2]),(51,[2])],
 [(30,[]),(30,[1]),(52,[]),(33,[]),(53,[1,2]),(53,[1,3]),(54,[4,4,4])],
 [(53,[1]),(53,[2]),(31,[3]),(31,[2,2]),(53,[1,3]),(53,[2,3]),(54,[4,2]),(54,[3,3]),(54,[2,3]),(54,[4]),(55,[3,3])],
 [(56,[])],
 [(57,[1]),(58,[2])],
 [(59,[]),(59,[1]),(60,[2,2]),(61,[]),(62,[3,2,3]),(62,[2,2,3]),(63,[4,4,4])],
 [(60,[]),(64,[2,2]),(62,[2,3,3]),(65,[3,3])],
 [(14,[]),(14,[1]),(66,[2]),(18,[2,2]),(67,[1,2]),(68,[2,2,3]),(69,[4,4,4])],
 [(16,[]),(14,[1]),(70,[2,2]),(18,[]),(71,[3,2,3]),(72,[2,2,3]),(73,[4,4,4])],
 [(74,[3,2,2]),(74,[3,3,2]),(75,[3,1]),(76,[2,2]),(68,[3,2]),(68,[3,3]),(77,[4,2]),(78,[1,4,3]),(78,[1,4,4]),(69,[1,4]),(79,[2,5])],
 [(59,[1]),(61,[2])],
 [(29,[]),(80,[1]),(30,[1]),(81,[3,3])],
 [(30,[]),(30,[1]),(82,[1,2]),(33,[]),(83,[1,2]),(84,[2,2,3]),(85,[3,3])],
 [(30,[]),(80,[1]),(70,[2,2]),(86,[2,2]),(87,[3,2,3]),(88,[2,2,3]),(89,[3,4,4])],
 [(31,[]),(90,[2]),(90,[3]),(91,[1,2]),(91,[1,3]),(92,[3,3]),(93,[4,4,4,4]),(94,[4,4,3,4]),(95,[4,3,3,4]),(95,[3,3,3,4]),(96,[5,5,5,5])],
 [(57,[]),(57,[1]),(60,[2,2]),(58,[]),(62,[1,2]),(62,[1,3]),(63,[2])],
 [(97,[]),(80,[1]),(32,[1]),(86,[1]),(98,[3,2,3]),(99,[2,3,3]),(100,[4,4,4])],
 [(30,[]),(30,[1]),(101,[2,2]),(33,[]),(102,[3,2,3]),(102,[2,2,3]),(103,[4,4,4])],
 [(104,[3,1,2]),(104,[3,1,3]),(105,[3,1]),(92,[2,2]),(106,[3,2]),(106,[3,3]),(107,[4,2]),(95,[4,2,3]),(95,[4,2,4]),(108,[1,4]),(96,[5,3])],
 [(109,[]),(110,[2,1]),(35,[3,1]),(35,[2,2]),(110,[3,2]),(111,[3,3]),(112,[3,3,3]),(112,[4,2,3]),(113,[2,2,3]),(113,[1,2,4]),(114,[5,5,5,5])],
 [(115,[5,5,4,3,4]),(115,[5,5,5,3,4]),(115,[4,2,2]),(115,[5,2,2]),(116,[3,3,2]),(117,[5,2,3,3,5]),(117,[4,2,3,3,5]),(117,[5,2,4,3,5]),(117,[4,2,4,3,5]),(118,[5,5,2]),(119,[6,5,5,6,6,6]),(120,[6,6,4,5,5]),(120,[6,6,4,6,5]),(121,[4,4,4,5,5]),(121,[4,4,4,6,5]),(122,[7,7,3,3,5,5])],
 [(123,[]),(124,[1]),(125,[1]),(126,[3,3])],
 [(125,[]),(124,[1]),(127,[2,2]),(128,[1]),(129,[3,2,3]),(130,[2,2,3]),(131,[3,4,4])],
 [(132,[]),(133,[2]),(133,[3]),(133,[1,2]),(133,[1,3]),(134,[3,3]),(135,[2,2]),(135,[1,2]),(136,[2,2,3]),(136,[2,2,4]),(137,[4,4,4])],
 [(125,[]),(125,[1]),(26,[]),(128,[]),(138,[1,2]),(138,[1,3]),(139,[2])],
 [(97,[]),(30,[1]),(140,[2,2]),(86,[]),(141,[3,2,3]),(142,[2,2,3]),(143,[4,4,4])],
 [(144,[]),(145,[2,1]),(145,[3,1]),(146,[1,2]),(146,[1,3]),(37,[3,3]),(147,[4,4,4,4]),(148,[1,2]),(149,[4,2,3,4]),(149,[3,2,3,4]),(150,[5,5,5,5])],
 [(151,[3,2,2]),(37,[2]),(110,[3,1]),(37,[2,2]),(110,[3,2]),(152,[3,3]),(153,[3,3,4,4]),(153,[3,2,4,4]),(154,[2,2,4,4]),(155,[3,3,3,4]),(156,[4,5,5,5])],
 [(157,[2]),(157,[3]),(158,[4,2,2]),(158,[5,2,2]),(159,[3,3,2]),(160,[5,2,5,3,4]),(160,[4,2,5,3,4]),(160,[5,2,5,3,5]),(160,[4,2,5,3,5]),(161,[5,5]),(162,[6,6,6,6,6,6]),(163,[4,6,6,5,6,6]),(163,[3,6,6,5,6,6]),(164,[6,5,5,5,6,6]),(164,[5,5,5,5,6,6]),(165,[5,5,5,5])],
 [(25,[2]),(166,[1]),(166,[2]),(132,[3]),(167,[1]),(167,[2]),(168,[3,1]),(169,[1]),(170,[4,2,2,3]),(170,[4,2,2,4]),(135,[4,1,2]),(171,[4,1,2]),(172,[2,2,3]),(172,[2,2,4]),(173,[4,4,4,5,5]),(174,[3,3])],
 [(33,[]),(27,[]),(35,[2,1]),(35,[3,1]),(167,[1]),(87,[2,1]),(151,[3]),(175,[2]),(176,[4,3,3]),(177,[3,2,2,4]),(38,[1]),(153,[2,2]),(178,[4,2,3,4]),(179,[3,4,4,4]),(180,[4,4,3,5,5]),(181,[4,4,4])],
 [(9,[]),(168,[1]),(87,[2]),(87,[3]),(168,[1]),(87,[2]),(87,[3]),(169,[2,3]),(169,[2,4]),(182,[4,4]),(89,[2,2]),(89,[2,2]),(183,[5,5,4,4,5]),(184,[5,4,4,4,5]),(184,[4,4,4,4,5]),(185,[4,4,4])],
 [(135,[3,4,2]),(135,[2,4,3]),(135,[1,4,3]),(135,[4,4]),(28,[4]),(186,[5,2,3,3]),(186,[5,2,4,3]),(183,[4,1]),(187,[5,2,2]),(183,[3,3,2]),(186,[5,3,5,3]),(187,[4,5,4,3]),(186,[5,4,5,3]),(187,[4,5,5,3]),(187,[3,3,5,5,4]),(137,[5]),(188,[4,4,6,5,5]),(188,[5,3,6,5,5]),(188,[5,3,6,6,5]),(188,[4,4,6,6,5]),(189,[6,2]),(190,[7,2,2,3])],
 [(171,[4,4,2]),(153,[4,4,2,3]),(153,[4,4,2,4]),(36,[3]),(89,[3,1,4]),(172,[5,5,4,4,4]),(172,[5,5,5,4,4]),(187,[4,1,2]),(173,[5,1,2]),(184,[5,2,4,4,4]),(191,[4,1,3]),(192,[5,1,3]),(191,[4,1,4]),(192,[5,1,4]),(193,[4,5,2]),(156,[5,2,5,3]),(188,[1,2]),(194,[5,3,3,4]),(194,[5,3,3,5]),(195,[2,5,3]),(196,[4,4,4,4,6]),(197,[3,3])],
 [(189,[]),(189,[2,1]),(174,[3,1]),(174,[6,3,3,5,4]),(174,[6,3,3,6,4]),(174,[5,5,4,4,6,5]),(198,[2,2]),(195,[1,3]),(195,[6,3,2,3,5]),(195,[6,3,2,3,6]),(195,[5,5,4,3,4,6]),(195,[2,3]),(195,[6,2,2,3,5]),(195,[6,2,2,3,6]),(195,[5,5,3,3,4,6]),(199,[3,4]),(199,[3,5]),(185,[6,4]),(185,[5,5]),(199,[4,6]),(199,[5,6]),(190,[3,3,3]),(200,[1,2]),(200,[1,3]),(197,[6,6,5,5,5,6]),(197,[7,5,5,5,5,6]),(197,[7,5,5,5,5,7]),(197,[6,6,5,5,5,7]),(201,[3,3])],
 [(30,[]),(30,[]),(26,[]),(59,[]),(60,[2]),(140,[2]),(37,[2,2]),(91,[2,2]),(142,[2,2]),(202,[1,3,3,4]),(203,[4,4,4])],
 [(30,[]),(30,[]),(26,[]),(30,[]),(26,[]),(26,[]),(37,[2,2]),(37,[2,2]),(37,[2,2]),(204,[3,3,3,4]),(161,[5,5,5,5])],
 [(128,[]),(84,[]),(142,[2,1]),(37,[3]),(84,[3,2,2]),(37,[2]),(142,[3,1]),(205,[1,3]),(205,[4]),(182,[4,4,2]),(149,[2,3,3]),(149,[2,4,3]),(206,[3,3,3]),(192,[3,2,3,4]),(192,[3,3,3,5]),(196,[4,4,4])],
 [(33,[]),(37,[]),(37,[2]),(37,[3]),(138,[1]),(84,[2,1]),(145,[3]),(207,[3,3,2]),(208,[4,3,3]),(209,[3,2,2,4]),(210,[1]),(149,[2,2]),(211,[4,3,3,4]),(212,[3,3,4,4]),(213,[4,4,3,4,5]),(214,[5,4,4])],
 [(139,[]),(147,[4,4,2,3]),(147,[4,4,2,4]),(85,[3]),(85,[4]),(211,[5,5,3,4,4]),(211,[5,5,3,5,4]),(215,[4,2,2]),(161,[4,5,3,3]),(216,[5,4,4,3]),(217,[5,2,5,4,4]),(213,[4,5,2,4]),(217,[5,2,5,5,4]),(213,[4,5,2,5]),(218,[4,1,5]),(150,[5,5,3,3]),(219,[4,4,5,4,5]),(220,[6,3,6,5,5]),(220,[6,3,6,6,5]),(221,[4,4,4,5,5]),(214,[5,5,5,5,5,6]),(222,[4,4,6,5])],
 [(30,[]),(30,[]),(26,[]),(30,[]),(26,[]),(60,[]),(37,[2,2]),(37,[2,2]),(92,[2,2]),(223,[2,2,3,4]),(224,[3,3,4])],
 [(33,[]),(37,[]),(37,[2]),(37,[3]),(37,[]),(37,[2]),(37,[3]),(225,[3,3]),(225,[4,3]),(226,[4,4,3,3]),(210,[1]),(210,[1]),(216,[2,2,3]),(227,[3,3,3,4]),(227,[3,3,3,5]),(228,[6,6,3,3,5,5])],
 [(25,[2]),(142,[3,1,2]),(142,[3,1,3]),(81,[3,1]),(142,[3,1,2]),(142,[3,1,3]),(81,[3,1]),(182,[]),(229,[4,2,2,3]),(229,[4,2,2,4]),(143,[4,2]),(143,[4,2]),(184,[5,3,3,4]),(184,[5,3,3,5]),(230,[4,4,4,4,5]),(185,[5,5,6,6,6])],
 [(36,[4,1]),(36,[3,4,3]),(36,[3,4,4]),(36,[2,2,4,4]),(28,[4]),(231,[5,1,2,3]),(231,[5,1,2,4]),(224,[4,1]),(203,[5,1,2]),(224,[3,3,2]),(231,[5,1,3,5]),(203,[4,5,2,4]),(231,[5,1,4,5]),(203,[4,5,2,5]),(203,[3,3,5,3,5]),(39,[5]),(232,[5,5,5,6,5,6]),(232,[4,5,4,6,5,6]),(232,[3,5,4,6,5,6]),(232,[2,4,4,6,5,6]),(233,[5,5,5,5,5,6]),(234,[6,6,6,6,7,7])],
 [(33,[]),(37,[]),(37,[2]),(37,[3]),(104,[]),(62,[2,1]),(90,[2,3,2]),(235,[3,3,2]),(236,[4,3]),(237,[3,2,4,3]),(210,[1]),(95,[3,1,2]),(238,[4,3,3,4]),(239,[2,4,3]),(231,[4,3,3,5]),(232,[5,4,4])],
 [(33,[]),(37,[]),(37,[2]),(37,[3]),(71,[3,2,2]),(109,[2]),(98,[3,1]),(240,[2,3,2]),(241,[2,4,2]),(209,[4,4,2]),(210,[1]),(112,[3,4,2,3]),(242,[5,3,4,4]),(243,[3,3,3,4]),(217,[3,3,3,5]),(244,[6,2,2,5,5,5])],
 [(61,[2]),(141,[3,1,2]),(141,[3,1,3]),(81,[3,1]),(245,[1]),(245,[2]),(31,[3]),(204,[]),(202,[4,1,2,3]),(202,[4,1,2,4]),(143,[4,1,2]),(94,[1]),(246,[2,2,3]),(246,[2,2,4]),(203,[4,4,3,4,5]),(233,[4,4,4])],
 [(48,[2]),(129,[3,1,2]),(129,[3,1,3]),(126,[3]),(98,[3,1,2]),(98,[3,1,3]),(31,[3]),(225,[]),(207,[4,2,2,3]),(207,[4,2,2,4]),(131,[4,2]),(100,[4,1,2]),(247,[4,5,4,4,5]),(247,[3,5,4,4,5]),(215,[4,4,4,4,5]),(248,[6,2,2,4,4])],
 [(48,[2]),(84,[3,1,2]),(84,[3,1,3]),(81,[3]),(71,[3,1,2]),(71,[3,1,3]),(15,[3]),(226,[3,3]),(249,[4,3]),(249,[4,4]),(85,[3,3,4,4]),(73,[4,1,2]),(250,[5,2,3,4]),(250,[5,2,3,5]),(251,[4,4,4,4,5]),(252,[4,6,4,5])],
 [(210,[]),(210,[1]),(210,[2]),(210,[3]),(210,[4]),(213,[5,3,3,3]),(247,[5,4,3,3]),(213,[5,4,5,4,4]),(247,[4,4,5,4,4]),(243,[3,3,2]),(253,[2,4,2]),(254,[4,2,5,4,4]),(254,[3,4,2]),(250,[3,5,2]),(243,[5,5,2]),(255,[]),(220,[4,6,3,4]),(256,[4,6,4,4,5]),(257,[6,3,5,4]),(256,[6,5,4,4,6]),(257,[5,1,5,4,6,5]),(258,[7,6,5,5])],
 [(149,[4,4,4,3]),(149,[4,4,4,4]),(143,[4,4,4]),(85,[2,3]),(131,[3,3,4]),(227,[]),(259,[4,4,2,3]),(243,[3,1,4,3]),(242,[4,4,5,3,4]),(259,[4,4,2,4]),(243,[3,1,4,4]),(242,[4,4,5,3,5]),(41,[3,4]),(251,[5,4,2]),(260,[5,1,5]),(150,[5,4,5]),(257,[5,6,6,4,5]),(257,[5,6,6,4,6]),(261,[6,4,4,4,5]),(244,[6,4,4,5,5,6]),(262,[5,5,5,5,6,6]),(263,[4,4,7,6,6])],
 [(112,[4,3,2]),(112,[4,3,3]),(54,[4,4,4]),(100,[4,3,4]),(73,[3,3,4]),(227,[5,3,3,3]),(254,[5,1,4,3]),(212,[3,5,5,3,4]),(264,[4,4,5,3,4]),(254,[5,1,4,4]),(212,[3,5,5,3,5]),(264,[4,4,5,3,5]),(218,[5,1,5,5]),(260,[5,4]),(265,[5,1,5]),(114,[4,5,5,3]),(257,[3,4,5,6,5,6]),(257,[2,4,5,6,5,6]),(266,[5,6,5,5,5,6]),(221,[4,4,4,6,5,6]),(262,[5,4,4,4,6]),(263,[6,7,4])],
 [(214,[5,4,4,6,4,5]),(214,[6,5,3,6,4,5]),(214,[6,5,3,6,4,6]),(214,[5,4,4,6,4,6]),(248,[6,5,3,6,4]),(248,[5,4,4,6,4]),(256,[6,6,3,4]),(256,[6,6,3,5]),(228,[6,4,4,5,5]),(266,[6,1,4,4,6,5]),(244,[5,4,4,3,6,5]),(228,[4,2,4,4]),(256,[5,6,4,6]),(244,[6,5,3,3,6,5]),(266,[5,1,5,3,6,5]),(256,[5,6,5,6]),(244,[6,5,3,3,6,6]),(266,[5,1,5,3,6,6]),(266,[6,1,4,4,6,6]),(244,[5,4,4,3,6,6]),(252,[5,6]),(222,[4,5,4,5,7,7,7]),(258,[4,4,7,4,7,6]),(258,[5,3,6,4,7,6]),(258,[5,3,6,4,7,7]),(258,[4,4,7,4,7,7]),(263,[4,4,5,5,7,6,7]),(263,[5,3,5,5,6,6,7]),(267,[4,4,8,8,6])],
 [(20,[1]),(20,[2]),(15,[3]),(15,[2,2]),(20,[1,3]),(20,[2,3]),(21,[4,4,4,4]),(21,[3,4,3,4]),(21,[2,4,3,4]),(21,[1,3,3,4]),(24,[5,5,5,5])],
 [(54,[4,4,2]),(54,[4,3,3]),(54,[4,2,3]),(54,[4,4]),(268,[4]),(269,[5,1,2,3]),(269,[5,1,2,4]),(270,[4]),(271,[5,1,2]),(270,[3,3]),(269,[5,1,3,5]),(271,[4,5,2,4]),(269,[5,1,4,5]),(271,[4,5,2,5]),(271,[3,3,5,3,5]),(55,[]),(272,[5,5,5,6,5,6]),(272,[4,5,4,6,5,6]),(272,[3,5,4,6,5,6]),(272,[2,4,4,6,5,6]),(273,[5,5,5,5,5,6]),(274,[6,6,6,6,7,7])],
 [(196,[5,5,6,3,4]),(196,[5,5,6,3,5]),(185,[6,4,2]),(275,[6,1,5]),(275,[6,1,6]),(276,[6,1]),(185,[6,3,3]),(196,[5,5,6,4,6]),(275,[3,6,3,5]),(275,[3,6,3,6]),(276,[3,6,3]),(196,[5,5,6,5,6]),(275,[3,6,4,5]),(275,[3,6,4,6]),(276,[3,6,4]),(275,[2,2,6,4,5]),(275,[2,2,6,4,6]),(276,[2,2,6,4]),(277,[5,5]),(278,[6,5]),(278,[6,6]),(197,[4,6,6,6,6,7,7]),(197,[3,6,6,6,5,7,7]),(197,[2,6,6,6,5,7,7]),(197,[1,6,6,5,5,7,7]),(279,[7,5,5,5,5,6]),(279,[7,5,5,5,5,7]),(280,[4,4,4,4,7]),(201,[6,6,6,6,6,8])],
 [(107,[4,1]),(107,[4,2]),(93,[4,3]),(93,[4,4]),(63,[4]),(161,[5,3,3,3]),(238,[5,1,4,3]),(238,[5,1,5,3]),(281,[4,4,5,3,4]),(238,[5,1,4,4]),(238,[5,1,5,4]),(281,[4,4,5,3,5]),(224,[4,4,2]),(282,[5,1,4]),(282,[5,1,5]),(96,[5,1]),(283,[5,5,6,4,5]),(283,[5,5,6,4,6]),(232,[3,3,6,4,5]),(232,[3,3,6,4,6]),(284,[5,5,5,5,5,6]),(234,[3,7,4])],
 [(285,[3,1]),(285,[2,2]),(285,[1,2]),(285,[3]),(286,[4]),(40,[1,2]),(40,[1,3]),(41,[4,1]),(41,[5,2]),(41,[3,3,2]),(40,[2,4]),(41,[4,5,2,4]),(40,[3,4]),(41,[4,5,2,5]),(41,[3,3,5,3,5]),(287,[]),(42,[6,6,6,6,6,6]),(42,[6,5,6,5,6,6]),(42,[6,4,6,5,6,6]),(42,[6,3,5,5,6,6]),(43,[5,5,5,5,6,6]),(44,[6,6,6,6,6])],
 [(288,[6,6,6,3,4]),(288,[6,6,6,3,5]),(289,[5,5,5,3]),(290,[6,3,3,6,6,5]),(290,[6,3,3,5,6,5]),(291,[5,5,6,3]),(289,[5,5,4,4]),(288,[6,6,6,4,6]),(290,[6,4,2,6,6,5]),(290,[6,4,2,5,6,5]),(291,[3,5,5,6,5]),(288,[6,6,6,5,6]),(290,[6,4,2,6,6,6]),(290,[6,4,2,5,6,6]),(291,[3,5,5,6,6]),(290,[6,3,3,6,6,6]),(290,[6,3,3,5,6,6]),(291,[2,2,5,5,6,6]),(292,[5,5]),(293,[4,6]),(293,[5,6]),(294,[4,7,5,5,7,7,7]),(294,[3,7,5,4,7,7,7]),(294,[2,7,5,4,7,7,7]),(294,[1,7,4,4,7,7,7]),(295,[4,4,4,4,6,6]),(295,[4,4,4,4,5,6]),(296,[4,4,4,4,6,6,7]),(297,[5,5,5,5,7,7])],
 [(298,[6,5,2,4,4]),(298,[7,5,2,5,4]),(299,[7,7,3,6,4]),(299,[7,7,3,7,4]),(298,[5,7,4,6,4,7,6]),(298,[5,6,5,6,4,7,6]),(300,[7,7,8,4,4]),(299,[8,5,4,5,4]),(298,[8,7,2,6,5]),(298,[8,7,2,7,5]),(299,[5,5,8,5,7,5]),(300,[5,5,8,8,6,5]),(298,[6,6,6,6,4,8,7]),(298,[8,8,2,6,6]),(298,[8,8,2,7,6]),(300,[5,5,8,7,7,5]),(299,[5,5,8,6,8,5]),(298,[7,6,6,5,4,8,7]),(300,[7,7,5,5,7,7,6]),(298,[7,3,8,3,8,7]),(298,[6,4,8,3,8,7]),(299,[7,7,5,5,6,8,6]),(298,[7,3,8,3,8,8]),(298,[6,4,8,3,8,8]),(299,[7,7,5,5,7,8,6]),(299,[5,5,8,7,8,5]),(298,[7,6,6,5,4,8,8]),(298,[6,6,6,6,4,8,8]),(301,[9,7,7,9,9,9,9,9,9]),(301,[8,8,6,9,9,9,8,9,9]),(301,[7,8,5,9,9,9,8,9,9]),(301,[6,9,4,9,9,8,8,9,9]),(301,[5,9,4,9,9,8,8,9,9]),(301,[4,8,5,9,8,8,8,9,9]),(301,[3,7,5,9,8,8,8,9,9]),(301,[2,6,6,8,8,8,8,9,9]),(302,[10,10,10,10,10,10,10,10,10])]]
end

/-- for each value a matrix with that permanent, thirteen bits a row -/
noncomputable def wits : List Nat := [639641139140744226722612093709895237600884562944,
  639529649037843108649184100172753988237737860096,
  639529670799636011092858963424130847482562223104,
  639652324914009915242277543967663842803566255104,
  639685735197423354441903099573261253923580156928,
  639551936155298901806820208949644028701963197440,
  639641215374795003312345766386109471990470417408,
  639563086524573961294201961129842944716224601088,
  639618933674774831038741165918480097783995964416,
  639551971551808526123065150361231240032793140224,
  639529629962425624360139591637210410636250455040,
  639551930707626061430751099492446496733972667392,
  639529649026214351139434861313355902460385827840,
  639485033927513538275678665699399566041085385728,
  639529646295978749757589178709343084237815815168,
  639485047526510990556698851496065303484322290688,
  639551949763440069421209750206599081373835729920,
  639529654466409918901503392185015323849666862080,
  639485066586976201108952728471333007764272192512,
  639529670796806857728177123783911453258135116800,
  639551976989348761141956979005354331078628744192,
  639551936150812189255178905168449852808059952128,
  639485069304587259927703033273755773158043950080,
  639551968827057937231283310241689919027624811520,
  639485052990966713192276950982341818313466715136,
  639529638137841398205854240606105266722218974208,
  639529638137178609748692641944711405347673218048,
  639551956571574762037995960933412676243160046592,
  639551936154635017718254475094110672046390254592,
  639485044814553978002855599496788151464397642752,
  639551949763436175416293387425710976789628591104,
  639529670799964991147727655859958513664893393920,
  639551936152141660837915629488539886644510071808,
  639485033920202784566341294010753400053591710720,
  639551955212606262947491653909093011495076240384,
  639529676243484480686146713466413361640228527104,
  639551955208618822408362041373969806353670085632,
  639529638131861697765480436409656121696947543040,
  639529649026212566356697467540447042926542855168,
  639529649021893021563566880733554993419230649344,
  639529638129868018031169361187254919726144429056,
  639551947043837480674457917182239082461236567040,
  639485069313887474838294692283863664413716257792,
  639563105583875265642437719484829477084078283776,
  639485069318539123756571693619285716328349965312,
  639485028475683940315230622817191408588128525312,
  639529649021560065586934440265400315108548156416,
  639529670796973660289429295539948083000868084736,
  639529670794981238188181915272936373586034170880,
  639485044809237552242891264097452141950386838528,
  639529649021562053154153816163906611515842632704,
  639485028475352890657241407129458143891963255808,
  639485044814222969078365789398095714210111560704,
  639563097416267752889739163439157071626064894976,
  639563097413279545492777778955055234620361546752,
  639551949766093900943898241028753718531281918976,
  639485047531164992264382968931716302769901018112,
  639551936155463635428747617204892977480891112448,
  639485047528504589637130988837621867139003587584,
  639529629966079541188388821429959514737342422016,
  639485085649436227081379717094139664650679098368,
  639485033924521477210897198157356595266732432384,
  639551936160782819002090810089902220558077008896,
  639485044813555961171532593140503547128265579520,
  639529649021559781761957846621706827361276664832,
  639485036638805044623519374446083870489910975488,
  639485052972358494549484156302284042488661416960,
  639529635410265388689957873183998161329848327168,
  639529638137841276555940698267173984410523409408,
  639529638127872715624682892570926292540575456256,
  639551936160783062381095246983749696689677540352,
  639529638129201294880410509914962071213513382912,
  639485052975680550497740381034706919912141495296,
  639529646298636719213973249819162216148399823872,
  639529649018902461941881563134290135325974993920,
  639485044806246789371236790558368595778069339136,
  639529649016909755406554816209272936442720427008,
  639551947041177442605353701845588262403730054144,
  639551947049816167147777492499768103955033234432,
  639485028473024023990149990064040328864966122496,
  639551947041840921026079889032797023199243017216,
  639485047526511396086117557355647613431032323072,
  639485028476679887587978371402491555273540377600,
  639485036637475005578955240017439618870229867520,
  639485044804252339370714992448707932790628293632,
  639529629961095422823501849673241421538572377088,
  639529649020896262895359878943556248582557277184,
  639485033917542462474110295833860443923585965056,
  639529649016907808295254635168678354083387546624,
  639485036639469658750140659110528700268295494656,
  639529654466078747544052767819465903050099530752,
  639551936154799224413378510722615145524461837312,
  639529649022889009520058289116756433453512137728,
  639485044805581566861442157163227072907211447296,
  639529635405613658790435681387055623029387172864,
  639529668076707593454033527464483590287405358080,
  639551947041840920907169934790610736549694807040,
  639485047528505400378656833910811570236202949632,
  639551930706294440145303724792608274028483845120,
  639485033921530146421918658500716104525067328512,
  639529638129201456961423958710376961130845182976,
  639485036638805044752315901021127856001569004544,
  639529638129202511943886999453165326989994761216,
  639485028473024348201626835429080037911760477184,
  639551947041176793568304406349655856003973913600,
  639485052971028617546283155873193192973412604928,
  639551947044499376779878205932416600030201256960,
  639485033921530795379759127212524602867878730752,
  639485033916546515052768626075127522710257671168,
  639551947039847078873926836759789112823849688064,
  639529668077375046939693663005693509489741798400,
  639485047527840137185191080394983049310857337856,
  639485069308569913976419397992849805656010529792,
  639529638129866719956877365665852460466475899904,
  639529638129202511904214877947028559172630223872,
  639485036638803908788757591966287422704188398592,
  639551947041842056682508162778845258269207829504,
  639485036641462932796754414664658173403817057280,
  639485069308569589299392507287012651164177013760,
  639485044809237552480595092684633039252255415296,
  639485052972357845512357496636149058094336318464,
  639529646295978911982231511303342071800752249856,
  639529646295978263024366865254868773413347924992,
  639485033917542462493985018599450425688353414144,
  639529635405613780494833082536268363775841672192,
  639529635405612806939201121472299790011262311424,
  639529649022889009599315469396500624162678643712,
  639485033917542462355403448212053075703166409728,
  639529646295978263182876379479702257361997536256,
  639485033916545541497151181565150477518777621504,
  639551936150811661922381955654877811907621821440,
  639485033917543111531092342537606778546957589504,
  639551936152142106922193233229945467829135350784,
  639485033919868043440442082419879524451947125760,
  639529649016907483776700976743681797368697592832,
  639485033917543435910948374883600488503445560320,
  639529635405612806780720630913887353802453949440,
  639485033917542462592971869435321404008611978240,
  639551947041176631685337177646205218378758495232,
  639529649022889983154937749602550861082637900800,
  639529649018237685209304625307977906972809763840,
  639529649018236711614044075880500271745582767104,
  639529654462755555904715636774065754575623691264,
  639485036637475005717604531497493169260604693504,
  639563086524241694652109486272061223339724643328,
  639529635409600490926584883312699715645662567424,
  639551947044499376849195561512267916303205932032,
  639485033921530795498591693678729262753474681856,
  639485044808239374014042760475673266183716477952,
  639529654465415310128920145308433423985125891072,
  639485044808904921002718969757844937967178619904,
  639551947041176793647508391528407752159155723264,
  639485036637475005420498916164314135845599714304,
  639485052975017112948951326544973826748212845568,
  639529638129202105998618315270787268025809640448,
  639485033917543111808342550171523640221522467840,
  639551930707623262631487828316100788918270565376,
  639529635405613780336376757503416233169820589056,
  639551947043835087350107771063967668153842932736,
  639529629962424732008380142518759244993728093184,
  639529646294648548171508781494467119180083633152,
  639485028475682479942105735828475512089883974656,
  639529638129201538110941946541593184777736821760,
  639485028475682479783649427327076887037212630016,
  639551930710281150576997518379915267259775327232,
  639551936156793350162719943536795396001476123648,
  639551930706293466589604085137281598742092323840,
  639485033921531119898312771473305069836828679168,
  639485044808904109429007228863498579453230980096,
  639551947039847078873926836760941893590968179712,
  639485052971028617684966284293147733976336571392,
  639529638129201538269359593027443916462148819968,
  639485036643456531441130603479572926373279308800,
  639551947041177442843057522758779967268345355264,
  639551930707623262631579724386689209912436726784,
  639485033920201567383964534032123598823363714048,
  639551947041841245445545156307752730283141504000,
  639485047528504751064241280392939068021503171584,
  639529638129201294880444346850539254391609760768,
  639485033917543436287282129112005685656888024064,
  639485036638804476864658897538018627072817110016,
  639529638131859750872067366605720325527674297344,
  639551936150811540356670099600701671949369089024,
  639485033917542462493951176944101536507210243072,
  639485033917542462493989854302728883895789427712,
  639485036638804476864586339559330478574224284672,
  639485033921531119977531285013117764256170777600,
  639485033916546190534272996084859586269648264192,
  639551930710281475214335385059182133354891844608,
  639485033917543436049607308254556239444689558528,
  639485033916546515052758958208328066164800363520,
  639485044808239049297350999459449538539954379776,
  639551947039847403590512213481883597019728059392,
  639485044808239374093241925296819175473295662080,
  639485033921530795498591693679882676684697115648,
  639485036638805126060169324252120781688682847232,
  639485033917542462355287385436321182801473838080,
  639529629962425381283196127791716667199630351360,
  639551930710282611148115419151834785411638500352,
  639485033917543111531043985504822052659665050624,
  639551930707623262631579719666051546375501388800,
  639485033917542462493951176944677786118946561024,
  639485033920201567502787434988388447527848909824,
  639485036642127465942287666270060067414851197952,
  639485047526510746811287077370220810415424674816,
  639485033917543436208121666444792899907966999552,
  639551936152141782562086223699941304437825346560,
  639485036643457180478237928595149732458577009664,
  639485033917542462493951176944677927096953084928,
  639485033916545541497112490040288161131143371776,
  639485033917542462652446179331257559151596805120,
  639551936152806639651768977940370774923216428032,
  639485033917543111768709127872165068434072148992,
  639485033917542462493951176944678489806363171840,
  639485047531163856211828369067432574216935840768,
  639485033917543436208102318909312582971526487040,
  639551936152805503975514311311513133553763228672,
  639551930707623262790002184142271411655551228928,
  639485033917542462652460686442246067570260057088,
  639551936152806639889540508139581756555804023808,
  639563097411948208205598070848938161366403914752,
  639485028473024023792045737394178718484039474176,
  639529638129865908719880483297931290702755404800,
  639485036638804477102304681745998383855911836672,
  639485033917542462355268034354742548293891398656,
  639529649016907808057570148806765262782255340544,
  639529638132524040054213514027941081891240680448,
  639485033917542462493951191113218386514126314496,
  639551930707623262492850635532634789702403103744,
  639529638127872066666781987602877538109312998400,
  639485028472027589850302253466810815689191857152,
  639485033920201567383945187677234902518435159040,
  639485047528505724699140088412484923220601871360,
  639529638129865908719880483297931501637189245952,
  639485028473024023792045737396196541965631757312,
  639685781469844378591981453950804448499126508544,
  639485033917542462652407498429126741444435909632,
  639485033917542462652392993679897372640944331776,
  639485047531163207174653355910144033094732094464,
  639551930707623262631521673512647586969662004224,
  639529638129202105998618315270787971885075274752,
  639485033917542462731674348930224753712016923648,
  639485033917542462493989862566869947442708618240,
  639485033921530795498591693676423912188060638208,
  639551938877057916322629407448112213677433691136,
  639485052975017437348633726980056962047349365760,
  639563097413278247418505136883763645976431041536,
  639485036638804476864620197748437660614935976960,
  639563081077730631168507603646254200432711703552,
  639485033920201567383945182952850314520405482496,
  639485033917542462355287385432862418304849943552,
  639551930710282611148144438095890124784730643456,
  639485028477677863438459366807436343142397254656,
  639485033917542462493951176942660947473355250688,
  639529639492491366440522043037407084997030976512,
  639529629961094935966462536431060463241056492544,
  639485028473024023792045737396197104967116397568,
  639529654461425678931249355730557510910549695488,
  639563086524242343926881962019121827425969773568,
  639485033917542462494009205381137195715591674880,
  639485033921530430266666014972004528376694971392,
  639485028473024023920776990830265852904354094080,
  639551951123069612349690809896339755391076277248,
  639485033920200918426099886802769745569063640064,
  639529649021559741008935490291451678264689433600,
  639485033917542462355287385432862418304862526464,
  639485033917542462493951176944966227601330805760,
  639485028475682479783601053766009330592007592960,
  639485033917542462493917323477936313080693660672,
  639551947043834965883467362907547001300952554496,
  639563086524241694652090135190483010700972137472,
  639485033917542462493951176940642561110524828672,
  639485036642127465863088513257135223163347540992,
  639485044806245653576120534982376783328158161920,
  639485033919869179255418572541380034447903038464,
  639485044806577635997087144392835655356274187264,
  639485036637475654497205798906977325493929384960,
  639529629962424732008380146060534670113112071168,
  639551947041177442724195945618713869627523341312,
  639551936150312876826180817826156547940137573376,
  639485033917542462592986378904610463201336761344,
  639485052971029753480082532789047812424816663552,
  639485052975015977252836418285616470738184707072,
  639529638131860399909174688181541008045221354496,
  639485033920201892021399125988256506211488242688,
  639485033917543111471637363650309578090684095488,
  639485069308569589299431183467641677319155751936,
  639485052972358656957381494799167056812038953984,
  639485047531163207174634029629347621541886565376,
  639485028475682479704372908962636916392695176192,
  639551930710282286629573857066855350784439098368,
  639485052972358657115750772450640240364945939456,
  639551930707623262631521681778806755730835643392,
  639529635410597898542783243425095279776450485248,
  639485033917543436049578318831633330818816941056,
  639485033920200918465699452689960419145879133184,
  639551930707623019242606434416698083288585083904,
  639485052971029266860747058750869084839218256896,
  639485028477676889684800540267074547264490839040,
  639485036638804477023062007397514716153211001856,
  639485033917543111669673920013022056745118211072,
  639485033917542462493951176942660384643660913664,
  639485047528504264286410801016701515592521227264,
  639485033916546515211195932163636787701161663488,
  639485033917542462493936678094948249141690506240,
  639485033916545541734782462204782194086450830336,
  639485028477676889684819887803707785825826642944,
  639551947045828929571544337271133477678962711552,
  639529629962424732246103318048097983890836167680,
  639551947045829578410552251328994732237192698880,
  639485036637475005479920052219129450643545136128,
  639485028477676889724361419347734936336746945536,
  639485033920201567383945182952850314675036888064,
  639485028470698848632347820515665644370343762944,
  639485033917542462493917343547993654170453285888,
  639485033917543111689480974803786336643808500736,
  639485033917542462493989854302728602781619330048,
  639485033917542462355287399599961374573107092480,
  639485033917542462493951168682554827786290207744,
  639485033917542462493989870831011292825377577984,
  639551930707623262631560367404169240189121600512,
  639529638133854241962186150664043588817183054848,
  639485033917542462493989862568022869308105300992,
  639485028477676889684761845198131737251192773632,
  639485028477677863458283337116384012090950556672,
  639551947043834641166756280329435847054585764864,
  639563086524241370133638048964996094027951512576,
  639485028477677538642679683982091829916723059712,
  639485028477677538761507431267824625709037394944,
  639551947041840921204290048968329541964982656000,
  639485052972357521439554135435663869365492653056,
  639485028477676889684747352255395317969340865536,
  639551930706293466668812908378765812832378297344,
  639485033917543436049578318828173722197898042368,
  639485028477676889724342093060596894134140148736]
noncomputable def vals : List Nat := List.range' 153 184 ++ extra
noncomputable def D9 : List Ent := D9of L6

/-! ### the computations -/
theorem s1 : stepOK L1 L0 C1 = true := by decide +kernel
theorem s2 : stepOK L2 L1 C2 = true := by decide +kernel
theorem s3 : stepOK L3 L2 C3 = true := by decide +kernel
theorem s4 : stepOK L4 L3 C4 = true := by decide +kernel
theorem s5 : stepOK L5 L4 C5 = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem s6 : stepOK L6 L5 C6 = true := by decide +kernel
theorem p0 : allE (fun e => posB e.c) L0 = true := by decide +kernel
theorem p1 : allE (fun e => posB e.c) L1 = true := by decide +kernel
theorem p2 : allE (fun e => posB e.c) L2 = true := by decide +kernel
theorem p3 : allE (fun e => posB e.c) L3 = true := by decide +kernel
theorem p4 : allE (fun e => posB e.c) L4 = true := by decide +kernel
theorem p5 : allE (fun e => posB e.c) L5 = true := by decide +kernel
theorem p6 : allE invB L6 = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem w1 : allW vals wits = true := by decide +kernel
theorem z : allE (fun _ => false) (dropE 13 D9) = true := by decide +kernel
theorem k0 : chkD 5 (nthE D9 0) = true := by decide +kernel
theorem k1 : chkD 5 (nthE D9 1) = true := by decide +kernel
theorem k2 : chkD 5 (nthE D9 2) = true := by decide +kernel
theorem k3 : chkD 5 (nthE D9 3) = true := by decide +kernel
theorem k4 : chkD 5 (nthE D9 4) = true := by decide +kernel
theorem k5 : chkD 5 (nthE D9 5) = true := by decide +kernel
theorem k6_0 : chkP 0 4 (nthE D9 6) = true := by decide +kernel
theorem k6_4 : chkP 4 4 (nthE D9 6) = true := by decide +kernel
theorem k6_8 : chkP 8 4 (nthE D9 6) = true := by decide +kernel
theorem k6_12 : Prt 12 (nthE D9 6) := Prt_end _ _ (by decide +kernel)
theorem k7 : chkD 5 (nthE D9 7) = true := by decide +kernel
theorem k8_0 : chkP 0 2 (nthE D9 8) = true := by decide +kernel
theorem k8_2 : chkP 2 2 (nthE D9 8) = true := by decide +kernel
theorem k8_4 : chkP 4 2 (nthE D9 8) = true := by decide +kernel
theorem k8_6 : chkP 6 2 (nthE D9 8) = true := by decide +kernel
theorem k8_8 : chkP 8 2 (nthE D9 8) = true := by decide +kernel
theorem k8_10 : chkP 10 2 (nthE D9 8) = true := by decide +kernel
theorem k8_12 : chkP 12 2 (nthE D9 8) = true := by decide +kernel
theorem k8_14 : Prt 14 (nthE D9 8) := Prt_end _ _ (by decide +kernel)
theorem k9 : chkD 5 (nthE D9 9) = true := by decide +kernel
theorem k10 : chkD 5 (nthE D9 10) = true := by decide +kernel
theorem k11 : chkD 5 (nthE D9 11) = true := by decide +kernel
theorem k12 : chkD 5 (nthE D9 12) = true := by decide +kernel

/-! ### conclusion -/
theorem inv9 : (∀ e ∈ D9, Inv 9 e) ∧ ((∀ e ∈ D9, G 4 e) → ∀ e ∈ L6, G 7 e) :=
  D9of_ok L6 fun e he => invB_ok e (allE_ok _ _ p6 e he)
theorem q6 : Prt 0 (nthE D9 6) :=
  (Prt_step 0 4 _ k6_0 (Prt_step 4 4 _ k6_4 (Prt_step 8 4 _ k6_8 k6_12)))
theorem q8 : Prt 0 (nthE D9 8) :=
  (Prt_step 0 2 _ k8_0 (Prt_step 2 2 _ k8_2 (Prt_step 4 2 _ k8_4 (Prt_step 6 2 _ k8_6 (Prt_step 8 2 _ k8_8 (Prt_step 10 2 _ k8_10 (Prt_step 12 2 _ k8_12 k8_14)))))))
theorem all13 (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) :
    ∀ i < 13, P i := by
  intro i hi
  interval_cases i <;> assumption
theorem all9 : ∀ e ∈ D9, G 4 e := by
  intro e he
  have hI := inv9.1 e he
  rcases nth_or_drop D9 13 e he with ⟨i, hi, rfl⟩ | h
  · refine all13 (fun i => Inv 9 (nthE D9 i) → G 4 (nthE D9 i))
      (fun h => chkD_ok 5 _ 9 h k0 4)
      (fun h => chkD_ok 5 _ 9 h k1 4)
      (fun h => chkD_ok 5 _ 9 h k2 4)
      (fun h => chkD_ok 5 _ 9 h k3 4)
      (fun h => chkD_ok 5 _ 9 h k4 4)
      (fun h => chkD_ok 5 _ 9 h k5 4)
      (fun h => Prt_ok _ 9 h q6 3)
      (fun h => chkD_ok 5 _ 9 h k7 4)
      (fun h => Prt_ok _ 9 h q8 3)
      (fun h => chkD_ok 5 _ 9 h k9 4)
      (fun h => chkD_ok 5 _ 9 h k10 4)
      (fun h => chkD_ok 5 _ 9 h k11 4)
      (fun h => chkD_ok 5 _ 9 h k12 4)
      i hi hI
  · exact absurd (allE_ok _ _ z e h) (by simp)
theorem hroot : G 13 ⟨[], 13, 1, Tr.l 1⟩ := by
  have h6 := inv9.2 all9
  have h5 := stepOK_ok 7 L6 L5 C6 s6 (posL_ok _ p5) h6
  have h4 := stepOK_ok 8 L5 L4 C5 s5 (posL_ok _ p4) h5
  have h3 := stepOK_ok 9 L4 L3 C4 s4 (posL_ok _ p3) h4
  have h2 := stepOK_ok 10 L3 L2 C3 s3 (posL_ok _ p2) h3
  have h1 := stepOK_ok 11 L2 L1 C2 s2 (posL_ok _ p1) h2
  exact stepOK_ok 12 L1 L0 C1 s1 (posL_ok _ p0) h1 _ (List.mem_singleton.2 rfl)

theorem extra_iff (x : ℤ) : x ∈ mkS 338 (List.map (fun v : ℕ => (v : ℤ)) extra.tail) ↔ ∃ v ∈ extra, (v : ℤ) = x := by
  rw [mem_mkS, show (338 : ℤ) :: List.map (fun v : ℕ => (v : ℤ)) extra.tail = List.map (fun v : ℕ => (v : ℤ)) extra from rfl,
    List.mem_map]
end G13

set_option maxRecDepth 4000 in
theorem G13.spec_eq : OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one.spectrum13 =
    Set.Icc 153 336 ∪ G13.mkS 338 (List.map (fun v : ℕ => (v : ℤ)) extra.tail) := rfl

theorem OMA.solution : type_of% @OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one.main := by
  rw [G13.spec_eq]
  ext m
  rw [Set.mem_union, G13.extra_iff, Set.mem_Icc]
  constructor
  · rintro ⟨A, h01, hr, hc, rfl⟩
    obtain ⟨v, hv, h⟩ := G13.root_ok G13.hroot A h01 hr hc
    rw [h]
    rcases hv with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨v, h1, rfl⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ G13.vals, (v : ℤ) = m := by
      rcases h with ⟨h1, h2⟩ | ⟨v, h1, h2⟩
      · refine ⟨m.toNat, List.mem_append_left _ (List.mem_range'_1.2 (by omega)), by omega⟩
      · exact ⟨v, List.mem_append_right _ h1, h2⟩
    obtain ⟨rs, h1, h2, h3⟩ := G13.allW_ok _ _ G13.w1 v hv
    exact G13.mat_ok rs v h1 h2 h3
