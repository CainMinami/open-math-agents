import OMAStatements.S_oeis_a092434
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A092434 (OEIS Foundation, CC BY-SA 4.0).
open OMA.S_oeis_a092434 List Finset

abbrev Word (n) := Fin n → Fin 3
abbrev walk (x : ℕ) (v : List ℕ) := v.scanl Nat.dist x
abbrev out (x : ℕ) (v : List ℕ) := v.foldl Nat.dist x

variable {n : ℕ}

-- Appending x creates a new antidiagonal, obtained by scanning
-- the previous one from x. It is allowed exactly when it ends in x.
def D (w : Word n) := List.ofFn fun i : Fin n => entry (extend w) i.val (n-1-i.val)
abbrev add (w : Word n) (x : Fin 3) : Word (n+1) := Fin.snoc w x
def fixed (w : Word n) := ∀ i : Fin n, entry (extend w) i.val 0 = (w i).val
instance (w : Word n) : Decidable (fixed w) := by unfold fixed; infer_instance

theorem prior (w : Word n) (x : Fin 3) {r i : ℕ} (h : i+r<n) :
    entry (extend (add w x)) r i = entry (extend w) r i := by
  induction r generalizing i with
  | zero =>
    simp only [entry,extend,dif_pos (show i<n+1 by omega),dif_pos (show i<n by omega)]
    exact congrArg Fin.val (Fin.snoc_castSucc (α:=fun _ : Fin (n+1) => Fin 3) x w ⟨i,by omega⟩)
  | succ r ih => rw [entry,entry,ih (by omega),ih (by omega)]

theorem diagonal434 (w : Word n) (x : Fin 3) : D (add w x) = walk x.val (D w) := by
  apply List.ext_getElem (by simp [D,walk])
  intro i hi hj
  simp only [D,walk,List.getElem_ofFn,Nat.add_sub_cancel]
  induction i with
  | zero =>
    simp only [Nat.sub_zero,entry,getElem_scanl_zero,extend,dif_pos (Nat.lt_succ_self n)]
    exact congrArg Fin.val (Fin.snoc_last (α:=fun _ : Fin (n+1) => Fin 3) x w)
  | succ i ih =>
    have le : i < n := by simpa [D] using hi
    rw [entry,getElem_succ_scanl,List.getElem_ofFn,← ih (by omega) (by omega),Nat.dist_comm]
    rw [prior w x (i:=n-(i+1)) (r:=i) (by omega), show n-(i+1)+1=n-i by omega,show n-1-i=n-(i+1) by omega]

theorem allowed (w : Word n) (x : Fin 3) :
    fixed (add w x) ↔ fixed w ∧ out x.val (D w) = x.val := by
  have h := congrArg List.getLast? (diagonal434 w x)
  rw [getLast?_scanl,getLast?_eq_getElem?] at h
  simp only [D,length_ofFn,Nat.add_sub_cancel] at h
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn] at h
  simp only [Nat.sub_self,Option.some.injEq] at h
  rw [fixed,Fin.forall_fin_succ']
  simp only [Fin.val_castSucc,Fin.val_last,add,Fin.snoc_castSucc,Fin.snoc_last]
  exact and_congr (forall_congr' fun i => by rw [prior w x (by omega)]) (by rw [h]; rfl)

-- N counts valid continuations, including the empty one.
def N : ℕ → List ℕ → ℕ
  | 0,_ => 1
  | k+1,w => ∑ x : Fin 3, if out x.val w = x.val then N k (walk x.val w) else 0

theorem tally (n k) : (∑ w : Word n, if fixed w then N k (D w) else 0) = N (n+k) [] := by
  induction n generalizing k with
  | zero => simp [D,fixed]
  | succ n ih =>
    rw [Nat.succ_add,← Nat.add_succ,← ih,← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n+1) => Fin 3),
      Fintype.sum_prod_type_right]
    refine sum_congr rfl fun w _ => ?_
    change (∑ x : Fin 3, if fixed (add w x) then N k (D (add w x)) else 0) = _
    by_cases h : fixed w <;> simp [allowed,diagonal434,h,N]

-- Pal d c w builds w by putting matching 0s or ds around centre c.
inductive Pal (d : ℕ) (c : List ℕ) : List ℕ → Prop
  | base : Pal d c c
  | side {x w} : (x=0 ∨ x=d) → Pal d c w → Pal d c (x::(w++[x]))

variable {d : ℕ} {c w : List ℕ}

theorem ends (x y w) :
    out x (y::(w++[y])) = Nat.dist (out (Nat.dist x y) w) y := by simp [out]

theorem sides (x y w) :
    walk x (y::(w++[y])) = x::(walk (Nat.dist x y) w ++ [out x (y::(w++[y]))]) := by
  simp [walk,out,scanl_append]

-- With an empty centre both starting digits return to themselves,
-- and the two new central digits are 0 and d in some order.
theorem evenP (h : Pal d [] w) : out 0 w=0 ∧ out d w=d ∧
    ((Pal d [0] (walk 0 w) ∧ Pal d [d] (walk d w)) ∨
     (Pal d [d] (walk 0 w) ∧ Pal d [0] (walk d w))) := by
  induction h with
  | base => exact ⟨rfl,rfl,.inl ⟨.base,.base⟩⟩
  | side b _ ih =>
    obtain ⟨u,v,p⟩ := ih
    rcases b with rfl|rfl <;> rcases p with ⟨i,j⟩|⟨i,j⟩ <;>
      simp only [sides,ends,Nat.dist_zero_left,Nat.dist_zero_right,Nat.dist_self,u,v,true_and]
    all_goals first
      | exact .inl ⟨.side (.inl rfl) i, .side (.inr rfl) j⟩
      | exact .inl ⟨.side (.inl rfl) j, .side (.inr rfl) i⟩
      | exact .inr ⟨.side (.inl rfl) i, .side (.inr rfl) j⟩
      | exact .inr ⟨.side (.inl rfl) j, .side (.inr rfl) i⟩

theorem goodP (h : Pal d [0] w) : out 0 w=0 ∧ out d w=d ∧
    Pal d [] (walk 0 w) ∧ Pal d [] (walk d w) := by
  induction h with
  | base =>
    simp only [walk,out,scanl_singleton,foldl_cons,foldl_nil,Nat.dist_zero_right,true_and]
    exact ⟨.side (.inl rfl) .base,.side (.inr rfl) .base⟩
  | side b _ ih =>
    obtain ⟨u,v,i,j⟩ := ih
    rcases b with rfl|rfl <;>
      simp only [sides,ends,Nat.dist_zero_left,Nat.dist_zero_right,Nat.dist_self,u,v,true_and]
    · exact ⟨.side (.inl rfl) i,.side (.inr rfl) j⟩
    · exact ⟨.side (.inl rfl) j,.side (.inr rfl) i⟩

theorem badP (h : Pal d [d] w) : out 0 w=d ∧ out d w=0 := by
  induction h with
  | base => simp [out,Nat.dist_zero_left]
  | side b _ ih =>
    rcases b with rfl|rfl <;>
      simp [Nat.dist_zero_left,Nat.dist_zero_right,ih]

-- Once a 1 has appeared, starting at 2 gives the same endpoint as
-- starting at 0. In particular the third choice cannot close.
theorem binary (h : Pal 1 c w) (hc : ∀ a ∈ c, a=0 ∨ a=1) (g : 1 ∈ w) :
    out 2 w = out 0 w ∧ 1 ∈ walk 0 w := by
  have all : ∀ a ∈ w, a=0 ∨ a=1 := by
    clear g
    induction h with
    | base => exact hc
    | side b _ ih => simp only [List.mem_cons,mem_append]; grind
  clear h
  induction w with
  | nil => simp at g
  | cons x w ih =>
    rcases all x (by simp) with rfl|rfl
    · have t := ih (by simpa using g) (fun _ ha => all _ (by simp [ha]))
      simp [out,walk,Nat.dist_zero_right] at t ⊢
      exact t
    · have m : 1 ∈ walk 1 w := by cases w <;> simp [walk]
      exact ⟨rfl,by simpa [walk,Nat.dist_zero_left] using m⟩

-- A 1 against an all-even diagonal creates an all-ones diagonal.
theorem flipP {k} (h : Pal 2 c w) (e : out 1 c = 1) (p : Pal 1 k (walk 1 c)) :
    out 1 w = 1 ∧ Pal 1 k (walk 1 w) := by
  induction h with
  | base => exact ⟨e,p⟩
  | side b _ ih =>
    rcases b with rfl|rfl <;>
      simp only [sides,ends,show Nat.dist 1 2=1 by decide,Nat.dist_zero_right,ih.1,true_and] <;>
      exact .side (.inr rfl) ih.2

theorem has (w) : 1 ∈ walk 1 w := by cases w <;> simp [walk]

theorem step (n w) : N (n+1) w =
    (if out 0 w=0 then N n (walk 0 w) else 0) +
    ((if out 1 w=1 then N n (walk 1 w) else 0) +
     (if out 2 w=2 then N n (walk 2 w) else 0)) := by
  simp [N,Fin.sum_univ_succ]

def B (n : ℕ) := 2^((n+1)/2)
def Black (n) := ∀ {w}, Pal 1 [] w → 1 ∈ w → N n w = B n
def White (n) := ∀ {w}, Pal 2 [] w → 2*N n w = (n+2)*B n

-- A binary odd palindrome closes twice if its centre is zero,
-- and never otherwise. The even alphabet also admits the switch to 1.
theorem blocked (n) (h : Pal 1 [1] w) (g : 1 ∈ w) : N (n+1) w = 0 := by
  obtain ⟨a,b⟩ := badP h
  have e := (binary h (by simp) g).1
  simp [step,a,b,e]

theorem freeB (p : Black n) (h : Pal 1 [0] w) (g : 1 ∈ w) : N (n+1) w = 2*B n := by
  obtain ⟨a,b,i,j⟩ := goodP h
  obtain ⟨e,m⟩ := binary h (by simp) g
  rw [step]
  simp [a,b,e,p i m,p j (has w),two_mul]

theorem freeW (p : Black n) (q : White n) (h : Pal 2 [0] w) : N (n+1) w = (n+3)*B n := by
  obtain ⟨a,b,i,j⟩ := goodP h
  obtain ⟨e,m⟩ := flipP (k:=[]) h rfl (.side (.inr rfl) .base)
  rw [step]
  simp [a,b,e,p m (has w)]
  have := q i
  have := q j
  rw [add_mul] at *
  omega

theorem switchW (p : Black n) (h : Pal 2 [2] w) : N (n+1) w = B n := by
  obtain ⟨a,b⟩ := badP h
  obtain ⟨e,m⟩ := flipP (k:=[]) h rfl (.side (.inr rfl) .base)
  rw [step]
  simp [a,b,e,p m (has w)]

theorem twice (n) : B (n+2) = 2 * B n := by
  unfold B
  rw [show (n+2+1)/2=(n+1)/2+1 by omega,pow_succ']

theorem both (n) : Black n ∧ White n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | one =>
    constructor
    · intro w h g
      obtain ⟨a,b,_⟩ := evenP h
      have e := (binary h (by simp) g).1
      rw [step]
      simp [a,b,e,N,B]
    · intro w h
      obtain ⟨a,b,_⟩ := evenP h
      have e := (flipP (k:=[1]) h rfl .base).1
      rw [step]
      simp [a,b,e,N,B]
  | more n ih _ =>
    constructor
    · intro w h g
      obtain ⟨a,b,t⟩ := evenP h
      obtain ⟨e,m⟩ := binary h (by simp) g
      rw [step,twice]
      rcases t with ⟨i,j⟩|⟨i,j⟩
      · simp [a,b,e,freeB ih.1 i m,blocked n j (has w)]
      · simp [a,b,e,blocked n i m,freeB ih.1 j (has w)]
    · intro w h
      obtain ⟨a,b,t⟩ := evenP h
      obtain ⟨e,m⟩ := flipP (k:=[1]) h rfl .base
      rw [step,twice]
      rcases t with ⟨i,j⟩|⟨i,j⟩
      · simp [a,b,e,blocked n m (has w),freeW ih.1 ih.2 i,switchW ih.1 j]; ring
      · simp [a,b,e,blocked n m (has w),switchW ih.1 i,freeW ih.1 ih.2 j]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a092434.main := by
  intro n hn
  have e : fixedCount n = N n [] := by simpa [N,fixed,fixedCount] using tally n 0
  have h := (both n).2 (w:=[]) .base
  unfold B at h
  rw [show (n+1)/2=(n-1)/2+1 by omega,pow_succ,← mul_assoc] at h
  omega
