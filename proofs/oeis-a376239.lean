import OMAStatements.S_oeis_a376239
import Mathlib.Tactic.Ring

open OMA.S_oeis_a376239

-- V lists, in order, the still vacant top positions after reading n letters.
def V (w : Word) : ℕ → ℕ → ℕ
  | 0,c => c
  | n+1,c => V w n (skip (w n) c)

-- A surviving label can move left only when it is on top. A label
-- in the selected column is henceforth strictly below the top.
theorem move {i c s : ℕ} (h : s ≤ c) (a : c = i → s ≠ 0) :
    ∃ d t, t ≤ d ∧ oldCol i d t = c ∧ oldSlot i d t = s ∧ d ≤ c ∧
      (s < c ∨ c = i → d = c ∧ t < d) := by
  by_cases g : i < c ∧ s = c
  · exact ⟨c-1,c-1,by simp [oldCol,oldSlot,skip]; grind⟩
  by_cases e : c = i
  · exact ⟨c,s-1,by simp only [oldCol,oldSlot,skip]; grind⟩
  · exact ⟨c,s,by simp only [oldCol,oldSlot,skip]; grind⟩

-- Order within columns and up to the tops of larger columns.
def before (c s d t : ℕ) := (c=d ∧ s<t) ∨ (c<d ∧ t=d)

structure OK (n : ℕ) (b : Board) : Prop where
  lower : ∀ c s, s≤c → n≤b c s
  cover : ∀ v, n≤v → ∃ c s, s≤c ∧ b c s=v
  inj : ∀ {c s d t}, s≤c → t≤d → b c s=b d t → c=d ∧ s=t
  inc : ∀ {c s d t}, s≤c → t≤d → before c s d t → b c s<b d t

theorem first : OK 0 initial := by
  have lt {c s d : ℕ} (hs : s≤c) (h : c<d) : tri c+s < tri d := by
    induction d,h using Nat.le_induction <;> rw [tri] <;> omega
  constructor
  · intros; omega
  · intro v _
    induction v with
    | zero => exact ⟨0,0,le_rfl,rfl⟩
    | succ n ih =>
      obtain ⟨c,s,hs,rfl⟩ := ih (by omega)
      by_cases e : s=c
      · exact ⟨c+1,0,by omega,by simp [initial,tri,e]⟩
      · exact ⟨c,s+1,by omega,rfl⟩
  · intro c s d t hs ht e
    unfold initial at e
    rcases lt_trichotomy c d with h|h|h
    · have := lt hs h; omega
    · subst d; omega
    · have := lt ht h; omega
  · intro c s d t hs ht e
    unfold initial
    rcases e with ⟨rfl,_⟩|⟨h,_⟩
    · omega
    · have := lt hs h; omega

theorem OK.hit {n b} (h : OK n b) : b (choose b n) 0 = n := by
  obtain ⟨c,s,hs,e⟩ := h.cover n le_rfl
  have z : s = 0 := by
    by_contra p
    have := h.inc (Nat.zero_le c) hs (.inl ⟨rfl,by omega⟩)
    have := h.lower c 0 (by omega)
    omega
  have ex : ∃ i, b i 0=n := ⟨c,z ▸ e⟩
  rw [choose,dif_pos ex]; exact Nat.find_spec ex

theorem ok (n) : OK n (board n) := by
  induction n with
  | zero => exact first
  | succ n h =>
    let i := game n
    have hit : board n i 0 = n := h.hit
    have val {c s} (hs : s≤c) : oldSlot i c s ≤ oldCol i c s := by
      unfold oldCol oldSlot skip; grind
    change OK _ (advance (board n) i)
    constructor
    · intro c s hs
      have l := h.lower _ _ (val hs)
      unfold advance
      by_contra! bad
      have := h.inj (val hs) (Nat.zero_le i) (by omega)
      unfold oldCol oldSlot skip at this; grind
    · intro v hv
      obtain ⟨c,s,hs,e⟩ := h.cover v (by omega)
      obtain ⟨d,t,ht,a,b,_⟩ := move (i:=i) hs (by grind)
      exact ⟨d,t,ht,by rw [advance,a,b,e]⟩
    · intro c s d t hs ht e
      have := h.inj (val hs) (val ht) e
      unfold oldCol oldSlot skip at this; grind
    · intro c s d t hs ht e
      apply h.inc (val hs) (val ht)
      unfold before at *
      unfold oldCol oldSlot skip
      grind

theorem label (n c s : ℕ) (hs : s≤c) :
    game (board n c s) ≤ c ∧ (s<c ∨ c=game n → game (board n c s)=c) := by
  have : board n c s = n + (board n c s - n) := by have := (ok n).lower c s hs; omega
  generalize board n c s - n = k at this
  rw [this]
  induction k generalizing n c s with
  | zero =>
    have e := ((ok n).inj (Nat.zero_le (game n)) hs ((ok n).hit.trans this.symm)).1
    simp [e]
  | succ k ih =>
    have hit : board n (game n) 0 = n := (ok n).hit
    obtain ⟨d,t,ht,a,b,l,h⟩ := move (i:=game n) hs (by grind)
    have e : board (n+1) d t = n+1+k := by
      change board n (oldCol (game n) d t) (oldSlot (game n) d t) = _
      rw [a,b,this]; omega
    rw [show n+k.succ=n+1+k by omega]
    have := ih _ _ _ ht e
    grind

theorem top (n c) : board n c c = kept 1 (V game n c) := by
  induction n generalizing c with
  | zero => simp [board,initial,kept,V,add_comm]
  | succ n ih =>
    change advance (board n) (game n) c c = _
    simp only [advance,oldCol,oldSlot,if_true,ih,V]

def pos (r t : ℕ) := r*t + tri t

theorem atKept {u r : ℕ} (t) (hu : u<r) : kept r (r*t+u) = pos r t+u := by
  rw [kept,Nat.mul_add_div (by omega : 0<r),Nat.div_eq_of_lt hu,Nat.add_zero,pos]; omega

-- The short part of a row is read into the next word. Each selected
-- vacancy gets its current rank as label. Other vacancies can only fall
-- in rank before they are selected.
structure Good (r : ℕ) (w : Word) : Prop where
  small : ∀ t u, u<r → w (pos r t+u) ≤ t
  run : ∀ t j, j<t+1 → w (pos r t+r+j) = t+1
  bound : ∀ n c, r*c≤n → erase r w (V w n c) ≤ c
  fill : ∀ n, erase r w (V w n (w n)) = w n

theorem base : Good 1 game := by
  have cap (n c) : erase 1 game (V game n c) ≤ c := by
    rw [erase,← top]; exact (label n c c le_rfl).1
  constructor
  · intro t u hu
    have h := cap 0 t
    simpa [pos,erase,V,kept,show u=0 by omega] using h
  · intro t j hj
    have e : pos 1 t+1+j = board 0 (t+1) j := by simp [pos,board,initial,tri,add_comm]
    rw [e]
    exact (label 0 (t+1) j hj.le).2 (.inl hj)
  · exact fun n c _ => cap n c
  · intro n
    rw [erase,← top]
    exact (label n _ _ le_rfl).2 (.inr rfl)

variable {r t u : ℕ} {w : Word}

-- While reading the first u letters in row t, high ranks are just shifted.
-- At low ranks the two vacancy lists agree after inserting the deleted blocks.
structure Match (r : ℕ) (w : Word) (t u : ℕ) : Prop where
  high : ∀ x, t≤x → V w (pos r t+u) x = pos r t+u+x ∧
    V (erase r w) (r*t+u) x = r*t+u+x
  low : ∀ x, x<t → V w (pos r t+u) x =
    kept (r+1) (V (erase r w) (r*t+u) x)

theorem Match.incl (m : Match r w t u) (hu : u≤r) (x) (h : x≤t) :
    V w (pos r t+u) x = kept (r+1) (V (erase r w) (r*t+u) x) := by
  rcases h.eq_or_lt with rfl|l
  · obtain ⟨a,b⟩ := m.high x le_rfl
    rw [a,b,show r*x+u+x=(r+1)*x+u by ring,atKept x (by omega)]
    unfold pos; ring
  · exact m.low _ l

theorem Match.more (h : Good r w) (m : Match r w t u) (hu : u<r) :
    Match r w t (u+1) := by
  have g := h.small t u hu
  have e : erase r w (r*t+u) = w (pos r t+u) := by rw [erase,atKept t hu]
  constructor
  · intro x hx
    obtain ⟨a,b⟩ := m.high (x+1) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc (r*t)]
    simp only [V,e,skip,if_neg (by omega : ¬ x<w (pos r t+u))]
    omega
  · intro x hx
    rw [← Nat.add_assoc,← Nat.add_assoc (r*t)]
    simp only [V,e]
    apply m.incl hu.le
    unfold skip; grind

theorem block (h : Good r w) {j : ℕ} (hj : j≤t+1) (x) :
    V w (pos r t+r+j) x =
    V w (pos r t+r) (if x<t+1 then x else x+j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,V,h.run t j (by omega),ih (by omega),skip]
    congr 1; grind

theorem Match.next (h : Good r w) (m : Match r w t r) : Match r w (t+1) 0 := by
  have e : pos r (t+1) = pos r t+r+(t+1) := by unfold pos; rw [tri]; ring
  constructor
  · intro x hx
    simp only [Nat.add_zero,e,block h le_rfl,if_neg (by omega : ¬ x<t+1),Nat.mul_succ]
    exact ⟨(m.high _ (by omega)).1.trans (by omega),(m.high _ (by omega)).2⟩
  · intro x hx
    simp only [Nat.add_zero,e,block h le_rfl,if_pos hx,Nat.mul_succ]
    exact m.incl le_rfl _ (by omega)

theorem aligned (h : Good r w) (t u) (hu : u≤r) : Match r w t u := by
  induction t generalizing u with
  | zero =>
    induction u with
    | zero => constructor <;> simp [pos,V,tri]
    | succ u ih => exact (ih (by omega)).more h hu
  | succ t ih =>
    induction u with
    | zero => exact (ih r le_rfl).next h
    | succ u j => exact (j (by omega)).more h hu

theorem inheritGood (hr : 0<r) (h : Good r w) : Good (r+1) (erase r w) := by
  let v := erase r w
  have decomp (n) : ∃ t u, u<r ∧ n=r*t+u :=
    ⟨n/r,n%r,Nat.mod_lt _ hr,(Nat.div_add_mod n r).symm⟩
  have short (t u) (hu : u<r) : v (r*t+u) = w (pos r t+u) := by
    rw [show v=erase r w from rfl,erase,atKept t hu]
  constructor
  · intro t u hu
    have e : pos (r+1) t+u = pos r t+u+t := by unfold pos; ring
    rw [e,← ((aligned h t u (by omega)).high t le_rfl).1]
    exact h.bound _ _ (by unfold pos; omega)
  · intro t j hj
    have e : V w (pos r t+r+j) (w (pos r t+r+j)) = pos (r+1) t+(r+1)+j := by
      rw [h.run t j hj,block h hj.le,if_neg (by omega : ¬t+1<t+1),
        ((aligned h t r le_rfl).high _ (by omega)).1]
      unfold pos; ring
    rw [← e,h.fill,h.run t j hj]
  · intro n c le
    obtain ⟨t,u,hu,rfl⟩ := decomp n
    rw [Nat.succ_mul] at le
    have e : c ≤ t := by
      by_contra! a
      have b := Nat.mul_le_mul_left r a
      rw [Nat.mul_succ] at b
      omega
    rw [erase,← (aligned h t u hu.le).incl hu.le _ e]
    exact h.bound _ _ (by unfold pos; omega)
  · intro n
    obtain ⟨t,u,hu,rfl⟩ := decomp n
    change erase (r+1) v (V v (r*t+u) (v (r*t+u))) = v (r*t+u)
    rw [erase,short t u hu,← (aligned h t u hu.le).incl hu.le _ (h.small _ _ hu)]
    exact h.fill _

theorem valid (n) : Good (n+1) (layers game n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact inheritGood (by omega) ih

theorem OMA.solution : type_of% @OMA.S_oeis_a376239.main := by
  intro r k hr hk
  obtain ⟨t,rfl⟩ : ∃ t, k=t+2 := ⟨k-2,by omega⟩
  have e : firstOfRun r (t+2) = pos r t+r+1 := by
    simp [firstOfRun,pos]; ring
  have h := valid (r-1)
  rw [show r-1+1=r by omega] at h
  constructor
  · intro u hu
    rw [entry,e,show pos r t+r+1-r+u-1=pos r t+u by omega]
    have := h.small t u hu; omega
  · intro j hj
    rw [entry,e,show pos r t+r+1+j-1=pos r t+r+j by omega,h.run t j (by omega)]
