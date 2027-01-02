import OMAStatements.S_oeis_a225552
import Mathlib

/-!
Reduction of OEIS A225552. The length is the supremum of the least mate lengths of legal
starts. Two facts determine it for every `n > 24`:

* `H1`, a witness start whose least mate length is exactly
  `2n - 3 + ⌊(n+1)/2⌋ - ⌊n/6⌋`;
* `H2`, every start that is a forced win at all is a forced win within that many moves.

Draws (a rook that cannot be saved, or stalemate) contribute nothing to the supremum.
This file proves the monotonicity of `Win` and the `sSup` comparison. The two bounds are
the remaining chess arguments.
-/

namespace OMA.R_oeis_a225552_R1

open OMA.S_oeis_a225552

/-- Some legal start has least mate length exactly `2n - 3 + ⌊(n+1)/2⌋ - ⌊n/6⌋`. -/
def H1 : Prop := ∀ n : ℕ, 24 < n → ∃ wk q bk,
  Start n wk q bk ∧
  Win n (2 * n - 3 + (n + 1) / 2 - n / 6) wk q bk ∧
  ¬ Win n (2 * n - 3 + (n + 1) / 2 - n / 6 - 1) wk q bk

/-- A forced win from a legal start is always available within that same bound. -/
def H2 : Prop := ∀ n : ℕ, 24 < n → ∀ wk q bk, Start n wk q bk →
  ∀ k, Win n k wk q bk → Win n (2 * n - 3 + (n + 1) / 2 - n / 6) wk q bk

lemma win_mono {n k1 k2 : ℕ} {wk q bk : ℤ × ℤ} (h : k1 ≤ k2) :
    Win n k1 wk q bk → Win n k2 wk q bk := by
  induction k1 generalizing k2 wk q bk with
  | zero => intro hw; exact False.elim hw
  | succ k ih =>
    cases k2 with
    | zero => omega
    | succ k2' =>
      intro ⟨wk', q', hm, hns, hrep⟩
      refine ⟨wk', q', hm, hns, fun b hb => ?_⟩
      obtain ⟨hne, hw⟩ := hrep b hb
      exact ⟨hne, ih (by omega) hw⟩

lemma bound_cast (n : ℕ) (hn : 24 < n) :
    ((2 * n - 3 + (n + 1) / 2 - n / 6 : ℕ) : ℤ) =
      2 * (n : ℤ) - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ) := by
  have h3 : 3 ≤ 2 * n := by omega
  have hdiv : n / 6 ≤ 2 * n - 3 + (n + 1) / 2 := by omega
  rw [Nat.cast_sub hdiv, Nat.cast_add, Nat.cast_sub h3]
  push_cast
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225552.main := by
  intro h1 h2 n hn
  let L : ℕ := 2 * n - 3 + (n + 1) / 2 - n / 6
  have hL : (L : ℤ) = 2 * (n : ℤ) - 3 + (((n + 1) / 2 : ℕ) : ℤ) - ((n / 6 : ℕ) : ℤ) :=
    bound_cast n hn
  obtain ⟨wk0, q0, bk0, hs0, hw0, hnw0⟩ := h1 n hn
  let S : Set ℕ := {k | ∃ wk q bk, Start n wk q bk ∧ IsLeast {j | Win n j wk q bk} k}
  have hmem : L ∈ S := by
    refine ⟨wk0, q0, bk0, hs0, hw0, ?_⟩
    intro j hj
    by_contra hlt
    have hjLe : j ≤ L - 1 := by omega
    exact hnw0 (win_mono hjLe hj)
  have hbdd : ∀ k ∈ S, k ≤ L := by
    rintro k ⟨wk, q, bk, hs, hwk, hmin⟩
    exact hmin (h2 n hn wk q bk hs k hwk)
  have hsup : sSup S = L :=
    le_antisymm (csSup_le ⟨L, hmem⟩ hbdd) (le_csSup ⟨L, hbdd⟩ hmem)
  have ha : a n = L := by
    unfold a
    exact hsup
  rw [ha]
  exact hL

end OMA.R_oeis_a225552_R1
-- Adapted from upstream R1 by @mbilenko03 and proofs by @felayerlatos (lefttosolve2/open-math-agents).
section Bound1
/- A225552.R1.H1: a spectrum of exact winning times.
Independent local proof for the king and rook endgame.
Proof plan: follow the clock until entry, then use a position-local
price certificate and descend to the requested time. No upper claim.
Chess statement: Sudharsan Rajendiran, H1 formulation: mbilenko03.
Submitted by @felayerlatos; AI-assisted Lean proof.
-/
open OMA.S_oeis_a225552
namespace KCentral
abbrev Pt := Int × Int

def Far (w b : Pt) : Prop := w.1+2 ≤ b.1 ∨ b.1+2 ≤ w.1 ∨ w.2+2 ≤ b.2 ∨ b.2+2 ≤ w.2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem farOf {w b : Pt} (e : w≠ b) (a : ¬KAdj w b) : Far w b := by
  simp [KAdj,abs_le,Prod.ext_iff] at e a
  unfold Far; omega

end KCentral
open KCentral (Pt Far)

namespace KQKLab.Rook

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem placed {n : Nat} {w q b W Q : Pt} (st : Start n w q b) (m : WMove n w q b W Q) :
    OnBoard n W ∧ OnBoard n Q ∧ W≠ Q ∧ Q≠ b ∧ Far W b := by
  rcases m with ⟨rfl,o,_,ne,nw,f⟩ | ⟨rfl,o,ne,nb,_⟩
  · exact ⟨o,st.2.1,ne,st.2.2.2.2.1,KCentral.farOf nw f⟩
  · exact ⟨st.1,o,Ne.symm ne,nb,KCentral.farOf st.2.2.2.2.2.1 st.2.2.2.2.2.2.1⟩
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem nextStart {n : Nat} {w q b W Q z : Pt} (st : Start n w q b)
    (m : WMove n w q b W Q) (r : BMove n W Q b z) (ne : z≠ Q) : Start n W Q z := by
  obtain ⟨wo,qo,d,_,_⟩ := placed st m
  obtain ⟨o,_,e,a,p⟩ := r
  exact ⟨wo,qo,o,d,Ne.symm ne,Ne.symm e,by simp [KAdj,abs_le,Prod.ext_iff] at a ⊢; omega,
    p.resolve_left ne⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem mono {n j k : ℕ} {w q b : Pt} (h : Win n j w q b)
    (upto : j≤ k) : Win n k w q b := by
  induction j generalizing k w q b with
  | zero => exact False.elim h
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨W,Q,mv,live,all⟩ := h
      exact ⟨W,Q,mv,live,fun v m=>⟨(all v m).1,ih (all v m).2 (by omega)⟩⟩

end KQKLab.Rook

open OMA.S_oeis_a225552
open KCentral (Pt Far)
namespace KQKLab.Bastion

def origin : Pt := (0,0)
def center (s : ℕ) : Pt := (s,s)
def seed (s : ℕ) : Pt := ((s:ℤ)-1,(s:ℤ)-1)
def Seat (s : ℕ) (b : Pt) :=
  (s:ℤ)≤ b.1 ∧ b.1≤(s:ℤ)+1 ∧ (s:ℤ)≤ b.2 ∧ b.2≤(s:ℤ)+1

def Out (s : ℕ) (w : Pt) :=
  w.1+3<(s:ℤ) ∨ (s:ℤ)+4< w.1 ∨ w.2+3<(s:ℤ) ∨ (s:ℤ)+4< w.2

def Gap (s : ℕ) (w : Pt) :=
  w.1+3≤(s:ℤ) ∨ (s:ℤ)+4≤ w.1 ∨ w.2+3≤(s:ℤ) ∨ (s:ℤ)+4≤ w.2

def Ring (s : ℕ) (w : Pt) := Gap s w ∧ ¬Out s w

def height (w : Pt) := (max w.1 w.2).toNat

def Rail (s : ℕ) (q : Pt) :=
  (q.1+1=(s:ℤ) ∧ (q.2+1<(s:ℤ) ∨ (s:ℤ)+1< q.2)) ∨
  (q.2+1=(s:ℤ) ∧ (q.1+1<(s:ℤ) ∨ (s:ℤ)+1< q.1))

def fee (s : ℕ) (q : Pt) : ℕ :=
  if (q.1+1=(s:ℤ) ∧ (q.2+1<(s:ℤ) ∨ (s:ℤ)+1< q.2)) ∨
     (q.2+1=(s:ℤ) ∧ (q.1+1<(s:ℤ) ∨ (s:ℤ)+1< q.1)) then 1 else 2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem feeBounds (s : ℕ) (q : Pt) : 1≤ fee s q ∧ fee s q≤2 := by
  unfold fee;split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem firstFee {s : ℕ} {q : Pt} (h : Rail s q) : fee s q=1 := by
  exact if_pos h

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem rankOrFile {q b : Pt} {blk : Pt → Prop} (m : Reach blk q b) :
    q.1=b.1 ∨ q.2=b.2 := by
  obtain ⟨d,hd,k,_,e,_⟩:=m
  simp [dirs] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> simp [Prod.ext_iff] at e <;> omega

variable {n s : ℕ} {w q b p u v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem sit (room : s+2≤ n) (a : Seat s p) : OnBoard n p := by
  unfold OnBoard; unfold Seat at a;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem together (b0 : Seat s b) (p0 : Seat s p) (ne : p≠ b) : KAdj b p := by
  unfold Seat at b0 p0
  exact ⟨Ne.symm ne,by rw [abs_le];omega,by rw [abs_le];omega⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem distant (away : Gap s w) (a : Seat s p) : Far w p := by
  unfold Seat at a;unfold Gap at away;unfold Far;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem nextGap (outside : Out s w) (mv : WMove n w q b u p) : Gap s u := by
  unfold Out at outside;unfold Gap
  rcases mv with ⟨_,_,adj,_⟩|⟨rfl,_⟩
  · simp only [KAdj,abs_le] at adj;omega
  · omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem reply (o : OnBoard n v) (adj : KAdj b v) (f : Far w v)
    (safe : v=q ∨ ¬Attacked w q v) : BMove n w q b v := by
  unfold Far at f
  exact ⟨o,adj,by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le];omega,safe⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem waitPair (s : ℕ) (q : Pt) (out : ¬Seat s q) :
    ∃ a c, Seat s a ∧ Seat s c ∧ a≠ c ∧
      (a.1≠ q.1 ∧ a.2≠ q.2) ∧ (c.1≠ q.1 ∧ c.2≠ q.2) := by
  let f (x : ℤ) := if x=s then (s:ℤ)+1 else (s:ℤ)
  have ok (x : ℤ) : (s:ℤ)≤ f x ∧ f x≤(s:ℤ)+1 ∧ f x≠ x := by
    unfold f;split <;> omega
  have x:=ok q.1
  have y:=ok q.2
  unfold Seat at out
  by_cases d : q.1<(s:ℤ) ∨ (s:ℤ)+1< q.1
  · exact ⟨((s:ℤ),f q.2),((s:ℤ)+1,f q.2),by simp [Seat,Prod.ext_iff];omega⟩
  · exact ⟨(f q.1,(s:ℤ)),(f q.1,(s:ℤ)+1),by simp [Seat,Prod.ext_iff];omega⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem waitMove (room : s+2≤ n) (cur : Seat s b) (away : Gap s w) (out : ¬Seat s q) :
    ∃ v, Seat s v ∧ BMove n w q b v := by
  obtain ⟨a,c,sa,sc,ne,ha,hc⟩:=waitPair s q out
  have move (v : Pt) (sv : Seat s v) (free : v.1≠ q.1 ∧ v.2≠ q.2) (neq : v≠ b) :
      Seat s v ∧ BMove n w q b v := by
    refine ⟨sv,reply (sit room sv) (together cur sv neq) (distant away sv) (.inr ?_)⟩
    intro check
    exact (rankOrFile check).elim (fun h=> free.1 h.symm) (fun h=> free.2 h.symm)
  by_cases e : a=b
  · exact ⟨c,move c sc hc (fun h => ne (e.trans h.symm))⟩
  · exact ⟨a,move a sa ha e⟩
end KQKLab.Bastion

namespace KQKLab.Bastion
variable {n s : ℕ} {w q b u p : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem tax (s : ℕ) (m : WMove n w q b u p) :
    height u + fee s p ≤ height w + fee s q + 1 := by
  rcases m with ⟨rfl,_,adj,_⟩|⟨rfl,_⟩
  · simp only [height,KAdj,abs_le] at adj ⊢;omega
  · have h:=feeBounds s q
    have j:=feeBounds s p
    omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem setup (big : 4≤ s) (room : s+2≤ n) :
    Start n origin (seed s) (center s) := by
  have att : ¬Attacked origin (seed s) (center s) := by
    intro yes
    have eq:=rankOrFile yes
    simp only [seed,center] at eq;omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,att⟩ <;>
    simp only [OnBoard,origin,seed,center,KAdj,abs_le,ne_eq,Prod.ext_iff] <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem forced (big : 4≤ s) (room : s+2≤ n)
    (m : WMove n origin (seed s) (center s) u p)
    (safe : ∀ v, BMove n u p (center s) v → v≠ p) :
    u=origin ∧ Rail s p ∧ ¬Seat s p := by
  rcases m with ⟨rfl,_,adj,_⟩|⟨rfl,on,_,nb,reach⟩
  · exfalso
    have seen : OnBoard n (seed s) := by
      simp only [OnBoard,seed];omega
    have adjB : KAdj (center s) (seed s) := by
      simp [KAdj,center,seed,Prod.ext_iff];omega
    have far : Far u (seed s) := by
      simp only [Far,KAdj,origin,seed,abs_le] at adj ⊢;omega
    exact safe _ (reply seen adjB far (.inl rfl)) rfl
  · have axis:=rankOrFile reach
    simp only [seed] at axis
    have gap : ¬KAdj (center s) p := by
      intro att
      have far : Far origin p := by simp only [Far,origin];omega
      exact safe _ (reply on att far (.inl rfl)) rfl
    refine ⟨rfl,?_,?_⟩ <;>
      simp only [KAdj,abs_le,center,Seat,Rail,ne_eq,Prod.ext_iff] at nb gap ⊢ <;> omega

end KQKLab.Bastion

namespace KQKLab.Wall

def K (m y : ℤ) : Pt := (m-2,y)
def R (m t : ℤ) : Pt := (m-1,t)
def Stage (n : ℕ) (m y t : ℤ) (b : Pt) :=
  Start n (K m y) (R m t) b ∧ m≤ b.1

variable {n k : ℕ} {m y t x z : ℤ} {w r u b v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem vertical {f : Pt → Prop} (ne : t≠ z) (free : ∀ j, ¬f (x,j)) :
    Reach f (x,t) (x,z) := by
  rcases (show t< z ∨ z< t by omega) with h|h
  · refine ⟨(0,1),by decide,(z-t).toNat,by omega,?_,?_⟩
    · simp;omega
    · intro j _ _;simpa using free (t+j)
  · refine ⟨(0,-1),by decide,(t-z).toNat,by omega,?_,?_⟩
    · simp;omega
    · intro j _ _;simpa using free (t+ -(j:ℤ))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem inColumn (behind : w.1< m-1) (eq : v.1=m-1) (ne : v≠ R m t) :
    Attacked w (R m t) v := by
  have ty : t≠ v.2 := by simp only [R,ne_eq,Prod.ext_iff] at ne;omega
  have a:=vertical (x:=m-1) (f:=fun p=> p=w) ty (by intro j;simp [Prod.ext_iff];omega)
  rw [show v=(m-1,v.2) by simp [Prod.ext_iff,eq]]
  exact a

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem sameSide (behind : w.1≤ m-2) (fromB : m≤ b.1)
    (reply : BMove n w (R m t) b v) (ne : v≠ R m t) : m≤ v.1 := by
  have minor:=reply.2.1.2.1
  by_contra bad
  exact (reply.2.2.2.2.resolve_left ne) (inColumn (by omega) (by rw [abs_le] at minor;omega) ne)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem waiting (big : 2≤ n) (behind : w.1≤ m-2) (ob : OnBoard n b)
    (fromB : m≤ b.1) (away : 2≤|t-b.2|) :
    ∃ v, BMove n w (R m t) b v := by
  let j:=if b.2=0 then (1:ℤ) else b.2-1
  have facts : 0≤ j ∧ j< n ∧ j≠ b.2 ∧ |b.2-j|≤1 ∧ j≠ t := by
    simp only [OnBoard,abs_eq_max_neg] at ob away
    unfold j;split_ifs <;> rw [abs_le] <;> omega
  refine ⟨(b.1,j),Bastion.reply ⟨ob.1,ob.2.1,facts.1,facts.2.1⟩ ?_ ?_ (.inr ?_)⟩
  · exact ⟨by simp only [ne_eq,Prod.ext_iff];omega,by simp,facts.2.2.2.1⟩
  · unfold Far;simp only;omega
  · intro hit
    have axis:=Bastion.rankOrFile hit
    simp only [R] at axis;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem notCaught (away : 2≤|t-b.2|) (reply : BMove n w (R m t) b v) : v≠ R m t := by
  have dy:=reply.2.1.2.2
  simp only [ne_eq,Prod.ext_iff,R,abs_eq_max_neg] at dy away ⊢;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem guarded (big : 2≤ n) (st : Start n w r b)
    (move : WMove n w r b u (R m t)) (behind : u.1≤ m-2)
    (fromB : m≤ b.1) (away : 2≤|t-b.2|)
    (all : ∀ v, KAdj b v → m≤ v.1 → Start n u (R m t) v → Win n k u (R m t) v) :
    Win n (k+1) w r b := by
  refine ⟨u,R m t,move,.inr (waiting big behind st.2.2.1 fromB away),?_⟩
  intro v reply
  have safe:=notCaught away reply
  exact ⟨safe,all v reply.2.1 (sameSide behind fromB reply safe) (Rook.nextStart st move reply safe)⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem shuffle (st : Start n w (R m t) b) (behind : w.1≤ m-2) (fromB : m≤ b.1)
    (target : 0≤ z ∧ z< n) (ne : z≠ t) : WMove n w (R m t) b w (R m z) := by
  have on:=st.2.1
  refine .inr ⟨rfl,⟨on.1,on.2.1,target⟩,?_,?_,vertical (Ne.symm ne) ?_⟩
  · simp only [R,ne_eq,Prod.ext_iff];omega
  · simp only [R,ne_eq,Prod.ext_iff];omega
  · intro j;simp [Prod.ext_iff];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem remote (big : 9≤ n) (ob : OnBoard n b) (t : ℤ) :
    ∃ z : ℤ, (0≤ z ∧ z< n) ∧ z≠ t ∧ 4≤|z-b.2| := by
  unfold OnBoard at ob
  by_cases up : b.2≤3
  · exact ⟨if t=8 then 7 else 8,by simp only [abs_eq_max_neg];split_ifs <;> omega⟩
  by_cases low : 5≤ b.2
  · exact ⟨if t=0 then 1 else 0,by simp only [abs_eq_max_neg];split_ifs <;> omega⟩
  exact ⟨if t=0 then 8 else 0,by simp only [abs_eq_max_neg];split_ifs <;> omega⟩

end KQKLab.Wall

namespace KQKLab.Wall

variable {n k : ℕ} {m y t : ℤ} {b : Pt}

def Ahead (n : ℕ) (m : ℤ) (k : ℕ) :=
  ∀ y t b, Stage n m y t b → Win n k (K m y) (R m t) b

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem followStep (big : 9≤ n) (next : Ahead n (m+1) k)
    (st : Start n (K m y) (R (m+1) t) b) (fromB : m+1≤ b.1) (gap : 2≤|t-b.2|) :
    Win n (k+1) (K m y) (R (m+1) t) b := by
  have move : WMove n (K m y) (R (m+1) t) b (K (m+1) y) (R (m+1) t) := by
    have a:=st.1;have b0:=st.2.2.1
    refine .inl ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [K,R,OnBoard,KAdj,abs_le,Prod.ext_iff] at a b0 ⊢ <;> omega
  apply guarded (by omega) st move (by simp only [K];omega) fromB gap
  exact fun v _ h yes=> next _ _ _ ⟨yes,h⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem follow (big : 9≤ n) (next : Ahead n (m+1) k)
    (st : Start n (K m y) (R (m+1) t) b) (fromB : m+1≤ b.1) :
    Win n (k+2) (K m y) (R (m+1) t) b := by
  by_cases gap : 2≤|t-b.2|
  · exact Rook.mono (followStep big next st fromB gap) (by omega)
  obtain ⟨z,ok,ne,far⟩:=remote big st.2.2.1 t
  have lo : (K m y).1≤ m+1-2 := by simp only [K];omega
  have move:=shuffle st lo fromB ok ne
  apply guarded (by omega) st move lo fromB (by omega)
  intro v adj h yes
  apply followStep big next yes h
  have bj:=adj.2.2
  simp only [abs_eq_max_neg] at far bj ⊢;omega

abbrev Ready (m y t : ℤ) (b : Pt) := 2≤|t-b.2| ∧ (m< b.1 ∨ y=b.2)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem advance (big : 9≤ n) (next : Ahead n (m+1) k)
    (stage : Stage n m y t b) (can : Ready m y t b) :
    Win n (k+3) (K m y) (R m t) b := by
  obtain ⟨st,right⟩:=stage
  obtain ⟨away,opp⟩:=can
  have mv : WMove n (K m y) (R m t) b (K m y) (R (m+1) t) := by
    have a:=st.2.1
    have ob:=st.2.2.1
    refine .inr ⟨rfl,?_,?_,?_,(1,0),by decide,1,by decide,?_,?_⟩
    · simp only [OnBoard,R] at a ob ⊢;omega
    · simp [R,K,Prod.ext_iff];omega
    · simp only [R,ne_eq,Prod.ext_iff,abs_eq_max_neg] at away ⊢;omega
    · simp [R]
    · intro j _ _;omega
  have behind : (K m y).1< m+1-1 := by simp only [K];omega
  have live : Attacked (K m y) (R (m+1) t) b ∨ ∃ v, BMove n (K m y) (R (m+1) t) b v := by
    by_cases f : m< b.1
    · right
      exact waiting (by omega) (by omega) st.2.2.1 (by omega) away
    · left
      exact inColumn behind (by omega) (by
        simp only [R,ne_eq,Prod.ext_iff,abs_eq_max_neg] at away ⊢;omega)
  refine ⟨K m y,R (m+1) t,mv,live,?_⟩
  intro v reply
  have ne:=notCaught away reply
  have keep : m+1≤ v.1 := by
    have hb : m≤ v.1 := by
      have h:=reply.2.1
      have k0:=reply.2.2.1
      have k1:=reply.2.2.2.1
      simp only [K,KAdj,abs_le,ne_eq,Prod.ext_iff] at h k0 k1
      omega
    by_contra bad
    exact (reply.2.2.2.2.resolve_left ne) (inColumn behind (by omega) ne)
  exact ⟨ne,follow big next (Rook.nextStart st mv reply ne) keep⟩

end KQKLab.Wall

namespace KQKLab.Wall

variable {n : ℕ} {m y t z : ℤ} {b v : Pt}

abbrev Chase (m y : ℤ) (b : Pt) := b.1=m ∧ y≠ b.2
abbrev Walk (y t : ℤ) (b : Pt) := 2≤|y-b.2| ∧ 3≤|t-b.2|
def side (n : ℕ) (y : ℤ) (b : Pt) := if y< b.2 then (n:ℤ)-y else y+1
noncomputable def tax (y t : ℤ) (b : Pt) : ℤ :=
  if Walk y t b then 0 else if |y-b.2|=1 then 1 else 2
noncomputable def cost (n : ℕ) (m y t : ℤ) (b : Pt) : ℤ :=
  if Ready m y t b then 0 else
  if Chase m y b then 3*side n y b+tax y t b else 3*(n:ℤ)+3
def forward (y : ℤ) (b : Pt) := if y< b.2 then y+1 else y-1

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem taxBounds (y t : ℤ) (b : Pt) : 0≤ tax y t b ∧ tax y t b≤2 := by
  unfold tax;split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem sideBounds (sy : 0≤ y ∧ y< n) (b : Pt) : 1≤ side n y b ∧ side n y b≤ n := by
  unfold side;split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bound (sy : 0≤ y ∧ y< n) (m t : ℤ) (b : Pt) :
    cost n m y t b≤3*(n:ℤ)+3 := by
  have u:=sideBounds sy b
  have v:=taxBounds y t b
  unfold cost;split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem positive (sy : 0≤ y ∧ y< n) (notYet : ¬Ready m y t b) :
    0 < cost n m y t b := by
  have u:=sideBounds sy b
  have v:=taxBounds y t b
  unfold cost;rw [if_neg notYet];split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem costChase (n : ℕ) (t : ℤ) (ch : Chase m y b) :
    cost n m y t b=3*side n y b+tax y t b := by
  have no : ¬Ready m y t b := by unfold Chase at ch;unfold Ready;omega
  rw [cost,if_neg no,if_pos ch]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem remains {b v : Pt} {t k : ℤ} (adj : KAdj b v) (d : k≤|t-b.2|) :
    k-1 ≤ |t-v.2| := by
  have u:=adj.2.2
  simp only [abs_eq_max_neg] at d u ⊢;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem walk_smaller (sy : 0≤ y ∧ y< n) (ch : Chase m y b) (go : Walk y t b)
    (adj : KAdj b v) (right : m≤ v.1) :
    cost n m (forward y b) t v < cost n m y t b := by
  have far : 2≤|t-v.2| := remains adj go.2
  rw [costChase n t ch]
  have sidePay:=sideBounds sy b
  have taxPay:=taxBounds y t b
  by_cases a : Ready m (forward y b) t v
  · rw [cost,if_pos a];omega
  have h : Chase m (forward y b) v := by unfold Ready at a;unfold Chase;omega
  have dec : side n (forward y b) v + 1=side n y b := by
    have d:=go.1
    have i:=adj.2.2
    simp only [abs_eq_max_neg,Chase,side,forward] at d i h ⊢
    split_ifs <;> omega
  rw [costChase n t h]
  have newTax:=taxBounds (forward y b) t v
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem pause_smaller (sy : 0≤ y ∧ y< n) (notYet : ¬Ready m y t b)
    (stop : ¬(Chase m y b ∧ Walk y t b)) (away : 4≤|z-b.2|)
    (adj : KAdj b v) (right : m≤ v.1) :
    cost n m y z v < cost n m y t b := by
  have far : 3≤|z-v.2| := remains adj away
  by_cases a : Ready m y z v
  · rw [cost,if_pos a]
    exact positive sy notYet
  have h : Chase m y v := by unfold Ready at a;unfold Chase;omega
  rw [costChase n z h]
  by_cases first : Chase m y b
  · have must:=fun go=> stop ⟨first,go⟩
    have keep : side n y v=side n y b := by
      have j:=adj.2.2
      simp only [Chase,abs_le,side] at h first j ⊢
      split_ifs <;> omega
    have dec : tax y z v < tax y t b := by
      rw [tax,tax,if_neg must]
      simp only [Chase,KAdj,abs_eq_max_neg,ne_eq,Prod.ext_iff,Walk] at h first adj far ⊢
      split_ifs <;> omega
    rw [costChase n t first,keep];omega
  · have f:=taxBounds y z v
    have u:=sideBounds sy v
    rw [cost,if_neg notYet,if_neg first];omega

end KQKLab.Wall

namespace KQKLab.Wall

variable {n k : ℕ} {m y t : ℤ} {b : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem kingWalk (st : Stage n m y t b) (go : Walk y t b) :
    WMove n (K m y) (R m t) b (K m (forward y b)) (R m t) := by
  have r:=st.2
  have ax:=st.1.1
  have ob:=st.1.2.2.1
  have g:=go.1
  simp only [OnBoard,K,abs_eq_max_neg] at ax ob g
  refine .inl ⟨rfl,?_,?_,?_,?_,?_⟩ <;>
    simp [forward,K,R,OnBoard,KAdj,abs_le,Prod.ext_iff] <;> split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem oneFile (big : 9≤ n) (next : Ahead n (m+1) k) (j : ℕ) (st : Stage n m y t b)
    (pay : cost n m y t b ≤ j) : Win n (k+3+j) (K m y) (R m t) b := by
  induction j generalizing y t b with
  | zero =>
    have sy : 0≤ y ∧ y< n := st.1.1.2.2
    have done : Ready m y t b := by
      by_contra blocked
      have bad:=positive sy blocked
      omega
    exact advance big next st done
  | succ j ih =>
    by_cases now : Ready m y t b
    · exact Rook.mono (advance big next st now) (by omega)
    have sy : 0≤ y ∧ y< n := st.1.1.2.2
    have low : (K m y).1≤ m-2 := le_rfl
    by_cases walk : Chase m y b ∧ Walk y t b
    · have mv:=kingWalk st walk.2
      apply guarded (k:=k+3+j) (by omega) st.1 mv le_rfl st.2 (by have h:=walk.2.2;omega)
      intro v adj right legal
      have dec:=walk_smaller sy walk.1 walk.2 adj right
      exact ih ⟨legal,right⟩ (by omega)
    · obtain ⟨z,ok,ne,gap⟩:=remote big st.1.2.2.1 t
      have mv:=shuffle st.1 low st.2 ok ne
      apply guarded (k:=k+3+j) (by omega) st.1 mv low st.2 (by omega)
      intro v adj right legal
      have dec:=pause_smaller sy now walk gap adj right
      exact ih ⟨legal,right⟩ (by omega)

def budget (n : ℕ) := 3*n+6

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem sweep (big : 9≤ n) (h : ℕ) (left : (n:ℤ)≤ m+h) : Ahead n m (h*budget n) := by
  induction h generalizing m with
  | zero =>
    intro y t b st
    have col:=st.2;have bd:=st.1.2.2.1.2.1;omega
  | succ h ih =>
    have more:=ih (m:=m+1) (by omega)
    intro y t b st
    have sy : 0≤ y ∧ y< n := st.1.1.2.2
    have pay:=bound sy m t b
    have win:=oneFile big more (3*n+3) st (by omega)
    apply Rook.mono win
    rw [Nat.succ_mul h (budget n)];unfold budget;omega

open Bastion (origin seed center)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem opening {s : ℕ} (big : 4≤ s) (room : s+2≤ n) :
    WMove n origin (seed s) (center s) origin (R 2 ((s:ℤ)-1)) := by
  refine .inr ⟨rfl,?_,?_,?_,(-1,0),by decide,s-2,by omega,?_,?_⟩
  · simp only [R,OnBoard];omega
  · simp [R,origin,Prod.ext_iff]
  · simp only [R,center,ne_eq,Prod.ext_iff];omega
  · simp [R,seed,Prod.ext_iff];omega
  · intro j _ _ hit
    simp [seed,origin,center,Prod.ext_iff] at hit;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem winnable {s : ℕ} (hn : 9≤ n) (big : 4≤ s) (room : s+2≤ n) :
    Win n ((n-2)*budget n+1) origin (seed s) (center s) := by
  let q:=R 2 ((s:ℤ)-1)
  have st:=Bastion.setup big room
  have mv:=opening big room
  have live : BMove n origin q (center s) ((s:ℤ)+1,(s:ℤ)) := by
    apply Bastion.reply
    · simp [OnBoard];omega
    · simp [KAdj,center,Prod.ext_iff]
    · simp only [Far,origin];omega
    · right
      intro att
      have axis:=Bastion.rankOrFile att
      simp only [q,R] at axis;omega
  refine ⟨origin,q,mv,.inr ⟨_,live⟩,?_⟩
  intro v reply
  have x:=reply.2.1.2.1
  simp only [center,abs_le] at x
  have ne : v≠ q := by simp only [q,R,ne_eq,Prod.ext_iff];omega
  have ok:=Rook.nextStart st mv reply ne
  exact ⟨ne,sweep (m:=2) hn (n-2) (by omega) 0 _ v ⟨ok,by omega⟩⟩

end KQKLab.Wall

namespace KQKLab.Matrix

def stretch (k seed : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => seed ||| ((stretch k seed r) <<< k)

def diff (a b : ℕ) := a ^^^ (a &&& b)
def readAt (a : ℕ) (step : ℤ) : ℕ :=
  if step<0 then a <<< (-step).toNat else a >>> step.toNat

def bit (a : ℕ) (i : ℤ) : Prop := 0 ≤ i ∧ a.testBit i.toNat = true

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bit_or {a b : ℕ} {i : ℤ} : bit (a ||| b) i ↔ bit a i ∨ bit b i := by
  simp [bit];tauto

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bit_and {a b : ℕ} {i : ℤ} : bit (a &&& b) i ↔ bit a i ∧ bit b i := by
  simp [bit];tauto

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bit_diff {a b : ℕ} {i : ℤ} : bit (diff a b) i ↔ bit a i ∧ ¬ bit b i := by
  unfold diff bit
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i.toNat <;> cases b.testBit i.toNat <;> simp

@[simp] theorem bit_empty {i : ℤ} : ¬bit 0 i := by simp [bit]
@[simp] theorem bit_unit {i : ℤ} : bit 1 i ↔ i = 0 := by
  rw [show (1:ℕ)=2^0 by rfl]
  simp only [bit,Nat.testBit_two_pow,decide_eq_true_eq];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bit_lift {a d : ℕ} {i : ℤ} : bit (a <<< d) i ↔ bit a (i-d) := by
  simp only [bit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases small : 0 ≤ i-d
  · rw [show i.toNat-d=(i-d).toNat by omega];simp only [small,show 0≤ i by omega,
      show d≤ i.toNat by omega, true_and]
  · simp only [small,false_and,iff_false];intro h;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bit_read {a : ℕ} {i d : ℤ} (hi : 0 ≤ i) : bit (readAt a d) i ↔ bit a (i+d) := by
  unfold readAt
  split
  · rw [bit_lift,show i-((-d).toNat:ℤ)=i+d by omega]
  · simp only [bit,Nat.testBit_shiftRight,hi,show 0 ≤ i+d by omega,true_and]
    rw [show d.toNat+i.toNat=(i+d).toNat by omega]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bit_stretch {a k r : ℕ} {i : ℤ} :
    bit (stretch k a r) i ↔ ∃ x : ℤ, 0 ≤ x ∧ x < r ∧ bit a (i-(k:ℤ)*x) := by
  induction r generalizing i with
  | zero =>
    simp only [stretch, Nat.cast_zero,iff_false_intro bit_empty, false_iff]
    rintro ⟨x,b,t,_⟩;omega
  | succ r ih =>
    rw [stretch,bit_or,bit_lift,ih]
    constructor
    · rintro (h|⟨x,b,t,y⟩)
      · exact ⟨0,by omega,by omega,by simpa⟩
      refine ⟨x+1,by omega,by omega,?_⟩
      rw [Int.mul_add,Int.mul_one,Int.add_comm,←Int.sub_sub];exact y
    · rintro ⟨x,b,t,y⟩
      by_cases h : x=0
      · subst x;left;simpa using y
      right
      refine ⟨x-1,by omega,by omega,?_⟩
      rw [Int.mul_sub,Int.mul_one,show i-k-((k:ℤ)*x-k)=i-k*x by omega]
      exact y

end KQKLab.Matrix

namespace KQKLab.Pace

def Box (k : ℤ) (p : Pt) := -k≤ p.1 ∧ p.1≤ k ∧ -k≤ p.2 ∧ p.2≤ k
def sub (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
def add (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
def inv (a : Pt) : Pt := (-a.1,-a.2)
def sat (c t : ℤ) := max (-c) (min c t)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem bounds {c : ℤ} (hc : 0≤ c) (t : ℤ) : -c ≤ sat c t ∧ sat c t ≤ c := by
  unfold sat;omega

def kingSteps : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

end KQKLab.Pace

open KQKLab.Matrix
open KQKLab.Pace (Box sub add inv sat bounds)
open KQKLab.Bastion (origin center seed height fee Seat Rail)
namespace KQKLab.Prism

def inner (s : ℕ) (x : ℤ) := (s:ℤ)≤ x ∧ x≤(s:ℤ)+1
def row (s : ℕ) (q : Pt) := inner s q.2 ∧ q.1+1≠(s:ℤ)
def col (s : ℕ) (q : Pt) := inner s q.1 ∧ q.2+1≠(s:ℤ)
def horiz (s : ℕ) (q : Pt) := q.2+1=(s:ℤ) ∧ (q.1+1<(s:ℤ) ∨ (s:ℤ)+1< q.1)
def vert (s : ℕ) (q : Pt) := q.1+1=(s:ℤ) ∧ (q.2+1<(s:ℤ) ∨ (s:ℤ)+1< q.2)
def beat (s : ℕ) (w : Pt) : ℤ := ((s-3-height w)%2:ℕ)
def avoid (s : ℕ) (w q b : Pt) :=
    (row s q → b.1≠(s:ℤ)+beat s w) ∧
    (col s q → b.2≠(s:ℤ)+beat s w)
def ready (s : ℕ) (w q b : Pt) :=
    (row s q → b.1=(s:ℤ)+beat s w) ∧
    (col s q → b.2=(s:ℤ)+beat s w) ∧
    (horiz s q → b.1=(s:ℤ)+1-beat s w) ∧
    (vert s q → b.2=(s:ℤ)+1-beat s w)
def Clear (q v : Pt) := v.1≠ q.1 ∧ v.2≠ q.2

variable {n s : ℕ} {w q b u r v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem tick (s : ℕ) (w : Pt) : beat s w=0 ∨ beat s w=1 := by unfold beat;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem stepPhase (early : height w+3< s) (rh : ready s w q b)
    (m : WMove n w q b u r) (tight : height u+fee s r=height w+fee s q+1) :
    avoid s u r b := by
  rcases m with ⟨rfl,_⟩|⟨rfl,_,_,_,mv⟩
  · have flip : beat s w+beat s u=1 := by unfold beat;omega
    have tw:=tick s w
    exact ⟨fun e=> by have g:=rh.1 e;omega,fun e=> by have g:=rh.2.1 e;omega⟩
  · have axis:=Bastion.rankOrFile mv
    have rail : Rail s q := by
      unfold Rail;unfold fee at tight;split_ifs at tight <;> first | assumption | omega
    have tw:=tick s u
    constructor
    · intro e
      have g:=rh.2.2.1 (by simp only [horiz,Rail,row,inner] at rail e ⊢;omega)
      omega
    · intro e
      have g:=rh.2.2.2 (by simp only [vert,Rail,col,inner] at rail e ⊢;omega)
      omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem onRail (r : Rail s q) (w b : Pt) :
    ∃ v, Seat s v ∧ Clear q v ∧ v≠ b ∧ ready s w q v := by
  let other (j : ℤ) := if j=(s:ℤ) then (s:ℤ)+1 else s
  have alt (j : ℤ) : inner s (other j) ∧ other j≠ j := by
    unfold other inner;split <;> omega
  have tw:=tick s w
  rcases r with g|g
  · have h:=alt b.1
    refine ⟨(other b.1,(s:ℤ)+1-beat s w),?_⟩
    simp only [Seat,Clear,ready,row,col,inner,horiz,vert,ne_eq,Prod.ext_iff] at h ⊢
    repeat' apply And.intro
    all_goals intros; first | trivial | omega
  · have h:=alt b.2
    refine ⟨((s:ℤ)+1-beat s w,other b.2),?_⟩
    simp only [Seat,Clear,ready,row,col,inner,horiz,vert,ne_eq,Prod.ext_iff] at h ⊢
    repeat' apply And.intro
    all_goals intros; first | trivial | omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem paced (w : Pt) (free : ¬Seat s q) (a : avoid s w q b) :
    ∃ v, Seat s v ∧ Clear q v ∧ v≠ b ∧ ready s w q v := by
  by_cases rail : Rail s q
  · exact onRail rail w b
  have tw:=tick s w
  by_cases y : row s q
  · have n:=a.1 y
    refine ⟨((s:ℤ)+beat s w,2*(s:ℤ)+1-q.2),?_⟩
    simp only [Rail,Seat,Clear,ready,row,col,inner,horiz,vert,ne_eq,Prod.ext_iff] at rail free y ⊢
    repeat' apply And.intro
    all_goals intros; first | trivial | omega
  by_cases x : col s q
  · have n:=a.2 x
    refine ⟨(2*(s:ℤ)+1-q.1,(s:ℤ)+beat s w),?_⟩
    simp only [Rail,Seat,Clear,ready,row,col,inner,horiz,vert,ne_eq,Prod.ext_iff] at rail free x ⊢
    repeat' apply And.intro
    all_goals intros; first | trivial | omega
  · obtain ⟨v,c,sv,sc,vc,vq,cq⟩:=Bastion.waitPair s q free
    have any (p : Pt) : ready s w q p :=
      ⟨fun r=>(y r).elim,fun r=>(x r).elim,fun r=>(rail (.inr r)).elim,fun r=>(rail (.inl r)).elim⟩
    by_cases e : v=b
    · exact ⟨c,sc,cq,fun h=> vc (e.trans h.symm),any c⟩
    · exact ⟨v,sv,vq,e,any v⟩

end KQKLab.Prism

namespace KQKLab.Prism

def Door (n s T : ℕ) :=
  ∀ w q b, height w+3=s → ¬Seat s q → Seat s b →
  ∀ loss : ℕ, loss≤1 → (loss=0 → avoid s w q b) →
  ∃ v, Seat s v ∧ Clear q v ∧ v≠ b ∧
    ∀ k, Start n w q v → Win n k w q v → T≤ k+height w+fee s q+loss

variable {n s T k loss : ℕ} {w q b u p v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem seatMove (room : s+2≤ n) (cur : Seat s b) (early : height w+3≤ s)
    (sv : Seat s v) (c : Clear q v) (ne : v≠ b) : BMove n w q b v := by
  have far : Far w v := by
    simp only [height,Seat,Far] at early sv ⊢;omega
  apply Bastion.reply (Bastion.sit room sv) (Bastion.together cur sv ne) far
  right;intro h
  exact (Bastion.rankOrFile h).elim (fun e=> c.1 e.symm) (fun e=> c.2 e.symm)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem chooseWait (room : s+2≤ n) (cur : Seat s b) (early : height w+3≤ s)
    (free : ¬Seat s q) (a : loss=0 → avoid s w q b) :
    ∃ v, Seat s v ∧ BMove n w q b v ∧ (loss=0 → ready s w q v) := by
  by_cases h : loss=0
  · obtain ⟨v,sv,c,d,r⟩:=paced w free (a h)
    exact ⟨v,sv,seatMove room cur early sv c d,fun _=> r⟩
  · have gap : Bastion.Gap s w := by
      simp only [height,Bastion.Gap] at early ⊢;omega
    obtain ⟨v,sv,m⟩:=Bastion.waitMove room cur gap free
    exact ⟨v,sv,m,fun z=>(h z).elim⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem hold (room : s+2≤ n) (door : Door n s T)
    (st : Start n w q b) (cur : Seat s b) (early : height w+3< s)
    (small : loss≤1) (r : loss=0 → ready s w q b) (win : Win n k w q b) :
    T≤ k+height w+fee s q+loss := by
  induction k generalizing w q b loss with
  | zero => exact False.elim win
  | succ k ih =>
    obtain ⟨u,p,m,_,all⟩:=win
    have range : height u+3≤ s := by
      rcases m with ⟨_,_,adj,_⟩|⟨rfl,_⟩
      · simp only [KAdj,height,abs_le] at adj early ⊢;omega
      · omega
    have free : ¬Seat s p := by
      intro sp
      obtain ⟨_,po,_,pb,_⟩:=Rook.placed st m
      have far : Far u p := by simp only [height,Seat,Far] at sp range ⊢;omega
      have eat:=Bastion.reply (q:=p) po (Bastion.together cur sp pb) far (.inl rfl)
      exact (all p eat).1 rfl
    have h:=Bastion.tax s m
    let j:=if height u+fee s p=height w+fee s q+1 then loss else 1
    have hj : j≤1 ∧ height u+fee s p+j≤ height w+fee s q+loss+1 := by
      unfold j;split <;> omega
    have a : j=0 → avoid s u p b := by
      unfold j;split
      · rename_i tight;intro l;exact stepPhase early (r l) m tight
      · omega
    by_cases e : height u+3=s
    · obtain ⟨v,sv,c,d,f⟩:=door u p b e free cur j hj.1 a
      have rb:=seatMove room cur range sv c d
      obtain ⟨ne,g⟩:=all _ rb
      have value:=f k (Rook.nextStart st m rb ne) g
      omega
    · obtain ⟨v,sv,rb,ok⟩:=chooseWait room cur range free a
      obtain ⟨ne,g⟩:=all _ rb
      have value:=ih (Rook.nextStart st m rb ne) sv (by omega) hj.1 ok g
      omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem anchor (big : 4≤ s) (room : s+2≤ n) (door : Door n s T)
    (win : Win n k origin (seed s) (center s)) : T≤ k := by
  cases k with
  | zero => exact False.elim win
  | succ k =>
    obtain ⟨u,p,m,_,all⟩:=win
    obtain ⟨rfl,rail,_⟩:=Bastion.forced big room m (fun v r=>(all v r).1)
    have h : height origin=0 := by decide
    have cur : Seat s (center s) := by simp [Seat,center]
    obtain ⟨v,sv,c,d,r⟩:=onRail rail origin (center s)
    have rb:=seatMove (w:=origin) room cur (by omega) sv c d
    obtain ⟨ne,g⟩:=all _ rb
    have pay:=hold (loss:=0) room door (Rook.nextStart (Bastion.setup big room) m rb ne)
      sv (by omega) (by decide) (fun _=> r) g
    rw [Bastion.firstFee rail,h] at pay
    omega

end KQKLab.Prism

namespace KQKLab.Prism

def index (w r : Pt) := sat 4 r.1 + 4 + 9*(sat 4 r.2 + 4 +
    9*(sat 4 w.1 + 4 + 9*(sat 4 w.2 + 4)))
def Lit (a : ℕ) (w r : Pt) := bit a (index w r)

inductive Axis where
  | rx | ry | wx | wy
open Axis

def cap : Axis → ℤ | rx | ry | wx | wy => 4
def stride : Axis → ℕ | rx => 1 | ry => 9 | wx => 81 | wy => 729
def period : Axis → ℕ | rx => 9 | ry => 81 | wx => 729 | wy => 6561
def levels : Axis → ℕ | rx => 3 | ry => 2 | wx => 1 | wy => 0
def coord (i : Axis) (w r : Pt) : ℤ :=
  match i with | rx => r.1 | ry => r.2 | wx => w.1 | wy => w.2
def change (i : Axis) (w r : Pt) (v : ℤ) : Pt × Pt :=
  match i with
  | rx => (w,(v,r.2)) | ry => (w,(r.1,v))
  | wx => ((v,w.2),r) | wy => ((w.1,v),r)

def ones (k : ℕ) := (2:ℕ)^k-1
def entire := ones 6561
def tile (k a : ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => tile (9*k) (stretch k a 9) j

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_tile {k a j : ℕ} {m : ℤ} :
    bit (tile k a j) m ↔ ∃ i : ℤ, 0≤ i ∧ i<((9^j:ℕ):ℤ) ∧ bit a (m-(k:ℤ)*i) := by
  induction j generalizing k a with
  | zero => simp [tile]
            constructor
            · intro h;exact ⟨0,by simp [h]⟩
            · rintro ⟨i,u,v,l⟩;rw [show i=0 by omega] at l;simpa using l
  | succ j ih =>
    rw [tile,ih,pow_succ,Nat.cast_mul]
    constructor
    · rintro ⟨i,lo,hi,t⟩
      obtain ⟨z,h,l,e⟩:=bit_stretch.mp t
      refine ⟨i*9+z,by omega,by omega,?_⟩
      rw [Int.mul_add,←Int.sub_sub]
      simp only [Nat.cast_ofNat] at e
      rw [Int.mul_comm 9 (k:ℤ),Int.mul_assoc,Int.mul_comm 9 i] at e
      exact e
    rintro ⟨i,lo,hi,t⟩
    refine ⟨i/9,by omega,by omega,bit_stretch.mpr ⟨i%9,by omega,by omega,?_⟩⟩
    have eq : i=(i/9)*9+i%9 := by omega
    conv at t => rhs;rhs;rhs;rw [eq]
    rw [Int.mul_add,←Int.sub_sub] at t
    simp only [Nat.cast_ofNat]
    rw [Int.mul_comm 9 (k:ℤ),Int.mul_assoc,Int.mul_comm 9 (i/9)]
    exact t

def stripe (i : Axis) (v : ℤ) :=
  tile (period i) (ones (stride i)) (levels i) <<< ((v+cap i).toNat * stride i)
variable {a : ℕ} {w r : Pt} {i : Axis} {u : ℤ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem axes (w r : Pt) :
    (-4≤ sat 4 r.1 ∧ sat 4 r.1≤4) ∧ (-4≤ sat 4 r.2 ∧ sat 4 r.2≤4) ∧
    (-4≤ sat 4 w.1 ∧ sat 4 w.1≤4) ∧ (-4≤ sat 4 w.2 ∧ sat 4 w.2≤4) :=
  ⟨bounds (by decide) _,bounds (by decide) _,bounds (by decide) _,bounds (by decide) _⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem indexValid (w r : Pt) : 0≤ index w r ∧ index w r<6561 := by
  have h:=axes w r;unfold index;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_ones {k : ℕ} {j : ℤ} : bit (ones k) j ↔ 0≤ j ∧ j<(k:ℤ) := by
  simp only [bit,ones,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_entire (w r : Pt) : Lit entire w r :=
  lit_ones.mpr (by have v:=indexValid w r;omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_stripe (i : Axis) (v : -cap i ≤ u ∧ u ≤ cap i) :
    Lit (stripe i u) w r ↔ sat (cap i) (coord i w r) = u := by
  have a:=axes w r
  rw [Lit,stripe,bit_lift,lit_tile]
  simp only [lit_ones,Nat.cast_mul,Int.toNat_of_nonneg (show 0≤ u+cap i by omega)]
  cases i <;> simp only [index,coord,cap,stride,period,levels] at v ⊢
  · constructor
    · rintro ⟨t,l,g,e⟩;omega
    · intro eq;exact ⟨sat 4 r.2+4+9*(sat 4 w.1+4+9*(sat 4 w.2+4)),by omega,by omega,by omega⟩
  · constructor
    · rintro ⟨t,l,g,e⟩;omega
    · intro eq;exact ⟨sat 4 w.1+4+9*(sat 4 w.2+4),by omega,by omega,by omega⟩
  · constructor
    · rintro ⟨t,l,g,e⟩;omega
    · intro eq;exact ⟨sat 4 w.2+4,by omega,by omega,by omega⟩
  · constructor
    · rintro ⟨t,l,g,e⟩;omega
    · intro eq;exact ⟨0,by omega,by omega,by omega⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_or {b : ℕ} : Lit (a ||| b) w r ↔ Lit a w r ∨ Lit b w r := bit_or
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_and {b : ℕ} : Lit (a &&& b) w r ↔ Lit a w r ∧ Lit b w r := bit_and
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem lit_diff {b : ℕ} : Lit (diff a b) w r ↔ Lit a w r ∧ ¬Lit b w r := bit_diff

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem relocate (i : Axis) (v u : ℤ)
    (e : sat (cap i) v = sat (cap i) (coord i w r) + u) :
    Lit (readAt a ((stride i:ℤ)*u)) w r ↔
      Lit a (change i w r v).1 (change i w r v).2 := by
  rw [Lit,bit_read (indexValid w r).1,Lit]
  apply Iff.of_eq;apply congrArg (bit a)
  cases i <;> simp only [index,coord,change,cap,stride] at e ⊢ <;> omega

end KQKLab.Prism

namespace KQKLab.Prism

structure Shape where
  a : ℤ
  d : ℤ
  g : ℤ
  p : ℤ

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem Shape.ext {x y : Shape} (a : x.a=y.a) (d : x.d=y.d) (g : x.g=y.g) (p : x.p=y.p) :
    x=y := by cases x;cases y;congr
structure Turn where
  fx : Bool
  fy : Bool
  sw : Bool

def flip (f : Bool) (m j : ℤ) := if f then m-j else j
def exchange (f : Bool) (x y : ℤ) : Pt := if f then (y,x) else (x,y)
def act (t : Turn) (m : ℤ) (b : Pt) :=
  exchange t.sw (flip t.fx m b.1) (flip t.fy m b.2)
def send (t : Turn) (n : ℕ) (b : Pt) := act t ((n:ℤ)-1) b
def rotate (t : Turn) (w : Pt) := act t 0 w

def Canon (n : ℕ) (b : Pt) (z : Shape) :=
  0≤ z.a ∧ 0≤ z.d ∧ 0≤ z.g ∧ 0≤ z.p ∧ z.p≤1 ∧
  b.1=z.a ∧ b.2=z.a+z.d ∧ (n:ℤ)=2*(z.a+z.d+z.g)+1+z.p

def foldA (j : ℤ) := if j<4 then j else 4+(j-4)%6
def key (z : Shape) : Shape := ⟨foldA z.a,min z.d 6,min z.g 7,z.p⟩
def rent (z : Shape) := (11*z.a)/3+z.d
def number (z : Shape) := (((z.a*7+z.d)*8+z.g)*2+z.p).toNat
def decode (i : ℕ) : Shape := ⟨i/112,(i/16)%7,(i/2)%8,i%2⟩
def active (z : Shape) :=
  decide (4≤ z.a ∨ 6≤ z.d ∨ 7≤ z.g ∨ 12≤ z.a+z.d+z.g)
def edge (z : Shape) (v : Pt) :=
  decide (0≤ z.a+v.1 ∧ 0≤ z.a+z.d+v.2)

def realA (x : ℤ) := if x≤4 then x else 5+(x-5)%6
def short (z : Shape) : Shape := ⟨realA z.a,min z.d 8,min z.g 8,z.p⟩
def choicesA (x : ℤ) : List ℤ := if x=4 then [4,10] else [x]
def choicesD (x : ℤ) : List ℤ := if x=6 then [6,7,8] else [x]
def choicesG (x : ℤ) : List ℤ := if x=7 then [7,8] else [x]
def possible (z : Shape) :=
  decide (5≤ z.a ∨ 8≤ z.d ∨ 8≤ z.g ∨ 12≤ z.a+z.d+z.g)
def reps (k : Shape) :=
  ((choicesA k.a).flatMap fun a=>
   (choicesD k.d).flatMap fun d=>
   (choicesG k.g).map fun g=> Shape.mk a d g k.p).filter possible

variable {z : Shape} {n : ℕ} {b v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem numbered (c : Canon n b z) (big : 25≤ n) :
    number (key z)<1120 ∧ decode (number (key z))=key z ∧ active (key z)=true := by
  have bound : 0≤ foldA z.a ∧ foldA z.a≤9 ∧ (foldA z.a=z.a ∨ 4≤ foldA z.a) := by
    unfold Canon at c;unfold foldA;split <;> omega
  unfold Canon at c
  refine ⟨?_,?_,?_⟩
  · simp only [number,key];omega
  · apply Shape.ext <;> simp only [decode,number,key] <;> omega
  · unfold active;apply decide_eq_true;simp only [key];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem known (c : Canon n b z) (big : 25≤ n) :
    short z ∈ reps (key z) := by
  have aa : realA z.a ∈ choicesA (foldA z.a) := by
    unfold choicesA foldA realA
    split_ifs <;> simp <;> omega
  have dd : min z.d 8 ∈ choicesD (min z.d 6) := by
    unfold choicesD;split <;> simp <;> omega
  have gg : min z.g 8 ∈ choicesG (min z.g 7) := by
    unfold choicesG;split <;> simp <;> omega
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,aa,List.mem_flatMap.mpr
    ⟨_,dd,List.mem_map.mpr ⟨_,gg,rfl⟩⟩⟩,?_⟩
  unfold possible;apply decide_eq_true
  simp only [short,realA,Canon] at c ⊢
  split <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem within (c : Canon n b z) (big : 25≤ n) (s : Box 1 v)
    (ok : edge (key z) v=true) : OnBoard n (add b v) := by
  unfold edge at ok
  have ok:=of_decide_eq_true ok
  simp only [Canon,Box,key,foldA,add,OnBoard] at c s ok ⊢
  split at ok <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem rent_small (z : Shape) (small : (key z).a<4 ∧ (key z).d<6) :
    rent (key z)=rent z := by
  simp only [key,foldA,rent] at small ⊢;split_ifs at * <;> omega

end KQKLab.Prism

namespace KQKLab.Prism

def jump (p h v : ℤ) := if h< v then p-1 else v
def incX (z : Shape) (v : Pt) := jump z.p (z.g+z.d) v.1
def incY (z : Shape) (v : Pt) := jump z.p z.g v.2
def lead (d x y : ℤ) := min x (d+y)
def tail (d x y : ℤ) := max x (d+y)-d
def frame (z : Shape) (v : Pt) : Turn :=
  ⟨decide (z.g+z.d< v.1), decide (z.g< v.2), decide (z.d+incY z v< incX z v)⟩
def rebased (z : Shape) (x y : ℤ) : Shape :=
  let l:=lead z.d x y
  let u:=tail z.d x y
  ⟨z.a+l,z.d+u-l,z.g-u,z.p⟩
def child (z : Shape) (v : Pt) := rebased z (incX z v) (incY z v)
def bump (z : Shape) (v : Pt) := rent (child z v) - rent z

variable {z : Shape} {n : ℕ} {b v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem folded_inc {x l : ℤ} (range : -1≤ l ∧ l≤1) :
    foldA (realA x+l)=foldA (x+l) ∧
    (11*(realA x+l))/3-11*(realA x)/3=(11*(x+l))/3-11*x/3 := by
  by_cases small : x≤4
  · simp [realA,small]
  have pay (y : ℤ) : 11*(realA x+y)/3=11*(x+y)/3-22*((x-5)/6) := by
    unfold realA;rw [if_neg small];omega
  constructor
  · unfold foldA realA;split_ifs <;> omega
  · have zero:=pay 0
    rw [Int.add_zero,Int.add_zero] at zero
    rw [pay,zero];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem equal_inc (c : Canon n b z) (s : Box 1 v) :
    incX (short z) v=incX z v ∧ incY (short z) v=incY z v ∧
    -1≤ incX z v ∧ incX z v≤1 ∧ -1≤ incY z v ∧ incY z v≤1 := by
  simp only [Canon,Box,incX,incY,jump,short] at c s ⊢
  repeat' apply And.intro
  all_goals split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem same_frame (c : Canon n b z) (s : Box 1 v) : frame (short z) v=frame z v := by
  obtain ⟨a,d,e⟩:=equal_inc c s
  unfold frame
  rw [a,d]
  simp only [short,Canon,Box] at c s ⊢
  have test (p q : Prop) [Decidable p] [Decidable q] (k : p↔q) : decide p=decide q := by
    by_cases h : p
    · rw [decide_eq_true h,decide_eq_true (k.mp h)]
    · rw [decide_eq_false h,decide_eq_false (mt k.mpr h)]
  congr 1 <;> apply test <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem aligned {x y : ℤ} (c : Canon n b z) (s : -1≤ x ∧ x≤1 ∧ -1≤ y ∧ y≤1) :
    key (rebased (short z) x y)=key (rebased z x y) ∧
    rent (rebased (short z) x y)-rent (short z) = rent (rebased z x y)-rent z := by
  have d:=c.2.1
  have l : lead (min z.d 8) x y=lead z.d x y := by unfold lead;omega
  have u : tail (min z.d 8) x y=tail z.d x y := by unfold tail;omega
  have range : -1≤ lead z.d x y ∧ lead z.d x y≤1 := by unfold lead;omega
  have upper : -1≤ tail z.d x y ∧ tail z.d x y≤1 := by unfold tail;omega
  obtain ⟨eq,cost⟩:=folded_inc (x:=z.a) range
  simp only [rebased,short,rent,key,l,u,eq]
  constructor
  · apply Shape.ext <;> dsimp <;> first | rfl | omega
  · omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem same_price (c : Canon n b z) (s : Box 1 v) :
    key (child (short z) v)=key (child z v) ∧ bump (short z) v=bump z v := by
  obtain ⟨a,d,rg⟩:=equal_inc c s
  simp only [bump,child,a,d]
  exact aligned c rg

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem reflected {p x h j : ℤ} (hp : 0≤ p ∧ p≤1) (lo : 0≤ h)
    (norm : (n:ℤ)=2*(x+h)+1+p) (range : -1≤ j ∧ j≤1) (on : 0≤ x+j) (big : 25≤ n) :
    flip (decide (h< j)) ((n:ℤ)-1) (x+j)=x+jump p h j ∧
    0≤ x+jump p h j ∧ jump p h j≤ h := by
  by_cases e : h< j
  · simp [flip,jump,e];omega
  · simp [flip,jump,e];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem normalize (c : Canon n b z) (big : 25≤ n) (s : Box 1 v)
    (ok : OnBoard n (add b v)) :
    Canon n (send (frame z v) n (add b v)) (child z v) := by
  obtain ⟨a,d,g,pl,ph,x,y,e⟩:=c
  simp only [OnBoard,add,x,y] at ok
  have first:=reflected (x:=z.a) (h:=z.g+z.d) (j:=v.1)
    ⟨pl,ph⟩ (by omega) (by omega) ⟨s.1,s.2.1⟩ ok.1 big
  have second:=reflected (x:=z.a+z.d) (h:=z.g) (j:=v.2)
    ⟨pl,ph⟩ g e s.2.2 ok.2.2.1 big
  by_cases swap : z.d+incY z v< incX z v
  · simp only [Canon,child,rebased,send,act,frame,add,x,y,decide_eq_true swap]
    simp [exchange,incX,incY,first.1,second.1,lead,tail]
    unfold incX incY at swap;omega
  · simp only [Canon,child,rebased,send,act,frame,add,x,y,decide_eq_false swap]
    simp [exchange,incX,incY,first.1,second.1,lead,tail]
    unfold incX incY at swap;omega

end KQKLab.Prism

namespace KQKLab.Prism

def undo (t : Turn) : Turn := if t.sw then ⟨t.fy,t.fx,true⟩ else t
variable {n k : ℕ} {w r b u q v : Pt} {t : Turn}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem reversed (t : Turn) (n : ℕ) (b : Pt) : send (undo t) n (send t n b)=b := by
  rcases t with ⟨_|_,_|_,_|_⟩ <;>
    simp [send,undo,act,exchange,flip]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem onto (t : Turn) (n : ℕ) (b : Pt) : send t n (send (undo t) n b)=b := by
  have e:=reversed (undo t) n b
  rw [show undo (undo t)=t by rcases t with ⟨_|_,_|_,_|_⟩ <;> rfl] at e
  exact e

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem distinct (t : Turn) (n : ℕ) (w r : Pt) : send t n w=send t n r ↔ w=r := by
  constructor
  · intro e;simpa only [reversed] using congrArg (send (undo t) n) e
  · exact congrArg _

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem sideways (t : Turn) (n : ℕ) (w b : Pt) :
    sub (send t n w) (send t n b)=rotate t (sub w b) := by
  rcases t with ⟨_|_,_|_,_|_⟩ <;> simp [sub,send,rotate,act,exchange,flip]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem remains (t : Turn) (o : OnBoard n b) : OnBoard n (send t n b) := by
  rcases t with ⟨_|_,_|_,_|_⟩ <;> simp [OnBoard,send,act,exchange,flip] at o ⊢ <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem near (t : Turn) (n : ℕ) (w b : Pt) : KAdj (send t n w) (send t n b) ↔ KAdj w b := by
  simp only [KAdj,ne_eq,distinct,abs_le]
  rcases t with ⟨_|_,_|_,_|_⟩ <;> simp [send,act,exchange,flip] <;> intros <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem vector (t : Turn) {d : Pt} (h : d∈ dirs) : rotate t d∈ dirs := by
  simp [dirs] at h
  rcases h with rfl|rfl|rfl|rfl <;> rcases t with ⟨_|_,_|_,_|_⟩ <;> decide

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem track (t : Turn) (n : ℕ) (b d : Pt) (j : ℕ) :
    send t n (b.1+j*d.1,b.2+j*d.2) =
      ((send t n b).1+j*(rotate t d).1,(send t n b).2+j*(rotate t d).2) := by
  rcases t with ⟨_|_,_|_,_|_⟩ <;>
    simp [send,act,rotate,flip,exchange,Prod.ext_iff] <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem path (t : Turn) (n : ℕ) {f g : Pt → Prop} (h : Reach f r b)
    (rel : ∀ y, g (send t n y)→f y) : Reach g (send t n r) (send t n b) := by
  obtain ⟨d,m,j,p,rfl,clear⟩:=h
  refine ⟨rotate t d,vector t m,j,p,track t n r d j,?_⟩
  intro i l h
  rw [←track]
  exact fun e=> clear i l h (rel _ e)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem attacks (t : Turn) (n : ℕ) (h : Attacked w r b) :
    Attacked (send t n w) (send t n r) (send t n b) :=
  path t n h (fun x=>(distinct t n x w).mp)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem noAttack (t : Turn) (n : ℕ) (h : ¬Attacked w r b) :
    ¬Attacked (send t n w) (send t n r) (send t n b) := by
  intro e
  exact h (by simpa only [reversed] using attacks (undo t) n e)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem restart (t : Turn) (st : Start n w r b) :
    Start n (send t n w) (send t n r) (send t n b) := by
  obtain ⟨wo,ro,bo,ne,rb,wb,ad,safe⟩:=st
  exact ⟨remains t wo,remains t ro,remains t bo,mt (distinct _ _ _ _).mp ne,
    mt (distinct _ _ _ _).mp rb,mt (distinct _ _ _ _).mp wb,
    mt (near _ _ _ _).mp ad,noAttack t n safe⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem white_turn (t : Turn) (m : WMove n w r b u q) :
    WMove n (send t n w) (send t n r) (send t n b) (send t n u) (send t n q) := by
  rcases m with ⟨rfl,o,k,d,e,f⟩|⟨rfl,o,d,e,h⟩
  · exact .inl ⟨rfl,remains t o,(near _ _ _ _).mpr k,mt (distinct _ _ _ _).mp d,
      mt (distinct _ _ _ _).mp e,mt (near _ _ _ _).mp f⟩
  · exact .inr ⟨rfl,remains t o,mt (distinct _ _ _ _).mp d,mt (distinct _ _ _ _).mp e,
      path t n h (fun _=> Or.imp (distinct _ _ _ _).mp (distinct _ _ _ _).mp)⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem black_turn (t : Turn) (m : BMove n w r b v) :
    BMove n (send t n w) (send t n r) (send t n b) (send t n v) := by
  obtain ⟨o,k,e,f,g⟩:=m
  exact ⟨remains t o,(near _ _ _ _).mpr k,mt (distinct _ _ _ _).mp e,
    mt (near _ _ _ _).mp f,Or.imp (distinct _ _ _ _).mpr (noAttack t n) g⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem rotatedWin (t : Turn) (yes : Win n k w r b) :
    Win n k (send t n w) (send t n r) (send t n b) := by
  induction k generalizing w r b with
  | zero => exact False.elim yes
  | succ k ih =>
    obtain ⟨u,q,m,live,all⟩:=yes
    refine ⟨_,_,white_turn t m,?_,?_⟩
    · rcases live with att|⟨v,mv⟩
      · exact .inl (attacks t n att)
      · exact .inr ⟨_,black_turn t mv⟩
    · intro v mv
      have reply:=black_turn (undo t) mv
      rw [reversed,reversed,reversed] at reply
      obtain ⟨ne,x⟩:=all _ reply
      refine ⟨fun e=> ne ?_,?_⟩
      · rw [e,reversed]
      · simpa only [onto] using ih x

end KQKLab.Prism

namespace KQKLab.Prism

open Axis
variable {w r d : Pt} {a : ℕ} {i : Axis} {z : ℤ}

def pull (i : Axis) (z : ℤ) (a : ℕ) :=
   let lo:=stripe i (-cap i)
   let hi:=stripe i (cap i)
   (diff entire (lo ||| hi) ||| a) &&&
     ((if z>0 then hi else if z<0 then lo else 0) ||| readAt a ((stride i:ℤ)*z))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem cap_ok (i : Axis) : 0< cap i := by cases i <;> decide

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem pulled (i : Axis) (e : -1≤ z ∧ z≤1) (on : Lit (pull i z a) w r) :
    Lit a (change i w r (coord i w r+z)).1 (change i w r (coord i w r+z)).2 := by
  have c:=cap_ok i
  simp only [pull,lit_and,lit_or,lit_diff] at on
  have low:=lit_stripe (w:=w) (r:=r) (u:= -cap i) i (by omega)
  have high:=lit_stripe (w:=w) (r:=r) (u:=cap i) i (by omega)
  by_cases same : sat (cap i) (coord i w r+z)=sat (cap i) (coord i w r)
  · have now : Lit a w r := by
      rcases on.1 with q|q
      · by_cases zero : z=0
        · subst z
          simpa [Lit,readAt,bit_empty] using on.2
        exfalso
        apply q.2
        rw [low,high]
        unfold sat at same ⊢;omega
      · exact q
    apply (relocate (w:=w) (r:=r) (a:=a) i (coord i w r+z) 0 (by simpa using same)).mp
    simpa [readAt] using now
  have mv : sat (cap i) (coord i w r+z)=sat (cap i) (coord i w r)+z := by
    unfold sat at same ⊢;omega
  apply (relocate (w:=w) (r:=r) (a:=a) i _ z mv).mp
  rcases on.2 with bad|ok
  · split_ifs at bad
    · rw [high] at bad;unfold sat at bad same;omega
    · rw [low] at bad;unfold sat at bad same;omega
    · exact (bit_empty bad).elim
  · exact ok

def join {α : Type} (L : List α) (f : α → ℕ) := L.foldr (fun p acc=> f p ||| acc) 0
def meet {α : Type} (L : List α) (f : α → ℕ) := L.foldr (fun p acc=> f p &&& acc) entire

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem from_join {α : Type} {L : List α} {f : α → ℕ} (on : Lit (join L f) w r) :
    ∃ p∈ L, Lit (f p) w r := by
  induction L with
  | nil => exact (bit_empty on).elim
  | cons p L ih =>
    rcases lit_or.mp (show Lit (f p ||| join L f) w r from on) with h|h
    · exact ⟨p,by simp,h⟩
    obtain ⟨q,mem,g⟩:=ih h
    exact ⟨q,by simp [mem],g⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem from_meet {α : Type} {L : List α} {f : α → ℕ} (on : Lit (meet L f) w r)
    {p : α} (hp : p∈ L) : Lit (f p) w r := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    obtain ⟨h,k⟩:=lit_and.mp (show Lit (f q &&& meet L f) w r from on)
    rcases List.mem_cons.mp hp with rfl|e
    · exact h
    · exact ih k e

def seven : List ℤ := [-3,-2,-1,0,1,2,3]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem seven_mem {j : ℤ} : j∈ seven ↔ -3≤ j ∧ j≤3 := by simp [seven];omega

def moveKing (d : Pt) (a : ℕ) := pull wx d.1 (pull wy d.2 a)
def moveBoth (d : Pt) (a : ℕ) := moveKing d (pull rx d.1 (pull ry d.2 a))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem king_ok (step : Box 1 d) (on : Lit (moveKing d a) w r) :
    Lit a (add w d) r := by
  unfold moveKing at on
  have u:=pulled (z:=d.1) (w:=w) (r:=r) (a:=pull wy d.2 a) wx ⟨step.1,step.2.1⟩ on
  simp only [change,coord] at u
  have y:=pulled (z:=d.2) (w:=(w.1+d.1,w.2)) (r:=r) (a:=a) wy step.2.2 u
  simpa only [coord,change,add] using y

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem both_ok (step : Box 1 d) (on : Lit (moveBoth d a) w r) :
    Lit a (add w d) (add r d) := by
  unfold moveBoth at on
  have k:=king_ok (w:=w) (r:=r) (a:=pull rx d.1 (pull ry d.2 a)) step on
  have u:=pulled (z:=d.1) (w:=add w d) (r:=r) (a:=pull ry d.2 a) rx ⟨step.1,step.2.1⟩ k
  simp only [change,coord] at u
  have y:=pulled (z:=d.2) (w:=add w d) (r:=(r.1+d.1,r.2)) (a:=a) ry step.2.2 u
  simpa only [coord,change,add] using y

def ways := KQKLab.Pace.kingSteps
def nine : List Pt := (0,0)::ways

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem ways_ok (e : d ∈ ways) : Box 1 d ∧ d≠(0,0) := by
  simp only [ways,KQKLab.Pace.kingSteps,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Box <;> decide
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem nine_ok (e : d ∈ nine) : Box 1 d := by
  rcases List.mem_cons.mp e with rfl|k
  · unfold Box;decide
  · exact (ways_ok k).1

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem ways_mem (h : Box 1 d) (ne : d≠(0,0)) : d ∈ ways := by
  simp only [ways,KQKLab.Pace.kingSteps,List.mem_cons,List.not_mem_nil,or_false,
    ne_eq,Prod.ext_iff,Box] at h ne ⊢
  omega

def beside (i : Axis) (v : ℤ) :=
  stripe i (v-1) ||| stripe i v ||| stripe i (v+1)
def touchMask (d : Pt) := beside wx d.1 &&& beside wy d.2
def caught (d : Pt) := stripe rx d.1 &&& stripe ry d.2
def openLine (d : Pt) := diff entire (stripe rx d.1 ||| stripe ry d.2)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem nearby {d : Pt} (b : Box 1 d) :
    Lit (touchMask d) w r ↔ ¬Far w d := by
  unfold Box at b
  simp only [touchMask,beside,lit_or,lit_and,
    lit_stripe wx (u:=d.1-1) (by simp only [cap];omega),
    lit_stripe wx (u:=d.1) (by simp only [cap];omega),
    lit_stripe wx (u:=d.1+1) (by simp only [cap];omega),
    lit_stripe wy (u:=d.2-1) (by simp only [cap];omega),
    lit_stripe wy (u:=d.2) (by simp only [cap];omega),
    lit_stripe wy (u:=d.2+1) (by simp only [cap];omega)]
  simp only [coord,cap,sat,Far];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem hit {d : Pt} (b : Box 1 d) :
    Lit (caught d) w r ↔ r=d := by
  unfold Box at b
  rw [caught,lit_and,lit_stripe rx (by simp only [cap];omega),lit_stripe ry (by simp only [cap];omega)]
  simp only [coord,cap,sat,Prod.ext_iff];omega

end KQKLab.Prism

namespace KQKLab.Prism

open Axis
variable {w r b q u : Pt} {n p k : ℕ}

def Between (a b t : ℤ) := (a≤ t ∧ t≤ b) ∨ (b≤ t ∧ t≤ a)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem noCross {f : Pt → Prop} (move : Reach f r q) (stop : f w)
    (lo : w≠ r) (hi : w≠ q) :
    (r.1=q.1 ∧ ¬(w.1=r.1 ∧ Between r.2 q.2 w.2)) ∨
    (r.2=q.2 ∧ ¬(w.2=r.2 ∧ Between r.1 q.1 w.1)) := by
  obtain ⟨d,dirs',j,l,endp,free⟩:=move
  simp only [ne_eq,Prod.ext_iff] at lo hi
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at dirs'
  have no (i : ℤ) (low : 1≤ i) (high : i< j)
      (point : w=(r.1+i*d.1,r.2+i*d.2)) : False := by
    have k:=free i.toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega),←point] at k
    exact k stop
  rcases dirs' with rfl|rfl|rfl|rfl <;>
    simp only [Prod.ext_iff,Int.mul_zero,Int.mul_neg,Int.mul_one,Int.add_zero,Between] at endp no ⊢
  · right;refine ⟨by omega,?_⟩;intro h;exact no (w.1-r.1) (by omega) (by omega) (by omega)
  · right;refine ⟨by omega,?_⟩;intro h;exact no (r.1-w.1) (by omega) (by omega) (by omega)
  · left;refine ⟨by omega,?_⟩;intro h;exact no (w.2-r.2) (by omega) (by omega) (by omega)
  · left;refine ⟨by omega,?_⟩;intro h;exact no (r.2-w.2) (by omega) (by omega) (by omega)

def common (i j : Axis) := join seven fun v=> stripe i v &&& stripe j v
def wall := common wx rx &&& common wy ry
def invalid := touchMask (0,0) ||| caught (0,0) ||| wall

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem eqStripe {i a : Axis} (same : Lit (common i a) w r) :
    coord i w r=coord a w r := by
  unfold common at same
  obtain ⟨t,m,t1⟩:=from_join same
  have e:=seven_mem.mp m
  have c (j : Axis) : cap j=4 := by cases j <;> rfl
  rw [lit_and,lit_stripe i (by rw [c];omega),lit_stripe a (by rw [c];omega),c,c] at t1
  unfold sat at t1;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem blocked (same : Lit wall w r) : w=r := by
  rw [wall,lit_and] at same
  exact Prod.ext (eqStripe same.1) (eqStripe same.2)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem real (far : Far w (0,0)) (nz : r≠(0,0)) (ne : w≠ r) :
    ¬ Lit invalid w r := by
  have z : Box 1 (0,0) := by unfold Box;decide
  rw [invalid,lit_or,lit_or,nearby z,hit z]
  rintro ((g|g)|g)
  · exact g far
  · exact nz g
  · exact ne (blocked g)

def shiftGuard (i : Axis) (z : ℤ) (a : ℕ) :=
  stripe i (4*z) ||| readAt a ((stride i:ℤ)*z)

def scan (i : Axis) (p : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 =>
    let a:=scan i p k
    p &&& (wall ||| (shiftGuard i 1 a &&& shiftGuard i (-1) a))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem follow {i : Axis} {z y : ℤ} (unit : z=1 ∨ z= -1)
    (eq : sat 4 y=sat 4 (coord i w r)+z)
    (ok : Lit (shiftGuard i z p) w r) :
    Lit p (change i w r y).1 (change i w r y).2 := by
  have c : cap i=4 := by cases i <;> rfl
  have byY:=bounds (by decide : (0:ℤ)≤4) y
  rw [shiftGuard,lit_or,lit_stripe i (by rw [c];omega),c] at ok
  rcases ok with bad|yes
  · omega
  · exact (relocate (w:=w) (r:=r) (a:=p) i y z (by rw [c];exact eq)).mp yes

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem reindex {i : Axis} {y : ℤ}
    (eq : sat 4 y=sat 4 (coord i w r)) (on : Lit p w r) :
    Lit p (change i w r y).1 (change i w r y).2 := by
  have c : cap i=4 := by cases i <;> rfl
  apply (relocate (w:=w) (r:=r) (a:=p) i y 0 (by rw [c];simpa using eq)).mp
  simpa [readAt] using on

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem runAxis (i : Axis) (y : ℤ)
    (corridor : ∀ v, Between (coord i w r) y v → (change i w r v).1≠(change i w r v).2)
    (len : |sat 4 y-sat 4 (coord i w r)|≤ k) (on : Lit (scan i p k) w r) :
    Lit p (change i w r y).1 (change i w r y).2 := by
  induction k generalizing w r with
  | zero =>
    exact reindex (by rw [abs_le] at len;omega) on
  | succ k ih =>
    simp only [scan,lit_and,lit_or] at on
    by_cases same : sat 4 y=sat 4 (coord i w r)
    · exact reindex same on.1
    have ne : w≠ r := by
      have g:=corridor _ (show Between (coord i w r) y (coord i w r) by unfold Between;omega)
      cases i <;> simpa [change,coord] using g
    have g:=on.2.resolve_left (fun b=> ne (blocked b))
    have step : ∃ v, Between (coord i w r) y v ∧ |sat 4 y-sat 4 v|≤ k ∧
        Lit (scan i p k) (change i w r v).1 (change i w r v).2 := by
      rw [abs_le] at len
      let u:=coord i w r
      rcases lt_or_gt_of_ne same with small|large
      · refine ⟨sat 4 u-1,?_,?_,follow (.inr rfl) ?_ g.2⟩ <;>
          simp only [u,Between,sat,abs_le] at len small ⊢ <;> omega
      · refine ⟨sat 4 u+1,?_,?_,follow (.inl rfl) ?_ g.1⟩ <;>
          simp only [u,Between,sat,abs_le] at len large ⊢ <;> omega
    obtain ⟨v,inside,len',pass⟩:=step
    have coord' : coord i (change i w r v).1 (change i w r v).2=v := by cases i <;> rfl
    have replace (z) : change i (change i w r v).1 (change i w r v).2 z=change i w r z := by
      cases i <;> rfl
    have c : ∀ z, Between (coord i (change i w r v).1 (change i w r v).2) y z →
        (change i (change i w r v).1 (change i w r v).2 z).1≠
          (change i (change i w r v).1 (change i w r v).2 z).2 := by
      intro z j
      rw [replace]
      apply corridor
      rw [coord'] at j
      unfold Between at inside j ⊢;omega
    have endp:=ih c (by rw [coord'];exact len') pass
    rw [replace] at endp;exact endp

end KQKLab.Prism

namespace KQKLab.Prism

open Axis
variable {w r b q u : Pt} {n p : ℕ}

def preMask (p : ℕ) :=
  meet ways (fun d=> moveKing d p) &&& scan rx p 8 &&& scan ry p 8

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem span (x y : ℤ) : |sat 4 x - sat 4 y|≤(↑(8:ℕ):ℤ) := by
  have f:=bounds (by decide : (0:ℤ)≤4) x
  have g:=bounds (by decide : (0:ℤ)≤4) y
  rw [abs_le];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem legalStep (st : Start n w r b) (m : WMove n w r b u q)
    (t : Lit (preMask p) (sub w b) (sub r b)) :
    Lit p (sub u b) (sub q b) := by
  simp only [preMask,lit_and] at t
  obtain ⟨⟨all,hor⟩,vert⟩:=t
  rcases m with ⟨rfl,_,adj,_⟩|⟨rfl,_,ne,_,mv⟩
  · have d : Box 1 (sub u w) ∧ sub u w≠(0,0) := by
      simp only [KAdj,abs_le,ne_eq,Prod.ext_iff,Box,sub] at adj ⊢;omega
    have k:=from_meet all (ways_mem d.1 d.2)
    have e : add (sub w b) (sub u w)=sub u b := by simp only [add,sub,Prod.ext_iff];omega
    have s:=king_ok (a:=p) (w:=sub w b) (r:=sub q b) d.1 k
    rw [e] at s;exact s
  · rcases noCross mv (.inl rfl) st.2.2.2.1 (Ne.symm ne) with ⟨same,free⟩|⟨same,free⟩
    · have ok:=runAxis (p:=p) (w:=sub u b) (r:=sub r b) ry (q.2-b.2)
        (by simp only [change,coord,sub,Between,ne_eq,Prod.ext_iff] at free ⊢;intro v c;omega)
        (span _ _) vert
      simpa only [change,sub,same] using ok
    · have ok:=runAxis (p:=p) (w:=sub u b) (r:=sub r b) rx (q.1-b.1)
        (by simp only [change,coord,sub,Between,ne_eq,Prod.ext_iff] at free ⊢;intro v c;omega)
        (span _ _) hor
      simpa only [change,sub,same] using ok

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem onBoardLive (far : Far w b) (nz : r≠ b) (ne : w≠ r) :
    ¬Lit invalid (sub w b) (sub r b) := by
  apply real <;> simp only [Far,sub,ne_eq,Prod.ext_iff] at far nz ne ⊢ <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem live (st : Start n w r b) :
    ¬Lit invalid (sub w b) (sub r b) :=
  onBoardLive (KCentral.farOf st.2.2.2.2.2.1 st.2.2.2.2.2.2.1) st.2.2.2.2.1 st.2.2.2.1

end KQKLab.Prism

namespace KQKLab.Prism

open Axis
variable {w r b q u d : Pt} {n a c : ℕ} {f : Pt → ℕ}

def shield (i j : Axis) :=
  stripe i 2 &&& (stripe j 3 ||| stripe j 4) |||
  stripe i 3 &&& stripe j 4 |||
  stripe i (-2) &&& (stripe j (-3) ||| stripe j (-4)) |||
  stripe i (-3) &&& stripe j (-4)

def safe (d : Pt) :=
  (diff entire (stripe rx d.1) ||| (stripe wx d.1 &&& shield wy ry)) &&&
  (diff entire (stripe ry d.2) ||| (stripe wy d.2 &&& shield wx rx))

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem screened (i j : Axis) (t : Lit (shield i j) w r) :
    (2≤ coord i w r ∧ coord i w r< coord j w r) ∨
    (coord i w r≤ -2 ∧ coord j w r< coord i w r) := by
  have cap4 (a : Axis) : cap a=4 := by cases a <;> rfl
  simp only [shield,lit_or,lit_and,
    lit_stripe i (u:= 2) (by rw [cap4];decide),
    lit_stripe i (u:= 3) (by rw [cap4];decide),
    lit_stripe i (u:= -2) (by rw [cap4];decide),
    lit_stripe i (u:= -3) (by rw [cap4];decide),
    lit_stripe j (u:= 3) (by rw [cap4];decide),
    lit_stripe j (u:= 4) (by rw [cap4];decide),
    lit_stripe j (u:= -3) (by rw [cap4];decide),
    lit_stripe j (u:= -4) (by rw [cap4];decide),cap4,sat] at t
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem not_hit (s : Box 1 d) (ne : u≠ q) (g : Far u (add b d))
    (ok : Lit (safe d) (sub u b) (sub q b)) :
    ¬Attacked u q (add b d) := by
  have other : u≠ add b d := by simp only [Far,ne_eq,Prod.ext_iff] at g ⊢;omega
  unfold Box at s
  simp only [safe,lit_and,lit_or,lit_diff,
    lit_stripe rx (u:=d.1) (by simp only [cap];omega),
    lit_stripe wx (u:=d.1) (by simp only [cap];omega),
    lit_stripe ry (u:=d.2) (by simp only [cap];omega),
    lit_stripe wy (u:=d.2) (by simp only [cap];omega)] at ok
  intro hit
  rcases noCross hit (show u=u from rfl) ne other with ⟨e,y⟩|⟨e,y⟩
  · rcases ok.1 with ⟨_,z⟩|⟨z,t⟩
    · simp only [coord,cap,sat,sub,add] at e z;omega
    · have f:=screened wy ry t
      simp only [coord,cap,sat,sub,add,Between] at e y z f;omega
  · rcases ok.2 with ⟨_,z⟩|⟨z,t⟩
    · simp only [coord,cap,sat,sub,add] at e z;omega
    · have f:=screened wx rx t
      simp only [coord,cap,sat,sub,add,Between] at e y z f;omega

def respond (exception : ℕ) (ok : Pt → Bool) (f : Pt → ℕ) :=
  (invalid ||| exception) ||| join ways fun d=>
    if ok d then diff entire (touchMask d) &&&
       (caught d ||| (safe d &&& moveBoth (inv d) (invalid ||| f d))) else 0
def pre (exception : ℕ) (ok : Pt → Bool) (f : Pt → ℕ) :=
  invalid ||| preMask (respond exception ok f)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem extend (e : diff a c=0) (h : Lit a w q) : Lit c w q := by
  by_contra bad
  have t:=lit_diff.mpr ⟨h,bad⟩
  rw [e] at t
  exact bit_empty t

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem transport {exception : ℕ} {ok : Pt → Bool} (st : Start n w r b) (m : WMove n w r b u q)
    (rule : ¬Lit exception (sub u b) (sub q b))
    (t : Lit (pre exception ok f) (sub w b) (sub r b)) :
    ∃ d, Box 1 d ∧ d≠(0,0) ∧ ok d=true ∧ Far u (add b d) ∧
      (q=add b d ∨ (¬Attacked u q (add b d) ∧
        Lit (f d) (sub u (add b d)) (sub q (add b d)))) := by
  obtain ⟨_,_,ne,away,far⟩:=Rook.placed st m
  rw [pre,lit_or] at t
  have post:=legalStep (p:=respond exception ok f) st m (t.resolve_left (live st))
  rw [respond,lit_or,lit_or] at post
  obtain ⟨d,mem,g⟩:=from_join (post.resolve_left (not_or.mpr ⟨onBoardLive far away ne,rule⟩))
  obtain ⟨s,dn⟩:=ways_ok mem
  by_cases yes : ok d=true
  case neg => rw [if_neg yes] at g;exact (bit_empty g).elim
  rw [if_pos yes] at g
  simp only [lit_and,lit_diff,lit_or,nearby s,hit s,not_not] at g
  have dist : Far u (add b d) := by
    have a:=g.1.2;simp only [Far,sub,add] at a ⊢;omega
  refine ⟨d,s,dn,yes,dist,?_⟩
  by_cases eat : q=add b d
  · exact .inl eat
  have no : sub q b≠ d := by simp only [ne_eq,sub,add,Prod.ext_iff] at eat ⊢;omega
  obtain ⟨y,more⟩:=g.2.resolve_left no
  refine .inr ⟨not_hit s ne dist y,?_⟩
  have opposite : Box 1 (inv d) := by unfold Box at s;simp only [inv,Box];omega
  have next:=both_ok (a:=invalid ||| f d) (w:=sub u b) (r:=sub q b) opposite more
  have eq (v : Pt) : add (sub v b) (inv d)=sub v (add b d) := by
    simp only [sub,add,inv,Prod.ext_iff];omega
  rw [eq,eq,lit_or] at next
  exact next.resolve_left (onBoardLive dist eat ne)

end KQKLab.Prism

namespace KQKLab.Prism

open Axis
def stall :=
  (stripe wx 0 &&& stripe wy 2 &&& stripe rx 1 &&&
    (stripe ry 1 ||| stripe ry 2 ||| stripe ry 3 ||| stripe ry 4)) |||
  (stripe wx 2 &&& stripe wy 0 &&& stripe ry 1 &&&
    (stripe rx 1 ||| stripe rx 2 ||| stripe rx 3 ||| stripe rx 4)) |||
  (stripe rx 1 &&& stripe ry 1 &&&
    ((stripe wx 1 &&& stripe wy 2) |||
     (stripe wx 2 &&& (stripe wy 1 ||| stripe wy 2))))

def Jam (w r : Pt) :=
    (w.1=0 ∧ w.2=2 ∧ r.1=1 ∧ 1≤ r.2) ∨
    (w.1=2 ∧ w.2=0 ∧ r.2=1 ∧ 1≤ r.1) ∨
    (r.1=1 ∧ r.2=1 ∧ 1≤ w.1 ∧ w.1≤2 ∧ 1≤ w.2 ∧ w.2≤2)

variable {w r b v : Pt} {n : ℕ} {z : Shape}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem stalled (hit : Lit stall w r) : Jam w r := by
  simp only [stall,lit_or,lit_and,
    lit_stripe wx (u:=0) (by decide),
    lit_stripe wx (u:=1) (by decide),
    lit_stripe wx (u:=2) (by decide),
    lit_stripe wy (u:=0) (by decide),
    lit_stripe wy (u:=1) (by decide),
    lit_stripe wy (u:=2) (by decide),
    lit_stripe rx (u:=1) (by decide),
    lit_stripe rx (u:=2) (by decide),
    lit_stripe rx (u:=3) (by decide),
    lit_stripe rx (u:=4) (by decide),
    lit_stripe ry (u:=1) (by decide),
    lit_stripe ry (u:=2) (by decide),
    lit_stripe ry (u:=3) (by decide),
    lit_stripe ry (u:=4) (by decide),
    cap,coord,sat] at hit
  unfold Jam
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem no_play (jam : Jam w r) (mv : BMove n w r (0,0) v) : False := by
  obtain ⟨on,adj,ne,sep,eat⟩:=mv
  simp only [OnBoard,KAdj,ne_eq,Prod.ext_iff,abs_le,Jam] at on adj ne sep jam
  have nr : v≠ r := by simp only [ne_eq,Prod.ext_iff];omega
  apply eat.resolve_left nr
  rcases (show (v.1=0 ∧ v.2=1) ∨ (v.1=1 ∧ v.2=0) by omega) with h|h
  · refine ⟨(-1,0),by decide,r.1.toNat,by omega,?_,?_⟩
    · simp only [Prod.ext_iff,Int.mul_neg,Int.mul_one,Int.mul_zero];omega
    · intro j l u eq
      simp only [Prod.ext_iff,Int.mul_neg,Int.mul_one,Int.mul_zero] at eq;omega
  · refine ⟨(0,-1),by decide,r.2.toNat,by omega,?_,?_⟩
    · simp only [Prod.ext_iff,Int.mul_neg,Int.mul_one,Int.mul_zero];omega
    · intro j l u eq
      simp only [Prod.ext_iff,Int.mul_neg,Int.mul_one,Int.mul_zero] at eq;omega

def negatives : List ℤ := [-4,-3,-2,-1]
def low (i : Axis) (k : ℤ) := join negatives fun j=> if j+k<0 then stripe i j else 0
def exempt (k : Shape) :=
  low wx k.a ||| low rx k.a ||| low wy (k.a+k.d) ||| low ry (k.a+k.d) |||
  (if k.a=0 ∧ k.d=0 then stall else 0)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem off {k : ℤ} {i : Axis} (bad : Lit (low i k) w r) :
    sat 4 (coord i w r)+k<0 := by
  obtain ⟨j,mem,bit⟩:=from_join bad
  have c : cap i=4 := by cases i <;> rfl
  have small : -cap i≤ j ∧ j≤ cap i := by simp [negatives] at mem;omega
  split at bit
  · rw [lit_stripe i small,c] at bit;omega
  · exact (bit_empty bit).elim

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem genuine (c : Canon n b z) (wo : OnBoard n w) (ro : OnBoard n r)
    (alive : Attacked w r b ∨ ∃ v, BMove n w r b v) :
    ¬Lit (exempt (key z)) (sub w b) (sub r b) := by
  intro ht
  simp only [exempt,lit_or] at ht
  have le : z.a=foldA z.a ∨ 4≤ foldA z.a := by unfold foldA;split <;> omega
  simp only [OnBoard,Canon] at wo ro c
  rcases ht with (((h|h)|h)|h)|h
  · have a:=off h;simp only [sub,key,coord,sat] at a;omega
  · have a:=off h;simp only [sub,key,coord,sat] at a;omega
  · have a:=off h;simp only [sub,key,coord,sat] at a;omega
  · have a:=off h;simp only [sub,key,coord,sat] at a;omega
  · split at h
    · rename_i eq
      have zero : b=(0,0) := by simp only [key,Prod.ext_iff] at eq ⊢;omega
      subst b
      have jam:=stalled (w:=w) (r:=r) (by simpa [sub] using h)
      rcases alive with att|⟨v,mv⟩
      · have axis:=Bastion.rankOrFile att
        simp only [Jam] at jam;simp only at axis;omega
      · exact no_play jam mv
    · exact bit_empty h

end KQKLab.Prism

namespace KQKLab.Prism

open Axis
def digits : List ℤ := [-4,-3,-2,-1,0,1,2,3,4]
def diffs : List ℤ := [-8,-7,-6,-5] ++ digits ++ [5,6,7,8]

def mirror (i : Axis) (a : ℕ) :=
  join digits fun j=> stripe i j &&& readAt a ((stride i:ℤ)*(-2*j))

def lane (i j : Axis) (d : ℤ) :=
  join digits fun k=> if -4≤ k+d ∧ k+d≤4 then stripe i k &&& stripe j (k+d) else 0

def diagonal (i j : Axis) (a : ℕ) :=
  join diffs fun d=> lane i j d &&& readAt a (((stride i:ℤ)-stride j)*d)

def orient (t : Turn) (a : ℕ) :=
  let a:=if t.sw then diagonal rx ry (diagonal wx wy a) else a
  let a:=if t.fy then mirror ry (mirror wy a) else a
  if t.fx then mirror rx (mirror wx a) else a

variable {w r : Pt} {a : ℕ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem nineBounds {j : ℤ} (h : j∈ digits) : -4≤ j ∧ j≤4 := by simp [digits] at h;omega
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem radius (i : Axis) : cap i=4 := by cases i <;> rfl
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem reverse_sat (j : ℤ) : sat 4 (-j) = -sat 4 j := by unfold sat;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem mirrored (i : Axis) (on : Lit (mirror i a) w r) :
    Lit a (change i w r (-(coord i w r))).1 (change i w r (-(coord i w r))).2 := by
  obtain ⟨j,mem,t⟩:=from_join on
  rw [lit_and,lit_stripe i (by rw [radius];exact nineBounds mem)] at t
  exact (relocate (w:=w) (r:=r) (a:=a) i _ (-2*j)
    (by rw [radius,reverse_sat];rw [radius] at t;omega)).mp t.2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem along (i j : Axis) {d : ℤ} (on : Lit (lane i j d) w r) :
    sat 4 (coord j w r)=sat 4 (coord i w r)+d := by
  obtain ⟨k,mem,t⟩:=from_join on
  split at t
  · rename_i bounds
    rw [lit_and,lit_stripe i (by rw [radius];exact nineBounds mem),
      lit_stripe j (by rw [radius];exact bounds),radius,radius] at t
    omega
  · exact (bit_empty t).elim

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem diagStep (i j : Axis) (on : Lit (diagonal i j a) w r) :
    bit a (index w r+((stride i:ℤ)-stride j)*(sat 4 (coord j w r)-sat 4 (coord i w r))) := by
  obtain ⟨d,_,t⟩:=from_join on
  obtain ⟨k,g⟩:=lit_and.mp t
  have e:=along i j k
  rw [show sat 4 (coord j w r)-sat 4 (coord i w r)=d by omega]
  exact (bit_read (indexValid w r).1).mp g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem mirrorX (on : Lit (mirror rx (mirror wx a)) w r) :
    Lit a (-w.1,w.2) (-r.1,r.2) := by
  have e:=mirrored rx on
  simp only [coord,change] at e
  exact mirrored wx e

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem mirrorY (on : Lit (mirror ry (mirror wy a)) w r) :
    Lit a (w.1,-w.2) (r.1,-r.2) := by
  have e:=mirrored ry on
  simp only [coord,change] at e
  exact mirrored wy e

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem swapBoth (on : Lit (diagonal rx ry (diagonal wx wy a)) w r) :
    Lit a (w.2,w.1) (r.2,r.1) := by
  have e:=diagStep rx ry on
  have k : Lit (diagonal wx wy a) w (r.2,r.1) := by
    unfold Lit
    rw [show index w (r.2,r.1)=index w r+((stride rx:ℤ)-stride ry)*
      (sat 4 (coord ry w r)-sat 4 (coord rx w r)) by simp only [index,stride,coord];omega]
    exact e
  have g:=diagStep wx wy k
  unfold Lit
  rw [show index (w.2,w.1) (r.2,r.1)=index w (r.2,r.1)+((stride wx:ℤ)-stride wy)*
    (sat 4 w.2-sat 4 w.1) by simp only [index,stride];omega]
  exact g

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem oriented (t : Turn) (on : Lit (orient t a) w r) :
    Lit a (rotate t w) (rotate t r) := by
  rcases t with ⟨_|_,_|_,_|_⟩ <;> simp [orient,rotate,act,exchange,flip] at on ⊢
  · exact on
  · exact swapBoth (on)
  · exact mirrorY (on)
  · exact swapBoth (mirrorY (on))
  · exact mirrorX (on)
  · exact swapBoth (mirrorX (on))
  · exact mirrorY (mirrorX (on))
  · exact swapBoth (mirrorY (mirrorX (on)))

end KQKLab.Prism

namespace KQKLab.Prism

abbrev Book := ℕ → ℕ
def thresholdBit (v t i a : ℕ) :=
  let p:=(v >>> (6561*i)) &&& entire
  if t.testBit i then p &&& a else p ||| a
def sheet (B : Book) (z : Shape) (t : ℕ) :=
  if t≤15 then
    let v:=B (number z)
    let a:=thresholdBit v t 0 entire
    let a:=thresholdBit v t 1 a
    let a:=thresholdBit v t 2 a
    let a:=thresholdBit v t 3 a
    a
  else 0

def price (z : Shape) (t : ℕ) : ℤ := rent z + (t:ℤ) - 5
def due (t : ℕ) (z : Shape) (v : Pt) :=
  max 1 ((t:ℤ)-1-bump z v).toNat
def grant (B : Book) (k : Shape) (t : ℕ) (v : Pt) :=
  meet (reps k) fun z=> orient (frame z v) (sheet B (key (child z v)) (due t z v))
def demand (B : Book) (k : Shape) (t : ℕ) :=
  pre (exempt k) (edge k) (grant B k t)
def trivialLevel (k : Shape) (t : ℕ) :=
  decide (k.a<4 ∧ k.d<6 ∧ price k t≤1)
def fail (B : Book) (k : Shape) (t : ℕ) :=
  if trivialLevel k t then 0 else
  if sheet B k t = sheet B k (t+1) then 0 else
  diff (sheet B k t) (demand B k t)

def levelsFail (B : Book) (k : Shape) : ℕ → ℕ
  | 0 => 0
  | j+1 => fail B k (j+1) ||| levelsFail B k j

def unitFail (B : Book) (i : ℕ) :=
  let k:=decode i
  if active k then levelsFail B k 15 else 0

def batch (B : Book) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => unitFail B (i+j) ||| batch B i j

def Closed (B : Book) := ∀ i, i<1120 → unitFail B i=0

variable {n i j k t : ℕ} {B : Book} {z : Shape} {w r b v : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem split_empty {a b : ℕ} (e : a ||| b = 0) : a=0 ∧ b=0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h:=congrArg (fun n : ℕ=> n.testBit i) e <;> simp at h ⊢ <;> tauto

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem unpack_batch (test : batch B i k=0) (lo : i≤ j) (hi : j< i+k) :
    unitFail B j=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [batch] at test
    have e:=split_empty test
    by_cases last : j=i+k
    · rw [last];exact e.1
    exact ih e.2 (by omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem unpack_levels (test : levelsFail B z k=0) (lo : 1≤ t) (hi : t≤ k) :
    fail B z t=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [levelsFail] at test
    have e:=split_empty test
    by_cases last : t=k+1
    · rw [last];exact e.1
    exact ih e.2 (by omega)

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem level (test : Closed B) (c : Canon n b z) (big : 25≤ n)
    (lo : 1≤ t) (hi : t≤15) : fail B (key z) t=0 := by
  obtain ⟨range,id,active⟩:=numbered c big
  have e:=test _ range
  rw [unitFail,id] at e
  rw [if_pos active] at e
  exact unpack_levels e lo hi

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem ceiling (ticket : Lit (sheet B z t) w r) : t≤15 := by
  by_contra no
  rw [sheet,if_neg no] at ticket
  exact bit_empty ticket

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem next_price (t : ℕ) (c : Canon n b z) (big : 25≤ n) (s : Box 1 v)
    (ticket : Lit (grant B (key z) t v) w r) :
    Lit (sheet B (key (child z v)) (due t z v)) (rotate (frame z v) w) (rotate (frame z v) r) := by
  unfold grant at ticket
  have h:=from_meet ticket (known c big)
  obtain ⟨a,d⟩:=same_price c s
  simp only [same_frame c s,a,due,d] at h
  exact oriented _ h

end KQKLab.Prism

namespace KQKLab.Prism

variable {n k t : ℕ} {z : Shape} {B : Book} {w r b : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem charged (test : Closed B) (big : 25≤ n) (c : Canon n b z)
    (lo : 1≤ t) (ticket : Lit (sheet B (key z) t) w r) :
    price z t≤1 ∨ ∃ j, t≤ j ∧ Lit (demand B (key z) j) w r := by
  suffices h : ∀ f : ℕ, 16≤ t+f → price z t≤1 ∨ ∃ j, t≤ j ∧ Lit (demand B (key z) j) w r from
    h 16 (by omega)
  intro f
  induction f generalizing t with
  | zero =>
    have hi:=ceiling ticket
    omega
  | succ f ih =>
    intro range
    have h:=level test c big lo (ceiling ticket)
    unfold fail at h
    split at h
    · rename_i eq
      unfold trivialLevel at eq
      obtain ⟨a,d,p⟩:=of_decide_eq_true eq
      left;unfold price at p ⊢
      rwa [rent_small z ⟨a,d⟩] at p
    split at h
    · rename_i eq
      rw [eq] at ticket
      rcases ih (t:=t+1) (by omega) ticket (by omega) with low|⟨u,e,p⟩
      · left;unfold price at low ⊢;omega
      · exact .inr ⟨u,by omega,p⟩
    · exact .inr ⟨t,le_rfl,extend h ticket⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem budget (test : Closed B) (big : 25≤ n) (c : Canon n b z)
    (st : Start n w r b) (lo : 1≤ t)
    (ticket : Lit (sheet B (key z) t) (sub w b) (sub r b))
    (win : Win n k w r b) : price z t≤(k:ℤ) := by
  induction k generalizing z t w r b with
  | zero => exact False.elim win
  | succ k ih =>
    obtain ⟨u,q,m,alive,all⟩:=win
    rcases charged test big c lo ticket with base|⟨j,more,target⟩
    · omega
    obtain ⟨wo,ro,_⟩:=Rook.placed st m
    unfold demand at target
    obtain ⟨v,s,ne,good,far,paid⟩:=transport st m (genuine c wo ro alive) target
    have aj : KAdj b (add b v) := by
      simp only [KAdj,Box,add,ne_eq,Prod.ext_iff,abs_le] at s ne ⊢;omega
    have on:=within c big s good
    rcases paid with eat|⟨free,toll⟩
    · exact ((all _ (Bastion.reply on aj far (.inl eat.symm))).1 eat.symm).elim
    have mv:=Bastion.reply on aj far (.inr free)
    obtain ⟨nr,won⟩:=all _ mv
    have can:=normalize c big s on
    have valid:=restart (frame z v) (Rook.nextStart st m mv nr)
    have play:=rotatedWin (frame z v) won
    have mark:=next_price j c big s toll
    rw [←sideways _ n,←sideways _ n] at mark
    have tail:=ih can valid (show 1≤ due j z v by unfold due;omega) mark play
    simp only [price,due,bump] at tail ⊢
    omega

end KQKLab.Prism

namespace KQKLab.Prism

def target (n : ℕ) := 2*n-3+(n+1)/2-n/6
def half (n : ℕ) := (n-1)/2
def mid (n : ℕ) : Shape := ⟨half n,0,0,(n-1)%2⟩
def residue (n : ℕ) := 25+(n-25)%12
def margin (n : ℕ) : ℤ := (target n:ℤ)+8-(half n:ℤ)-rent (mid n)

def seats : List Pt := [(0,0),(0,1),(1,0),(1,1)]
def kings : List Pt := [(-3,-3),(-3,-4),(-4,-3)]
def coords : List ℤ := [-4,-3,-2,-1,0,1,2,3,4,5]
def clamp (x : ℤ) := max (-4) (min 5 x)
def relative (s : ℕ) (q : Pt) : Pt := (clamp (q.1-s),clamp (q.2-s))
def skipGate (q b : Pt) (j : ℕ) :=
  decide ((0≤ q.1 ∧ q.1≤1 ∧ 0≤ q.2 ∧ q.2≤1) ∨ (j=0 ∧
   ((0≤ q.2 ∧ q.2≤1 ∧ q.1+1≠0 ∧ b.1=0) ∨ (0≤ q.1 ∧ q.1≤1 ∧ q.2+1≠0 ∧ b.2=0))))
def usable (q b v : Pt) :=
  decide (v.1≠ q.1 ∧ v.2≠ q.2 ∧ v≠ b)
def quoteAt (n : ℕ) (q : Pt) (j : ℕ) (v : Pt) :=
  max 1 (margin n-(fee 0 q:ℤ)-(j:ℤ)-bump (short (mid n)) v).toNat
def vote (B : Book) (n : ℕ) (w q : Pt) (j : ℕ) (v : Pt) :=
  let z:=short (mid n)
  let t:=frame z v
  let a:=invalid ||| sheet B (key (child z v)) (quoteAt n q j v)
  a.testBit (index (rotate t (sub w v)) (rotate t (sub q v))).toNat
def ballot (B : Book) (n : ℕ) (w q b : Pt) (j : ℕ) :=
  skipGate q b j || seats.any fun v=> usable q b v && vote B n w q j v
def exam (B : Book) (n : ℕ) :=
  kings.all fun w=> coords.all fun x=> coords.all fun y=>
    seats.all fun b=>[0,1].all fun j=> ballot B n w (x,y) b j

variable {n s j : ℕ} {w q b v : Pt} {B : Book}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem period12 (big : 25≤ n) :
    short (mid (residue n))=short (mid n) ∧ margin (residue n)=margin n := by
  have e : (n:ℤ)=(residue n:ℤ)+12*(((n-25)/12:ℕ):ℤ) := by unfold residue;omega
  have m : 25≤ residue n := by unfold residue;omega
  have l : (half n:ℤ)=(half (residue n):ℤ)+6*(((n-25)/12:ℕ):ℤ) := by unfold half;omega
  have a : realA (half (residue n))=realA (half n) := by
    have h : 12≤ half (residue n) := by unfold half;omega
    unfold realA;split_ifs <;> omega
  have h : 11*(half n:ℤ)/3=11*(half (residue n):ℤ)/3+22*(((n-25)/12:ℕ):ℤ) := by omega
  have r : (target n:ℤ)=(target (residue n):ℤ)+28*(((n-25)/12:ℕ):ℤ) := by
    unfold target;omega
  constructor
  · apply Shape.ext <;> simp only [short,mid,a];omega
  · simp only [margin,mid,rent];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem close_to_center (big : 25≤ n) : Canon n (center (half n)) (mid n) := by
  simp [Canon,mid,center,half];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem seat_list (v : Pt) : v∈ seats ↔ 0≤ v.1 ∧ v.1≤1 ∧ 0≤ v.2 ∧ v.2≤1 := by
  simp [seats,Prod.ext_iff];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem entryKing (big : 12≤ s) (door : height w+3=s) : relative s w∈ kings := by
  simp [height,relative,clamp,kings,Prod.ext_iff] at door ⊢;omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem entryRook (s : ℕ) (x : ℤ) : clamp (x-s)∈ coords := by
  simp [clamp,coords];omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem entryFee (s : ℕ) (q : Pt) : fee 0 (relative s q)=fee s q := by
  simp only [fee,relative,clamp,Nat.cast_zero]
  split_ifs <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem invited (door : height w+3=s) (free : ¬Seat s q)
    (a : j=0 → avoid s w q b) :
    skipGate (relative s q) (sub b (center s)) j=false := by
  unfold skipGate
  apply decide_eq_false
  have zero : beat s w=0 := by unfold beat;omega
  simp only [relative,clamp,sub,center,Seat,avoid,row,col,inner,zero] at free a ⊢
  by_cases h : j=0
  · have i:=a h;omega
  · omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem offers (ex : exam B n=true) (big : 12≤ s)
    (door : height w+3=s) (free : ¬Seat s q) (sb : Seat s b)
    (hi : j≤1) (a : j=0 → avoid s w q b) :
    ∃ v∈ seats, Clear q (add (center s) v) ∧ add (center s) v≠ b ∧
      vote B n (relative s w) (relative s q) j v=true := by
  have b0 : sub b (center s)∈ seats := by
    rw [seat_list];simp only [Seat,sub,center] at sb ⊢;omega
  have j0 : j∈([0,1]:List ℕ) := by simp;omega
  simp only [exam,List.all_eq_true] at ex
  have act:=ex _ (entryKing big door) _ (entryRook s q.1) _ (entryRook s q.2) _ b0 _ j0
  change ballot B n (relative s w) (relative s q) (sub b (center s)) j=true at act
  rw [ballot,invited door free a,Bool.false_or,List.any_eq_true] at act
  obtain ⟨v,mem,yes⟩:=act
  rw [Bool.and_eq_true] at yes
  obtain ⟨can,price⟩:=yes
  unfold usable at can
  have possible:=of_decide_eq_true can
  have range:=(seat_list v).mp mem
  refine ⟨v,mem,?_,?_,price⟩ <;>
    simp only [relative,clamp,add,sub,center,Clear,ne_eq,Prod.ext_iff] at possible ⊢ <;> omega

end KQKLab.Prism

namespace KQKLab.Prism

variable {n j s k : ℕ} {w q b v : Pt} {B : Book}
def Exams (B : Book) := ∀ n, 25≤ n → n≤36 → exam B n=true

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem shift_clip (x u : ℤ) (s : ℕ) (h : 0≤ u ∧ u≤1) (f : Bool) :
    sat 4 (flip f 0 (clamp (x-s)-u))=sat 4 (flip f 0 (x-(s+u))) := by
  cases f <;> simp [flip,clamp,sat] <;> omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem entryIndex (s : ℕ) (t : Turn) (w q : Pt) (h : v∈ seats) :
    index (rotate t (sub (relative s w) v)) (rotate t (sub (relative s q) v)) =
    index (rotate t (sub w (add (center s) v))) (rotate t (sub q (add (center s) v))) := by
  obtain ⟨xl,xh,yl,yh⟩:=(seat_list _).mp h
  rcases t with ⟨f,g,_|_⟩ <;>
    simp only [index,rotate,act,relative,sub,add,center,exchange,ite_true,Bool.false_eq_true,
      ite_false,shift_clip _ _ s ⟨xl,xh⟩,shift_clip _ _ s ⟨yl,yh⟩]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem quote_cost (big : 25≤ n) (door : height w+3=half n) (h : v∈ seats)
    (legal : Start n w q (add (center (half n)) v))
    (won : Win n k w q (add (center (half n)) v)) (closed : Closed B)
    (offer : vote B (residue n) (relative (half n) w) (relative (half n) q) j v=true) :
    target n ≤ k+height w+fee (half n) q+j := by
  have size : 12≤ half n := by unfold half;omega
  have room : half n+2≤ n := by unfold half;omega
  have sv : Seat (half n) (add (center (half n)) v) := by
    rw [seat_list] at h;simp only [Seat,center,add];omega
  have s : Box 1 v := by rw [seat_list] at h;unfold Box;omega
  have c:=close_to_center big
  have can:=normalize c big s (Bastion.sit room sv)
  have st:=restart (frame (mid n) v) legal
  have win:=rotatedWin (frame (mid n) v) won
  have f:=same_frame c s
  obtain ⟨same,cost⟩:=same_price c s
  obtain ⟨z,tax⟩:=period12 big
  let needs:=max 1 (margin n-(fee (half n) q:ℤ)-(j:ℤ)-bump (mid n) v).toNat
  have got : Lit (invalid ||| sheet B (key (child (mid n) v)) needs)
      (sub (send (frame (mid n) v) n w) (send (frame (mid n) v) n (add (center (half n)) v)))
      (sub (send (frame (mid n) v) n q) (send (frame (mid n) v) n (add (center (half n)) v))) := by
    rw [sideways,sideways]
    refine ⟨(indexValid _ _).1,?_⟩
    simp only [vote,quoteAt,z,tax,f,same,cost,entryFee,entryIndex _ _ _ _ h] at offer
    exact offer
  have pay:=budget closed big can st (t:=needs) (by unfold needs;omega)
    ((lit_or.mp got).resolve_left (live st)) win
  simp only [price,needs,margin,bump] at pay
  omega

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem certifiedDoor (closed : Closed B) (checks : Exams B) (big : 25≤ n) :
    Door n (half n) (target n) := by
  intro w q b h free cur j small valid
  have m:=checks (residue n) (by unfold residue;omega) (by unfold residue;omega)
  obtain ⟨v,mem,c,ne,ticket⟩:=offers m (by unfold half;omega) h free cur small valid
  refine ⟨add (center (half n)) v,?_,c,ne,?_⟩
  · rw [seat_list] at mem;simp only [Seat,add,center];omega
  · intro k st win
    exact quote_cost big h mem st win closed ticket

end KQKLab.Prism

namespace KQKLab.Prism

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem cut_at {α : Type} (Good : α → Prop) (W : ℕ → α → Prop)
    (base : ∀ x, ¬W 0 x)
    (drop : ∀ x k j, Good x → W (k+1) x → ¬W (j+1) x →
      ∃ y, Good y ∧ W k y ∧ ¬W j y)
    (j k : ℕ) (x : α) (ok : Good x) (yes : W k x) (no : ¬W j x) :
    ∃ y, Good y ∧ W (j+1) y ∧ ¬W j y := by
  induction k generalizing x with
  | zero => exact (base x yes).elim
  | succ k ih =>
    by_cases h : W (j+1) x
    · exact ⟨x,ok,h,no⟩
    obtain ⟨y,g,w,n⟩:=drop x k j ok yes h
    exact ih y g w n

variable {n k j : ℕ} {w r b : Pt}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem reduce_time (st : Start n w r b) (win : Win n (k+1) w r b)
    (too_soon : ¬Win n (j+1) w r b) :
    ∃ u q v, Start n u q v ∧ Win n k u q v ∧ ¬Win n j u q v := by
  obtain ⟨u,q,m,live,all⟩:=win
  by_contra h
  apply too_soon
  refine ⟨u,q,m,live,?_⟩
  intro v mv
  obtain ⟨ne,yes⟩:=all _ mv
  refine ⟨ne,?_⟩
  by_contra slow
  exact h ⟨u,q,v,Rook.nextStart st m mv ne,yes,slow⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem intermediate (st : Start n w r b) (win : Win n k w r b)
    (late : ¬Win n j w r b) :
    ∃ u q v, Start n u q v ∧ Win n (j+1) u q v ∧ ¬Win n j u q v := by
  let G : (Pt × Pt × Pt) → Prop := fun x=> Start n x.1 x.2.1 x.2.2
  let W : ℕ → (Pt × Pt × Pt) → Prop := fun t x=> Win n t x.1 x.2.1 x.2.2
  have cut : ∀ x c d, G x → W (c+1) x → ¬W (d+1) x → ∃ y, G y ∧ W c y ∧ ¬W d y := by
    rintro ⟨a,b,c⟩ k j good ok no
    obtain ⟨u,q,v,h⟩:=reduce_time good ok no
    exact ⟨(u,q,v),h⟩
  obtain ⟨⟨u,q,v⟩,h⟩:=cut_at G W (fun _ bad=> bad) cut j k (w,r,b) st win late
  exact ⟨u,q,v,h⟩

end KQKLab.Prism

namespace KQKLab.Prism
noncomputable section
def blob0 (i : ℕ) :=
  let z:=0x70dc370dc3705c16fd98618e2334a31fc5d0e419709c2709c2701c06f99761ce3334a31fc5d0e4196adab6adab6a9aa6f596618e2330a21fc5b0e40d6a5a96a5a96b1ac6b595610e03289f1f8440a40c511445354d5495254550538dd31c8419042094094791e4c9324c5314c12d4a8ae264791843f0580740d034290a42508418f63c4a824c710c81301001749d2749d2749cf729c96397e358c221c6711828741d0741d0741cd729c96397e358c221c671181c731cc731cc745ce729c96397e358c221c5c0e81b6d1b46d5b56ddb66c9b16357d354a02005a0e01a54d535a5695a56859d65558de3209d1ec5609c0b4e1384f93e4f93b4e92e4acb52ac9718c410900844110441104410841cf93ccb1254731442f0180375dd6755d4751d374dcb6418036cc423c6d1382c75dd6755d4751d374dcb6418036cc423c6a1202c75dd6755d4751d374dcb6418036cc32306911c2c6f1bb6e9b96e5b86e1b363d7f364bf22c680f0205c9715c16f5bd6e5b96655d5435cbc1f4590dc1852147519455153d4f1394d9342b49c1e0550d01546d1a4651344d124450f3d4b429c7514c310480368da2689a16819f6798c5f0d43048a1c04d0b81068da2689a16819f6798c5f0d4304891bc4d0b81068da2689a16819f6798c5f0d3300891b84c0ac0f68da2689a16819f6798b5ecd22f888198450a80e5795c5755b5694c52d4a524d12ec85194430980a4912348d214811f4891d470af2687a1884008c073fcfe3f8fd405003f0f73c8a92507213c1301001721c8721c7719c571199620e4338a420c600f822721c8721c7719c571199620e4338a420c600f421721c8721c7719c571199620e4338a42085f0f41f6a1a86a1a7699a569194614e132ca12045e0ec1d58962589615815f5915953cdf3249e1f0570d40b49926499254a1274cd2f4b0b62b0981d84108c0840902415044350c42cfa3d0b2294731402f0140278de378de3789e1781df64982370c62386c12c2d78de378de3789e1781df64982370c62386c12c2d779de779de775dc76dda64982370c62386c1282d6c1b06c1b06bdae765d864581368c52346b1241e58d6358d635ad6a5b56c56155360bd218580d8174a5294fd3f50d42505404dd352c09b1dc540cc144390e4611845d16455143e0b32987414830044037bdef7bdef7b9ed7b19b624e533caa25892244907adeb7adeb7a9e97a19a0000000000000000000079de779de7799e50000000000000000000000000791e4791e40000000000000000000000000000005d575000000000000000000000000000000000005d174000000000000000000000000000000000005cd73000000000000000000000000000000000007e1f87e1f87ddf77d9f56718a398d02e8b92e0b77d1f47d1f47cdf300000000000000000000000007c9f27c9f20000000000000000000000000000007c5f1000000000000000000000000000000000005dd77000000000000000000000000000000000005d976000000000000000000000000000000000007c1f00000000000000000000000000000000000080a0280a0280a028160480d9360ceb3a8e93a0e7806018060100000000000000000000000000000080200000000000000000000000000000000000005e97a000000000000000000000000000000000005e579000000000000000000000000000000000007e9fa0000000000000000000000000000000000081e07000000000000000000000000000000000007f1fc7f1fc7f5fd7f5fd7ed9d3ecf03bcee3b4ec7f9fe000000000000000000000000000000000007fdff000000000000000000000000000000000005e178000000000000000000000000000000000007e5f90000000000000000000000000000000000081a06000000000000000000000000000000000008220800000000000000000000000000000000000
  z >>> (10*(i%2048)) &&& 1023
def blob1 (i : ℕ) :=
  let z:=0x11361cccd7190a26644c86b32dbec34994df219cca6f50ca6537e863329bdc30994dda17cca8750b664c4485932221c2b98f106154c788504e6338b85331625c37988d0213cc367d09a61b3c84b30d9dc24986cfe11cc267b08a6133a8433059cc20980d9a0ecbf59d0725f2cd8392f96641c97cb2e0dcbe59d06a5f2cd8352f96641a97cb2e0ccbe5950625eac98312f56441897ab1e0bcbc46d03e5da3581f2ed1a40e9768ce05cbb46301e5da3681b2e91ac0d9748d2064ba4670265d23180b2e919c0a9728c6034b9490ffa5c2477fd2e1233fe970909ff4b8480ff65c22f7f92e1173fc9708b5fe4b8452fee5c2287f72e113bfb970875fd4b847cf8e5c2257c52e111be19706b5fb4b7358fda5b9ab7eb2dcd53f496e6a5f9cb7340fca5b9a07e32dccfbf096e67df7cb7338f7a5b99c7bb2dcce3de96c921ff4b548effa5aa467fd2d5213fe96a901fecb545efe65aa297f12d50f3f796a871fbcb547cf8e5aa257c12d511bdf96a886004b44410025a21f7ff2d0ce3dc968669f64b3332fba591987db2c8cbbe59626b5eacb0358f56581ab7a92c0d53d39606a5e94b030af32579847992bcc1bcb95e609e5caf302f2a579807932be2141295cce1b7cad58acaa562c56532b0b6b289565a5934ab2d2c965596964d2a8b4b249525b5914a86f2e26539fe62d298ff31594a80189ca4400c4e519fc623288fe310942595874a02c8c3a4fb376c92796230693a58582c9c2bac0a4e15d603270b0b049365758049b6f0e1e4d1f65cf264fb2e69307dd724973e8b8e4b1f25c3254f92e09285416fc9329eb7e4937185d245c543892112a1b48f66d07e4736583d23563416918b0e0ac8b62f052452457d7225223eb91290df5c89482fae44a3f7d5225194089108c20248841700a43a0a80321d163e990c899f4486448f6e4322a7b5219113d990c6a1f3c85412f5a421a779f20cd33cf906695e7483348f364197f76b208bf3b59045f9da4822faece4117c767208b63279027f58a4803fec4a3f9fb61f1f8faae58fa7cd7147c456fa63d99f7cd1e8ce3d88f45a591c792bec0e3c15c5ff1e0cb3e48ee5e5d94762f0ec63b1636151d4a72de8e88f5e8c73478f4239a3b7a11cd1d3d08e6655ebc72436f1e38a1a78d1c50cbc58e2861e2471406f0e382177851bd0abc18de851e0c6f424f0237a1177d1bd09bbd8de859dfc6e3f2c36369fa6191b0f8add8d67c16e46a342ef23499e7771a4cebbb8d266ddd4692d6c863416a6411a0b431f8d05797f4672c0bf63395b5f919d013b08cc68ddc465344ede3298a75f190c4baf8c85edd74642f4eba3217476d18cbbbad8c45d9d64622eaeae31187773184b130b8c05216dc5f472e922f2387471791bba28bc841d4c5d41eea22ea0e74f17506ba68ba831d2c5d410e862e2077411710339f8b8815cf45c408e762e20173916cca39a8b464dccc5a324e622d19172f168c83978b463dcb45a318e522d18b727168c73958b2635cac5930ce4a2c18871f15cb9b908ac5c9c84562e2e3a2b17071d158b7b8d8ac5b9c8c558810462a16763d14cb331d8a67e17cc52294be2289495ef144ad2f68a05657ac4f2b0bd2279475ad138a32d589d0fe0844987d00e2443d79111e1e3aa88d0edcdc456eee15c4375706e19ba381708dcdbfb826e4dc1c033568adb9612d96da55d5036c2a4a71b5952536dacaba9f6d45494d3692aca79b415453ad9ca8a996ce73d48b633a4a39b11cf520d84e8a8d6c073947b5f3a0a31af1cd514d74e6a896b85354435b298a21ad94c510d68a5a876b2cc5a1358582b49ab9434ced589fa636aa4fd31355282999aa13f4c2d4ca02656a45093235127c981a89244b0d409225769e4952ab4e244951a69204a2d307ba506963d92834b24494da50f64a0d2491a56690485293471e293da3330668d1197b32686cb597341658cad99955530c70a9a976364e94b31a272a558d138526c649ba9263073145b0928aa198414450ac209ea5f60e4f12f2fb2769757d2c059ebcc9b2845e44d541af2268971789334b6bc49925a5e03f4e4aef1f0719770f838abb87d1c85da3f0e5aec1f0711758f938eba87d9ca5d23d4ea2e81e874d740f049cb6877a4d5b43cce12d81e470d6babd57eb507624c5a63ad25ad31d492969abb578b455caba5a0ae15babe2206f55b10e378ad4871bb56843cdcab321e6e1590bc36cac45d9b65622ecdb2b02186dd5790d374ab85d1b555a2e4da2ac166421558af20eaac579065542c4852a915a411540ad206a9c5910b54c2b882aa5160425520b8366a8c5b9b25442b0812a1156405508aa200a84771c15283b4e029416c6c5410b4360a085a9af5022546ea80128375400941ba9fc730e74fc38072a7d1c03913e0e11c69ec708e34f4384712791bc37d3c0911b89dc480db4ec23c6d27511c3653a08d1b09d0460d74e627467272130335388981989c04b0ca4de26c68a6e12c3293689b1a09b04e0d34d62686926b12e32d3509919e9a4498c94d0248642681523fd2c8a81fc964458d64922286aa49112351248a614e7bc408823dc204411ed140290f60a01487ac500a33d4284529e9142294f409f14479c3c8803cc1dc3f1e50f01fcf20760fa78c3a87c3c41d03d9e10e61e8f00670d677c3086b3bc198381dd0c01a8ee0630da76c2f0683b4188361d90ca1bcec0640dc75c2f8693ae1742d9d60b8168ea85010c6fc440c637c21c629be0e41c4d703b0864c42a8522601582992f0660e4970330704b4190372581502892b0680e89503106c4a4180352500b4179270580b89304f07e47c2483f23c1382091d0900fc8e04d08246c2383e234130211190961088c04a08045c2303d22c1141e1150880f08a02304844c158292240a81411104a160748590ae3a01382618e0680c8c4030048618170223080b010182054078c00280385f81401a2fc0980c17c02c050bd0120204f02203e2141081e1080800e88300c0100e00500606c0100100e00000000
  z >>> (33*(i%2048)) &&& 8589934591
def blob2 (i : ℕ) :=
  let z:=0xbdbbdbbdbbd0bdbbdbbcfbdbbdbbd3bd8bdbbcbbd6bdbbcabd6bdbbc9bd6bdbb53bd6bdbbcebd4bdbbcdbd4bdbbc2bc7bdbbc1bc5bdbbc0bc5bdbbbfbc5bdbbbbbbdbdbbb3bb9bdbbb2bb7bdbbb1bb7bdbb8bba6bdbb8aba6bdbb89ba6bdbb83ba6bdbb82ba6bdbb81ba6bdbb80ba6bdbb7fba6bdbb7dba2bdbb79b9dbdbb76b9dbdbb73b9dbdbb70b9dbdbb3eb3fbdba00a07bdb9ffa06bdb9fea05bdb9fda05bdb9fca05bdb9f9a03bdb9ea9ebbdb9e09e8bdb9df9e8bdb9dd9e8bdb9dc9e8bdb9d89e5bdb9d79e5bdb9d59e3bdb9d49e3bdb9cc9d1bdb9cb9d0bdb9ca9cfbdb9c99cfbdb9c49c5bdb9bb9c2bdb9ba9c2bdb9b89c2bdb9b79c2bdb9b69c2bdb9b59c2bdb9b39c0bdb9b29c0bdbbd2bd7bdabd1bd5bd9bccbd5bd9bbebc4bc8bbcbc3bc6bafbb6bbabaebb4bb8badbb0bb5b7eba3bacb88ba1babb86ba1babb7cba1babb7bba1babb72b9cbabb6fb9cbabb60b9cbab9fba04bab9de9e7bab9db9e7bab9d69e4bab9b99c1bab9b49c1babb7aba0baab78b9bba99faa02ba99c89ceba9b77b9aba8b5fb97ba89d29e2ba89b19bfba8b71b96ba7b75b94ba7b6eb93ba5b6db93ba5b6cb93ba5b6bb92ba59da9e6ba59d99e6ba59b09beba59af9bdba5b6ab91ba49f8a01ba49c79cdba4b5eb8db9fb68b8db9eb5eb8db9eb67b8cb9eb5db8cb9eb69b87b9e9d39e1b9e9ae9bcb99b5bb85b98b5cb84b98b5ab84b98b59b74b95b58b66b90b57b65b90b56b64b90b54b63b90b54b62b8fb55b61b8eb3bb3cb52960961b51945948b50944947b4f943946b4e941942b4e932933b4db4cb4bb4ab49b48b47b46b45b44b43b42b41b39b3ab40b36b37b3db33b34b38b28b29b35b11b12b2bb31b25b1db32b27b1cb30b24b1cb32b26b1bb2fb23b1ab2eb22b19b2db21b18b2db20b17b2db1fb16b2cb1eb15b2ab14b13b04b05b109efafbb0fb07b02b0eb08b01b0db06b03b0c99ca61b0b99ba61b0b998a5fb0b99da60b0a99aa5eb0a999a5db0a994a5bb09a31a11b00a30a10affa2ea0fafea2da0fafe9f2afaafd9f7af9afc92aa96af8929a96af8926a96af8925a95af8928a94af7927a94af7924a93af6923a92af5922a91af495baf3af295faf0af1807ad7aef806ad7aef807ad6aef806ad6aef805ab7aee7f7a90aed7eda8eaec7e8a8daeb8cbae9aeaa2da0fae8a2da0eae7a2ca0dae6a2ba0cab8843ae5ab6841ae4ab6842ae2ab5840ae1ab583fae4ab483fae3ab383eae1ab283dae0ab182cadfab082cadeaaf82baddaae82aadcaada2aa0ba8f820adba8c81fadaa8c839ad9a8a838ad8a8a84bad5a8984aad4a89837ad0a89834acfa89835acea89837ad0a88834acfa88835acea8880fac9a8780fac8a8780dac5a87804ac0a8780bac7a8680bac6a8680bac5a8680bac4a86809ac3a85809ac2a857f9ac1a84849ad3a83848ad2a83836acca82833acba82803abba8180aabea807f8abda7f7efabaa7e847ad1a7d832acfa7d827acda7d832acfa7c827acda7c801ac0a7b801abfa7b801abfa7a831acba79828acaa79826acaa79800abca787eeab9a7781eaa9a7680eaa8a7580eaa7a7580caa6a75802aa5a75846a9ca74846a9ba747fdaa4a737fdaa3a737fcaa0a737e7aa2a727e6aa2a727e3aa1a727e3aa1a71a29a0aa5883caaca5783baaba5783aaaba56829aaaa55818a8ba5482fa9aa53830a99a5382ea99a5382fa9aa5282da99a51825a98a517ffa97a50808a70a507fea6ea4f7eaa6fa4e7fba6da4d7faa6ca4d7e1a69a4c7e5a9fa477e5a9ea477e4a9ea477e2a9da467e2a9da45817a6aa447f0a6ba437e0a65a427dfa64a417dfa63a417dea62a41a28a09a2f824a4ba26823a4aa26823a49a26822a49a25821a48a24845a68a23844a67a23844a66a2381da40a2281ba40a2281aa40a2281ca3ca22819a3fa21816a35a1fa27a08a1c7f6a3ea1b7f5a3ea1b7f4a3da1b7f3a3ba1a7f2a39a1a7eca37a197f2a39a187f1a38a187e9a3aa177b6a20a167dca36a157eba34a147dda33a137dba33a139f69f49f59f39f09f19ee9ec9ed997a5c9e99ab9ac9c6996a5a9c39a79a89ad995a599aa9a39a49a996fa329a699f9a09a596ea1e9a29689699a196da1d99e99398898099298797f99198697e99398897d99098597c98f98497b98e98397a98d98297998c98197898b97797398a97697298a97597198a97497098996b96a96ca1296792194a96694996296588f8d49658818d39648808d396487f8d396487e8d396487d8d296387c8d296395e95c95d95a95895992093595778b8c59567888c495678a8c39557878c29557898c19547868c09547858bf9537848be9527838bd9527828bd9527818bc95193494b9508548bb94f7678ba94e7668ba94e7658b994d7648b994d7638b894c7628b894c6fd8709406fc86d93f70087393e6fa86f93e6f686e93e6ff87293d6f986c93d6fe87193c6fb86b93b6f886a93a6f786993990192d93892e9369378fc9309318f692b92f8ec8fd92c91f90d91791f90c91691d90b91591d90a91491c90991391b90891291f90591191e90491091a90790f91990690e9189029039008fe8ff8f08f88fb8e28ee8fa8e78ed8f98f78f48f58f38f18ef8f38eb8e88e38e48e68f28ea8e58f28e98e18df8de8e07da8918dd7da8908dd71288a8dc7118868db70f8898da70f8888da70f8888d970e8878d87108858d770d8848d670c8838d670b8828d570a8798d17098788d087b8ce8cf87a8ce8cf78e8c78cd78d8c68cc78c8c68cc8c88c98ca71a7788b771a7788b67197778b571b7768b47187758b37147748b27147748b17137738b07087718af7177728ae71676f8ad70676e8ac7077708ab76d8aa8a876c8a98a774d89a8a67d98538a55bd7568a45bd7558a35bc7548a25bb7538a15bb7538a05bb75289f5ba75189e5b875089d5b974f89c5b774e89b74c89989874b89989871576a8977047688967057698955b673a8945b67398935b573889284e86888e76b79088d73578f88c70178f88b6dd75d8776da75c8776dc75b8766db75a8766d975a8766d87598756d77588756d675e8745d86ec8675d86ec8665d76eb8655d96ea8645d66e98635d56e88625d46e78615d46e78605b46e585f5b36e485e5d36e685d5d26e385c5b26e285b6e185a8597d884d8586c673f8576c573e8575b06de8565b16de8558128508526df7028517b581184f7ab81584c79c7ad8147b08108137c17cc7d77bf7cb7d67bf7ca7d67bc7c67d57c07c97d47be7c87d37be7c77d37bd7c37d27b97c27d17bc7c67d07bb7c57cf7b77b87ce7ba7c47cd7b37b17b47b27ae7af7a47a67ac79b79d7aa7a97a57a379f7a07a27a87a179e7957967987a779a7977a77997947917927935a073478059f73377f59e73377f59d73277e59c73277e5a273077d5a172f77c59b72e77b59a73177a59972d77959872d77957a6cb7615796cb7615786ca7615776ca7615766ca7615756c97605756c975f5746c875f58c72c75758b72c7575736c774a5ad6c37495ad6c27485ac6c17475af6c47465ab6c07455ab6c07445ab6bf7435aa6be7425a96bd7415ae6bd7405a86bc73d5a76bb73c6a970373b5a66ab7375a56aa73655958372b55958372a55858272955c58872855b58772755a58672655658172555758072455758072341e58572241d5847213fe57f7203fd57e71f3cf57d71e3cf57d71d57c5a471c57b5a471c3be6a86f53be6a76f43bd6a66f33bb6a56f23ba6a56f23b96a46f13b96a36f03b86a36f03b66a06ef3b76a26ee3b56a16ed3b46a16ed3b369f6e03b269f6e036d5676d536c5666d436b5656d33685646d236a5636d13685626d13695616d03675696cf3675606ce36655f6cd3655686cc3f35426ba3f35416b93f25406b83f55436b73f053f6b63f053f6b53f053e6b43ef53d6b33f653c6b23f153a6b13f453b6b03c45396af3c35386ae3c25376ad5285a36ac38d3a069e38d3a069d38c39f69c3a23a969b38b39e69b38b39e69a38a39d69938939c6983233a86972ff39b6962fe39a6952fd3996942e537e6932e337c6932e437d69236e3c169164e65c69064c65a69064a65a69064e65b68f64c65968f64a65968f64a65868e64a65768d64865668c64865468b64765568a64d65368964b65268964965268964965168864665068764564f68664464f68661764368561264368560d64268460364168360364168260364068160364068061263d67f61263a67f61263c67e61263b67e60a63967d60163867c60563767b60563267b60563667a60563467a6036356796036336785fc6316775fc63067661563f67561063f67560b63e67460e62b67361262a67360962967261662f67160c62e67060262d66f60262c66e61162866d60f62866d60c62766c60462766c60062466b60462666a6026256696146236686146226676076216665fe6206655fe61f66461761e66360d61d66261361c66160861b66060661a65f5ff61a65f60861965e5fd61865d5f55f85fb5f45f75fa5f35f65f95f05f15f25e15e85ef5df5e75ee5df5e55ed5dd5e65ec5dd5e45eb5e05e35ea5de5e25e95dc5da5db5cf5d05d15c05c75ce5c05c65cd5c25c75cc5c25c65cb5be5c55ca5bf5c45c95c15c35c829c52759729b52159629b52059529952659429952559329852459229752359129752259029451f58f29651e58e29551d58e29351c58d29251b58d29151a58a29151a5892905195891e43565721e23555711e33545701e135156f1e035356e1de35056e1df35256d1dd34f56c1dc34e56c1db33d56b1da33c56a31d37455e31c37355d55455355554d54955254d54855154c54755054c54655054a54554f54b54454e32237b53632137a53532037953432037853331f37753231e37653131e37653031e37552f31b37252e31a37152d2eb37052c2eb36f52b2e03c052a2df3bf52935735951834434851734434851634334751534534951434534951334234651228128851125926351025926250f25426050e25526150d22f22c50c22d22a50c22e22b50b1f729f50a4a64ca5094a64ca5084a54ca5084a44c950749d4c850649d4c65054a64b75044a64b75034a54b75034a44b65024a14b550149e4b450049c4bd4ff4a34c44fe4a04c34fd4a24bf4fc49f4be4fb4994c04fa4984bb4f94a04ba4f84a14c24f749e4c14f649b4b34f548e4b24f448c4b14f34964b04f24954af4f14944ae4f04964ad4ef4954ac4ef4954ab4ee48d4a94ed48d4a94ec4954ab4eb4934aa4ea4914a84e94914a84e848b4a74e74854884e64864874e546a4804e44684804e446647f4e346447e4e346247d4e245f47c4e146a47a4e046847a4e04664794df4644784df4694744de4674744de4614774dd45d4764dc4654734db4634724db4604714da45b4704d945646e4d845546d4d745946c4d645846c4d545746b4d440b40c4d349a4c74d249a4c54d14974bc4d04984bb4cf4904b94ce48f4b84cd49248a4cc4934894cb45e47b48445c47548345c47548245a46f48144344a45444444845344244945244144745144044645044044644f43f44544e43b43e44d43943d44c43a43c44b42943143842843043742742f43642b42e43542a42d43442642c43342642c43242042242541f42142441f42142341741941c41641841b41641841a40a40840e40a40940d4054064074044004024033ff4013fa3fb3fc3f93fb3fc3e23dd3ee3e43db3ed3e13d93ec3e13d93eb3df3d83ea3de3d83e93e53dc3e83e03d73e73e33da3e64154123d34154113d24144103d141340f3d03f83cc3ce3f73cb3cd3d63ca3c73d53c93c63d43c83c50e12de3bc0dd2d73b10e02d63b00df2d53af0de2d43ae0dc2d33ae0db2d23ad0da2d13ac0d82d03ab0d92cf3ab0cb2b63aa0ca2b63aa3a63a33a739338f39839338e39839439139739439039639238f3950c91ae3640c41ac3630c81ad3620c41ab3620c71aa3620c31a93620c61a83610c61a83600c51a735f0c21a635e0c11a535d0c01a435d06818b35c0bf18235b0be18135b3a535a35838834d34138734c34038534b33f38334a33e20c22633b20b22533a20a22433920922333820922333720922333620822233520722133420722133320322033220221f33120121e3301fa1fc32f1f91fb32e32830f31932c30e31832b30e31732730d31632630d31532430c31431130b31331030a31232d30530932a3043083253033073293023062f92f62fc2f82f52fb2f72f42fa3012ed2ea3002ec2e92f32f02e82f22ef2e72f12ee2e617129e2e217029d2e12d82d92dd3a12db2da2bd2c02ce2bd2c02cd2bc2bf2cc2bc2be2cb3882ca2c23862c92c12b72b82bb37f2ba2b91b31cc2b519719d2b419619c2b319519b2b218e19a2b118c1982b018d1992af18017d2ae17f17c2ad17e17b2ad1ba1ca2ac1b81ca2ac1b91cb2ab1b91cb2aa1b71c92a91b61c82a81b61c82a71b61c82a61b41c72a51b51c62a41b01c52a31af1c52a30bd0e52a21761782a11751772a004615d29a04115328f04015228e03f15128d03e15028c03d12828b03c12728a02111d28928528328728428228625e25a25f25c25a25f25d25625825b25625724023c23723f23a23624023b23527d21d21328021c21227421b21127221a21027b21920f27921820e26f21720d27e2162062762152052762142042422001fe2411ff1fd1f31f21f53a42dc1f41e71ea1f11e61e91f01e61e91ef1e51e81ee3822c61ed3842c81ec3812c41eb01d0631d927c1d81c427f1d71c32731d51c22781d61c12711d41c027a1d31bf2771d21be26f1d11bd2691ce1bc2681cd1bb2661d01b22651cf1b12531a31942531a219324e1a11922521a019125119f19024d19e18f23918a18723818918623818818523118417a2301831790b50b617405f0e417305e0e317305d0e217215615715c26815b15813313514f13213414e13313514d13213414c12b12e14b12a12d14b12912c14a25314913925014813824f14713724b14613624613c13124613b13024413a12f22911c11b11a1181190f91021150f81011140f60fe1130f71001120f70ff1110f50fd1100f50fc10f0f40fb10e0f30fa10d27516f10c27316d10b26b16c10a26a16410926f16310826f16210727316a10627316910526a16410426c15f1032341240f22331230f10ec0ee0f00eb0ed0ef1f81170ea0600610e90e60e70e83822c50d73842c70d63802c30d50d40cd0d10d30ce0d00d20cc0cf0bc0b80b727516e0b127016b0b02701660af26f1610ae26e1610ae26d1600ad2731680ac2701670ac2701650ab26c15e0aa2641550a92641540a80980970a709e0960a609d0950a509c0940a409b0930a309a0910a20990920a109008f0a026715a09f07e08308e07d08208d07d08208c07b08008b07c08108a07a07f08924a14308824c14508724814108624513e08524313d08407507307907407207823212207723212107622812007122811f07006d06b06f06c06a06e1f61160690670650660ba0640620550540570bb05c0560b405a0530b30590520b205804f05104b04e05004a04d04804904c01101704701001604726715904504404204324c14403b24914203a24814003924713f03823e12603723d12503603502d03103402c03003302d02f03202c02e02b02502802a02402702902302622711e02201f02001e0b905b01c01a01901b00600901501801400f01801300e00b00500d00a00400c012008007002001003000000000
  z >>> (36*(i%2048)) &&& 68719476735
def blob3 (i : ℕ) :=
  let z:=if i < 2048 then 0x52b00021f6a5400043ed3fa00087da7e80010fb66200021f4c8f00043e948800087d290c0010fa4f780021f493900043e923400087d16880010fa2cd80021f459900043e8b3000087d27f00010f952100021f0a4100043e13da00087c1a440010f834800021eead300043d8b3400087a9a380010f44fc80021e69f800043cd3ee000879a7d80010f34fa80021e69f400043cd3e400087926600010f24cb80021e499600043c8d1e00087896380010f12c600021e2a9500043c1528000877a9d40010ee54c03221daa9706443b552c0c8876a8981910ed51283221daa24062c3b53dc0c4876aa581910ec421831e1d669e02443a90820c6874ab0c5230e85610a461d0ac1148c3a157c2918742af45230e855e0a461d0ab914843a10b628f874214851f0e851909ea1d09ff13943a17ac32b873af506570e75e98cae1cebd1195c39d79c32b873ac4c6530e74358ca61ce86a194c39d7783188739e144550e657a8c421ca59700043913f60008719d341610e24320ca61c2863194c384eae28f8701c780010df3a6028a1bc750147c375bd050d837b33800106e70212820dad5123b41b10bc328835a17465106b4070ca20d63f900041a8e9e28e83499c00010683a5828a0ce9990004198e9c28e8328b6c0010641f780020c673405141896c02c482eaea055d05c3d184d60b673b1474164e7428e82c992800105839982860ae2da00041587da00082a9cc81410541dc00020a615b0004148440000828a501f7702f49fbc5205a37d791c0b06faf158158df1e2b02b7b7b966052f6e72cc0a5d22e59814bdb5cb10297b63962052e9072c40a5ed6e56814bda9cad02973a3956052e7372ac0a594ee55814bf09ca50287e03942050fbf72840a1f88e428143f0dc850287dfb906050fbe727c09df7ae40813b20400101d640000203a9d0000407539600080ea72800101d4e4000203a954000407525600080ea4a800101d490000203a56b0004075314e5780e1831ca901c1bdb93602438e0004040386000807870800100f7b3b8a6006f66714c00decae29801bd91c5300365a38a6006cb3714c00de30e138013c5dc2500178bb84a000e6a71c3fe9fb6e3a7fcbf69c74ff97ad38e9ff2f5971d3fe5e12e397fcbc21c72ff97b0b8fdff09b30003fdd3640007fba6c4000ff74d80001fee9af0003fdd35c0007fb96b8000ff72d68001fee5ac0003fdd30ee287fb261dc50ff54c338a1feaecc708bfd0c2e0007f79858000fef3098001fde6120003fbcc220007f79840000fef3078001fde60e0003fbc74a0007f78e90000fef73538ddfdce6971bbfb82160007f68424000fed650b9a1fd83680003fac6ce0007f58d7c000feb0848001fc61080003f8c6f4e1a7eb3eddbccfcd7d9378df9afb16f1bf35e14de27e63ed9bcafcb786b795f96fb06f0bf2de0ede07e53245bbefc94b18001f909620003f212c20007e4182c000fc83050001f906090003f207620007e41820000fc73038001f8e5bf0003f1cb7c0007e38784000fc70f00001f8e0ff0003f181fc0007e3260dc7cfc55798001f5aa7e0003eb14fa0007d629c4000fac52d8001f58a580003eb0f5a0007d5a998000faa5328001f54a6f0003ea54da0007d4a9ac000fa95340001f52a670003ea54aa0007d4a950000fa95298001f525a10003ea0b300007d41b64000fa736b8001f4e6d50003e98b2e0007d29648000fa549eb821f3093e765bdc86f4e1a7b4bd058e4f60736b1c5ec0e6c638bd81ec6c6f7b03d898def60747b1bdec0f406373d81e7ec6e7b03a358dcf60652b1b5ec0f3d6363d81da6c5b7afbb498b6f5f768b16debef0f62bbd79da0c577af3b3d8aef5e764b15debcece62b3d79d9ac557aea7b0000f554f58001eaa9cf0003d553920007aaa71c000f554e30001eaa9460003d552520007aaa4a0000f5548f8001eaa5aa0003d54bfcc6b7aa3afd892f531bcb171e961c20003d29e78c227993ced844f3279d3089e64f396113cc9e70c2279932c9844f32658b089e649856103cc5d90be67983b1d7ccf30707af99e60ec65f2bcc1d8abe579838397caf307052f91e60e0a5f23cbdc12be3797b5797b4f2e78630e5e5af0b61cbcb5cbac387963971870f2c6f7b0dde569856103c99308c2079326b8000f254d68001e4a9ac0003c95356000792a698000f254d28001e4a9a30003c94b580007928da0000f241b30001e486060003c88c0a0007911810000f223018001e446020003c88c020007911800000f222ff8001e443a30003c887440007910e84000f220838001e421060003c8420a0007902569936f1f1b28001e2c35e0003c586f0c047833b0d6a2efc7612d45df8ec15a83bf1e0ab4f77dbaf169eefb75dad3ddf6eba5a73bedbe0b4d77d3ae5698ef96482d2ddf09600003bdd2be00077ba578000ef72fe8001dee5fc0003bdcbf600077b97e8000ef72de8001dee5bc0003bdc3b600077b0768000ef607e8001dea0fc0003bd52b2c4177a3528356ef36a486adde6d4a0d53bcda921aa779b520352ef36a386a5de6bb80d4bbcda601a7779b4c034cef35110615de4a210c2bbc9a661a1778b4bc342ef16970685de2d2d0d0bbc57641a1778aec4342ef167f0681de2cfd0d03bc59f21a0778addc33eef167c0679de2cf70cf3bc59ec19e778b3d433cef15ba8679de2b740cf3bc59b219d778b36033aef167e0665de2cf40ccbbc5a62198778b4ac330ef16950661de2bb00cc3bc59f6197778b3e832cef15bb0659de2cf30cabbc59e4195778b35c328ef166b0651de2cd50ca3bc59a8193778abb831cef16990611de0d2c0c23bc15f61837782880302ef050f8601de0a1c0bfbbc143c17e778353c8a4eef6a71149dded4f228bbbda9c451777b53c8a0eef6a71141dded4d2283bbda98450777b52c8a0eef6a31129dded46224bbbda8c448777b47c85eeee68f90b9ddce0d2a23bb5c18544776b740a86eed6e7950dddadd02a13bb5b9e542776b738a84eed6e69509ddae0b29ebbb5b9853c776b730a76eed6a29111dd8d442223bb1a864447763508888eec69b1111dd8d352223bb1a3a4447763470888eec68d9111dd8d1a2223bb1a324447763450888eec6871111dd8d0d2223bb1a18444776342c888eec6851111dd8d092223bb17104437762e1c886eec69f90e9dd8d3e21d3bb1a7a43a77634f0874eec68c10e9dd8d1721d3bb1a2c43a7763454874eec68990e9dd8d0721d3bb1a0c43a7763414874eec69d90dddd8d3a21b3bb1a7243677634e086ceec69b90d5dd8d41216bbada8042d775aedc858eeb68f10a9dd6cef2153bad9e0429775b3b8850eeb6e494d5dd4dc829abba9b8e53577536e8a6aeea6b414d5dd4dc929a3ba9b90534775371ca68eea6e314d1dd4dc529a3ba9b88534775370ca68eea6e014d1dd4dbc29a3ba9b7653477536e4a68eea6dc14d1dd4db729a3ba9b88533775370ca66eea6e114cddd4dc1299bba9b7e53377536f8a66eea6db94cddd4db6299bba9b6a5337752fdca66eea64705f5dd2a230be3ba4d3812a77434d0840ee75ac907ddcea2c2083b99ae0528772b598a4eee56b09499dc8bb80d4bb8d7d2450771300ca84ee15ba0679dc0b720cf3b816e219e7702db833cee05b68679dc0b730cabb816d81957702e1c886edf5c3110ddbeb85221bb7d70844376fae0c886edf5c110e5dbeb8121cbb7d7ee53376f2fd8a66ede5f994c9dbcbf22993b797e253276f2fb0a64ede4f40619dbab7821a3b715e400076da9f0000eda53d8001db4a640003b694c600076d2988000eda52d0001db4a570003b6975e1a976cafa089eed86011505daeb700cf3b596de19e76b2da833ced65b48679daca7f0ce3b596d619576b2da032aed65c2910ddaab83221bb5554044376aae00872ed55bf90e5daabf5299bb517e853376a2fc4a64ed45f814c9da8bef2993b514c20007592980000eb252f8001d64a5e0003ac94a40007592944000eb25280001d645960003ac4b280007589b60000eb036b0001d606ac0003abcb22000757159c000eae52f0001d5aa500003ab5498000756a92c000ead5250001d5aa490003ab54900007569658000eac2ca8001d585930003aac8cc000755a4f1ab8e8e49daeb1d18e674883995ccc910732b92d21ee65789a435ccaf12486b995c9490c732b925218e657242431ccae8b485b99194690a7323289214e646b7a38dcc6dfe471398dbfa8e2731b7f11aee626fda35dcc4dfa46bb989ad88d773135ad1aee626b5235dcc4df946b3989abe8d573097c5212e602f82425cc0d5d46a397daba8d372fa6a0000e534d38001ca69a4000394d24e000729a498000e533db0001ca67b5000394cf620007299a20000e532d48001ca65a8000394c3820007270dd91cae4c1baa395c98e4743bb8d5c8c87771ab9150eee3572221ddc6ae4343bb8d594087671a327d0ece344c121d1c66d593e7b8c9ab07cf719355cf9ee326ab1f3dc64d553e738c9aa87ce7192eecf9ae315d69f25c60bad3e4b8bdbe88b97172e4916ee2d75c22f1c58eb745db8b1bec8bb7163ad9174e2c75aa2e9c58eb445d38b1bea8ba71637d1172e2b6f9a2e1c5639f000389873c0007132bb4000e255270001c48a4d00038913ce0007122798000e244f18001c489e200038915e21a8711b004a82e225801139c42a5d0c8b8814b819171020f4322e2041e0645c4083a0c7b8817dc53270fa2b4a62e1f45594c5c3e8aa298b87d53e44270f2a78884e1e4521105c3c8a3220b87914444170f2274870e1e3438001c3a6860003874d0a00070e9a10000e1d33e8001c3a67c0003874cf400070e96ac000e1d2c50001c3a589000387439000070e071c000e1c0e28001c365f90003864bf000070c97dc000e192fb0001c325f50003864be800070c97cc000e192f90001c3239d000386073800070c03ec000e1707d0001c2e5b44a838592b0b8f70a8ddd060dee6a99e0dbbcded3c0b775bd87816eeb7acf02ddd6949e05bbad283c0b775be47826ee37c4f04ddc6939e05bb6dea3c0376dbd27806edae5cefedda5cb1dfdbb4b913bf376572077e6ec97b4000dd84ae8001bae95c000375d2b60006eb97b0000dd72f58001bae5e90003758b760006ea96e8000dd42dc8001ba81d9000374c3b00006e983dc000dd207b0001ba493a46437455f40d96da2be01b2db45498361b68a9306bb6d15240d16da2be41a0db457b8341b68a90067b6d14320cc6da2860196db4548830db68a8c06136d15160c26da2a28184db45448309b68a8806136d150e0c26da28a4184db450d8309b68a1a06136d142e0bc6da2858176db450a82e9b68a1105bb6d14200b66da283c16adb450682d1b689ea05a36d13e20b36da27c0166db44f502a9b689e905536d143a0ca6d9a850194db334e812db64a4f03f36c54180816d82a0c1aadaf5410351b5ea7706a36bd4ee0d36d7aa0419cdaf5400335b5ea13064b6bd4ec0bf6d7a9d817cdaf50902e5b5ea0a05cb6bd4160b86d79a6c098dae34d0131b5c69902536b8d3004a6d71a5c092dae4ee01edb5aa8f06bb6b151c0d16d62a34186dac5438309b58a8606136b150a0c26d62838156dab4f482a9b56bb914d36a96fc29a6d52b2c534daa5650a69b54ac9146b6a959028d6d52b0051adaa55f8a35b54abb146b6a957428d6d52ae051adaa5590a35b54ab1146b6a956028d6d52abc51adaa5570a35b54a40146b6a956e28c6d52ab4518daa5db0a09b54b7d14136a976a2796d52d684f2daa51989e5b54a2e13c36a945a2776d52ecc4e2daa5ab89c5b54a3913836a947826e6d528ec4dcdaa51c09b5b54a3613636a96aa26b6d52ed04ecda95aa08b1b50d67195b69d7b032b6d3af5c656da75eb0cadb4ebd5195b69d7a832b6d3af4c656da75e90cadb4ebd1195b69d7a032b6d3af3c656da75e70cadb4ebcd195b69d79832b6d3af2c656da75e50cadb4ebc5195b69d78832b6d3af0c656da75df0cadb4ebbd195b69daca32a6d3ac4c652da75890ca5b4ebc218cb69dac43186d3af04630da76b00c5db4ca37137b69546c26c6d2aa944aeda451d0961b46bba189368975c3116d11f201a6da13e382f9b427c405f3684f6e0b86d0adf052cda05630a59b40ac614ab68158a2956d02b14528da05620a51b40b7b140b68156a2816d02ad4500da055a0a01b40ab413fb68156627f6d02d604ecda051f89d9b40a3f13ab68147c2756d028f84e8da051e89cdb40a2b116b67d45422d6cfad4c456d9f50188adb3ed6418f3679ac631e6cf2f2463cd9e5e40c79b3cbc718f367978c31e6cf2c3c63ad9e5870c75b3cb0d18eb67961631d6cf2c2463ad9e5868c71b3cb0c18e367961631c6cf2c28638d9e5848c71b3cb0818e3679ac03176cf2f0062ed9e5df8c5db3cb0718b36796083166cf29e81acd9d5420309b3aa7906136754f00c26cea100184d9d41f8309b3a83e06136753be0906ce2774120d9c4ef0239b38ac714cb66d56c28c6cdaab0518d9b5558a31b3685a146366d0b228c6cdac40652d9a58a0c9db34b11193b6696203276cd21a864ed9a4348c9db34a35132b6654682656cca8d04c6d995830ca5b30b05194b66160a3276cc20e41acd9741c0309b2e837061365d07e0c16cba0f8182d973e08301b2e7c0060365d0b82996cb2168518d9642c0a31b2c85114636590a028c6cb1f58516d964368ca5b2a86c194b6550dc3276caa1b464ed954360c9db2a82c193b654f8c0d26ca1f1417ad943e182f5b287d814a364cfa627f6c9a098638d924120c71b246d40003644da60006c89ee41a4d903dc82f5b207b805eb640fae2946c79f484fed8f4128c71b1c82318e36390ce3296c6a19864ed8d4328ca5b18856132362d0aa2606c5a1504bed8b4210979b166d003d36293b80756c528c4496d895818c39b10b02187362146024b6c3a8bc494d873c481f5b0c78e1293614ff830e6c21fd461cd833fa0c39b066a703a3608d9e06b6c11e30492d813f10915b026ab0003600d540006c01e200f8d7f3c68949afc7fb18735f4ff430e6be9fb461ad7c3f60c35af8a4700035ed3c20006bda780000d7b3da0001af67b300035ecf640006bd9c68000d7b38c8001af67bd05935e8f7e0af6bd1ef415ed7a3de02bdaf472905735e8e4e0ae6bd20dc158d7a3dd82b1af47be054b5e90d83296bca0ac64ed794148c9daf2822191b5e503e3236bca074646d794068c8daf280c191b5e4fb22986bc213c516d783ea8a2daf07d1144b5e0fa82876bc1cf050ed783e60a0daf0865194b5dcffe3266bb9ff863ed77417823daec82e04535d905a08a6ba9a30112d752310001ae866403535cccc80696b99e2c488d723c5890dae483612eb5c4f7425c6b89ebc4b6d713458219adc679042b5b8cf00846b71194000d6d2320001ada46300035b4c8eaef65815c4f60c9d3231eb9938e012a6b1f5c0e54c63eae80a52c7c71e952d8f6e3c2a5b1edc0c54a63db814a94c7b70015258f6c462a431ed93454663d3264a8cc7a2f795158f25ee2a2b1e5aa452463c2e7ca48c785cf14918f0b9d29231e15d252263c2e70a46c775cd948d8ecaf0290b1d4d04000635199c000c6a57606958d2c002a0b1a116454063421cca7ec6857f91398ce7ac000319916453e6329a28000c6434480018c86810003190d0000063219fc000c6433300018c8585000318cb08000631a0ec322c6252306418c4a450c8318906a1906312fb4a64c6145614c58c28aa298b18553a4426302a70884c6045091058c089e220b1813ca00062fa790000c5f3d580018be7aa000317cf5200062fa2a4a60c5e43894bd8bc870297b1790de52f62f2188a5ec5e43094bd8bc860297b178aac52f62f1554a5cc5e42f94b58bc1c0000317437e00062e86f0000c5d33f00018b467b0003168a3000062d145c000c5a28b00018b45140003168a2600062d1620000c592c380018b258600031648d600062c8718000c480e20001890374295311dc064a161b380c93ec36701127d86cc4524f30d988849e61b310c93cc3664f127186ac4224db0d529e49a61a2e688eac335cc91d5866b9823ab0cd5d0474619ab9c8e8c3357311d1866ae5239b0ccf944726191f088e2c313d411c18608a6226b0bca3200061720d034ac2d33b8001858d2628630ada4a50b615b490a16c2b6919429856d22284b0ada42508615b480a0ec2b5ca9419854b94282b0a91404406149d6c87ec293ac90fd85275421fb0a4a2a0006141000000c281ff80018503fe00030a0cec00061399bc000c27337000184e4ad000309d06418a6131cc4312c26398062584c72f0c4b09971c504612ae34a08c242f5000183e5e8000307cbce00060f9798000c1f2f2800183e5e4000307cbc600060f9788000c1f2f0800183e39b000307873400060f0e64000c1e07c800183a0f800030750d032960e20ac64ec1c4150c9d838828193b07104e32760e2088646c1c40f8c8d83881e191b07102a32360e2034646c1c366800183671c0003068e3600060d19b4000c1a33600018346680003068e3a00060c9c60000c1938b800183266a0003064e500a860c1cb013ec18395827d83072804fb060e4c09f60c1bdc13cc1836902c582e6d2056b05d02431b60b2040636c163a40a6182a747145b054e8c28760a9c2450ec153708a4d8286df13f3050e9409f6099ca813ec13391827d826722048b04ceb02886091d10510c1239f0a0d82474313db0490ae3146089ff4626c1135300018206a50003040d480006081ac80f2c0f35881dd81e6b003bb03cff230e6071fe061cc0e3f98c2d81c6bf12b3034d722526069ae04a4c0d3f58c318187ea1863030fd230b6061e28484c0b35409058166a9120302ce9225a6049c7c4b2c091c68001810672040301cce207f603998c0cac06328019180c662031b0188c20006028d3c000c05163000180a5b33c9afacce67925f506c8900b8c1b991fd716b9322c2d28bc00005a49d70898b48452912d68e8330d2ad185c40005a29008000b44678915d686b6722bad0d6cc4575a1ad948aeb435b2115d686a0922aad0d6c64565a12d888a8b415b091516829530002d012a40005a0177c000b402ef000168089f2202cfceb443f59f9d5887eb3f3aa90fd67e75221facfcea243f59f940c87eb3f28110f567e8310c52cf8e5c18959f0fe8000b3d170800167a2e00002cf495800059e1004000b3c2ec000167675321f2ce8e5a18959c8b7c000b381f9800166e795229acd8b7000059a96dc000b342db00016685b50002cd03ae0005998758000b330ea80016660f50002c981e8000593175c000b252eb000164a5d50002c94ba8000592974c000b252e9000164a5d10002c94ba0000592973c000b251cc0001648644288ac541e600057083c8000ae11d81b39302393233a5447184604a3aeac66691961f0cc9232ae417a246188033048bb0fc6609175d50cc122ec3d197a45d87832f48ba33065c9175d10cb522cba1196a458bba32c48a97706589155718bcd22879f179a4515c42f248a1e785e49143ce8bc522679c178244cb202ef48911bc000908368829120e6d104a241d02231b483203c6369063700a4920a6de13ea414cca000482207064a90340c0c95206814192a40d042323481a08064690340d8c8d20681a191a40d032323481a05c64690340b0c8d206813191a40d016323481a0286469034048c8d206808191a40d00e323481a01864690327a8c852064f4190a40c9e632148192646409034028c8d204804191a40900631b480a0086369012790c69202801192240100032248013c462a8ff23700011fc46d00023f88d200047e91a00008fd35781e11f87f718723ecfec30e47d9fc86168fb3f88c2d1f66bc12aa3e8cc200047c9ab80ec8f835701cd1f06b7126a3dccc000047b197c0008f63f80c2d1ea7ef185a3d4fdc30b47a9f986168f52740c1d1ea4e7183a3d49cc30747a939460e8f52720c1d1ea4e3183a3d49c230747a92606088f524b0c111ea7e418523d09c430747a138060c8f424b8c111e87e5187a3ccfc62ff4799fa06128f23f38c211e24df182a3c092a3034781a5847e8ef34a88f91de69411e23bcfc22fe4771f805fa8ee32f01891da65d030a3b4c9e0604769f7c6048ec3ef0c051d84de18023acfba2fc4751a345f68ea1a700011d234d00023a458a00047483c40008e807800011d00ee00023a09662fa47393645f28e619b8bdd1c851200023847fa0004708ff00008e117680011c22ec00023845ac00047091a80008e01ed80011c02eb0002380e2229746f9d185148df3840a1d1be707143a37ce1e28646f9c3850c8df26b8a151be73d1352378e1426746f1be44cc8de377829d1ba72504fa374dec09e46e9bd013c8dd377826d1ba6ec04da37492809b46e99ac0008dc23d00011b847900023707d200046e0fa00008dc1f100011b8721046a36cde208c46d9ba41168db33480011b447800023687ce00046d1b0c47a8d92b308ed1b265102fa3487d805e46906f80008d10de80011a22e400023405c60004680fd45ec8cf1b90be119c3f417aa334b9c00045b1c583488b51f880011682d200022ccb9a00045897300008b12e5800116258100022c4e2a1884581c4c3108b025906211602d100022bc41400045785940008af1f8800115c33500022b84500004572e9855a8a85d38ab1150ba615622a174a2ac454232c5568a84650aad1508c915522a17482a9453ae8c5528a72ed8aa11385da154226c8be2a544d1c4052e8993a28a2913270c143a264e0c28744c9c1050e8993868a1913270b14322649ae28544c9cd44c489837c09851306dd149225cdb827d44b8b6400089616f000112a2dd00022545b800044a8b5400089516a000112a2d3000225459a00044a1bb814e893392027d1266f504f224cde609e4499bc813c893377026d1266eb04da24c92809b4499b30146892366024d1243f000022447cc0004488f940008911f200011223e100022447c00004488f7c0008911eb8001120720044223cde00874478fb800088e1f1800111cb5f161a2356b82c2446ad7858288d5ae8b0511ab5c160a2356b62c1446a82058088d5038b0111aa0615fa234f302be4461e6057a88c35f09551126bb12aa22498c2544449ad849888935a89311124c012422245b00004440b5c00088816700011103da000221c5980004438b280008871eb000110c3d500022187a80004431a8c0e488535101c910a48d0392214d5a06d4421a7c0d888424481a110846c000220c7a60004418f480008833ca0af110456511ba204ac0236440957c46a8811ec815d1003d802b220077e05544012e046887f25b08cd0fe67515da1f8ce82ba43f0a9000087d15180010fa15500021f41da00043e03b000087c07480010f83f202a21ec7d605343d86e800087a0dc80010f42c900021e458e00043c80900008531fb9170fb63d022d9f683622a73c80d7454c78f3810a5cefa70114b9df4e0a2873be9c0c50e77d37e0a1cefa7001431df4dfe2863be9bf850c77d37e8a18efa6fc1431df4df62863be9be850c77d26b0a14efa4d51429df49a82853be934c50a77d2138a10efa4261421df540a2a03be169c00077b36d89f4ef44c913e1de899027c3bd1b2c1267791070000ef02ea0001ddc9a42693bb13484d07765020a7ceea79714f9dd53fc29e3ba9e1c53c7752d30000ee85a50001dd0b480003ba168c0007740ea0000ee61d30001dccd7a2553b91ae84aa7722638950ee44c512a1dc89882543b9130c4a87722610950ee44be12a1dc884a2533b910904a6772211094cee44c11289dc884624f3b91ad048e771359891cee24bf1231dc4d420723b81a800e477024601c8ee048b0391dc041a0003b7883000076f1748000edc2e80001db8d260673b69a480ce76d2408198eda2090001db04100003b607ec00076c1738000ed62e60001dac5ca0003b59e5853a76a3c30a70ed44bd1281da484224e3b49b0847476836088e4ed04bc11c1d9c9762383b393444647661fb08c4ecc2b61179d948ba29b3b20cd046076310c0148ec41540001d841de0003b003a000075f10d08b8ebc2190fd1d74b060003a116080007422c00000e8457f0001d08afc0003a115ec0007422bd0000e845790001d08ae60003a11b9814c7413768274e826ea04e9d04dd009b3a0924c136741249026ce826e604c9d04dca0993a09b9013074120b8258e822d00001d0059e0003a005880007400b08000e801600001d002960003a005280007400a48000e801480001d007bc00039f8f7400073f1130000e7e2250001cfc43c00039f887400073f1020000e7e6c002d9ce4b1e05a39c87480007380e88000e702cb0001cdc2b400039b8f700007361108000e6c20f0271b2004600036383ac0006c60a90000d8a1530001b1071640d2ec874054459e0e78a88b3a1b4150962d18c1752af231c2e855d46285d0aba8c40ba15751861742aea3082e855d3d205ccaba8c10b9157117e1712ae23002e055c38a0620ab67120c4156c9621872ad8f0000055a1148000ab42270001568afa0002ac95d40005592ba0000ab217900015602c80002ac058c0005582d005bcaae59f0b7155cf4c1342aa1e9c2665543d384c8aa87a20991550f421322aa1e982625543d284c4aa851a0981550f4012f2a99e8025c5531fc04b0aa43f809595485901692a791f02d853a23d85b4a724770b594b056816a295906824c5251e70064a400e4000147c37600028f085c2d051d10b059ca382020b3146cdc60a52809b9c1385013738268a0249104d140492009a2809b8c12e501371025ca0241604a940491e083280123c1045002bc00009fe3be00013f877a00027f0ef00004fe1ae00009fc35b00013f86b400027f0e280004fd24402489f822400013ec44600027d88880004fb10e00009f621b00013ec40600027d88500004fa0a380009f215e00013e02ba00027c05700004f80a100009f014100013e028000027c087c0004f70ac80009ec57c00013c0aee00027815d80004f02b900009e039700013c072c00027812280e44ef24381c49de41503813bc90c06f27790500dc4ef0af80009dc14600013b828a00027705100004ee0a180009dc21500013b442600027688480004ed0ff80009da1fe00013b439c00027607280004ec23f01649d647d02c13ac420000275081c0004ea0ab00009d213f00013a47d405126e8fa80a04dd0dc00009b81b7000137036c00026d86d40004db0a880009b415000013682ec04d26c167025a4ca0a780009740ea00012e41c400025b8ac824a4b51e884d896820000b92c01c200025784f40004ae0d784a48b41ae094916835a12822c903c24e44715984908661e309190c836612221884782424300e4800083c40e00c10743f800020e04f800041b0a7005483213c00a106029a00020584ec00040b08d004c81402200010240420002048080000408070000080e0df000101c06200020300c80004050d6046479e79b01d8d2c90a0921a507d80003491ac80006900460000d1cf3403a1a31e6407434628800e468c50f01c8d18d940381a2917806e34524201c46884830388d108260701a210480e0344241017468641102e0d0c3ea0001a107d00003420f880006841f00000d086b00001a08d5c0003411ab00006823550000d0408a0001a001100003400f9800067e1f20000cfc3de00019f87e400033e0fc000067c1f70000cf808600019e810800033d020800067a2b00278cf069803619d80f000033a08f80006721200000ce040c02f19b07f402c2b906f00005700dd0000adc06000015a84740582b108a846042211508b88441c60db102844c050201089809c4020dc01585dc22802e0ac045005a15808900482ae112007855c03e00009d007800013900e000027001b00004dc1b402908e009801c11b012803408002a00d00fc03a00001f003000003d008800006a01000000d00160000198000000000 else
    0x962cb1658b1d6961cb163a32c2962c7425832c58cb4b0658b1ce9604b1632b2c0962c73657f2c58ca4afa58b19395f4b163252be962c6b257b2c58d5caf258b18d95dcb163192ba962c6465732c58c84ae258b18f95bcb1631d2b6962c73256b2c58e5cad258b1c8959cb163932b2962c24a5632c58444ac258b091957cb1610f2af962c21a55d2c5842caba58b084956cb1638f2ac962c2065572c583b4aaa58b1c6954cb1638b2a8962c1c254f2c58e1ca9a58b061952cb163852a4962c13a5472c58304a8a58b04d950cb160992a0962c12653f2c5825ca7a58b04894ecb1607f29c962c7065372c58e04a6a58b1bd94ccb16377298962c6ee52f2c58dd4a5a58b1b894acb16073294962c0ce5272c581d4a4a58b1b5948cb1606f291962c0c65232c581c4a4258b0339484b1636928f962c0ca51f2c57ceca3a58af97946cb15f2728c962be465172c57cb4a2a58af92944cb15f23288962be4250f2c57534a1a58aea6942cb15d45284962ba2a5072c5743ca0a58ae86940cb15d13280962ba264ff2c57c7c9fa58af8e93f4b15f1b27e962ba7a4fd2c5742c9f658ae9d93e4b1595d27b962b2b64f52c57c449e658af8793ccb15f0d279962be164f32c57c249e658ae9f93ccb15d39279962ba6e4f32c574d49e658ae9993ccb15d09279962b2ea4f32c565c49e258ae8393bcb15925276962b2524eb2c574149d258ae8193a4b15957273962b9fe4e52c573f49ca58a995938cb15329270962a64e4df2c54c949be58a9919374b1528726d962a5e24d92c54bbc9ae58a9809354b15301269962a5fe4d12c54bf499e58a97d933cb152f9266962b9f64cb2c5656499658a9769324b152eb26396299064c52c5321c98658a6409304b14b9325f9628e264bd2c51c4c97658a38192e4b1470125b9628e1a4b52c58a2c94258b18091a4b15cf91d5962bde237f2c573dc6fa58ae7a8de4b15cf31b9962c3163612c585ac6be58b0b18d74b1619b1aa962c2ee3532c585a46a258b0d28d14b161791a1962c2e63412c5869c66e58b0ca8cd4b16175199962c48e2f32c58d3c5d258b11c8b9cb15f75138962c08a25f2c57d9c4ba58af5b8894b15d7b111962bb2a21d2c572f43f658ad5087e4b15ab50d6962b1d21ab2c5570435258abe28684b157c30d0962af7e1a12c55ef434258abdd8684b157b90d0962af6e1a12c5575433e58abe08674b152230cc9629b261972c5427431258a84d8624b150990c4962a12e1892c5425431258a8498624b1508f0c3962a11a1872c5422c30a58a844860cb149570c096292aa17f2c5254c2fe58a4a885fcb1494f0bf962929a17f2c5252c2fe58a4a385fcb149450bf962a12217d2c525242f658a54e85c4b148190b7962c6b40012c58a2000258b1100004b1621e000962c4100012c5864000258b0c70004b1618c000962c2cc0012c5859000258b0b00004b1615e000962c2b80012c5856800258b0ac0004b16156000962c2a80012c5854800258b0a80004b16144000962c2740012c584b000258b0950004b16126000962c2000012c583f800258b07e0004b160fa000962c1e80012c583a800258b0730004b160e4000962c1c40012c5823800258b0410004b16080000962c0f80012c581e800258b03c0004b16076000962be8c0012c5754800258acd20004b1591a000962b2300012c5645800258ac8a0004b15912000962b2200012c5643800258ac860004b1590a000962b2100012c5641800258ac820004b158fe000962b1f80012c54ed800258a9da0004b153b2000962a7600012c54eb800258a9d60004b153aa000962a7500012c54e9800258a9d20004b153a2000962a7380012c54e6800258a9cc0004b1538a000962a7100012c54e1800258a9c20004b15382000962a7000012c54df800258a9be0004b1537a000962a6f00012c54dd800258a9b80004b1536e000962a6d80012c54da000258a9aa0004b15352000962a6700012c54cd000258a9740004b152e6000962a5c40012c54b8000258a96f0004b152dc000962a5b40012c54b6000258a96b0004b152d4000962a55c0012c54ab000258a9550004b15270000962a4dc0012c549b000258a9350004b15268000962a4cc0012c5499000258a9310004b15260000962a4bc0012c5497000258a92d0004b15258000962a4940012c5492000258a9230004b15244000962a4840012c548f000258a65c0004b14cb600096299580012c532a800258a6540004b14ca600096299480012c5326000258a64b0004b14c9200096299200012c5322800258a6420004b14c7a00096298f00012c531d800258a63a0004b14c7200096298e00012c531b800258a6360004b14c6a00096298d00012c5319800258a6320004b14c6200096298c00012c5317800258a62e0004b14c5a00096298b00012c5306800258a5ca0004b14b90000962971c0012c52e3000258a5c50004b14b8600096296c80012c52d8800258a5b00004b14ae000096295bc0012c52b7000258a56d0004b14ad800096295a80012c52b4800258a5680004b14ac8000962958c0012c52b1000258a5610004b147960009628f280012c51e4800258a3c80004b1478e0009628f180012c51e2800258a3c40004b147860009628ee40012c51db800258a3b60004b1476a0009628ec80012c51d7800258a3ae0004b1475a0009628ea80012c51d4800258a3a00004b1472a0009628e500012c51c9000258a3910004b147200009628e3c0012c51c2800258a3840004b147060009628dc40012c51b8000258a36f0004b146dc0009628db40012c51b6000258a36b0004b146d40009628d900012c51b1800258a3620004b146c20009628d800012c51aa000258a3530004b146a40009628d440012c51a8000258a20b0004b143dc00096287b40012c50f6000258a1eb0004b143d400096287a40012c50f4000258a1e70004b143cc00096287940012c50f2000258a1df0004b143bc00096287740012c50e6800258a1cc0004b14396000962870c0012c50d8000258a17a0004b1429800096284580012c5088800258a1100004b1421e00096284340012c5082000258a1030004b141ce00096283980012c5072800258a0470004b1401400096280240012c5004000258a0070004b1400c00096280140012c5002000258a0030004b1400400096280040012c58e5c7865891c58f04b1236f1df96240da3bd2c48d9c776588f9c8ee4b11d431db96242462c32c48304582588f838afcb11f0515f9623e062bf2c474c457e588cb98afcb11d0115e96226422bb2c484a00024b30a084fc9621310da92bc26e193257851c2964ad09700049561350db92a42721a325484c80024a70a7853494a13d0dc928c2861492518e845d649f19480dc93e16c000927c6de2e524e81ac5c649cea58b8493a36f16f92740d62dd24e8d945b649cf958b64939d1116b9273e3203524e7c5c06a49ce9780d4939f010199273dfe03324e74ac06649c98f80c493931b0179273e0202d24e7bfc05a49ce9580b4939cf101592739de02b24e4b9405249ccaa809c93a39516a926c7122d324d8db45a249af9b8b3c935d41166926c241fe724d82fbfca49af7e7f8c935efaff1926b2ddfe324d4c63fc249b1a4808c93239f136925c519ea524b7d200024971b689ac92a06913492546c626724a7ca44ca494ea4898c929d4713192532be26124a7c53d46494f897a8c929d2cf519253df1ea124a7bdbd42494f7a7a84929ef2f509253a51ea124a73b3d3e494e757a7c929952f4f9252639e9d24a4c5bd3649463e7a6492a298f49924c68dfab24888eb96a490eaa000492223ce51923c081e032467da31c248ccd30004919f6ac58922bd61bc924475f243a48899d0004911d808d8921b96d6a52426ad951e48464e00049095be000920ab7800124156e8002482adc00049055b6000920ab6800124156c80024827910004904aa0000920ab6000124062a302a47ec5360548fd8a4c0a91fb14581523f628302a47ec4f60548fd89cc0a91fb13581523f625b02a47ec4a60548fd898c0a91f2cc911723d598a22e47ab30445c8f565e88b91eacb911723d596a22e47ab2c445c8f564e88b91eac8c9a123d591134247ab2126848f56404d091eac7c9a123d58f134247ab1d267c8f56384cf91eac6099d23d595a22e478b2a445c8f165288b91e2ca111523c58d9336478b1a266c8f16324cc91e2c5c99723c20180024783cd00048f078200091e0ee800123c58b21ca476b0124748ed8e678491d2bac66323a1dd800247508000048e63c715691c458a2ab2388a745524711a67ffc8dd2f71d491b0e2228f23583a000246708b84548ca0f10d7918c20a11d23083b800245f08d84648ba0f30d9916c20e11322c83e000245715880748aa2af00e915453e01b22a8ac402e455157805c8aa29b00a915455dfd52298a83fa645312c7f448a6256fe8914c495fcf229810bcce45065a000489e11ef2a913324e2cb2254bd459244a9798b1c890c7f0089118dfe00f2231c3bf8a4449798b1c88470efd791044b1e9121f895bd2243f12a7a4487e252f4890fc4a1e9121f893bd1e43f1267a3c87e248f4690fc1ec00121e890bc6643afd971b4870cb200090dbe89c4f21a4a244b643237e7a24861f70e1090bbeb98772167d0800242af3e610c850cb0000909bb117b321232b8002422ced00048419d800090833ac0012106750002420ce900048419d0000908280400121050000024206da000483d9a2000907334000120d6e594e2418dbd29c4831b945379062ffca6f20c5ff14de418bfd29bc8317f853790635a4a6d20c682068e416d030d1c82da041a3905b40434720b5bd068e416b790d1c82d9fe19b905a8a033520b554868a414aa80d14825a24446904344488d208688111a410d0f22348217144459042e2488b2085691116410ad1222c821a1043c9043400877208513860a40eb56215c819404000902afeca6f204553864a406ad0222c809d668be900bc450eb20075400023fedf73e5c7f999e0008fe8fec0011fc5fd14de3f67dc00047e954c1928fcab3c88b1f85fc94de3eebf829bc7dd59c4458fb15440011f555206363e8de728747cc5dc0008f937fc93b1f156691163e0acc222c7bd5544458f7aa8c31b1ee20200023da99b00047b154418c8f585ec0011ea1e600023d2ba9157c7a154218b8f399340011e61e100023ca178000479208c0008f118ac0011e231500023c46290004788c500008f1189c0011e22e200023c43a900047887500008f14695ffd1da8a5bff63b4f9a7fe476821c0008ec84340011d9817454e3b0e927fdc75dce50068e9b9c600b1d2821000233f04386c467a09504f8cec16a0a119c4a13f863309417f0465e294fd48c5c525fa918b8133f523170257ea462e03efd38c5c079fa718b8a4bf463170247e8c62e046fd08c5bdc1f9f18b8a43cde31512079b4629fbef368c53e65e6b18a4b4800231296800046252ce0008c4989800118931280023126210004624c400008c4987c0011892e100023123b400046247580008c48e500011891c10002312e937e94621950fce8c3c0c20191867bbc02630d02a7f3461608a0008c2189000118431180023086220004610c360008c2186800118430c800230861800046107500008c20e9c0011841d30002308e6f79a460dcdcf348c140a9fcd1810ee00022fe10300045fc2040008bf843000117e08600022fa10a00045f53440008be268400117c82f3ca62f712278f45e9ce10048bc39aded1177735bd0e2ec9bc00045713740008ae26e400115c4da80022b89b400045712680008ae247800115c2d800022b85af0004571eecf288adbdd5e5115b7ba3ca22b6f73794456d96cf288adb2d5e5115b4c4bc9e2b4988793c5686d20008ac8d800011597f2bc762a4fe478ec549f82f1c8a8bef1e3715188fbc0e286fde781450deb8f028a1c46de0114388d3c02287119780450dfbaf008a1bf71e011437ec3bfe286f5777fc50deacefe8a1c461c771424b3000228296500045052c80008a0987800114130e800228261c0004504c2a0008a098500011412e080022825c000045047660008a08eac0011410f10002282ca677ec501ee2f4589fc11000113e7de3c6a27a10100044f020000089e3e81c5513b4d00002274fb970a44e5948f4289bbebd8751177cf000222cf9f611c45533e00088a3c397cf113666800221accc0004435996000886b32800110d57a000221acc90004431294000885a52400110b6738002214ce600044299c8000885338c00110a6710002214ce100044299c0000885337800110a66e8002214cdc00044299b6000885336800110a6618002214cc20004429982000885330000110a65f8002214cbe000442997a000885326000110a64b8002214c96000442992a0008852bf800110a57e8002214afc00044295ec00088529d000110a5398002214a7200044294b2000885253800110a4a6800221494c0004429296000885339400110966f8002212cc70004425290000884251400110848e800221091c000442123600088433140011074f9800220c58d0004415e088bd881b7e0fa11027538002202f1043c440133c00087f9a0c0010fe66400021f6cc600043ed97800087db2ec0010fb56b80021f6ad600043ed5aa00087dab500010fb54d80021f6a9a00043ed53200087da9c00010fb53700021f6a6c00043ed4d400087da9a40010fb
  z >>> (39*(i%2048)) &&& 549755813887
def blob4 (i : ℕ) :=
  let z:=if i < 2048 then 0x634570035e18d15be4d7763416f835d9c8b5b08d75664d6c235d598a5b08d7563f16c235d58fb5b08d755e496c235d57915b08d7571056c135d5c325b04d75637930635d17924c18d745e4530635d178f4c10d745e3530235d178d4c04d7466016c035cd97f5b00d7363416bf35c98d05af8d72633d2e235c574d5af0d705bf52e135bd78e4bf8d6e63196bd35b57714bf0d6c5d2d6a635ad9c95ad4d6a5bed2d335a56fa4b48d6854252d1359d5084b40d6659691023595ba943c4d641ec48c635807af2314d60641d319352dc8e5c70d4a664971b3529c8a5c64d49641d31735259074c58d49722971835219925c5cd48641130a351d2f93548d4646d4d4535191b43514d4646ccd4535199044b90d394bb4d3734d584a4b60d3146b4d2e34c1e855bdcd2f7a096f734bdc8e5bdcd2f72296f734bde5b5bd8d2f70396f634bd5194b38d2d72296b234b1c655ac8d2c641d2d534b18ca4b50d2b641d29234a99054a48d2a632527b34a58234b30d27663d6b134999875ac0d2675016b43495ca45978d24695965d349190743ecd2363a50fb348d50f43d8d2242a90a634849482690d1f60812ca3478a7a29d4d1c4048fe83465ba1441cd186e7d1063461b9b4414d1864790fd345d4163f1cd164898d5e34551db3574d14475cd5d34513633a28d134890d5f344922a3578d114898d5e3445223346cd1061892d7343d4054b58d0e5bd52d734352e04b58d0c3798d5b342cdce3568d0b3730d58342d35c4f14d094d693c43420ed13bd0d07505d2c5341934a4b10d0526949a733f0aed2bb4cfb6ed10ff33e87c233e0cf91f00aec33ddc0d5ae4cef66116b833b99c95ad4ced65516a533b18224b2cceb673566133a99554f64ce94b6522033a0ea63814ce78185ae33399adb44c8ce46c251313369b0844c4cda5b7913033456dd44c0cd15b7113033456a844bccd00f18bf43330400336cccb2e6cc3b332c3c42fccccb0eb0519332c4cb1460ccb0c70518332c3c02fa8cca0ffccd73324b9930e8cc92e58c3933243a92f74cc90ea0bdc332439a1454cc912cc51433243191450cc90e6451333244aa1448cc90c6051233243fe3358cc80e88bda33203a12f64cc70e6cbd533183912f34cc50e40bcc33103fa30dccc30e48bd0330838f141ccc10c4850a33005812f2ccbf125450932fc38c24b0cbe0c8892b32f53f13cd0cb55f9cf3332d17d73ccccb45f98f3232d18f24d00cb1704175832a13eb3ca0ca73ce4f28329d7d83cc4ca65f5cf3132993f03cc4ca64fbcf3132998f34ce8ca4636533332913d53c44ca4703d6ca32858f34a60ca0634d29732698c849e4c96607d32c32558f94c64c8d63e531732318f94c58c8c4f4cf15322d8f24c28c8a636930932287d620ecc890eb451632244191400c890c6850032258f24b90c8763552e3321d9024c00c864f50f103218f363c40c860e5c50c32147ce20acc8410604f4321031613d0c844f44efb31f939a3898c794e34e2331e0e6d31fcc775f98f1b31d97e63c68c765f58e3e31d97d538f8c765dcce3d31d98f94a44c7563e129031d58c849e4c74640928e31cd8f94a34c73640528c31cd8f84a2cc73637528b31cd3a03890c72631d27731c582649e0c70607127631bd3813878c6e60792cc31b58f343f0c6b54390f431a98f943e4c69638d0f931a590643e0c6963a10f831a550e43ccc6954390f231a13e938f0c674fa4e3b319d3a138e8c664f70cba3184f2432e0c605da8ec52f0d3a93b10bc35da8ec12f097683b04bc24ea4ec02f093a73b08bc14e9cebf2f057613abcbbe63cd3002ef176a3ae4bbc5da0eb92ef13a93ae0bbc4e98eb72ef13a73ad8bbc4e94eb52ef0f353ab8bbc3cb4eae2ef0f353ab4bbc3cbcead2ef0f2d3ab4bbc3cb4eac2ef0f2b3ab0bbc3ca8eac2ef0f293aacbbc5d84ea52eb93893a8cbad63cd28d2eb17653678bab4e8cd9e2ead7633674bab4e80d9d2ead39f3654bab5b24d892ea93813620ba95d94d992e993a33664ba64e88d972e997633660ba54e80d982e953913650ba55b24d862e90f043188ba23988c632e84f0a3178b9e3c28c5d2e78f04316cb9d3940c5c2e70e463170b9c641d3182e617943b18b98641d3152e5d7943b0cb975da8eba2e5576a3adcb954db4eb72e560bc6b34b8d79ad5d42e31c60574cb8c750d5d22e31c065744b8c52fd4852e2d98c56d8b8566155b52e159074a3cb825dc0e9e2e094b151d4b803dd4f582e006021800b7f64010fa2de57653658b744da8ba32dd0c942ea0b733238b9a2dc832113b0b6815147da2d945441f64b6410044e82d8c304139cb63605d2c62d793523a80b5d3c64e9f2d7128533c0b5763712fb2d457613accb514d9ceb32d4576f3ac8b515d84eb12d453653ac4b5163592df2d418d44b7cb505db0ea82d3d7603a9cb4e5d80ea42d30f1f3a88b4b3c7cea22d298db49d4b4960952742d2582449d0b495db8e9b2d255043a68b48540ccf32d1d4b65200b4652492842d154924a0cb4552292c92d118184b24b433dd4f572d098cb43d4b413ff8fc22d00ffd3f04b3f5d84cf62cf976133d4b3e4d98b5a2cf93652d64b3e5404cf22cf5e115918b3b675d47d2ce99d851f8b3952e54782ce54b251e0b38675d4772cdd4ba51dcb3752e94762cdd6b63a48b345ad8e922ccd4863a1cb323b30b362cc4ecc2cd4b303df4f5c2c84f7b3d6cb203decf562c7de0d5908b1d59651022bfd0133f84afd404cfbd2bf5b9c5970af8694965b2be1b9e56ccaf769415b22bddb8656c4af76e155b12bdda5056c0af76e1d6482bd9ba053ecaf56e794fa2bd5a5353e4af56e714f72bd1b8153d8af46e0d4f52bd1b8153d4af4693d4f42bd1a4f53ccaf43db0f492bc8f6a2c24af2646d0e42bc591a437caf1440cb0e2bc11032c38aef3f24b052bb8ff62c28ae93dacb082ba58d34378ae85f98b132b9d7e52c4cae763e50dd2b998e34374ae6635d0dd2b9950e4370ae654350db2b958f34374ae46de14f82b8d53343f8ae35db4b122b88f713d20ae13da0f472b80f672c1cae05d38b112b7cff32c34ade3fc8b0d2b78f652c18add3d90af32b7210b82e4ad5842e0b82b5610882dcad584160b62b55e4b7864ad56ea1acf2b520e8787cabf839de1a2afe0e56b48ab282edace2ac60626b04ab03da4ada2abcf682b5caab3d94ad62aa13f42a98aa54e48aa42a5cf162a20a87812dabe2a093832b6ca81782d6432a01a876874a7f3e0cf6d29f0f743d8ca7b55594ab29dcb102c10a7329a8a6d29c1ff86ae8a6f298ca6529a4a632990a68298ca65299ca6c29b8a6280116402985dcf5900a617fed63f2985ff958fca61772960b2985dc8582ca616a2960b2985a89582ca616a1960929855a45584a61771d607298159e5580a60801163e297ddcf58f8a5f7fe563d297ddcc58f4a5f6a25604297d5a4557ca5f7fed63d2979a865808a5e7fe563c2975dcc58f0a5d569155e297600358eca5c6a216002971ffa58e0a5b772d638296d5a35574a5b7f8d63a2969db858e8a5a69fd5ff2969fe358e4a5976e16392965a7f57f8a597f7d6372961fdc58dca5876cd63729615a05570a587f7d636295ddb358d8a577f89635295ddb758d4a57568155b295d59f5568a577f256342959fc258d0a56766d634295959c5564a56555d5522954a6b2998a537f456332929da058cca4a69f55f92929f1758c4a4975996312925ef758c8a4875856322921595551ca4856515442921e6a5644a47797d591291dd475644a47564d543291ca542948a457c5d59228f5d665648a3d69a954528f5ea4560ca3c727558228ed58854b4a3b728d58128e9c9d5604a3a562149728e9c5755f4a39715957d28e5c3455f4a392944a4428d8a462910a362908a3828d4a3728e0a35716d58028b1c5b55f8a2c70f157e28b152a51c8a2b6e114f228a98e553c4a29548d47128a58fe53a8a2863f54ea28a18e653a8a28549147028a18755394a2761d14e5289d90353a4a2663d54e728998e2539ca2628c0a312888a2f2894a2128b8a242880a232890a201b248c128618735390a1750650ce28594224334a1550850cd28554194330a155090fbc28514223ef0a145084fbc28514193eeca145080fb9284d3ec3ee8a124fb0fb728493de3ec4a114f74fb12845a205830a102834a0e283ddca5828a0c559d4d2282da1f5818a0a77256082825dca580ca087725601281ddc95804a0676c15fd281556a533ca0576bd5fc28095695338a02758154627c954c52f49f270cd52c27c153652589f054d549527c18e453a09d163314e6274551551bc9d1544946e2744a4327a49cf28b49cd272154940389c0405900d270154940309c041e100b27010723fd49c041dcff427010723fac9c041c4fea26fd0263d749be4094f5126f90243d409bd4dacfb826f135e3ed89bc4d34fb426f135e3ed49bb4d34fb326ecf7e3d849ba3df8f6026e4a1b27289aa28689c926a46c21ec89a81b087b026a0a19269899f3df8f5f2664f703d789993df8f5a2664f7e3d6499927b89d626609fd276899727f49d9265c9fd276099727f49c7265c9ee275499627b89c62658f5526cc9953be899126409fa275c98f3df0f5b2638f7b3d5898d1b047b026110663fa49804198fc626010653f1497f4194fc425f90653f1097d4040a7925f100f29e097b4e58ad925c93542b609724d84fad25acf012a8096a3c3ca9f25a4f0d2a7c9694e4ca9e25a0eff2a709673c3c9662578f0d259895e3c049652578f0e258c95d3c309622574f06258895d3c9caa1256cf272a749563c2c964254ce4f2584952252894724e14cb52a8935532d4a924d54ca529093553354a124d50273de4935409cf7824d50283dd893540a09f324d4a4d27cc93527b89c624c96c63a4c9314d24e8624c14c942a092a530cf7724a902c3ddc92a409cf7724a93483a149284d20e85249c6f524989201bd092524746f3249491d1dc891e24747521dbc91d1b3876f24741fe1dbc91d1bb892424713f548fc9164fd523e24546f2226890a1bc489924286e8225c9036e950cf2405bb343509001b208bf23fc8f023f08fd6f3921623e9b5a48548f964b521223e192c48488f864ad21223e17b937fc8f86c1d21c23dd92b48488f6633521223d531136e88ed37e0dba23b4df823b88ed37d48eb23b491a23ac8ed23b08eb23b491a23ac8ea4c34db923a0df436e48e837d08e923a01cd1b888e407306e1238ce1737a88e13858dea2384df237a88e137c4db3237cdf123808df37b88e0237cdeb23808df245c8e0237c915236c8df23748db237c8dc236c8df23688d923781c81b788d607186dc235494528748d346d0d04233cd5135108ce3540d442338d4123348cd05986df23311b1340c8cb46b8d03232cd34340c8cb46b0d0223281631b508c91ed07fc23202d81b588c807146db23101c41b688c407046da230d1d635708be64814ef22f5b8353b88bd6e054ee22f5a4e53b88bd64754ed22f5b8253b08bd6e014ec22f58ce53b08bd29c88bb22f0dce35648ba3730d5722e964e33848b96b1ccdf22e168533488b75a14cd222d968433488b65a0ccd222d968233488b65a04cd222d968033488b659fccd222d913a33348b54fa8e4b22d0f3939288b30eb451622bc3a714448af1b3c74522b840c1c308ae103070b22b83ac14548ae0c6845f22b831911788ae07c445e22b81f011788ae0c6845d22b81f011708ae4ee523822b53b748d08ad4ed123422b53b748cc8ac4e1ce1322ac6ce1d008aa0e6851022a81ec116c8aa0c5c45a22a86cd1cfc8a90e5450b22a431511648a907ac45922a53b648dc8a84ecd23622a13ad48d48a84ed9233229d3b348cc8a74eb1233229d3ab48c88a74e64e0e22993a448c48a54e14e0e2291353382c8a30e38508228840a1c108a10c2845122841e711488a04428e07227c31d13ac89c4ea0de52224f3537608893cc0dd82224f2d37608893cacdd52224f1d37288883c6092d221090921d487e242087521f890421d487e241c87521f490621d487d241487521f46e9226087c3cb8dd821ecf2c376087b4d9cde321e939c378887a4d94de221e8f26375c87a3c94dd721e8f23375887a3c88dd421e539b37208783b50dc721dcf1e37248763c70dc221d0eca36448733b28d9021cc303111087208b871021c110429d086f075c44321b910429d086d05886dd218c3f921c48624404d63216536032e48583c90cb8215c161110485610084e921542d711008545f58b02214d7d52c048535dfcc98214578132dc84f5e00cb6213d75432a484f4cd8ca9213cf14320084e38b08502139777326484c320c84b212886021248485ee8c5121117be38008435ee8c51210d7b831448435b54e0121097ba314483f5ee0c5120fd7b2313c83e49051e420dd240478c82448f11d8209123d373c82348ecdcf206939a365c8123c28c652044f0a31908113998c632040e62318c810396cc5f203c7fe1ff480c4e60cf41fc13662d687f04d94b591fc0f042d607f04d2ccf11fbcf0a2e807ee3c1cb561fb8f022d507ee376cb9f1fb4dd32d547ed3714b531fb4c912d487ec3b2cb2f1fa052926507e724d09931f98d8f24a47e136387e31f8134f46e87df4754d281f797652bf87dd5d40afe1f755022bf07dc4368af91f6cd331f547d434287d31f50b711f4c7d42dc07d31f50b6f1f447d22db87cf1f40b691f207ca5dd54eb1f25506438c7c954190e21f24ff12bac7c64194fbf1f1505d3ef87c43fb8a761f0cfee27147c317605d21f049fd274c7be27f49c41ef49eb270c7bd27989871ef49ed27087bc27949c11ef05cd17247bb3a3c9831ee8c932e9c7b9360492f1ee064b19287ae192864a1eb84071eac7ad101c6481eb167e2cb87a3467cb2d1e7119e2cb479c449079f1e7119d2cb479b44e4b2c1e691cb2c9477136bc76d1dc4cb01db477132b876d1dc4b2b1db47711e5c76d1dc476b1db47711e5c76a1dc51ca2c9077036b476c1dc0caf1db077005946e01db8cb31e5876932947961da4cad1d88768328c7621da0b2a1d887681e507621da07921d887681d707621da075c1d847681d6c7611da0cb31e5876732c87951d98cad1d88765328c7621d947931d8076532b075f1d90cab1d7876432a875d1d90ca21d6876305806d91d6415e1b6075805746c31d6015c147474d4724b231d18dab1d1074630d873e1d0cbba1cf87432c8873d1d08c351cf074130d073b1d04c331ce874139b09141cdce6b245073739a09131cbce67244c72f398c9121cb8e5e2440724396890f1c78bc01c2870e2e4c7091c3440b107070805901fd1c2014f07bc70805cc1ee1c2127a3468700056c1f81bf415a07e06fd392489e1bf0e4722746fb39208831be8e4222046f9374c8821be0dc522006f8324087f1bdcb8f1b546d736488c71b48d8b1f886d1172c5c81b1c8681b406c605341e51b1015107886c4089040f1b0022310386c005b81df1afc16b07786bf05301dd1afd8ef42f468e64910c91a358f6432c68863d10c61a217e643846785f910e019e17d6434c6785d950d119e174f43406786e9564c19d97d54348675636164419d09ac19c866d263098919b0f1824b46692c3c68c199cad21a2c6665dccacf1994f4b1a046644fa0ac4198d38c2b346624e68ac919853502b006604e08ac7197cf661a1465e3d2868019749ad19a065c5d94ad0196d7502b4065b5408ac619693a32b386594e30acd196538b2b286594d40ac0196139a2b306574e8cac2195939a2b046564e30ac119593942af86564e20abc1958fd029c4655415cb031950fed26086533d3c6771948f4e19cc6515d94acb19417612ae86505d30aba19413862ae46503f74ab81940ff02adc64f2be8682193098b19b864b085c47f192493719bc64751750b5191945342cc6458979e2c18ee23f78b063b886de2c18ee23f78ac63b88fde2a18ee20778a463b88f5e2818ede51789c63a6ec9ada18e538f2a8c6374fc8a9818d93932a6c62d3d3863f1884e6a190c62039a46431880e5f190c620494061b186124f186461738d860e1834e60191060a421903f182508640f4608421903a181d08640dc6064215033181508240b8604420d032180cf6f3d50601421903c17fd08640b45ff421903917f908640d85fd421503517f107640a45fb41d902317e907640885f941d902117e107640805f741d902017d9076407c5f641d501e17d507540705f441d101a17d101740605f3419d00317bd06740085ee419d00117b506740005ec4184fe417a905c3f8c5e94170fe017a0fde3ec85e63be495f1790e1f25805e340c4f92178902b3e1c5e124e49361765011279c5d740449e0175ca3f27805d728fc9dd175ca3f276c5d727a8988174cb0c26285ce2c2c6831730e5919085c716f85c217185be17085c516f85c117105bb16fc5c3687960516e956b53445ba55ad4d016e556b53405b816d45b616dc5ac16bc5b416b05af16cc5ac16bc5b216f85c016c45bd17005b116b05ae16a85bc16c05a716ac5a816985ad169459916885a316605a9169059716845a4165c59c165858d163c587161858c161458440c0f9115f502f3e4057c40bcf8f15ed02b3e2457a28fc9df1548a3f277055227e094415449f8250c55127e094215449f8178055117c85e015449f8177c55117c85dc1544a3f277855027e0941153c9ec250054f27e093c153c9f824ec54f27e05de153c9f8177454f15fc53d14f0e51190452e393064114b8e43190052d377061614b0dcd185452c372c61414b0dcd185452b372c61414ac9f724fc52727d856214989f924f852527d893d14949f624e8524279098614889e22614521278498114807e514c851f0bb051c14503ac14545140c6438b14502e10e2c51402e038b14502eb146c50e0ba851a143839a143c50e0e6050d14383140db850e0b8036e143809b0db850e0c5036d14382e00db450e026c36d143838d14145060b98504141808b0cd85060c2433514182df0cd4506381899213b82e411084ea4f6cab61398d8223f84e55edcc50137d7b631404df59f4c5913793be31344dd4ef4c4d13753bc31344dd4ef4c4d137134c31344db35408391328d4320e44ca21ac839132886a20d04ca21ac4ff132886613f84ca21a84fc132886913f04ca20d84c5132883113144ca13f44c513284c613144ca20bc4c11328d4220244c820e8809132083a13244c820d44c413204fd13104c8353c838131cd4e20c84c33500808130883320204c213e84ba130086520c04be21944fb12f8d3820b84b734d882d12d4d3220b04b421904f712c882a12c44b020a44b112c082812c44b0209c4b112c082212c44b020984af12c082512bc4b013d84ad12c04f512b44b013cc4ad12c04ae12b44b0129c4ad12c081712884ac20584a212b04f212844ab20844a812a481912944a620604a3129885a13c44a4204c49f12904ef126449d13c049a126c5281600496124449012504ed123c49312104831248b711edc48e2db47b61234b6c1ed848d2dac7b61234b6a1ed848d24cc7b512318ef42f848b5d950c8122974f431c48a415cad112253692acc4884d98aae122135d2ab84883a58aaa121ce962aa44863a54aa712149e825e8482278c68412018f5432847d63d10c511f58ee431447d5dcd0c411f13a3430c47c4e290c211f138a42fc47c4e690ad11ed3822b2047a5d890c011e576142f047954150bb11e576443044784e8cfb011dd38a3ebc4774e68fae11dd3e82b144774fa0ac311dd3942af44764e20abb11d935142e84753f50ad311d0a1f25c44733f3c96f11c8fec25c047126d067f11c057e14ec46f26c867e11b49e525d846c278897511ad6451ea4467448879e11991231e78465448879e11951211e78465448079e119511f1e74464447879d1190fca1e60463211c79111888461e44462057c1f9114016c0bbc44f0538190113cd8321b044801f8192111cb002148446243851e10fcafb1744439050c29810bc7e4138442b45908411095218210042448446f010892111bc042148406f0108520f1bc042148446f01080f4d1bb441d148c540104446a14c44101b1440810249cc19ac406272c66a101424f092c40408f423a100d11d1af83fd2d886bd0ff0b611af43fc2d806bd0fecb5f1af43fb211468f0f80bba1a9c38a207c3f70e287310dac38a1af036b0e28b911a60389201036a0e2472d0da83891ca836a0e246bb0da83892eec6a80e208200fe03881cd83f80e207320fe03882ee86a70e1c81f0fdc3871cd43f70e1c7310fdc3871cd03f60e1c7330fd43871cc436b0e1c6bc0dac3870fd036b0e1c3650dac3871cc43680e1cb941a983862e446980e148040da83851cb436a0e1472a0da83851aec36a0e143f30da83851ccc3f50e10bb91a943832ee06a40e08bb71a8c3812ed86a20e00b901a5c37f200c3690dfc72c0da437f1cac3660dfcb4d1a6437e2ed46a10df4bb31a7c37d2ec869e0df4bb41a8037c2ec069b0df0baf1a6837c2e4869d0dec7310fd437a11603670de83ed0d9c37a1cc03640de86ba0d8c37a20783f10de481e0fc437820743f00ddc7270fc83761c9c3620dd881c0fbc37520543ec0dd481b0fb83741c983eb0dcc7250fa83721c703400dc471d0f983701c743e60dbcbb11a7036c2d6c6940d847220d303601ae034c0d803e90d303600d1434c0d807220d3035f0fa434c0d7c3e70d3035f0d1434c0d7c3410d3035f1adc34b0d7c6b60d2435e1ca434a0d747280d1835d1c843460d703e90d2435b1ad43480d6c3e80d0c35a1c843460d647200d0c3591c803430d6071f0d083571c6433b0d5c71a0cf43561ad03390d546b20cdc3551c6c3e40d506b30ce03531c4c3330d487230d1c3511ae43440d403e50cf034f1ac432c0d386b00cac34d1abc32a0d347120f8c33f1c443310cf84450cd033a0f883340ce83df0c7c3320c9c3280ca429f0a4c31e20082fb0bf8b8f1a482fd2e386910bf06d31a402fa3c84a960b5935f2a502d53c84a8e0b50f092a4c2d33c0ca900b4ce6518cc2d239846330b48e5f18cc2d23be09500b44e6018d02d0396462f0b3cf0925642cd3c0c9570b34e4e18ac2cc391462b0b3097417282cb25cc2ce0b289ab0b242c71a1c6710b1068619c02c43c0ca8c0b08f0925542b33c1494e0accefe252c2b305b42160ac8d8d18882ad1a282bc0ab13682ad02ab4d98aad0aad34e2ab02ab648d6540aa93db2ad42a93a5096e0aa0e9425b42a7363061e0a945460a982a403d421b0a8ce4418b02a1390c6290a806860b1429e04ac1d20a6c92e0ad429a39106270a64e401890299151c2a20a5cd8a187429626d496c0a542910a40292324828f0a18c920a38286324828d0a14dda184c28437346110a10dc41840284323c28c0a0cc8f0a2c28337346110a08dc41840282323c2880a057522a282805d6ca8909fcc8809f827b5d74a8609dd75c2a182775d4ca8509dd3352a142773c4ca8409dce2b1830277320827c09dc85f09e027719f42bf09cca50280c2722940a0109c4a4f280027028f89fc09bca3e27f026e28f89fc09b4a3e27d026c29389ff09aca4b27f826a29049f109a4a4027bc26928d09d409a0a33274826728c89d0099c9b725e426626d89780994a1e25dc26426e095c098c8c019e826219ec67909889b118f82612930a040980a3e27ec25f28f89fb09789b018f425a268063c09649f8176c25817c45da095c9f51758256166c55609585f01758255164c55c0950593156c254164c55909505931560254164c55509505eb1754252164453809445931538250157453409285e717402491628537092099e0b0424326742be090c99c0b00242266c2bd090867b14e824119f024708dc23508d823308c823008bc9f9252422908b022d089422b087c21d08a821e087052a11f821236806cc083cc9f10f820f31f443e083c75107f020f367c6cb0838c9e10f420e1d3c1fc083444c07f020d31ec4560830861115820c327443b082cc9710ec20b31f043b082cc7a10ec20b30bc43b082c84d10ec20b31ec4560828b7810f020a325c43b0824c9d10ec208325c43b0820c7c10ec20831e843b0820c9c10ec207327043b081886111582051d401fb081074e07ec2041d401fb080cc9b10ec2022174456080485c1158201216c456080474e07ec200115c1fb080044b07ec20011281fa0800c6c10ec1ff30b46ca07dcc3210581f630b841507d8b1e07a41f530b441407d0b7b10501f430b041307d0b7b10501f32e204140784b760b701e051490b4077145a42d81db3c80a95076938e2a881d9038014607606890ae01d548386ef0744dfd1bb01d0313041f0740dfd1bb01cf37f06ec073cdfb1bb01cf36146ec0738d841bb01ce106c1c9072c43707b41ca10c41ea071c1e807081c311a425b070029d07981bf0a701e406fc1e306f41be4d7ca9206f13932a681bb3c80a8d06ecf092a441ba3c20a9106e8f032a3c1ba3c00a8b06e4e6418c81b8397463106e0e5c18c01b8398063506dcef725441b6388062e06d412f04d01b404a813606cc9af188c1b2272c63806c45e50b201b0173c2b906bc53e0ad81ae17502ba06b454909181ad13902b006b04e20ab81ab120423f06a13f42a641a73c2495a0698f0825681a63c0c9580698e44253c1a63c209540694f0525341a53bf494c0694e4418981a538fc6250694e4d18a81a4390c62a0690e4118a01a426b861f068c9a118701a215282b406844e208ec1a011b82380678061049019d01801230674053048819d014812106744260f8419c314842305e8c490ba4179312c41e05e0c4a0ba417831242e905e0c480ba417830ac41e05dcc2a0ba41772f282e705d864e104817519342e305d46e60b68174084422205c019f084c16f0be415705642f305a81580bc416905581890550155060c168054c182059c15204c012c0540548052c148152014a051c52f08f014409d827405080e103ac14101080e305002c304ec13204c40ee04c4126019012e049406304b486709e81290aec21004a01aa04cc12709d41d404801a904d411f168057904785a015dc11e167857804745a015e411c168057704705a015cc11b168057204685a015c411a168057004645a015b8119168056f04605a015b4117168056c045c59a15a41161648568045459215a01141648567044c59215981121648566044459215941101648564043c592158c10e167c56b043459f15a810c1654561042c594158010a164855f04245921578109163855a042058e155c107162c54c041858b152c10516405540410590154c1041608533040c59015341021624536040458814d410014fc2b703fc5390ac40fe162053003f45830b180fc167457603ec59d15d40fa167457403e425d094c0f808f821a03d84e30abc0f4097024503cc24e09000f2093423903c454204f40f0150413c03bc1d605140ec03a80e903a813f03b40e82e282f7037cb7e0bdc0df1fec2f7037c7f70bdc0df2ddc2de03787f60b780de1c5c1870378705061c0de1fec2f70374b890b780dd2df42de0374b770b780dc1fd82de0370b870bd40db2df02f5036cb860b700da2dd42dc03687f80be00d91c6019b0364707066c0d91fa42f603606e40b740d71fec2f703587f70bdc0d61f1c2f7035870606680d61fd82de0354717061c0d51c1418703547f50bd40d41fcc2f5034c7ea0bd40d21fc42dc034471606180d12e102f50340b7a0bd40d01fe82f503407f40bd00d02c702dc033c70606680ce10a81870334455066c0cc1c1819a032c45406680cb10a8187032870606680c91fe42f503207f40bd00c81c1819a031c45406680c60cc0095031832502540c60c8c095031831302500c50c400940314455066c0c4113819b031044d066c0c4115019a030c43606680c310d019a030c43306680c30cc0095030c32e02540c30c94095030c32402540c30c8c095030c18f02540c30638095030c31302500c20c40094030830802500c2115019a03047f20bd40c01fc82f502fc7f20bd00bf115019a02f843506680be0cbc09502f87f20bd40bd1efc2f402f445306680bc10d419a02f06ff06640bb1bfc19802e86ff065c0ba10c019a02e432602540b91fd02f402dc449065c0b6112419602d47eb0bc80b41c0c18502cc70106140b21c5418502c471406140b110a418502c0311023c0b010a418502bc311023c0ae1c5418502b470206140ac0c4408f02ac30f023c0aa0c1c08f02a818d023c0aa0c1c08f02a418d023c0a90c4408f02a030f023c0a81c50185029c6fe06140a61bf8185029430f023c0a40c3808f029030d023c0a31bf8185028842706100a210a0185028430b02380a00bc008e028030502340a010e8193027c42d064409e0c1c08f027418d023c09d10c8195027032d024409c0c3008f0268306023c09a0bb808a02642ed022409808540880260438063009710b018b0258214021409310b819402483200240092062008602301d30604087060008302106e70b6c0822c6c2da0204b1a0b640801b942d902006e305c807f493861a01f4dd9184807c373460f01f0dc3183c07c266828a01ec99a0a2407b266828701e80410134079012004a01dc03d017c07600f005e01d85430524074311c2e801c4b3c0b9407020f42e501c0b3c0b9406f20f42e501bc4680b8806e006c04501b401a011406d005c04401b024404e406b088013701a824c04e80690a50171015803f019805500f806501500510140051013c04e013c075012c0490118062011c03b007804300e0013010013e038803a01e004c00e423408a003708c422700d82260864035089821800d022104e003303dc0e700c80f7039803101cc03000b80f7039402b03dc0e400a8028009c029062805c009817e017402505fc05a009017d016c02305f0059008817b016002101c8057008001c007401f01a002d006406800b4018004400c00580140048015003c00b004007300bc00e019c02c0035b05594c00a6c156520025b05593c0086c1564f001d6e1593c0064cd10b00014f122a0c00438a860b000cc8109f4002217827900040000000000 else
    if i < 4096 then 0x8b3df767dd62ce7dd9f758b31f767dd62cb7dd9f758b29f767dd5bf37dbdf6e6fd1f707db59a0730df647d8df637d8decd7d8df637321f637d8d90e726df628ce9f9e7d723397d7df5c8cc9f5f7d7232e7d7df5c7d4df597d65bf174ddf5977e1f557d5dc1b72cdf567c1df437d29f967d25f487d25f487d21f487d21f487d09f487d21f3f7d21f4890ae3147d1a42b8a69f4673a9f1f7c8ddb57c25f1d6851dfa7c71a0c75adf188c1a3047c423018a3df0f8c1a2ff7c3a3058a39f0d8c1628d7c322908a35f0c8c0228c7c2dff37fb9f0a76d5f097c19c437809f048d0deeb7b9a3427ba9ee58d05eea7b963407ba9ee58b25ee97b922c87ba5ee48b1dee97b922c67ba5ee46035ede7b7580c7b79edd6035ede7b7180c7b79edc602dce47b6dec17b2decb7b05eca7b29a597b0dec565f998d7b123187e51eb68c61f477ad9f957e4deb58c25f417ad23187e2deb17e55f8a7ac230d7ccdeac8c1df307aadfe77c69ea7682da687a95ec27b01ea38c51f7b7a7e2fe7df1e9d7d01eda7a6e28f7db1e9a7b21ec67a65e957a61e947a4de977a4a28e7dade697cf5ed979a1eb37b65e687d85f6a799df607da5e6678f5e45794de3b7911e5378e9e42794de3b790de5278e5e41791de3678fde4778e1e407919e377901e4678d5e3e7919f7978c1e317bb9e2e78be10d83ade267c9de2378620838195e177c99e167855ef97841e0a77d5df57805df577d5e0077d5df477fddf577cddfe7719dc477f19457071df977c9df277c9df177c5df177c5df077c1df177bddef77b9dee77b9deb77addeb77a9dea77a9deb77a5de98035de8775e00a77a1dd77785de8775e00d779ddd67785de7775a00c779ddd57781de7775600d7799dd48029de677520057799dd47785de67751dde7799dd48029de6774e0057799dd37779de6774e00c7795dd37781de5774e0097795dd27775de5774a00c7791dd27781de4774a00b778ddd1777dde37745dd07741dd077b5dc277060097789dbc8021de276f1ddd7789dbc7771de276f1b79740dda576edda27685df0770dd7f802ddbf75d5ddf76fdd757fa5d7e75d1dbe75f9d747e09d7d75d1d7875f5d74710de0275a99da69add657fa1d7c7591f8175f1d6476f5d7c7591d7775f1d647e0dd7b758dd7975edd6375b1d4e7535bd774e9d3a5119c0074e54457001d395115bc974e63018a3dd3674add3074d63058a35d348a4228d74d1d2a74bdd337fc9fd474c9dc0768dd3174b9d2e74b9bd174b1d2e50fdbc774a63347d79d268ccdf5d74963327d75d258cc5f5d74963307d75d258cbdf5d749632d7d75d256dddcfa7481d097461d1f7c59d1e7479f157475d1d7c51d1d7475f137475d1d7c49d17746ddb475c1d036769a6073f153c563dcfb7e09d6f73e1f8275bdcf775e1d6f73ddf287895cf67c6dcff73d5f2475b9cf475a5d6e73d1d6873f9cf4741dcfe73d1d0273f9cf48b15ce8739e2c473a1ce78b0dce8739e2c273a1ce789f5ee77399bd27385cdf6f35ce0737d37c6fb1cde4df1bac73793766489cdd6029ce37365809738dcd96021ce273662bb749dcc98ae9d2773262b97335cc98ad5ccd7325bcc731dcba72e9cba72e9c1d72d5cb46845df77289c947271c9c695dc967265a577259c9860bd988725dd1c7221c87721dc87721dc85721dc877a71c5f7219c5e717dc867459c84720df947ce5c817e3deaf71edc19719dc5c6829c1a70f94d46961c3d7419cf970bdd0173e5c2f71b1c4870b9c6a71a1c2d7df5f2970b1f517c45c258a3df6c7089f3d7b61c217acded87085fd47c65c207715d72707dda675c5c1f768dd6d707985d6a95c177ab5ed77055cb67349c148b05bff6fe62c06ffdbf989f1bfe6fe227b6ff5bf789e9bfd6fde2796ff5bf77f4dbfa6fd92706fbdbeb49bdbef6fad26e6fbdbeb49bdbef6fa92666fb9be96e55bca6f29b946f21bca5611bc46f1941b50edbc51e4120d6e6474c4835b991e1d20c6e647494831b991e2d2006e6474b4801b9923d11ff6e6478147e5b991d1d1f96e648f147e1b991ce51e76e646eb479db991ce11e66e646ea4799b9923451e56e648d04795b991e3d2046e6078b4801b9823d11ff6e6078547edb981e051f96e608f147e1b981e011f76e6078147d9b986bedb026e5daf96c05b971e392036e5c78b4801b9723d11ff6e5c78347e9b971e051f96e5c8f147e1b977d1dd136e3df3e744db8f7cf1d136e3df3c7431b7f7ce9d0c6dfdf34742db7e7cb9c4d6deddfb711db7a53195876dd9b966e49b737455cee6dbdf3b73b5b6e7ce5ced6db9d1473b1b6d744dcec6db5f2a73b5b6a7ac9cd86da1eb2735db687ab9cd66d9dbb16ebdb66757dc186d91b936d95b616d81b626d7dead7359b2c7ab5cd56cb1ea67351b2b71fdbe36ca9cb8734db2972e1cd16ca5b8e6f89b2871f9be16ca1b8e6f85b2872c9cd06c9daf86c01b126bd9afe6c49af76bfdb116bd5afd6c45af46bf1b1159b16756c4166a59c9b0f59a56716c3dd0d6b81ae173a5ade6b7dc6b6b65acc7299ac36af5a2d68e1aa468b5a376a8da2d68ddaa268b5a366a89a2a68c9aa168a9a326a81a2a68c5a9f6a41a976a75a8f6a59a9b6a31a946a69a9c6a79a996a3da936a65a8c6a4da996a3da8b6a65a8c6a4da986a3da956a15a8e6a55a846a39a926a0da8e6a45a8268b1a1969d9a296861a756a35a8169bda8069cda6e69c5a7269b170165f5a6769c1a6d69796e360c1a5c697da616955a2b68ada4d68a1a306931a2868bda4b689da276929a266899a4a68a1a2e6925ddb6921a3e68fda4768f5ddb6919a3c6895a3568f1ddb6919a3b7769a4568e9a2468d1a3a6891a3368e5a2b68ada2b6899a266899a23688da236885a216885dda6911a1b6909a44686ddd9690da1a6905a436869dd868719f76901a1c67dda2268559f66889a1567d5a1367d19f4685d9fa67b5a1767e59ed75d99f067719f867c19dc683d9ea676da1667bd9d468359ee675153754e59d2759d9dd67459ec67759d15f119b166c17c366c59b03bb580066bcee760019af3b9d7f866bd7bb66b99ad3b7d7ae66b19a1669d9ab75c9d5066a9d5175419aa667d9a866a62b87b419a58cb1ecf669232b7b3d9a48ca9ecf66922b773319a48ad9ccc66922b473319a4668d9a3668dea166659997a899986661ea066599977a79996665d982664198e67f9a5d660d6fe65f19817421c4065edd0570e197a7401c3865e9c5d65e197a7199c3765e5c4570dd97970ed97765e596b65dd979659d97765e5c2b65cd97370a997165c9c2865c5972709996c65c1069418d96465a9975656196665d59588899bfb654a225654d95288919536549fbb6fb59517eed94d65461026fc19505f0594b65217c0652d9485ecd94a6520dc05fdd94736fd7f6651cdb24ea994636c53aa6519265653d941499194c650126d653993f499594e64fe2b3732d9308ac9bd664c22b16f5993089e1cca64bd8ab64a592a59bd687646166d5a199181e3520264608f447fd9181e2d1fe646077e47d191823c51f3646077c47c99186441910644183163a98ff60c58ea639d4cc69518d262d98c563158ab63118c554598bc62fd2ac507d8bd4aa941e62edc2962bd8b06dc58ae62c1b7062b98b06da587662b5c2762a989f7ce1c516279d12714189c8c49e8d625a3117a318968b7de786255f2f713d88f743dc4e62394d3545d85c71699766119c5965d184670e597461198c262e9845630d8b861118c062e184470e9965610d9d3658d84261e58606105cf2715584073c5c556101cf0712983f73bdc4a60fdcef712583f73adc4960fdc8d708d83e7225c2460f5cb7733d83871f5bdd60ddca0733983670fdbdc60d5c7c6f8183471f1bdb60d1d4f70c183367bd9d660c92c860b582e6df5bdf60a5b7d6f798296df5bd960a5c526f698286df1bd860a18eb64e9827637d936604e2236c5580f8889811603e1536c5180e7a45b135ff1e906c4d7fc7a457ff5ff1e8f5ffd7fc75297fe5fecce360157f533798045fd0ce3600d7f333798025fc8cdd60097f233657fa5fc573f5ed57f05ce17b45fbd7385ec17ee5cfd7b15ec57385ec17b05cc97af5ec10585eb17ad3a60ed25eae3127a357898c45e8c5e262a172017897d49c7a5e262df79e17888ba5e805e1e27671d97878ba9e7f5e1a2e779fd7868ba9e7e5e1a2e779f57868b8de7d5e1a27771d578689d5c755e19f5071d57867d39c755e1a27771d17867d41c545e19f4e7151786899de7a5e162e679f17848b89e7c5e122e179ed7838b7de785e0e26671c17828995c6f5e09f2171617827c81c535e083de31197470f74c465d1c30231157470efcc3e5d1c3bd30f97470f70c445d1830231117460eecc3d5d183db310d7450f48c405d143d530997450f50c265d1430130957451368c235d144d930897450f54c205d143be30757450ef0c1d5d144d230717450f68c425d103d330917440c04c245d104d930857440f64c415d0c3d030fd7430f54c265d0c4da308d7430f44c205d0c4da307d7430f5cc285d083d530997421368c235d083d830a57410f4cc245d044d9308574159ad6745d003d6309d7400f4cc245d004d930857401368c1f5cf84d8307d73e0f3cc1e5cf43b930f173b0edcc0d5cec4d1303173b0edcc0b5cec3ba303d73a0edcc0d5ce84d1303173a1344c0a5ce83b6302573a0edcc085ce966859cd7390ee0c0e5ce43b730357391344c0c5ce44d1300d737443d12e5cd43cc306d7351368c175cd43c730557351358c045cd03ce30097330f38c005cc566759c17300ed0bff5cc03b52ff97300f04bfc5cbe2e079e5729720998b5c583b22f99714443512a5c4dc79662570f71e19895c3d96f65a170e8961b465c362e8792970c89c5b8c5c262636e297098985b8a5c222706e2d7078985b895c1e2416d117068901b435c162406d09704712d8685c0da5b617d702696985e5bfcf88416d6fc5f8971d5bcd73c5cd96f271dd95c5badc7365716eb71c995c5badc7165716eb65b995b5ba996d656d6ea6e3593e5b99960655d6e5628183b5b916e05b896df8b95e775b6e2e579d96da89d1c6e5b65f4c6e416d989d1c6d5b622e573716d78b79cdb5b5e27470d96d68975c355b5a2db79696d48b75e595b4e25c70316d37c0dc0c5b4df036d056d38b6de595b4a25770316d28b6de595b4625770316d17c05c0c5b45f016d056d07f5de555b3dfd779556ce7645c025b39d5c70096cd7571b305b322dd79616cb8971c0b5b2e2d479516ba8b75d3e5ade2d774f56b77f61d3c5addfd96bc16b78971c055acdf0370156b37c05c055ace25570116b37f05c035acdd5d700d6b36df593d5abdb7d64f16af625d7d35ab98ed64ed6ad63b59395ab58ed64e16ad62497d25ab18915f416ab63b19375aa97155f456a97f59e035a91fd677d96a48b75e085a8e2db78216a38b75e075a8e2dd78196a38b75e045a8e2db78216a28b6de065a8a2db78156a28b6de065a85f036cf96a0895dc075a7e2dc78d169e8b69e345a7a25b702969e8959c0a5a7a25c702569d895dc095a75f03702569d8971c085a75f03702169d8971c075a762da78cd69c895dc075a6df01701d69b7c05b3d5a6a2dc78896998b69e215a6625b6b616998959ad75a6623c6c796988b61e1d5a5e2dd6bcd6968b6daf35a5a2db6bc569676b5aef5a59d946bbd6958b6daf35a5225c6bc9694895daf25a51f036bc96947c05af25a522db6bc56947651aef5a51d5d6bbd6945c2d7cd5a49fd677d96917641b1d5a41d596c7568f8b69e205a3a256788168e8429e1e5a3a107787968e8959e1c5a39f00787168e8b59ab259f1fde6ac967c76b1aae59f22546ab567c7f35aad59f22536ab167c7f31aac59f1fca6ab167c764daaa59f1a10678567b68259ca59eda08672967b7f79ab159e9fcd6aad67a8b75d3e59e625c701567867c59c559dd9f166ed66067a59bb597d9e966e965f6651657595995659416517485ad55935ca960b164d63c1655592d991591d6418b91630573e27358b95cf7f8162d573dfd058ad5cf68495f45739fc858995cd76ad5fa5731fc858955cb68014ac57299fd52995c98b556225721db658895c88b55621572225258855c8767d621572225158795c8767961e5721fc858595c77f2161557195a856b15af56a15ac56b95a556a55ad569d5ab56895a756a959d56995aa56755a1566d599566959b5665597566158a565959056251c05071585536d4e055f14d9537d57b53614de55e957255d957955bd57355e157255d556d55c557755954da535955455c156c55454d55321541554d55054f9558553553d553d54054e953f550153a553953854dd58c5639527562d528549d522548151c469d2ad546d1a64aad51a3fecffb544553b549951054955265441a0957d150068415f453fda0957d14ff68215f453fd4d753714e353614dd538956e55d14e1531d4b852514c152dd48c67f54a35211fb6677d4837f81ab351d1fd06acd4747f15ab351d1fe06ac14747f41ab051d1d986ac14747f41aa951d1fc56aa54747f41aa751d1d986a9d47476a99e051d1d8a67814747f3d94451d1d9765094747f6daaf51cdfc46abd473487d46d51a88f34985469487946c51a121d51b1468484d46b51908e74981463239925f51888e5497d462235d2075185444513545050f944e513e2b06f5544b8abdbd5512e2206f5144a7da1bd35125f676f4d4497d99bd35125f656f4d4497d69bd35121447511d4471e31201511c8f447fd4471e291fd511d11347f144723d11f5511d443510d4435101442510c77947c544323c51f0510c77747bd44344451ee510c8f147b544150e543d50f14c4561943a6dc543750e137b4ded4364de137a50d9b7250d14346dbd43250cdb6c50c94336dad43250ce2986f094317d15bc250c5d1a6f094317269bc250c5be86f094316f9dbc250c5be66f094318a5dbbf50c62726ead4306f95bb950bdbe46ee142f6d8d42350b52ae4d8942646f5418506996962e541563058b750518be62dd414624d4125051521547d4133fdcfdf502d45550414035145410500d8716131402616d8475009850503d40178918064ff207860053f979417fd4fe1e4f5ff53f874fd7f94fdd21b4fb93e748693ee4f9d2054fb53e620392584f9480d495d3e42018dde4f7c80137413da1e291ef4f60eec3ce13d81dece554f60b2939513d833713fb4f5ccd84fe93d71dd91ec4f58ee53cdd3d62c9ce534f5877439493d6333d3f64f48cce4fd93d27b599314f0ded55f193c37a3992e4f09ecc5ef53bf4c753bb4eed30b4ee93bb3f5532d4e104da305d37e443912d4df4b1844b137d2c6112b4df43cc306937d0f2cc194df44d9305937d0f18c154df43c5305137d0f30c114df43c6304137d1354bfd4ddd10c44a13750ec4bfb4dd44d12fe93750ec0bf94dd44d02fe13740ebcbeb4dcd3b84dc53710eccbe54dc0b1544a536f0e7cbd84dbc3a52f8d36e442d1274db0f86541d3557d49b914d11cc26e4534373058a94d09bc362a534289d9b594cfdf4f6d4933f748db514cfdcc06d4533f6f05b514cfdbc06d4533f6eddb4f4cfdbb762a133e7d41b504cf5f4d6d4133d7301b504cf5cbf6d4133d7afd8a94cf1ebe62a533c73018a94cf1cbf62a533c72c58a94cf1cb062a533c6f018a94cf1ea9629d33b33fcea14caccfd3a7532a7d31b904c51cbe62cd314627531a4c4d6f04c493135bbd3124c4d6ee4c493135bb53124c4d7e04d193105f7d3464c417dc4d193105f793454c417dd4d153104f413454c413cf4d153104f393454c416e84b9530c62293084bea2716d612f87cddb584be22716d592f889bdb564be22626d592f87cddb564be1f356d592f87cb5b564be1f376d392f87cd5b4c4be22506d1d2f87af589b4be1ebd62652f87ae98994be1eb962652f889c1b574bde2616d552f77cd9b4d4bddf2c6d2d2f7897db544bd9f056d4d2f67c15b4a4bda2626d212f58941b3b4bd62406d092f47bd1b364bd1e96622d2f2799188b4bca24f6ced2f171318674bbdef36d252ee8969b3a4bb1f4c6dd52eb8b65e494baa24a6ce12e97ef5b214ba1fbc6c812e7761db184b99f036cbd2dd7c05b2f4b75d5d6cb92dd72f98544b722456cd52db563551d4b3cf7a3f592c762514114b0d88d50412c24e5d3214b057564c912c05d993284afd3414ca12bf4cc93234afd50a4c7d2be4cbd31e4af951454612bd544d40c4af196161b12bb657d8634ae995e618d2ba65758624ae995a61892b965658614ae58b260f12b862c583a4ae18a560e52b870c59354addb7464d12b763859334ad98e064c92b562417cf4ad19d5613d2b3524d48e4ac949152352b23f5cfd84aa5490522d2a8523d48b4aa0d204a952a734752a44a9a25b6d012a07c09b404a81f036cfd29f7c0db3e4a7de8b628d29f72bd8a34a7de8b628929f72bd8a24a7df016cf129e7a298a14a79ca5628529e72958704a79efe6ce929d7bf1b384a722596ce529b8925b374a6a25b6b592997c09ad64a659e861692967c05aed4a55d5d6bb12957c0daed4a51f016bb52947575aec4a51e8b61652947a298594a51cad616129472ad8584a51caf615d29472ad8574a51d466159294704d8554a51caf614d29372ad8534a4dc12614529361ad7ce4a2986a5f3128a61a97cb4a2970a5f2528a61a57ca4a2584b5f212885bd17c74a213e04f292874f8d3cd4a193e34f2d2864f8d3c94a193e24f252864f853c94a19ef06c852827ef9b214a05fbc6c7d2807555b1849fe1066c6d27e7619b1649f5d846c1127c7611aa649cde2d5a35271793968c49a1e4d5a2d2676d7968a4975b5d5a2925d6d7168a4975b0e5a2525c6721688496c7a849a9256474920b495878a47bd2561e251ef495877b248d25623bc922495875724892561e9d26349547a6498d2551e9526249551cf48292551dd91eb49547722485255238892049547562481255473d209495077647a92541dc892149508e224812541d5892049507a24969253474920b49351cf482924c4735208493226e6e212467cc9b884919d116e21246724590b4919bbe517d2466eed45f4919bba517d246652545c4919467516d2455199459491146551612438935b454908a1c47a523a3550df948e4d3a37dd23989b5b2548c1f316c952307441b2548c226c6c9122f724182b48b9bbd50d522e6ed93ae48b5bb5492d22d649524a48b145e492522c4fcd24848ae24c6c652274949247489624b6ccd20623088d447a1c93626d1e27af58994789eb962651e2724d88c4789c9262311e27cd9b4d4785f2c6d2d1e17af189a4785ebb62691e17af18984785ebb62611e17ae18984785eb762611e17bd1b364781e64622d1df711186f4779e6062111dd79858814771e5e61ed1dc8921add4765cbd62991cc6ef142e47322536aa11c87f31aa84721fca6aa11c88b4dd3b471e25a6cb51c688edb26471a25a6cb51c588edb264715a08671d1c48911b06470df4b589d1c27d2d61a4709cbc576d1c172f582a46fd51e4b3d1be29f4a7e46f19e966cd1bb72ed5bc46e5ba44d651b849451d346dd1d047391b662b140846c9885501d1b0620d40446c188250111b0503540646bd88350011ab61e940046a94094ffd1a92688d6146951d146a11a48981ae6468df2b6b991a37439ae6468e2606b951a3891dae4468dc8f60491a36ed13fd468e2426b711a27f216164685d9a58591a17f015ec468555554c51a0550952e4681d226d0119872b98a44661bb050b11986ea942c4661ba750ad19863c542b466145750a51987bf9b3a465de8762251977bf1b384659e84621919672398884655efd6ce51947a198874651e855c711948929b34464defc6cd11937bf1b32464e24a6cc51937bf1b31464e23b6c8d1937bc9b23464def26c8919388edb21464def26c851937a11880464de8461fd1937a1187d464dc8a61f11937bedb374649e8361f91927a0971a464a2466cc51917be9b314645efa6cc519079b587d4641e8161fd18f79b587d463dc6361f118f718987c463d45650a118e7489ad64635cae61e118c6eb941d462dbaa4a8d18b7631ae74629ba6467118963bd19b462545346691884e41199461dcaf628d18572b18a34615cac62851856e8d42c4615ba250a91858201acb461207c6b2d18481f9ac8460e24a6bb91827bf1aee4609e8461dd18279d1ac54605e736b111817bf9aeb4601ef26ba91807561ae84601ef2670d1807a1d8664601e5d61951807509864460224a6ba917f7bf1aea45fdd8b6ba117f7561ae845fde8461b917f750986d45fde84619517f750986445fdc01612117f89659c445f9efd671117e88e99c245f9ef1670917e72b585245f5e89650d17c752d94345f1ca8599517c727d66545f1c8e612517b719584945edc01612117b7a1984e45e9e5c613517a71a564a45e5d62585d1787bfd61745ddd62585d177758960f45ddef6585917679b961445d9d5b57b117675155e945d9ef6585517579b961345d5e6e5859174752561645d1e6e5839174752560e45d1ca85779173727d5de45cdca85769173727d5da45cdca8570917371915d845c9c42576117271915ba45c9c4256e917272b181445c5caa6051171679d82145c19d0598917067ad5ee45bd9eb579516e67415d645b954b54c916d552153045b554854c516c552152f45b1534543116c54d150b45b153453f916c69a59c045adca756ed16a72795bb45a9c6456e116971095b845a5c6456dd16871095b745a153453f916754d14fd4599ba34d5d1656e893564595fc7584516376355e64589a7a578916169dd49f4585efc6cc51607bbdb1f457de57607515f79596bb4579d876c6115d7555b184575d536c5d15c7551b18456dd556c6115a679581a45659e5606d158679581a455d9cf606515788e1b1c455a2386c71155678d81545519e2605515467896b5454dfbf6c851527ef5b1c4545d856c111507549b04453d9e45a4d14f7bf1ae9453a2396b5114d8411ad0453223b6b2914b7bc9aca452e2386b2514a7ed19bd45259f366d914867c99b645219f166d914867a59b445219e966c91487ecd9bf451d9f166d514688ed9c14515ef2670514576059c04515d5766f914588e19bc4515fbf66e51457ed59b84515d8066fd14476019b7450dd5666dd14352ed49e45094bb527514252ed49a45094b5520514252ed49c45054ad526d14175058164501d41598d1405c2d3cc44fd3e34f2113e4f893c744f92f0488913d4d913c844f135b4f1913b7549aa644e1bad4ff91378425e1b44da0e66b4d13581f5b1a44d12da4885133763d5f844999fc529512570456494471d8f57ad11b7f195f24469ef557c911a76395ea4469d5a57a911a79b15d94469d44575d11a67f54a244654c0521d119676547f44619d951fd117818dac2445a07b6b191158131abf4451ef859990f0757966443c14bb52610ef52d547b43bd4bc51f10ee667165843b599a59610ed647910943b191944250ec647d10843ad52953f10ea63a510043a550f43dd0e852d1479439d4b351e50e752cd47943994b151e90e58205e13436607f784d0d97f8562f4361fd258bd0d876c962c4361d9d58b10d87f496284361fe058910d87f416244361fe0588d0d87f4161c4361fd2586d0d87ee96124361dae57d90d876615f64361d9857c10d876615ef4361fce57850d87ee55e04361d9657710d876095dc4361e7257150d87f7562a435dfcb58a90d77f75620435dfda58810d77f2d620435dfc358810d776ad620435dd9258810d7765561d435dfcb58650d77f0d619435dfcb58410d77f0d610435da7b57d50d776a15f3435da7b57c10d769ed5ef435da7c57b50d77ee15df435dfb7577d0d769e55dd435de7157110d7798d5c4435da64570d0d779c55c0435de6357010d769915be435da7e52810d767fd4a0435dea858350d679c15c14359e6f56fd0d679895bf4359a6656f50d6698d5bd435a081783d0d581fde0f435607a783d0d579d5e0e4355e656b010d551810b942e140e42c50b251510b742be06478490ac509d0ae42ad9fb42a50a553150a942954c0429d0a5425509e429109242710a3425509b428909142610a142410974281090425d09f425509d4235094427508c425109a422d08f425908a42510994211093422507f423d08841f908e422107e421d08141cd080420507341e907d41bd07941c106e41ed06c41a906841b505e2e0ce994164fa13ea50563e7cfa74154f9e3e990543e74fa5414cf9c3e910523e84fa84144f9c3e8d0503e80fa8413d043412104e41090474135043411504c4109044412e0046af104a7ff1abb412904241190408011ab940f9ffd6ae503e7ff1ab840f9a89681503e8011ab740edffd6add03b7ff1ab640eda89681103b8011ab540e1dcf6ad50386a25a0340e1fe36ad103476e1ab440d1a7f68090347f45a784075da069e101d69f5a014075ea4698901b7531a62406da65677901b6e7557f3ffdb9a55fcfff694552b3ffd07c4050ffc41acff93fe10643fe8fef55994be3f9556452f8fe555914b03f955635224fe561cd4f03f8987253c0fe22d9cd003f649ce2738fd3417d0603f450194028fce40650083f390154020fce40550053f354c25264fcb40a90093f2d019401cfcb2d98cfe3f2154a5208fc040650063eb0f9b3e88fab41050493ea8fa03e68f973e80f9a3e58f983e50f953e64f8b3e14f933e28f843e38f823dccf8c3e04f723e34f803db90623f48f533df8f623d31da957ecf4676c56293d15d9c58a4f45767161f3d15d9c5860f45769d5f73d15d8957dcf4576655f13d15d8357c4f4576255e83d15d88579cf45681d5e73d15a06579cf45760d5e43d15a06578cf45760d5d53d15a065740f4575215b93d159e656d0f4568394af3d1556852bcf4555994ae3d1556452b8f4555914a83d15564529cf4555894883d155494030f4540650073d11015401cf4440550043d10f7e3d88f433168f423cfc4d33354f3e3158f413cf4c553d04f3d3138f403cf04bc3350f3b12eccd33ce849c30e0efc3ba4ef53bd9ed45f14ef27b4d7c53bc9e4c5f08ef173197bc3bc1cc45ef0ef073197bc3bbdcc55ef0eef72857bc3bb8eec3bb0eec0f28c183bb04d93058eec0f10c133bb0b173048eec1368c073bac4d7301ceeb1364c063ba84d63014ee81350c013b98ee53b94ee53b88ee43b943ab2fdcee51344bf63b943aa2fccee52c58bf23b943ab2fc4ee50ea8bef3b94b162fb8ee51344bec3b8c4cf2fb0ee31330be93b844ce2fa0ee01334be83b804bf2f90ede0e90be13b744bd2f88edc0e78bd73b6c4b92f80eda12e0bdf3b644b62f58ed82c50be73b5cece3b58ed51280bd33b4c49e2f44ed03dfd05a3b3c49c2f3cecd5bbd2b13b256ef3b20ec936f0dbc3b1cdb736ecec70f18bf43b1c3c32fc0ec70eb4bc73b1c6ad2f18ec70eb4bc53b1c6ad2f10ec70e8cbdb3af96f13af4ebd5bb12b03af16ec3aecebc5ba4ebb3af16e74abceb45b9ceb03ad039c2ef4eaa3404da53aa46962efcea91260bce3a70b813a40e97125caea3a454254ca4e8e4ce53273a353314c98e8d4bcce8b3a30f523a10e844e553253a093384c88e814cdd3203a053304c80e814d8ce8a3a012de3a24e804cb92cd39fcfdc3f68e7e3f6ce8839f5ad149ace7c785126939e9b0d4978e776c3525e39d9b0c4978e766c2d25e39d9b0a4978e76671925939d4b9b32f0e731dec92139cc75622c8e7314048b239cd9285f64e722e64cbb39c4772247ce7113e48b139c475422c0e7166797db39c19275f6ce7066757da39c19275f64e6f64997d939b8c54395ce35314ce5738d59214ec4e2964253b138a599c5e30e28667178b38a191f4ec8e2864793b238a191c4ec0e2863e93b038a191e4ebce28666d76b389cc313958e2530c0e5638944172050e220f18bf438743c22fb4e1d0f10bf338708ef246ce1c202890c3870807242ce1c0eb489438703ac224ce1c1ab489238706ac2244e1c0e9889038706ab223ce1c1e90e79386c7a139e0e1a48a4e1538652283854e190ea4bde38608e22464e18236091838606aa2238e180e7488d386039d2230e181aa488b38607a039d0e140e80bd43848394221ce110e58bd238407993884e0f1a5488a38348d22444e0c0e4c88638287b32408e091a4c8853821bd04f00e046f3d2173811bcf485ce036d6d3c13809bcb4850dfe5fa93b537d91da3790df35fb579637c17ec5e58df05fad79537c1c935e28def724d77e37bdc925df8def7a2177d37bdc935df4def724977d37bd90a5df0def711176937b5c445d9cded710575737b5c165d78dec644d75a37b17ec5e4cde95fa539e37a17e84e78de85fa139d37a19125d64de75f85759379dc8e5decde17a0d77a3781c8a5de0de0718975f377dc615d7cddf634174a37759ce5b20dd267396c837459cc5b20dc6268cd623705c8a5de4db6722977836d9c625d7cdb5718575f36d579d38d0db05e70e3436c179938ccdb05e6ce3236c179a38c4db04d1ce3136c179838b4dae3c5ce3036b0e3938c0dac38e0e2f36a8e3738b8da97a0d75536a19cb5b1cda772297513699c8a5d24da671957493699c015d20da666716c5369191f4e00da4647937f36919865a9cda372316c43689c655b10da270056c336899cb5b1cda164792a2367191b4d60d9b63dd1d4366d91a4a84d9a63d118636689463f30d93404cfe7361d0133f98d87404cfc3361dc935c90d80645d72336019165c8cd806451723360190a5c7cd80642171e3601c935cb8d7f665572c35fdc935c9cd7f665572735fd9175cb4d7e5ea572b35f97a85cacd7e645d72835f99165c98d7e645172535f99155c8cd7e5e9d72135f97a65c84d7e5e9572135f97e35c80d7e5e9172035f97a35c80d7e642971f35f99085c48d7e5e5d71135f99175ca8d7d5ea972a35f59175c88d7d5ea972235f57e15c40d7c644d30735ed9114c1cd7b5e8930735ed7a14c14d7b5e8130535ed79f4c14d7b5e7930335ed7904bfcd7b5dd92ff35ed7744bfcd7b5e8930635e97a04c10d7a5f512fd35e57724bf4d79 else
    0x90be42f90be42e90be42f90a642f90be42790be42f909a42f90be42490be42f908e42f90be42190be42f908242f90be41f90be42f907a42f90be41d90be42f907242f90be41b90be42f906a42f90be41990be42f906242f90be41790be42f905642f90be41490be42f904e42f90be41190be42f904242f90be40e90be42f903642f90be40c90be42f902a42f90be40990be42f902242f90be40790be42f901642f90be40490be42f900e42f90be40290be42f900642f90be3ff90be42f8ff642f90be3fc90be42f8fee42f90be3fa90be42f8fe642f90be3f890be42f8fde42f90be3f690be42f8fce42f90be3f290be42f8fc642f90be3ef90be42f8fb642f90be3e990be42f8fa242f90be3e790be42f8f9a42f90be3e490be42f8f8e42f90be3e090be42f8f7a42f90be3dd90be42f8f7242f90be3db90be42f8f6a42f90be3d990be42f8f6242f90be3d790be42f8f5a42f90be3d590be42f8f4e42f90be3d290be42f8f4642f90be3d090be42f8f3e42f90be3ce90be42f8f3642f90be3cc90be42f8f2e42f90be3ca90be42f8f2642f90be3c890be42f8f1e42f90be3c690be42f8f1642f90be3c490be42f8f0e42f90be3c290be42f8f0642f90be3c090be42f8efe42f90be3be90be42f8ef642f90be3bc90be42f8eee42f90be3ba90be42f8ee642f90be3b890be42f8ede42f90be3b690be42f8ed642f90be3b490be42f8ece42f90be3b290be42f8ec642f90be3b090be42f8ebe42f90be3ae90be42f8eb642f90be3ac90be42f8eae42f90be3aa90be42f8e8642f90be3a090be42f8e7e42f90be38a90be42f8e1e42f90be38690be42f8dfa42f90be37890be42f8dde42f90be33b90be42f8ca642f90be32890be42f8c9e42f90be32690be42f8aaa42f90be2a990be42f8a9a42f90be22d90be42f88ae42f90be21590be42f882e42f90be1f990be42f87ca42f90be1ed90be42f877e42f90be1de90be42f852e42f90be14a90be42f851642f90be14490be42f850e42f90be14290be42f90ba42e90be31690b242f8a8a42c90be42890a242f8bca42890be3298e3642f8e1638990be1e38e2242f876238890be1d78e2242f8df238090be1e28dfe42f878637f90be1e08dfe42f8c9e33e90bdfa38cf642f7d8a33c90bdee28cf242f8c6632590be2a28c9642f8c9232490be3238c9242f7e1a32490bdf858c8a42f8c8632190bdf068c8642f74b62bd90bdf538aba42f72e62ad90bdbf48ab642f7d8e2a590bded18a9642f8a922a490bdd038a9242f643622e90bd807888642f725221f90bdbd2887a42f72ea21d90bd379883a42f643220a90be1ce87b242f872a1ec90bde3c87aa42f6bea1e990bc8f287a242f1e221e890bc78687a242f1e121e890bc78287a242f1d2a1e890bc74887a242f59ba1e790bc8f2879a42f1dfe1e690bc77d879a42f49b210190bd7bf840242f62d20ff90bcdb883f642f4c720fc90bd37283ee42f23ca0f990bd11283e242f1dea0f890bc77883e242f23ca0f790bc77883da42f2ca20f590bc77583d642f338a0df90bcdb4837a42f48660dd90bc778836a42f1de20d990bc773836242f2c9a0d790bcd56835a42f1dce0d590bc805835242f1d560d490bcc58834e42f1dce0b390bc7d882c242f1d4e0b090bc4f882c242f90be42f90ba42e90ba42e905a42e90ba40690ba42e8fb242e90ba3e590ba42e8f8a42e90ba3df90ba42e8f5242e90ba2a290b242e8bca42890ba3168c6642e7dd231990ba42990a6429800a37690a60008dd64287e3631390a1f8c8c4e428909e427909e426909a426909a42590964249092424908a422908a4189062418905e417905e417905a41690524149052412904a412902e40b902e4089022408901e407901e407901e4069012404901240090024008fde3f78fde3f68fda3f6801e0168fda001805a3f68fce3f38fcddce803e3f38fc63f18fc63ef8fbe3ef7735dec8fbe3ed8fb63ed8fb63ed8fb23ed8fb63eb8f9a3e68f9a3e38f8e3e38f8e3e38f8a3e38f8a3e28f8e3e28f86181860a3a885a61f08e9e163868e3a78ea63a68e9a3a48e8e3a38e963a28e8a195865a39e85ce1f18e76164869239d90924248e6a417905a398901e4078e5e42f90be38d909a39b8e2e1a986aa38485ee1a88e0e16686963838dee37d8e0a1d587e238187521f78e061d687da38186b21ad8dea18f864e37985b61768de5f738bca3757dca2848dd63748dd23748dce3738dce36e8dca36d8d8a3648db635d8d8636b8d723608daa36c8dc63698db23708da236c8dbe3678d6235b8d9a3598d6a3657b8e33d8d5dee28cf23568ca233f8cfdee17ec233f7b81fb08cfdfa37e9633f7d89fa48cfe3278cfa33e7b7dfaf8cf9ce57dc633e7d89f638cfa3298ca63297e1a3208ca1f7a8c7e3277c1a31f8c9e3198c663258a8a3198c95cb98aae3257d51f7e8c95f887e4a3247c21f448c85d0a7d123218e7231e8c7a3558c7a31e8af1fa08c7a3968c7631d8e5631d8c763948c7631d8d4a31d8c763508c7631d8d3e31d8c7634d8c7631d8d2e31d8c763548c7231c8d4e31c8c723518c7231c8d3a31c8c7234c8c7231c8019ff48c6dfe67fd231b76e9feb8c6a42f90ba319903e3198c663fe8c663198e4a3198c663918c663198e3a3198c663198c663198a8a3198c65f5b8c663198bca3138c6642e90b231690ba3198c5a3198c5a3168c5a3168c5a30b8c5a3168c0e3168c59cb98aae31672e5f588c5a42e90b23158fd630e8c323f18fc230a8fc230a8c223288c662fa8fb63ea8bd63ec8c1a2f48c1a3068bd24068c3e2f37ffa2f28bca2ef8bc62ee8bb62f08bb22d28b462eb6fd62bd8b41bf47dc22bf8aa62be8af9bf274e22be74b5d2e8af9f537d662ae72e5d248ab1d038a8e2a97b45f788a99f637d8e2a6643deec8a95c9573ce2a57411d198a9234a8a822a08d2629f8a7e3488a7e29f8d1e29f8a7e3468a7e29f8d1629f8a7e3448a7e29f8b3629d8a7a23074a229e76e5da48a7242e90ae29a90ba3188a6a42d90aa29990b63178a6642d8a6e2998fd630d8a563f48a5a2948fc23098a4e3ee8a4a2918aaa2a78a2e42c8e3228990ae3148a223068c122878c162908a1a2a88a2a2858a062838a0227f8a0a27e8c1a2ff89ae3058a3a26a8a4228e89a630f8bf62686029ce388c5c94727222f6f49ce188b1cba72ea22c4df1bec88aa2327ba222988619a688a61b886de22888d2219889d8b5658a21c87461ef885e1d087be217873e1ee885e1cd87ae21787321eb885e1ca87ae217872e1e5885a1c9879621687221e4885a1a2867a21449b594e8848dc05fde21162d98c588417c1652e20f6441910883537b4dee20c884dbfc8825e48513220987161dd87fa1c387761fe870a1dd87fa1c1876e1fe86fa1da87fa1c087661fe86fe1d987fa1bd87661fe87121dc87f61c287721fd86fa1da87f5e3979061fc6be1b0087ed66c59d61fa0f78c4687e83db310e1fa0f64c4187e830030fa1fa0f5cc2887e83d5309a1fa1368c2387e82ff30761fa1348c1c87ea1bb874e1f5443d12e87d03cd306e1f41368c1787d03c930561f42c6512c87cc3cd306a1f30f20c1587ce11d84721d2846211a871e117844e1c6826a09886f202b80aa1ba826608b86e531b502a1b686c181086bdb033bce1af882220586ba20688061ab849212e869d30e4c3e19a354ce83866530e4c3e19888121b3865de3249ca19259d88fb864a1ff869a190847a122862a363861e1888d7e187862235e861e188880e194860cd3f353617e34f4d4d85f8d3c353617e34ecd4d85f87cc200217e1f2c80085f8d3e353217d1f347ff85f6200864617c86d618e85ea1b48632179868618d85e1ae2339617744404e085de36385d2175867618985be1a0862e16b86ca17f85aa19f8602165861a16c858a19c85c2161861616e8582184859e15f8672168857a19b85c615d86c61728572234856a15b88d21588566234855a157899221a854a151853214c851a146852613484ce148893a202851e13e84f214088de14e84ea23e854213784d613284da237853613184b212984be23684ee1278556138849615484e612388d614f848612d849a11f84fe1308466233850611684f6128845612b848211484aa11b844a111844611184420f483be11083ce0ea843e0f283a60aa82b20e2890e0fe83720db834a0d1840e0fa83420cf833e0cf82ca0b1833a0c5831a0cd83c60cc83260f0832e0c8832a0cb83220c383120c783920e082d20ba82d60ab829e0a882a610e838e0a683ba0c2829a0ed83060a583b20c0829610e82fe0a484320be828e0bd82be0a283860ad827e0ae827209d828209e826e095825a09782820928242093824608f8286094823a093823608a824e08c8226088822208833813fb81dd31d4eee076486d3ee81d480e49620741368c0781ccdbd36fa0720f20bf581c86ae2f260720eb8bc881c8d5537ea0700f20bf581c080b24360701ab889681c03ae225607081be06f81be08781ba06a821e06d81a608681b20681ea8e7b8180c57396205f1bd889b817a07981c605d0f20bf581707d720f205b0eb8517816c41a140e05b0c6c502816c3ae145e05a103470f81641f211860590c6c4608166049811e05880ee03a815e04e813e05581ae0548146052814e0508102041810a04a812203c80d603780e603480da038821605680ca085811a032821204580c6082811203080f603380b602f80b2029819e04d80a2066810e0278092025809a03f80fa0237831e098086022808201e80ba01f807601a806a01a80660198066017805e017805601580560158056014805601480520158052013804a012804a0108042010803a00e803a0187fddff67aa9f257fd60117fc5ff07369f067fb1f228071fea73f601b7f91ff17fbdfd57b49fb27ec99a27bb5fb16689ec97ec63ec8c19fae8c1a3067eba3068c19fad8f8a3027eb1fa17e99fab905a3107ea9fa27e9dfa98051ff37ea1ff37fcdfa87e95fa57e95ece7e95fa58e662fc7e763938bedf9c8e4a2fb7e723908bedf9c8e3e2fb7e723387e7df9c8cddf9f7e723367e7df9c8cd5f9f7e71c467c79f9b8be5f997e65f897e45f987e1df917e622f87e5df978bddf977e5e2f67e5df977e5df977e5df907e5df977e39f977e5dfff7fb5f867f95f9a7e19d7377f5f8475cdd7a7e019f469d1f7f7b45f787de190f7bb1f77643dec77ddd90f726df77
  z >>> (42*(i%2048)) &&& 4398046511103
def blob5 (i : ℕ) :=
  let z:=if i < 2048 then 0xb8bd56022f6d5355808bdb52956022f4e8f501c8bd5cccec622f51783b088bd45e0ec122f67723a388bd5ccce8e22f57333a348bd5ccce8822f516d3a208bd4074e8822f4fbc3a208bd5ccce8722f4e532d0c8bd3938b4322f4e5317bc8bd394c5ed22f4e5017348bd5cc4e6122f101b39848bc9dc4e5e22f0e4b2cf48bb3a3d0a122e8e8f42808ba2b7cade22e4adf24888b929985f122e0a6617288b826ac9c322dc97a161c8b623fd7c122d48fd47748b54608f6f22d4deb3ce08b523a8f2b22d49ca27ac8b525b096b22d4928b53c8b424a2bf022d09288d888b43c8dd6822d0e8173a88b43a05ce922d0e8173908b43a05cd522d0e8173148b43a0593d22d09285efc8b4b75154722d2dd555188b4b75554322d0e81410c8b422d100022d0e813a5c8b45ccce8e22d0dd539888b422d0b1122d08b42c408b422d0b0f22d092827a08b427289e422d092827188b4263c9b722d08d1261c8b4234498622d08d126148b426488d922d08ad22d08b422c48eb22cc8ad25f08a83a05ce92288e8155cc8a226f49bf2288d734fc089c35cd1552270ab62ad889b2ad0ab6226cab52ad489a2604980226489222548982ac8ab22240a68299c88f26b49ac223ce80a0f087622ad53621d55edb97c87457b686221cd5eda17087357b685b21cce80a0f08723c922d421c15ed7c7086f3a0283221b8e807c6086e3c9153721a889f54d8869227d53521a4f2472088683c91c8121a0f2471f08683a0157d219c89f471086625763482194ede74c88653b79d31219495a74c48652569d2e219495a7488865227c9792172e29b994857b5e6e65215ed63b994857b526e65215ed41b9948575506e65215d540b9948575502e64215ee3bb964857b89ae59215ed7ab964857b5e2e59215ed64b964857b58ee59215d587b9648575506e59215ed78b934857b532880215ed49a200857561e880215d540a2008579fc6878215ed4ca1d48579fc6875215d587a1d48575502875215d53fa1d4857b50e37e215e7f18df8857b50e362215e2778d8885721c28562158870a1548563c923622158f258d5485621c634c21588718d28856257634821588718d20856245633d21588688cf0856245633b21589158ce885621a233a21588688ce485621a2334215886b74c485621a9d31215886b74b885621add2d215886b749485621add23215895a74888562439d22215886b74808563c94f342158f093c2085520fe878215083f8d8885422d1d81215083f760085422d1d58215083f75508547bb15f7215173656c88547bb11d52151736473885425849912152e29b9948535506e65214ee27b964853b89ae59214d542b9648535506e59214c868a14c8523c92362214886b8d0885221a233a21488788cdc85221a23352148f24894c8523c91d4b214886b74c485221e5d29214886b747485221add1a214886b7464852b89ae592145541b9648513df1d32214491374c48512439d31214490e74b88512439d24214491374888512439d22214490e747c85139a1d0a2144e687424851119dcb9214446772dc851119dcb4214446772c48511191c922144464724485124397b7214490e5eb885124357ac2144e67566c851240159a21444645560851119155121444645538851119154c2144e67473485124050a7214490142308512401051214446440f4851119103921467723a388515ccce8d21457333a1c85145a8e602144fb43980851236cb4721408d22b208502348a75213c96025a884e22b6cbb21348688ce084d21a233621348ad8c4484d22b6309213486b74ac84d21a9d2621348ae734c84d9dc8e8e21357333a3884d5ccce8d21348ad39d884d5cc4e602134d30398084d5cc4e5d21348cf279884d263c9b7213498f26d884d22b88a6213495f17c084d257c5ef213488b17bc84d22285ef213488b17b484d221c5cd2134e808c4484c57b6878212d5ed8d8884a57b635f2128e808c448493a02305212483a106484820e820421215ed5f1484720e840f211883a0808846b866e592115527b9648453a010a42110e80413c8443ed0e2a210cfb238a48433ec4e28210e76a20e484387fc838210d5f3962484257cdf502108f9a7d2c8423e69f4321095f35f108423dd55e82108f233d508422b50ad52108ad42b4c8423cb09d12108a7927248420f362e42104e8288e48410f39cac210543060e0841106955621048f84148841220c57e210492b8b5484024a236220fc928755083f24a17be20fdc7954e883f71e552f20fd52a54ac83f2b589d020fc928249883f264885a20fc92b21b083e20cc83f20f0896225082f29e49c920b8891260882c224489420b088e2238824223888c209089f5490812227ce14204090e748880d119dcb1203490e5ee480d24015982034464556080d11915572034464555080d1191553203446340d880c118d035203046340cc80c11749e3202c45c278480a11709df202883f8d9080920fe36220248078d8880920fe359202480775fc809201dd7d202487574c480921a9d31202486a74c080921d5d2b202486a74ac80921a9d28202486a748480921a9d1c202485d746880921a9d18202486a745c80921a9d15202485d74508092175d13202485d744880921d5d0820243d172e48090f45cb7202483f7030809201dc0b202486a567080920fcf1c20243ce72b08080f39ca520203d75558808227c80320194503d047f351049551fc8dfe37f47f13714dfc1fc4a832a087f029d0a811fbd1883dc07ee2a58a941fb4a782a4c7ed34850b71fb0a302d847eb3800de81fa8a7c25f47e9347cd3b1fa0d1634e87e828bcaf01fa0a282bb87e826249991f9c98926207e7267499e1f9897626587e525d49961f947e345f47e4343d0651f9042f373c7e41f8cdc01f9045437007e4289cb5c1f90a552cb87e41f90a921f907e42a447e41f909ee1f9099326307e425d08aa1f9091f24787dd2890b511f64a232d407d937a8ae11f607e40bfc7d71f90a7b1f587d229e87d54604f701f5092329cc7d329589481f4cde93ce47d236bcf391f48de93cd47d2357c9291f48a762d247d11f90a721f407e40bf87cf305c9471f38a78251c7ce37a4f391f34de93cd47cd305c9471f34a53251c7cd1f909271f347ca2c307cc1f28b0b1f307bf26d47cc1ef89b11f30a6923907cc29a48e31f307c4101c7cc1f0c4061f308a711dc7c822588951f0889222547c21f687db1f0488e22347c01ef89b01edd44025547b136949501ec0da950607af36990a51eb0da6415c7ac287cb9b1eaca1f2d2c7ab289cb5c1ea4a492cfc7a91ea09e71ea07a727087a807987b61ea01e61ed47a807987b41ea0a232d407a436904621e8cd6f11887a236a5bbb1e7cdaa502c79f369cb8f1e74da62e3879d3698b401e74da62cec79d369c72a1e74a4f1c5c79c295092c1e6ca2217b079a28806121e64a1f184479928805e71e64a1f179879928845eb1e60a2117a879828845e91e60a2117a07982908ac51e5cd132b0c7971ef89ae1e5c7c6220c79728785cc1e58a1e172c79628785c91e58796161879651123271e394448c9878e5111cff1e3943f3bac78d1e942031e307952e3478a1e54b381e287952cdc78a1e546101e28795183c78a1e545e51e28795179078a1e545e31e29466a14477d518091b1df477973f077c1de5c3d1df076c1db876b1d747661d9c75d1d987651d747661d9075c1d987631d6c7661d887551d807611d6875f1d787571d587591d5c7581d507571d587531ca47521d407291d4874f1ca07521d387271d4474d1c9874c1d2c7261d307481c9874c1d1c7251d307471c9474c1d187231d287451c887491d107221d247431c907421d047371cf873f1cd873e1cf07351cf873c1c847401cec7201d0073b1c7c73d1ce871e1d007391cb47331cd071d1ce07321c707381cc871b1ce07311cb07301cb07141cbc71a1c607191c6070d1b4c70f1c306cb1c387001c2c7091bf870a1c206ed1c1c7051bb07071c146ed1c187041bac7061c0c6ec1c1c7011bac7071bfc6ea1c1c6ff1be46f81bf06f71bcc6fa1bbc6f01bc46ea1c186ee1b6c7021b986d91b586d91b446e71b406f71bd06cf294cb161b206da1bf46c71b607151b187131b946c51ba46bc1b107121b8c6c21b506ab1b047112a406bf1ba46bc1aec6d41aac6aa1adc6ca1aa06751a806a119d069d1a846731a6c6a119c469e1a7c6681a5869a19986961a686651a5869a19806931a646681a5c698199c6971a606651a5c69819806941a545dc1a70691177069c1a405db1a70690194468e1a3c6501a2868d195068b1a3064d1a2068919306871a2464b1a1868919bc6841a1466419fc68318fc67c1a0863d19f068219906921a0463f19f467e18f867d19f864a19e867b18f467d19e063c19d867719b466e19c864619b0670198867919ac63a197466a190c66119a46441a0066318ec67d197c636196c65c18d465b197060a196c65c1824659196863a1978658183065b195860b1948653191c6481938641190064e18e06391924638195c64517f863318d05fd18cc63417e863118c85f518bc63017f463318b85f918c462d190864f18345f418bc6051800602181060718dc60117f063317ec5fb18185fb17e063117d85f718c45f6182060e17885df180c5e117785ff17805d717545d817405d317405dd17cc5cf13284cc17205c7113c5c817645da16ec5d417585b916385b616d058d16d85b4157c5b616d055e16d45b315e05b016c856b16bc5b215e05b016c456b16b85b115745ae16c455c16b85b115e05b016b457716c05ad15dc5b016b057716c05ab15d85b016ac57716c05aa15d85b016a457616c05a815d05b016a057316c05a815d45a6169c54b16845a315285a1168c54a16845a015245a11680549168459d15205a1167456c167c59c15185a2166c545168859b151c5a1166c546168459b16505a5166855516605931554598164854416845901550598163c553166058f150c5a11630579169057a154c59815e8552166057a154859715b453415a456814b85671598534159456414b8563158850e1660561143459815845421678560140c59e158055b156455b154054d15406d71b5454015bc44414fc58a162453e12e44cb14e44b912e0539153c54d14e054f1530538153c41f14e05310f7453217005bf14a855a16f852916e85bc14a052714b0528146057114847e21f8451a16e05bd1464551166450a142c58b142450c165c508142059614205081644508140859514106b116104f813983dc139c50816584e3156055713844db14d84e0136853613804d810984d5135c4261354524148c4d4131c4c813344c513104c912484c2130449213004bf0ef44bb12e83bb12ec4ba12b04aa12d84b4130c4b312cc4b512cc4a8129c4a811f84211224a5915c8485247491c11e4e8f8c444613a3dcd31180e8f733c4609e9684c117ce8fa13045fb166311117e2368c4445f88d6311117ce8f8c4445f88d6310117ce8f8c3445f88da309117e235735c45f6f99cd3117ce8f734c45f6f99ccf117dbe7732045f6f99cc7117ce8f50d845f3a3d3f1117d431413045f3a3d049117ce8f3a3045f39e4e7c117ce8f3a2c45e3a1231a1168e848c4c45a3a3e3111168e848c4445a22d230c11688b48c2845a23ba30811688b48c2045a22d22fe11688ee7cd045a3a3dcf81168e8273bc45a22d1cd111688ee733445a23b9cca1168e84731845a23b993c11688ee5e8445a22d158111688ee3a5c45a23b8e931168abd2af04591f3097e116096926f845724689be11588ad39d845522b4d0e1154968343045534349661154a47239445214f06f6113052714ac449147051d1120507141844713e02fd1118e8511984403a3e83d10fce928bd843f3a3e2f710f8e8f8bc843d3a3df3110f0e85b8fc43b3a06e3f10ece85b8f843b3a16e3c10ece85b8dc43b3a16a9710ece85a11c43b3a0684310ece85a10843b3a0683a10ece81a0e443b3a0683810ece81a0d043b3a0658610ece85961443b3a3e31110ec8b48c3043b228a30c10ec8a18c3043b22d230b10ec8ee8c2043b22d230810ec8a28c2043b22d230710ec8a18c1c43b22d230610ec8b48c1043b3a0630310ec8b48c0443b3a062fe10ece818be043b3a062f410ec8b47ce043b3a15f3710ece817cd843b22d1cf610ece8573c843b22d1ce810ec8b4739c43b3a3dcd310ec8b4734443b2289cd110ec8a1734443b2289cd010ec8ee733443b2289ccd10ec8b4732443b2285cc910ece8f730043b22d1cbf10ec8b472f843b23b993c10ec8a15ea843b22897a910ec8b45ea043b22897a810ec8b45e9843b22897a410ece815e8c43b22d158110ece8555f843b228505010ece81413843b22d104610ec8b43a5c43b2288e9310ece853a1843b3a04e8610ece8f411043635b4d6c10d48a12af043422d0a6c10cc8a129ac433235c9bf10c88a226fc4321f3097e10c4e8173a84303a0557410c0ab92af04301098dce10bc7df305042f1f14b0910b8a45239042e25c08d610b896f235442e1f248ac10b86b21b3842d1ac06ce10b46ba1b8842b13fc4fe10a84fb13f042913c848710a04d113404271f7d17c10987df37004261098dc0109842635784261f14b0a10987df29384261098a4e109842629284261f14a4110986b41c404261ad06e110984261b804261ab06df10986b41ad4426146051b109842613f842610984fa109844512f8426110848c1098482110c42612043ff10983e30eb0426227dc7f106c89f7200416227dc7f105889f71f4416227dc7b105889f389c40c22b631a10208b18c4c40822c631110208ad8c4440822c630910208ad8c2440822b5ce510208ad736040822b5cc6102090e64ec4085cd0e911022c733a3c4089dc8e8e10217333a38408420ce8e10208ad39e040822c4e7610208ae39d840822b4e71102277235804089dc8d591021eec30c84085cd0aad10217332ab4408263c9b710208a826bc40822b496710208b422d040823208b110208ad229040822b48a3102083a38c04053594e7a10108ad35a44041f2053d1011c7954e840371e552f100ec7238d840354a8e36100c5701614401122c56e0ff44b712bc3fc22d17a70fe57333a383f9420ce8e0fe57332ab03f95cccaaa0fe4fb42aa43f922d08b40fe50831c583f91f7050f0fe07cc0bf03f7155853b0fd848312a43f512102db0fd57333a343f43ed0e5d0fd098f26d83f412f44c60fd03e30eb43f320e9c7e0fc883a8b483f10f8c2020fc083a8b4c3ef20ea2d20fbc83a8b403ee20e82020fb43e308083ed20e97910fb089f73383ea10211cc0fa883a722c3e920e9c870fa483a54e03e920c902f0fa552a38d83e954a4e360fa552a38983e93890e260fa43e308043e820e89de0f9c83a20f43e712b84b00f9846d11b03e61092bd20f94424734c3e510910a30f9442439d43e520c89a30f9483220fc3e510904ab0f943fa11ec3e50f9447a0f944ae11e03e512204000f9477628703db1dd87750f6ce80a0f03d33a022f50f48e808bc43d2227dc710f4089f54803cc227d51f0f30e803b983cb20c4e330f2887572e83c721a9cba0f1c86a72e03c721a9cb60f1c90e72c83c7119dcb10f1c86a72b83c721a9ca90f1c85d72a43c721a9ca80f1c85d729c3c7243993b0f1c86a5e7c3c721a979e0f1c86a5e743c711915500f1c46455343c711911c50f1c85d42883c7119103b0f1c85d40dc3c72164aaf0f1c8c822c43c70f784740f0889f26843c111346cd0efee26b8fc3bab866e3f0eeae18b8fc3bab5e2e3f0eead77b8fc3bab58ee3f0eead62b8fc3bab526e3f0eead48b8fc3ba3912e3f0ee8e21b8fc3ba3882e3f0eead78b8e03ba3912e380eead63b8dc3ba3912e370eea7f5a9f83bab04a84b0eea7f1a12c3ba9fc284b0eea7efa12c3ba390e84b0ee8e42a12c3ba390684b0ee8e40a12c3ba387e84b0ee8e1ea12c3ba390284a0ee8e40a1243ba39068480ee8e3ea1183bab89a8420ee8e44a1083bab89a8410ee8e44a1043bab85e83f0eead61a0fc3bab5da83e0eea7f4a0e83ba387e83a0eead61a0d83ba387e8350eea7f4a0c43ba39025870eea27795a43ba9fc23170ee8e1e8c5c3ba387a3160eeabe88c443ba89d63110eea2748c443ba89d230f0ee8e1e8c3c3ba387630f0ee8e1d8c383ba89d63050eea2758c083ba89da3000ee8e1e8c003ba38fa2ff0ee8e1d8bf43ba38f9f330ee8e1d7cc83ba7029f1d0ee9c057c5c3ba89d1cf70ee9c0673c43ba3875cf00ee9c05734c3ba7015cd20ee9c05732c3ba7019cbd0ee8e3c5eac3ba516d7a50ee945b5da83ba51715790ee8e1c55e43ba38f104d0ee8e17411c3ba3858e960ee8e3239f43ba3854e770ee49a526f03b8227e3110edc4168bc03b70f422ef0edc41b8bb83b7105a2ee0edc4168bb43b70f422ed0edc4168bb03b7106e2eb0edc4168bac3b7105a2ea0edc4168ba43b70f422e80edc41b8b9c3b7105a2e60edc40c8b983b7105a2e50edc4168b8c3b7105a2e20edc4168b843b710322e10edc4168b803b7105a2df0edc40c8b7c3b7105a2de0edc4168b743b710322dd0edc40c8b6c3b710322da0edc89f734c3b7227dccf0edc40c72ec3b7105dcba0edc3d172e43b70f45cb70edc41772d83b7105dcb50edc3d172d03b72439cb20edc41772c03b7105dcaf0edc41772b83b71059ca30edc3cc72843b70f31ca00edc3cc727c3b70f31c9e0edc3cc72743b70f31c9c0edc3cc726c3b70f31c9a0edc3cc72643b70f31c980edc3cc725c3b70f31c960edc40c72543b70f31c940edc40c724c3b7103179b0edc40c5e683b70f317990edc3cc5e603b70f317970edc3ce55603b70f395570edc3ce55543b70f395540edc3ce554c3b710355520edc3ce55443b711915500edc40d553c3b70f3954e0edc3ce55303b711911c50edc40d42883b7103109c0edc40c426c3b70f3903d0edc3ce40f03b70f390390edc40c40e03b70f390360edc3ce40d43b70f390330edc89f39e03b7227ce760edc40d39603b7102cb360edc3c92cd43b7102caae0edd7332ab03b74074aac0edd7332aa83b72bbcaa90edc3c8278c3b70f109e10edc3c4277c3b70f049b40edc3c425883b7116c8a50edd0831c583b75ccc5c60edd08317183b75ccc5c50edc97825ec3b620b08930ed87cc0bbc3b50ef86f20ed03e514e83b4125c4b20ecc3a28c443b20f95cd60ec83e5734c3b20e89cd30ec83a273043b20e895850ec83e555fc3b20e8957a0ec83a255a43b25ccce8d0ec83a239cc3b23ed0e5d0ec97332aac3b23ed0aa80ec8fb32aa03b227509b30ec89d226c83b2262c8ab0ec83e522a43b20e888a90ec973317103b23ed05c30ec898b160c3b212f04ad0ec83e511bc3b20e8846e0ecae18b8fc3b13882e3f0ec6e19a1083b138868420ec43cc8b943b00f322e40ec03cc8b703b00f39caa0ec03d672883b0105503a0ebebb638d83af54a4e360ebebb638983af54a4e260ebce2338983af10249d90ebd52921783af0fec5370eb892520e43ad0f8c8280eb448612803ad120c49c0eb4e808c443ab3a01cd30ea8e80732c3aa0e801c70ea43a002c83a90e801c70ea0e7439dc3a70e800b10e9883126a83a50e801c40e903a002bc3a31091cd30e8842455a43a21090e750e8951938603a2aed4e110e8951938443a23834e110e88e0d383c3a23834e0e0e883a270203950e888970e54a4722c8392291c8e50e44a4622c839129148e50e407c722c83901f2c8b00e4076d114438f1ae042c0e386c91b9038d16dc44e0e304e0112c38c148051f0e2c376147838a1ae46fb0e246af1b4838813b46cc0e1c4f016203861f807de0e144501b0038414044fd0e0c7c722bc3821acc6f50e046b30bec38114945220e004f915ec37f13e42fa0dfc6b61b0c37e14545140df84ee0be437d1ab86be0df06ad1af437c14005410df04ef141437c1adc6e80dec4cf153837b138044a0dec516145c37a13b05350de44ec13ac37913b04ea0de447d0b3c37810808820ddc42011f03770dd4a350dd81e11ecc3760dd47ae0dd83751b783760dd46dd0dd84de15a83760dd84250dd84710f883760dbc36e0dc0376043c36816dc44e0d9c4e0112c36711044f60d9837613dc36510984f50d9042611fc363134841e0d8842013a4361138044a0d844f413c43600dd810e0d7c376108c35e0d706dc0d74358070035d0ff84f60d583a212c43560dd048a0d5835512283561e509e50d4c79427883531e509e00d4c79416083531e505810d4c79416003531e5057f0d4c79415f43531e5057c0d4c4d8109834e135c4220d384df109834d13744260d344df109834b13744220d2c172003c34605c400b0d14d758b643441de55450d10779551034435d041d0d0c77871dc3421de15280d08778388834205c00010d045260bd834013cc25c0cec4d30b9033a0dd85130ce43250cd43330c903340cc83230cd03320c743300cc431d0cc032f0c743300cb831c0cc032c0c8832d0cac3210cb432b0c8032a0ca431f0c983280c643260c9c3170c783180c5031b0c583150c683160c5031a0c4830f0c383100c4c3110c343040c3030b0c0430a0c243010c283080c143070c183020c0c3020bb01f50bb42e80c002ea0b982f70b9c2d90b802df0b642e00b742d90b782dd0b602de0b742d20b4c2d40b402e10b442d70b682ca0b202cb0b242c50b4c2c60bc42eb0b082f50bd02c10b002f40b002c00af02c00b382cc0ae42b80b342b80b1c2cb0ae02b80b2c2b813905120ad42f00be02b40b0c2dc0acc2bf0bcc2b20af82ee0ac82be07d02b20bc82c40ac42be0af42b10af82bb0ac42af0ab42b10b382a30ab82e914442a611c82cf0a902ce0a8c2a20ac02bd0a802b00aec2a00dd85100a582900a502930a442950a482880a3c28d0a2428b0a3028a0a382850a082870a042840a1828009ec28309f021d087027809d027609dc27e09fc27509f427f09b027909e826b0988267099826009942630958264097427109c825b096426d096821a086c25108682190944250073025109c026f092c25909b824a09cc26d092426a09b4249096026d09242480930249090023d090423f08f4241095425e08ec23a097823b08cc23508d8269107022f097c26108b8257094c22d08ac1a908b0226089c228084420d08482e20b8c206b6928290806da4a0a0201a0268260806da58b3c201b6922cf0806da58b38201b6922ce0806da48b34201b6922cc0806da48b20201b3e22c608068098b18201a0262c50806da48b10201b2ea2c208062898b08201b6922c1080483a721c2016f89c850805c7954e820154a8e36080552938d820135909a6080482b2098200b69282507feda48b381ffb6922c907feda48b1c1ffb6922c307fc833722c1ff20e9c8707fc833721c1ff20d1c8407fc834720c1ff0f9579407fc83a54f81ff20e953807fc3e538dc1ffb1c4e2607fc40320fc1ff20a483007f83e513941fd1a944a607f03e511d81fb0d7447507ec46b12941fab6922cb07e6da48b281f912906a407e446a1a881f91a8c46907e437536081f807647b207e03751eb81f80dd47a007e03700db81f71dc477007d82b10ab41f30ac42ac07cc26807b41f208dc23e07c44ce07c01ee20ea2d207ac83a71f81ea20e9c7a07a483a5e441e820d5f30079c8357cbc1e70f95c86079c3e55e541e70f95793079c83554e41e70f95030079c83538d01e720d49a9079c83526a01e70f949a4079c3e520fc1e720d4836079c83a20ec1e50f9453307903e513a01e30d7447507883751eb81e10dc47ae07843751eb41e10dc479e07843711e4c1e10dc476a07843751aa41e10dc46a7078436b0da41e00dac1d507803591a981df0d74470077c35c0d681df0aa82ab077829b0a841dd0a6c29c07742990a5c1dc0924247076c24609101db09181d1076c20f07581da07647a107641d913881d907644dc07641d913641d907644d607641d90b941d90a6c29d07641d908401d908301ef07641d907581d9072c1ca072c3de1fe81c2aed8e36070552938d81c154a4e26070502d38981c1388ce260704e2338941c1388c83a070481f20e81c1207c83707043e320a81c1207c82907043e420a01c15ccc5c2070573317041c13ec452f070449e128c1c1127849d070448012701c10fcc3e407044260ae81c15464e1806fd51938441bf383480406fce0d20041bf0d7437306f835d0dc81be093c24e06f020508d01bb086021706e498a14b41b80d7410d06dc20508901b607641d806d83a071bc1b50e81c7006d03a071bc1b40e81c6d06cc3a042681b20e80e1006cad9c8ab81b10e8145e06c6ba61fe41b106ac0ae06c03a011cc1af0e803a106bc33f0cf81ae083818406b41d720941ac0cf433c06a03c327741a70ef0530069c3550f801a60d543df06988137cb81a52045796069544e5e481a55139768069480f40c81a535c8e31069480f269c1a51ffc82d06947fd209c1a412584a2068c49612841a3124449b068849112681a2071579006841c25e3c1a1071902e06841c227701a107089a206841c320841a106f449f06841bd12641a10e783da06801ac094819f06b152c06781ac0f8419e06b03d906781ac081c19e0d6c498067035b0b5819c0a7c2b7066c29f0ad819b0a7c1d0066c24108f419a090423d0664243090819808d8235065c228089c1960db036d064c36c0da81930aa42a806482a909141920a682d5064429a04301910a782a70640230042c18f0a602a50638239095018e08c423c06381d4031818d07500530634223088818c088c22006301d4082c18c0624195062c1ec08e017d074c18205f0188021817b061c08605ec1ba08e017a08281cf05e41aa03141781ddc1c905c0225061016f074818305a81860218169061408605a416d05b016605b416b059816d02e816605b40b9059821e073c16505b80520590140057c15e04e815f0578140057c15c050015d056813f057415a04fc15d056413e056c15804f815b055c13d055815404d41550548135055415004d0153053c134054c14b04d01510528133054414a04cc1510524132054414904f014e052013b053814804e014d051c137053414704c414c0518130051414304bc1450508136051013904a014404e412b04b812d049814104a412304b012404881250490121049411f049c12a047811b047411c0484125046811804801190448115045011104541140440115044c105041c10604040ff04040fd03ec0fe03f00fb03f811704580fa040810403e4102040c0f903e410303e410004280f504000a603d40ee03c40f0042422103b40fe03ec0e808c821f03840dc03780e003700de037c0da02fc0cb03e00f703280f803d80ca03e005103280f801400ca08a41cd030c10807380c2036c0b503000fe03ec0bcb68a2bc02bad9c8af00aeb68a2bb02bad9c8aec0aeb68a2ba02bad9c8ae40aeb68a2b802bada28adc0aeb68a2b602bada28ad40aeb6722b502bada28ad00aeb68a2b302bada28ac80aeb6722b102bada28ac00aeb68a2af02ba8088ab40aea01e2ad02bac138ab00aea0222ac02ba8078ab00aea0222ab02bada28aa80aea0222a902ba2888a9c0ae8a1e2a702babe98a980ae8a222a602ba2878a980ae8a222a502ba8088a900aea0222a302ba2888a880aea0222a102ba2888a800ae8a2229f02ba2888a780ae7051f1602b83a071cc0aeb689c7202b9c1471b00ae7051c6b02bada271a40aeb671c6802ba807719c0aeb671c6602ba28771940ae8a1dc6402ba287718c0aeb671c6202ba80771840ae8a1dc6002b9c13717c0ae704dc5e02b9c1371740aea01dc5c02ba287716c0ae8a1dc5a02b9c1371640ae704dc5802ba287715c0ae8a1dc5602b9c1371540ae7051c3b02b9c1470e80ae51e176702b94795d980ae0e8152102b947854700ae51e151b02b947854680ae35f901102b8d7e40400ae5464e1902b951938600ae28c8aa202b8d7e20380ae383480502b87f520140ae383480402b899f20100ae1fd480102b878920000ae0e807fe02b87f51ff00ae124449502b849112500ae0d5049302b849112400ae123c48e02b43480e740ad093422a02b2d9c8abc0abb6722ae02aed9c8a740abb671c6a02ac39c0e7c0aa062878b02a418a0d400a9062834f02a418a0d280a9060019402a40f406040a9062819402a016305880a7062818102940eb03a80a3039c0e602880d203740a10e81c6f02803a0547809f0e8151d02783a0268009d05fc17e0270161058009b03c80f302680e903b009903a40ea02640e30388098035c0d6025c07a00c409601b4021025807a020809501e4082025407901d809502e00b702440b802d8091024008e024009002340903830804023048d124008c0e683a00230215085808c08542090230215082008c03940e4022c19d1fd008a034007002240cf01c0089032402d02200c900b0088062c195021c0a403c408503800de02100a1037808403300c402000d3013807f03540d401f816705a007d02480be01f009302d007c01e407701ec07901dc078023c0b301d408f023407505ec0ef01c80d1036007102500c101bc17b03bc06b032006101a40c7018406901a006701a0066019406605a40ef01900cd03640630250048018816903bc060017005f017805a017405b015c059016005601640540154059013c04d0130046013404b0118045010c045011404201140410100041011004700fc044010803f012802b00f004a009403c00e803900ec03700d8038006801b00d147753d003235f502c00c878825dc0321e2039600c83470e4c03205dc21400c8177084c03203380bd00c0083020802f025808100bc06a012402e01d007300a4074009802900f803d00a003e0090028008802300880ce02f402001ec0bb007c07802ec01f020c082007c08301d801f01a8049007803b00e401d00d40360070018005c0180058015005809601b801300a801b004800d004000d002800c0028000002400000000080000000001c00000000060000000001400000000040000000000c000000000200000000000000 else
    if i < 4096 then 0x465926a49e128c4c1d2754a2d30749d52744b4127549c52d049d527349c927549bd2ce49c126d4b3927049b52ce49bd2684b6126746b12d4498d1ab4b512634a2d307495928b4c1925649d12fd49592744b3d256493924f49412814bfd23e49792f448f925e4ac123e46ad2d448c11aa4b5123046a52d448b916b496922445c12cb488916f4b2d2223db522148811974bcd21e46592f3487918d479d21d459526248711954bcd21b49b52ce486135a4dbd21549cd2cf48412194ddd20f482d36e483920a4d3d20e49b126e481524d493d2044935207481126b4a951fb42190fd47e935d4d711f949312a447dd1f547cd1f747d11f847d9214484d1ed484921147a516947791e045a51de477d1db3c891dc37811ca472c8ab470d1c747011c2470521748591bb480106446e91a84b511b146a12d346c51a74b4d1b145bd2cb46c119249751b0464525d46c0f6c48851af469927646411a6497d1904595262463d15d4bc918045752f1460115c4ab518045712ac460115b4aad18045712aa460115b4aa518045692a9460115b4aa118045692a846011634a5117f370529345f9159327d17b4564c9e45ed159319d17b370529245e8ddb459d16844bd15145511164549153452114d4541147453515044ed14d45411484531150450914a453d12b452914f44a914a453d129452914f452114d4539147453514e44ed14d4539148453114e450914a452d12b452914b44a914a452d145451114944d514445191284501141450d14444e11344511138449d14044dd1274501136445513244cd00f44e9131402913944c500944e5131373513944c112d44fd12e443d12c44b910e4495126448913e44911144481123373111d447d0df446111a402111e445d0b542e5112448513e44451134481110443111b443510944f510b441d11944290e7441910a42d50b8440d0c744051024241101440908e43fd10042390fe44010d243e10fb40390f143bd00d43c10eb372d0ed43a500443b10e841b90e543990f243cd0e3442113c438510544650e041b50e54375097436d0dc43650d843690d343e90d743550fc43590d144110cf4341104433d09844110cf41c90de433d06d43950cc41b10e4432d07143390be41ad0e542ed06a43910ba43550d44264dfb430d09637ed0c34254dfa430d09537e50c24250df9424d092401d0ee4244de442b108f367d0aa4234df9430908b37e50c24228fe1432508934c50c84224d9e42a908841f507b41fd07841d907e41d107741e507441dd07840190ee41bd00543b906f41a50ca419d06843290673c908fc4168dde412104a41c1085408d070421102338250cd4030d26432100b34950c8402c902400900123a50024004ddd3ff0ffd3774ffb3ff5e0eba70ff4783a8a73fcde0e9664ff2783ae9c3fc5dffa2fcff1783a8a73fc5e0e9668ff177fe41c3fc5dff9060ff1784e01e3fc5e0eba70ff0783a8b33fc1e109e18ff0784259e3fc16e2964cff05b8a5923fc16e2963cff05b8a3f93fc1e1084acff0784212a3fc1e108078ff0784201d3fc1e038074ff0784201c3fc1e10806cff078420153fc16e2804cff07805f8b3fc1e107e14ff0780df843fc1e037e04ff07841f7c3fc1e107decff07805f783fc1e017ddcff07839f6e3fc1e0366c0ff0780d9ad3fc1dff4960ff05c952a23fbd7174a88fef5f797d73fb97783148fed57f6e873fb1c48b9ccfec5af258d3fb15fd8ee0fec57f63b73fb15fd8ec8fec5af23a73fb16bc8890fec5a71f8f3fb169c7e38fec5a71f8d3fb169c7e2cfec5a65f8b3fb169c7e04fec5a71f803fb169c7dfcfec5a71f7e3fb169c7dd8fec5a71f753fb169c7dbcfec5a71f6c3fb169c76d0fec5a719af3fb169c66a8fec5a719a93fb169c654cfec5a719503fb193864e4fec5a8184c3fb16555948fea483536d3f991ec47acfe447a11e53f8de038dd0fe0784289d3f7d67f572cfde780cff53f75e0eba70fdc7842e813f71e0eba04fdc783ae773f71e0eaa60fdb77feea03f69e0eba70fda7842e933f69e0eba4cfda7842e913f69e10ba28fda77fee833f69e10aa80fda783a8a73f69e0ea298fda783a8a23f69e0ea248fda78428913f69e0ea244fda77fe8903f69e0e9680fda783a5963f69e0e9654fda783a5943f69e109054fda783a4133f69e109044fda783a2693f69e0e87d0fda783a0173f69e0e7db4fda7835e123f69e0e783cfda7805db73f69dfc77e0fd9783a0113f61c098720fd75a699393f59958655cfd55fa57e83f557dd5f58fd577fe8b63f51dffa2d4fd45a728a73f516e19644fd45b865903f516bd9640fd45b8658e3f516bc9634fd45b8658c3f516bd9630fd45af258b3f5169c9048fd4780e4043f51dff9010fd477fe4033f516bd8fe0fd45b863cd3f516bd8f34fd45af63cc3f516bc8f20fd45af23c73f51dff8f14fd45af23a53f516d38e90fd45af23a33f51dff83e4fd45b4600f3f516bd7e18fd45af5f833f516bc7e0cfd45af1f7a3f5169c7da4fd45a71f673f516d17d68fd45aedf5a3f5169976dcfd45b2989d3f516bb6138fd45a8184c3f5169a612cfd45a257ef3f516a05f8cfd45a817d53f517264a84fd45a256853f4d67459c0fd3593529f3f496394a68fd14d553553f413544d54fd04d4d3533f3d255494cfce48bd2533f3923d48f0fcd48392543f312064ab8fcb46e11b53f290c142fcfc9407901c3f20fc05a58fc73d00f813f1cf403dfcfc759f9f733f1967e750cfc659f9d413f192094d40fc53da90f73f10f6642d8fc43d7d0b43f1107441dcfc45a824033f0cf403e04fc23d00f7f3f08f403cf8fc23d00f7e3f04f403dc4fc13d00f363f056808d38fad3ef28a73ead680a1a4faa3ef28a73ea4fbca278fa95a0286a3e99680a1a4fa65a0285e3e98fbc7e4cf9b5a668a73e51615a264f945a6641a3e516159008f9458563e43e516158f58f945a722233e516a08068f945a820193e516997e24f945a65f883e516a07e14f945a81f843e5169c7de4f945a65f723e516997dc4f945a81f6b3e5169c7830f945a65e063e5169976ecf945a65db63e516a066c0f945a659ac3e516996558f945a7168d3e516824960f9459516503e355f9a1e0f8957e68783e215f97d1cf87b1eae9c3e19689ba70f865a268ab3e1ac7aa2a8f865a25f893e1968b7de4f865a65f763e196897dc8f865a25f713e196897dc0f865af5f663e196bd7d94f865a71f623e196997d88f865a2df5e3e1968b7830f865a25e053e19699770cf865a25db93e1969976d0f865a259ac3e19699654cf865a659503e197254a88f865c9529e3e197253298f865c94ca53e197253284f8657eee873e155f0b98cf8557bae623e155fba22cf8557e68783e14940a190f8525028633e14940a180f85250285a3e14940a164f8525028583e14940a15cf8525028543e155fb8ed8f8557ee3b53e155fb8ec8f85584a3ae3e156108ea0f8558423a23e157248810f8557e5f483e157164a78f855c55bc53e115e2579cf833ef17f03dd91f247bcf73482d3523dc93f74900f655a728a73d91699a29cf645a028a73d91680a27cf643b9288a3d916999068f645a824023d916a08f90f643b8e3ad3d916807e50f645a81f753d916997da4f645a65f673d9169c77ecf645a01df63d916a0770cf645a65c023d916996140f645a817db3d9167777c4f6359a57ee3d896695dacf6246e92023d8507f41ecf6057c15ca3d795f9b968f5d57e6e513d755f9a198f5d3ce89563d70f3a256cf5b57e495b3d695f99970f5922b48643d608ad218cf5822b48623d61680b3f4f575a028a73d5cf86a284f575a028a03d5d613a264f573e1a8993d5cf86a260f573b928893d5cf949008f573e1a4023d5d6159000f573e623e43d5cf868f90f573e623dd3d5cf988f68f573e1a3da3d5cf458f68f5758563d63d5d6138f44f573e623d13d5d67f8f10f575af23a73d5cee38e98f575af23a53d5d6bc8e8cf573e4a3973d5cf928e58f573e4a3933d5cfbc8080f573e61f8c3d5d67f7e24f5759fdf793d5d67f7dc8f5759fdf713d5d6bc7d90f575af1f633d5d6bc7d80f575af1f5c3d5d6bc7d6cf5759fdf593d5cf907d48f573e35f513d5cfbc77dcf575a81dc23d5d67f76e0f5759fddb63d5d67f76d4f5759fddb33d5d6bb6694f575aed95c3d5d6a06134f575a698483d5cf8d6114f5759fd7dc3d5d67f5f64f5759fd7d83d5cfde495cf5759a184f3d595eeb97cf5557bae5e3d555f9a1f8f5557e687d3d555f9a1e0f5557e68733d54f27a1c8f553c9e86d3d555eea1a0f5557e67fb3d54f928e58f553e4a3933d555f98de0f553c9e3613d555ee8d58f5557ba3543d549448d34f55257634c3d549438d2cf55257634a3d549448d18f55256a3433d549448d04f55251233f3d54f068888f553e35d8c3d54f0674bcf5557e5bb93d555a26548f5556819513d54f066510f553e357ca3d55eec57dcf557bb15f43d557244a78f555c5929e3d555a2492cf5556892433d555a24908f555c8cca53d5568b3290f555c8cca23d557232f7cf555c5929e3d4d68b3270f5357e58413d4920c4820f5148051fc3d4120141e8f5047c91f03d3d1f147bcf4f479d1e43d391e6478cf4e47991e23d391e64784f4e5a112993d353f74900f4d3be12363d3150b3280f4b22b48613d288ad2180f4a4060b763d250614208f4840a10623d20f988f90f473aee3e43d1cf988f58f473aee3d63d1cf988f44f473e523d13d1ceb98f44f473e523cb3d1cf987e44f473e61f903d1cf987e30f473ae9ddf3d1ceb9777cf473ae9dd63d1ceba7754f473ae5dd43d1ceba7748f473ae5dd13d1ceb97708f473e5ddc03d1ceb976e8f473e59dae3d1cebf7634f473ae57e73d1ceb95f98f473e517e43d1cf945f7cf473ded6863d1d45358f0f4746e52033d1d07343e4f4741cd0c03d1cfc03efcf473d01d3f3d18f4074f8f463d01d3d3d18f3a74f0f463cc1cc43d18f2f558cf463cb95623d18f2f557cf463cb955e3d18fc0b5a4f453f02c163d14fc0a29cf455a824033d1567f900cf453e1a4023d14f458f68f453d163d93d14f458f40f453b963ad3d14ee58e98f453e4a3973d14ec08e5cf453e4a3963d14ec08e58f453e4a3923d155ee8dccf4557ba3723d14f278d84f4523f63613d148ef8d84f4523f635d3d148ef8d74f4524663493d149198d1cf4524663453d149198d00f45246633e3d14fc08084f453e49f563d14f45782cf4559fdde43d14f457780f4557b9d693d155ee75a0f453c95d683d148fd7598f453ce9d563d155ee7508f453955d2f3d155ee6538f453ce994c3d14f066510f453c0d9433d14f0664fcf453c0993f3d14f945f68f453e317c93d14e555ed8f45394d7b23d14f455dc4f4552395b93d1548e56e0f453d1521f3d14fc043d8f4541cd0f53d14f6b42f4f453f010b33d1507342a4f453d010a83d14f5f4198f453da501a3d1518b3dc0f454628f703d14f3a3d14f453cc08f73d10f3023d4f443c949513d0cf4023e4f433c8c8f63d0cf2323b4f423ce95d03d00f235740f403ce95be3d00f2356f8f403a148ec3cfcf2375a0f3a3cb956f3ccce9255b8f323a4956d3cc8f3a56b4f313cb91c63cc55ee8dc8f2757b9d683c9d5ee6538f27517da943c851db48e0f2047652383c811da4768f1f40650173c790544154f1d3c54f193c754423c48f1147612373c41053421cf0f46b91ad3c3964a2f74ef758fcbdd3bdd63e2eb4ef745d12983bd916e2f70ef545b8bac3bd50162d60ef43afdd9e3bccebf7674ef33afdd8e3bccebf5f28ef33af57c93bcce535ec8ef3394d7b13bcce8439b8ef23a10e6d3bc88fa7414ef13d15cee3b956818becee477faea03b815eda188edf3cdd5763b795edb97cedd3cddcec3b71dfeba0cedb77fae763b6d5edb97ceda3ef28a73b65680a110ed877fa5983b5d5edb940ed63ef23e63b54fbc8f5ced53ef28bf3b48fbc9070ed23ef24143b48f2473b0ed05a022fc3b3d6808bccecf57b5f463b395ed7c70ece3c9155d3b11681a29ceb95a028a73ae5681a27ceb95a023e63ae56808f60eb95a063ca3ae56808eeceb95a056933ae56715a48eb95a016923ae167159e0eb859a166a3add43b50f0eb741cd0783adcffa4094eb73fe50253add680a29ceb65a027cf3ad97222f80eb65c88bde3ad8ff82ec4eb622028503ad4880a13ceb558463a13ad55c58e60eb53eb23913ad4fac8e40eb53e4a38f3ad495d8d30eb5257634a3ad495d8d20eb5256a3333ad495a8cc0eb5256a32f3ad495a8cb8eb5220231e3ad4f928878eb55715f583ad55c47694eb53eb1da43ad4f927690eb52569d313ad495a7480eb53c19be03ad4f066f34eb57bb15f73ad5eec57d0eb57bad5b73ad592656dceb55cd95b73ad4f025098eb521fe3223ad08808c80eb47bad5b23ad0f0248cceb43da10bd3accfbd4948eb23ef52513ac8fbd47b8eb23ef4fe53ac8fbd3f88eb23ef4fba3ac8fc3a23ceb13e4a3973ac4f928e58eb13e4a3953ac4f928e3ceb13cee3623ac4f3b8d44eb13e49f563ac4f927690eb13cedd7b3ac4f3b75e8eb13cedd3a3ac4f3b74e4eb13cedd383ac487f73eceb13ec1bbc3ac4f915f40eb17bb15f73ac5eeb56dceb1b2395b33ac5eeb56c8eb13c014253ac4f005044eb13c0140a3ac4f054908eb13c192343ac4f0248cceb13c192323ac4f0448c8eb13c092323ac4f024758eb13c091d43ac4eff473ceb13da10bd3ac50224178eb1508cf743ac51863dbceb14614f6f3ac51853db8eb13c14c6c3ac4f0531aceb15c84bde3ac57212ec8eb13ec0bb03ac567f2e9ceb13c14ba23ac4f052e84eb13d1472e3ac57211954eb15c5062c3ac4fb018a8eb142046273ac5dfeba70eac3a484663aad5ed8d88eaa57b68783aa5dfea29cea877fa89c3aa15eda1e0ea757b686f3a9c8ad1050ea63a3c9113a94e8f11a0ea53a3c9113a91dfe807cea33a3c4663a888ad2190ea122804133a8489f104cea1227c4113a843e31038ea110903cf3a86ea9bab0ea0baa2eac3a82ea7bab0ea0b40aeac3a82d01bab0ea0b336eac3a82d02baacea0b336eaa3a82ea9ba7cea0ba32e9a3a82d01ba64ea05a028a73a816808f98ea05a023db3a80fbc59c8e9f3ef166f3a7c95a8ccce9e256a32d3a7895a8cb0e9e256a32b3a79eeb56dce9e57b58443a755ed605ce9d5e1d5683a7178655a0e9c5cd15643a7116e3a20e9b22804123a6889f1048e9ab332eac3a66c8bbab0e99b22aeac3a65e41bab0e997902eac3a65e3fbab0e997826eac3a65e08bab0e99781eeac3a65e41baace997826eab3a65e41ba94e997906e9f3a65e09ba7ce99b1eee9c3a66c7aba70e99b1e6e9c3a66c78ba70e997826e9c3a65e07ba70e995c46e9c3a65710ba70e995c3ae9c3a6567dba70e99b1eae9b3a65711ba6ce99b332e9a3a66c8aba68e9978fee9a3a65e07ba68e9978fee993a65e07ba64e99b332e983a65e3fba60e997826e933a65e07ba4ce997826e8a3a65e09ba24e99781ee883a667b9aa8ce997826a9f3a667b9aa74e999ee2a9c3a65e36aa70e997826a993a65709aa64e99b1e68aa3a65e07a2a8e995c428aa3a65e07a2a4e999ece8a73a65e07a29ce995c3e8a73a65707a29ce995c1a8a73a6567da29ce999ece8a63a65707a298e995c1a8a63a6567da298e995c1e8a53a65e07a288e995c228943a65707a24ce9978268913a65e07a244e9959f67c43a662419978e995bee65d3a65e07967ce99890259b3a65e079654e995be65953a65e099040e99781e40f3a657068face995be63e63a656f98f94e995bea3bd3a656f98ef0e995bea3ba3a65bfd8218e996ff20163a65e097e54e995b39f8a3a656ce7da0e9977e9dfb3a656cf77e4e9959fd6b13a6567359e0e9959b96723a651fe47f4e995a1d0803a6566e41f0e9941cd0753a6489f1040e9957c287a3a62c76a1e0e989ec68783a615f0a1e0e989ec68773a615f0a1d0e983e4a3973a60f928e58e983e4a3953a6095a8cc8e9857c22473a60f927d54e986fedf433a60f927690e98244dd313a6090e74c4e98244dd2b3a6090e74ace982439d283a6090e749ce982439d1c3a609017468e982439d183a6090e745ce982405d143a60901744ce982405d123a60f926118e983e457d03a60f0648c8e983c112323a60f004744e983bfd1cf3a60f2f4114e983cb90423a60f043180e983c00c603a60eff30d0e985c84bdf3a60f002e54e983c10b943a60fb018ace983ec06293a60f041880e983c006203a60f041878e983f028a73a5cfc3a114e973f023e63a5cec08e5ce973b023963a5cfc07e1ce973b01da43a5c90e74c0e972439d263a5c90e746ce97119dcb93a5c46772dce971195cad3a5c4647298e97365dca43a5cddb6c6ce97376d7693a5d78555a0e975e155673a5d7875598e975e155663a5d7855594e97376d5613a5d733556ce9747fd2593a5ce5548c8e973f010b23a5ce4d427ce9741cd04b3a5d7853b18e975e14ec53a5d7853b0ce9745e4ec23a5d1783b08e97376ce903a5ec7e3a38e975e14e8d3a5d7853a1ce975ccce873a5ce552e54e973a148eb3a54fc33b44e943a09ce93a48e8173a4e923a09cd43a48e8264f4e923a095733a48e8155cce923a0956b3a48e8155ace923a08e973a48f1b3c5ce7e3c5121a39ecf143c5ce7b3c3105f39c8f0d3c34e723c34f0a39c88ab384ce6a227ce1339a88ab3848e6a227ce1239a8f6742bce693e356533998f8d5944e66243159c39996492eb4e6658f4bad3998faf2e8ce663bccb3e3998fb018a0e663ec06263998faf1894e663ec05f23998f301748e663afdda13994ebf7674e653afdd9c3994ebf7668e652449d083994ebf5f44e653af97cf3994ebe5f38e65394d1d33994e514748e6539451d03994ddb4724e65376d1c83994ebc42f4e653add0bc3994d27427ce65376ce8a3994ddb3a24e653768e893994e532d0ce653938b4339944240f18e642221bc8398c88943d0e6322250ea398c8894274e63221509d398cfb92e98e5b3ee0ba5396ce7f42b8e5a39fd0ad3968e5c42ace5a392cb423968e4a2d08e5a3ca4ba43964f247228e3f3c9153738f4f2454b8e3d257634838ec95a74c4e3b38e28a738e8e979074e3a38e241b38e8e978fa4e3a21c634c38e88718d28e3a21ae34238e491674a4e39217d03138e07bc38d4e381eece2e38be7b43978e2d1ee141638b101b4048e2b3ec8e2938acfb138a0e2b38e28a8386ce38a290e1b386a8a4386ce1a8f90e1b38e2283386ce1a89f8e1b52f52a038294ca4928e0852c1249381d1bf46f8e0646cd1bd38191b74050e054639241381102a40ace0340a5026380d1644970e0238250cd3808e094318e0234950c53808d2242c4e0240a50203809029407ce02469525f37e14bd4a80df752ed29d37dd0213eecdf63ded68637d54bc4920df3379523537c949c4910df1416506337c1015404cdef37d11b637b8dec5dbcded253549837b49325090ded253518737b494c461cded34410b037b4de34174ded4624f7037b4f2e25fcdea3cb497f37a8f1b3c64de73c54f19379cf0d3c2cde6459924137851b446c8ddc378905837654193dd0dd9460cf7037651843dbcdd94610f6e37651843dbcdd823a1000375cdd63a40dd7346d09e3750d1b4104dd43758e8a3750dd63a24dd4346903f374c88440d0dd2506dbd03728d234318dc945612a737211584a98dc834650c43720d1842c4dc810e8dd1372043a3740dc8458923f370d0274090dbf4690c7736f94b731b8dbd52e529b36f14b8491cdbb52e124636ed4b631b4dbb52dcbb336ed4b84914dba5071bcf36e541a6f10db8506941236e149b3198db74570c9d36d915c31a8db64570c6736d915931a4db54564c6836d516247a8db410e4dc236c91573194db2455cc6436c9157318cdb2455cc6236c949e2eb8da25274bab36891612d80da14584ba83680db12e68d9836c4b9836611562f6cd964558baf36584383670d9510dcd9c3654453366cd95347105636491562eacd914558baa36451562ea4d9134490403640dc72d7cd8e3718b5e3638d1140f8d8d36a0b5d3631c04a214d89700d638362142d6ff8d8750b5bed361d42d6fb0d8736c12313618dae4a44d8536b923a3614dad48e4d8536b12313614dab4298d8536b4c5f3614dad3178d85511638036114458dfcd843674eec360cdb12e4cd8136c0b923604db12e64d8036b8b993600db12e60d8036b8b983600dae2e5cd8036b8b963600dad2e4cd8036b0b923600dab2e44d7f36acb9035fc7808c84d7a1dfa31f35e5467b9b8d785184fb535e07798c74d771de5cfc35dc77973f0d761de9c3e35d84023574d5c355cd5a35603c03558d553538d513548d4f3540d4d3514d4a3530d47352cd463508d413510d4034f8d4334d0d4934f4d333524d3d34a4d3734d8d323520d353500d3f34b9193488cd2434b4d2c3478d2b34a8d1d345cb553450cdd3428d0b316cd09342ccda3410d083354d01341ccdb3414d063368d053418cd53408d0332f0cff3400cbc33f8d0032eccfd3400cd933e0cfb32c4cf533e8cb133d0cfa32c4cf633dcce133c8cf330b0d0933b0c2b33f0ceb30b0d0933a8c2b3424cea30acd0933a4c2a33f0ce830a4cfc33a0c2833f0ce83098cf1339cc2733f0ce63098cf03394c2533c0ce530a8ce4338ccd833e4ce23378ce0337ccd633b8cdc3358cef335cc99334ccd43260cd33350c97334ccd4324ccd13348c92333ccd03258cc93328c243338cc53090cce3310c243334cc43088ccd3310cc033bccc132f4cbf32f8cb4332ccb832d8ccc32dccb433b4cb53258cc932c0c953324cb031e4cae32bcc7832b0cad308ccba3244c2132acc903080cab3240c1f32e4c8f3078cab3238cb23320c8d32ccced3230c883228c89321cc563224c94331cc7d31f8caa31f4c7c32a8c7d3208ca831d8c8b330cc753210cc231d4c82320cc753218c853174c1d3200c5a3074c7f3168c1b31c0c593068c6f3164c1c31fcc583064c6f315cc1930f8c573204ca8314cc4e31d0c533154c833140c4b3144c4f312cc4d313cc4a2ba4c4f31f0caa311cc7b31e8c4630e494a30ec9f82858c3a3154c8330e0c54320cc383120c4930d4c3030c4c2f3060c3e3058c1930f0c163060c3c3058c1330f0c163048c333054c122b1cc152930ac73054b2d3040c112fdcc0e303cbf53024c0c2fd4c0a302cb2c3040c072cacc0d3018b263034c062c90c0d3018b2b3040c052c90c0d3010b233034c042c84c08300cb252ffcc012c88c002fecb203008bfa2c84c002fe4b1f3000bf92c78bfe2fe0b1c2ff8bf82f20bf32fd0aeb2facbf22a18bea2fc8b872fbcbf12e18bed2fb8bb82fb0bee2e18bec2fb8b852fa0be92edcbec2f8caea2facbd52c9cbd42f4cb1d2fd8bd22c6cbfe2f44b1a2f24bd02c68bfd2f3cb6a2f30bcd2da4bcc2f34b882f28bcb2f1cbf32f14bc62fccbc52f10be72f14b752f38bc52bd4bbf2f00b8a2fc0bbd2da4bcc2ef4b672eecbbd2d94bbc2ed4b682f30bb42d98bbb2ed0af52efcb8c2a3cbbe2e30a8a2ef8b8c2bd4bbf2e2ca8f2ef8b8b2bd0bbf2e0ca8e2f08b822a34bc22e08a8a2ee8b8129c4ba02e00a2e2e10b7f28b8b842df8b192ff0b7d2a24bba2df0a852f88b7b2c60b6b2de8a842f64b792dccbe12dd0b702f84b742dc8b712dd0b642eecb622d8cbbb2d88c4c30dcb4f2ddcc362d3cb4c2d34b4e2a34bc22cc0a2d2d4cb2f2ca4bc32ca8a8c2f04b282a2cbc12ca0a2c2d4cb1728acb532c5c8e12c54b142380b152c508de2c4cb122374b132c48a5e2bdcb0e2930ac62c34a6f2c1cb0829b8b072c20c4531c4b0631ccca72c14c5c329cb053170c722c14b042c0cb042be8af92bf8af32bc8af33110c432b98c42310cae63110c412b98c423104ae62ccc9452b94b6f2db8ae42b8cb022b8cae02ba0ae22b80ae72b88afd2becadc2d28b4d2b6cacd2d20adb2d28add2b6cb6c2f58ad22758a112b449d62824ad13100c3f2b40c3d30f0acf2b2c8e22b38af12bb4ac92bc4aec2b24af12484ac92bc49202b24b012db4ac229b8abf2b04a292af8ac129b8abf2b00a292af8ac02aecabc2af4ab62278ab82ad889d2adcafe2be4ab334bcb562ac4aca2ce8ab0216caa52a987ba2a94aa61ee4aa32a90a9d2a84a9f2a70aa02a7ce0137fca982a54a992a5ca882ee4a872a20b892a1ca2b2d4ca8028a8b522a00afc2beca7f2b5c9c429f8a9e2f0ca7728a8b5129c08e02c54a6d2380b1129b48df2c44a6d2370b1029a88dd2c3ca6a2370b0f29a8a312d84a632984bd82988a602f5ca62297cb592988a262d4ca5d2894b522974b002bfca582b30af6295ca4d2b10a562a6cb5b2948a9b2de0a512970b572940a652d6ca442990b5b2910a5a2d68a43292cac728f8a4c2b10a3e292cac428f8a4824b0a3e292092b28f8a22326ca3d2888c9a28f4a213184a3d2888b9f28f4a222e78a3d2884b9e28f4a212e74a3d2888b9c28f4a222b10a3d287c92b28f4a4c2d04a3c290088328eca221874a3a288861c28e8a22185ca3a288861628e8a3f220ca39288861b28e0a221868a382874aa728dca1d220ca37296cb3c28d8d152ce4a36288461828d0a221864a33288861528cca221850a33288861328cca19286ca1a25cca1728609f32848a14283ca1528409ef27c0a0b27a49ea282899c2838a062670a0e281499b2838a052668a0c281099a280ca022634a01280097227fc9fd25c89fe27f499a28309fc2668a0c27ec97127f89fa281ca0827e49f4284c9f72768a0d27c89f627d49db21609d8275c9c727149d326f49bf27008d827049bb2b68bb626e49ba27c49b82b64aba265c9c827549904650b342638fb73ed89842a68af8260c40a25b896d34a0b54259096527b496325949ec258d5f9a1e095957e636225615f97c6c957b1dee6625595f9b9989569eca87825595f9a1e09569eca366255a23f8d8895657e636225595f97d2095657e68782550f85a1b895457e637025515f98dbc9543e1636125515fd8d789543e1635e255160f7d089543e2df412550f8b7cf495457e5bb82550f8a653c9543d7923b255100317449533cea87e2548f3aa1e09523cea8702548f3a8d88952b555d36254ad557430952b555d02254ad557400952b555cfe254ad5457e09523ce95e42548f3a4fc89525144f7d25354423c4894b30b4c2d2524d2034f094657c9ceb25115fb8dc494057c895b24f55f9b96893c57e6e5724f15f9a19893c57ee86524f15f9a17493b57e658824e95eeb99493957bae5f24e55f2b96493957bae5924e55fba1fc93957e687824e4f27a1c89393c9a87224e4f85a1b89393c9e86e24e4f26a1b89393c9e86d24e4f26a1b493957ba86824e55eea18893957ba86124e55fb962493957ee37b24e55f98d889393d1636124e4f278d849393c9a36124e492c8d849393e1635e24e4f458d789393c9e35e24e49528d7893924b235e24e55f98d6093957ba35424e55fb75d893957ad5e724e15e9579493857e584024d944f6a4c93557bae5924d157cb96493457ba37324d0f268d84934232635d24d0f407d0c93457b9d6924d15ee75089343d0183d24d0f4060f09343d1505b24d0f2e3cf49343cb8f2a24ccf1d3c589333c60f1324ccd3834e493130b8c2e24c099d267892f272c9cc24b88b123d092d24b118724b0d2b34b092c34acd2a24b08b123b092a3c91cbc2454f248be49143c922fa243cf248be490f3c91cb324115b674cc8ff3df1d3323fcf3aa1e08fd3cea37023f4f3a8d9c8fd3cee36223f4f3a8d888fd3e1635e23f4eb58d788fd3d15f4523f4f3a75f88fd3ce9d7a23f4eb575948fd3ad5d4a23f4eb175248fd3ad5d4623f4eb1652c8fd3ac57bb23f4f3b57908fd3ce95dd23f4f3a3ffc8fd3d14f4523f4fb018908fd3ec062323f4f1a3c5c8fb3a3e31123cce8f8c448f23a3e30923c8e8f7c648f13a3d57823c0f3aa1e88efb16a87823be7a7a1e08ef9e9a87823bcf3aa1e08ef3cba87823be7a7a1d88ef3cea87123bcf2e8d9c8ef9e9a36623be7a68d948ef3cba36523bcf2e89188ef3df1d3223bcf3365148ef50c984223bd43357a88ef3ce943823bcdea2b848ef3ec062223bcfb018848ef3d1461f23bcfb017b88ef3cc05ce23beda7a0c08eeb69e82e23b8e8f7cd48ee3ac1d3223b8eaf74b08ee3abdd2a23b8eaf5ee08ee3ab97ad23b8eae56d08eeb52d58023b8eae475c8ee3ab505c23b8d68359c8e7249106023989cd27388da2660b32235099426548d32660b312340a7d273c8d03d163612338f458d788ce3d1635c2338f258d448ce3c963502338f457d3c8ce3d15f4c2338f45753c8ce3d015ea2338f24578c8ceb1f15b32338f2556ac8ce3c955a92338f2556a08ceb1f15a5233ac7c564c8ceb1f14372338f453d148ce3ac4f3c2338f002d188ce3c00b452338f1a57708cd3c3105f2330f0c3ff88cc460cf70232ca7e2b608ca2071cfd232487f73ec8c92075cfa232481c73e88c95cd95b2232481b562c8c921f958a232481a56248c921f4ee823248183b9c8c922b484d23208ab21348c8227c802231ce8fa1008c63a3e83d2318e8f8bdc8c522b445f23108ad11988c33a3e8372308e8f80348c10f8c3c522fcf24b3048be3c9236222f88ef8d848be22d236122f88b48d808be3e1635e22f88fd8d788be23be35e22f88b48d788be23be35d22f88b48d748be23f635c22f88b48d5c8be23f5f4e22f88b475e08be22d1d6722f88b475988be3c91d5a22f88ef754c8be23bdd5222f88ef75408be23bdd4e22f88ef75348be23bdd4c22f8eb575288be3ac5d4922f88ef751c8be23f5d3b22f891374c48be2439d3122f890e74448be2405d1122f890e74388be2405d0d22f8eb1652c8be23bd7c322f88ef5f088be23f57c022f88fd5ef08be24397af22f892457988be23f4f4522f8f0030d08be3c00b4422f8f002d0c8be3bfc72b22f8e81a10c8bd3a0683322f6da7a0bc8bd3a3e31922f4e8f8c448bd228a30c22f48a28c1c8bd3a3e27d22f4e817ce48bd3a3dcf922f446772e48bd119dcb722f446572ac8bd3a057a222f6e2f56008bd else
    if i < 6144 then 0x94628ba78ea518a255e3a7a2a8b878e6518ba15e389462e7978e1ef4ab05e377a2a5a178d5ef4bf15e315cf6f3178c173dbcb1e309462fd378b6518be7de2d9462fd378b2518be7de2c9462ac278b2518bf4de2b9462f9f78ae518be7de299382f9278a5eb8be49e299382f8478a5eb8bdc5e299382f6378a5eb8bd8de29932260778a64c897f1e2993225fb78a610b8501e297a7ef8078a2518bdb5e287a7ef6178a237abc41e288deaf0f78a237abc39e2875def0e78a237abc1de287a869ed78a1ea1a791e287a869ca78a24c8981de287a7e60778a24c897f1e287a725fc78a1e9f97e5e28783a40e7895e018ff9e2478063fa7891e018f4de2478063fa788de0177b5e237805dec788de017785e237805de17889e017775e227805ddb7889e01774de227805dd07889e0e5c31e217838ff67886a02bf4de20a80afc57881e103fd5e1f930ef31787a4c3bcb1e1e930ef0a78796813e89e1d783970c7871e0e3fd5e1b9462ad978696803e85e1957e4f9e7864f3a3e75e193ce8ed47864f3a3b4de199462fd37862518be7de18930e66d785cf3a3e71e169462fd37856518be7de159462f997855ef4ab49e157f820527855fe08141e157f81fe378564dfbe49e147adef927851e9fbe49e147adef907851e9fbe41e147adef817851e9fbe01e147a7ef7f7851e9fbd8de147adef627851e9fbd89e147adef547851e9fbd39e148deaeef785237abbb5e148deaee97851d77bb99e148deaece785237abb35e147adeac37851ea1a7b1e147a869e378524dfa781e147a869c9785248ca721e1492329c07851e9fa6ede147a7e9ba7851e9fa6c5e147a7e9b07851eb3a655e147ace99278516f3a5ade14586a944785161aa509e145bca9397851619a4e5e145bca9387851619a4e1e1458669377851619a4d1e148dea91a785237aa465e148de691878516f3a45de145bce90d78516f0a421e145bde8f878516f7a389e145bde8e178516f7a379e148d4e8d57851e9f9cade14937e66f7851e9f9835e147a725fc7851e9f97e5e147a725f878524df97bde14920a5ee785248297b5e14937e5ec785248297a5e147aca5e17851e9a9739e145bce5cc7851e9a9719e145bce5c47851e8f96f5e147a6a5b27851e9996c9e147a6a5b17851e9a96bde147a6a5ae7851e9a96b1e145bd65a978516f39395e148a364c2785228d9305e14711a4b778516f092a9e145bc24a378516f79275e145bca4987851e8f91e5e145cae4767851d779195e14711a4647851c469179e145cae22a7851e9a84d1e147a6a12d7851fc8812de147ada03e7851e9a80a1e147a7dfdc78516f07f15e145cadfbb785171d7ed5e14bf1efd3784efc6bf4de13a832fd3784ea0abf4de13949afd3784e523bf4de13948afd3784e518bf4de137bdefd3784e523bf49e13948efbb784def9be81e13a82af9f784e522be7de139462f9f784def7be7de139462f73784def6bda9e137a6af0a784de9abbc1e13948ead8784def7ab49e13948eacc784e518ab31e137a6aaa9784d6dea5ade135bc2969784d6dea5a5e135bc2943784d6dea50de135866938784d6f0a45de135b7a917784d6f0a459e135bc2915784d6f3a435e135bc290d784d6dea435e135bc290c784d6f0a429e135bc2908784d6f0a41de139422902784d6e2a3e1e135b868f8784d6e2a37de135bde8de784d6e2a379e135b868de784de01a2d5e13783a897784de9a99a5e137a6a667784d6f09741e135bc25c8784d6f0928de137806403784ddff900de133e96402784cf999009e13783a401784de0e8fede133e623e4784cecd8f91e133aee3e4784cf988f85e133b363e0784cebb8f81e1378063c6784de018725e13845e17d784d6f08419e1378060f8784def780f5e13789e03c784dfe08061e13789dfdb784de137f69e135bc1fcc784d6f07f15e135ca1fba784d7197ee9e137a25f9d784de0e7e49e137a71ebf7845e9fbb79e107a268fe7841e01a2d5e1077fe8b57841e01a28de1077fe8a37841dff900de105a66403784167f900de1077fe3e87841dff8725e1077fe0f87841e008f9de0a59fe3af7808fbe778de007a0a13777f5ef1ba91df4711a45c77cdef2bed5df27bc5df077bd680738ddcf5a01ce1773d6807381dcf58728d2773561ca345dcd58728d2773161ca345dcc568e58a77315a38eaddcc5a04f95772d61ca331dc6586e455771961b9145dc6586e450771961b9125dc6586e43e771961b90f5dc6586e43c771961b90eddc6586e45277157298855dc579b202577156e48001dc55b91fa2771596a7e85dc5797da19771572b66eddc55c759b977156de92a9dc45b7a49877116de841ddc45b7a10677116de7f2ddc45bc1fb777116dd7ecddc45b525a4770d61b9139dc35b52448770d6d39121dc3568a010770d96b7f51dc35b49fa0770d6447e7ddc35689f61770d72b66eddc35c9d866770d7186199dc37801de276fddfe7789dbf5a25d7076f95f175c1dbe57c5d6f76f968975b9dbe57c5d6d76f96807309db27949a1776c56ed7ebddb05b41f9a76bd5c990e5dad586e44d76a561b9131da9586e44a76a561b9155da8586e45076a16eb9135da8586e44d76a16eb9131da8586e44a76a161b9125da8599a7c3769d66190b1da7599a25d769d5a27ffdda75689f61769d5a27d7dda73e7df5776995f15761d9b572642876555c990a5d945726427765145376a9d897a2e377760de8aa209d827a2a8817609e8a8dddd7c5d0e37775f1e8a8d69d7c9456fd375e6515be91d793cddcdf7584f24737dd613c91cdd7584f377371d613c91cdb7584f377369d613cddcd97584f247221d603cececb75655038759d55540df3f75555038755d54568600e75515a17d01d54567dffe74dcf452441cf59456fd073d2514bf41cf49452f9e73d2515b459cf49456d1573d2514b451cf47236fa37239cf3bda5c897236f697225c8cbdadc7571daf6b71d5c8cb63dc747232d8e71d1c76bd1dc6e71daa7f71b9c2d8211c5270ae0457149c2480e9c515909fa47141c1e7f4dc4f5911f9e713959f7ff5c47567df3c711dc286929c297085a157089c1c6859c1d7071a157075e8e7cb5c1b7a39f2c7069c276861c1989c2f42706226b7bc1c1788ee7c87059449a03dc151e05c41704877f7101c11518deef7041469bcddc0f1dedc3f70395f155ddbfa514ddaa6fe54589ed5bf86f95bf36fa54e98859be1539e2146f75bd79dbdbdb88067706f68ef06f55bd43a115346f4d41f881dbd2368dbca6f1cda36f25bc76f09bc66f0d9236eddbae648dbb66eb59236eddbaa648dbb66ea59236ed9ba86489bb56e9d9216ed5ba76481bb56e9d9226ed1ba6647dbb46e9591e6ed1ba56475bb36e9191c6ec9ba3646dbb36e6591b6ec9b986469bb16e5d9156ec1b94645dbac6e519156ec1b936455baf6e499156e85b926455baf6e459156e85b916455ba06e459176eadb906455ba26e3d4e46e6db8e5391b9a6e399156eb1b876455bac6e199156ebdb856455baf6e119156e85b846455ba06e119156e7db846455ba16e0d9156eadb82645dbab6e059156e89b806455b9e6dfd9156e75b7f6455b9c6dfd4e46e6db7f5391b9a6dfd4e46e35b7f5391b8c6dfd9166d81b7e5391b9b6df59156e79b7c6455b9c6df14e46e35b7c6445a496dc99256db5b6f6429b716d9590a6dc1b656429b6e6d914de6dadb636425b6a6d894df6da5b625379b686d8990a6dc5b5f6429b706d7d90a6db9b5e5379b6b6d759086db1b5c641db6c6d719066db1b5c5375b6b6d714dc6d99b5b6491b546d394e56d3db4b63f9b676d294d56d3db455355b436d158fa6d5db3e63e9b576cf58f46d55b3c63d1b496ced4d46d45b3a535db4d6ce98fa6d59b3963e9b566ce18f46d4db3763e9b526cdd4da6d41b375355b4f6cdd4d46d3db375369b446cdd4d56d0db375351b426cdd4d96d41b3663d1b486cd94d76d31b355351b3f6cd14d96d41b336451b616cc99146d81b326455b5a6cc99136d61b3263e9b566cc58f96d59b31644db596cc19136d61b305351b516cc14e36d1db305351b4f6cbd8f36d21b2f5359b4c6cb94d46d19b2d534db466cb54d46d05b2c534db416cb14d36d01b2c525db8b6cad4976ca1b2a5241b8a6ca54916e25b295241b896ca55036c9db295241b266ca54976dedb235241b786c894906dddb226449b606c699126d69b1a63e1b566c6590f6d61b186445a496c5d912684db176445a136c5d8f86841b1663dda106c5990e6849b156439a116c514e26d1db1353498966c494e266ddb1153859b76c414cf6191b10533d8636c414d16189b106435a146c398f56841b0d6441a0f6c318f66839b0b6c29b086c29b096c21b0a6bd1b066c1db036bfdb056c09aff6c15afe6bf5b056bbdafa6c11b036c01b036c09b006c0db016c01b036bbdafb6bf1ac56be1af96b11af86be5af66bd5af76bc9af16bcdac36bb5aee6b09aed6bb9ab86badaec6ba1ae96ba9ac16b8dae46b45af06b51ad26bc5ad36b39ad06b3dac96b95acd6b45af16b29ac96b99aca6b05ae36b1dac06b8dac76af9ade6afd91a6b89ab76465add6ad9ac86b95ab16b31ae76ac1aa96b7daae6ab5aa66ab9aaf6b99aab6aa5ae16aadaa96ab1aaa6aa1aac6aa9abe6b79aa56b2dadc6a8da9f5d75aa26b2dae76a858926331aa06461ae26a659186b75a986431add6a5d90b6b69a9663c1ad96a5990b6b61a96642dad56a55a916a41a926a3da8e6a3da7d6a39a8f69f1a8c6a35a786a29a8b69d1a856a25a766a11a8969d5a846a25a436a05a8869c5a806a21a766a19a8769d5a866a1da746a19a8769c5a826a0da436a09a8369e9a7969eda7369c9a7767d9a6e69bd9f569b9a6f67d1a6e69bd9fb69b1a6d67e9a6a69ad9f969a1a696995a6469999f969a1a5d67e1a6869759f769a1a526415a7f6931904699da4b6415a7f692190569fda47640da676919902699da456405a6769159006971a4463fda5c6911a356905a42673da3f69019ce68f9a406701a3a68eda3869f9a3968d9a7068dd90368f5a3468c1a3268c5a2d6985a2f68b5a6268b9a286981a2a68a5a3c68a99f36979a2566fda3a68919f769a1a2266cda2068859bf68e9a1c63f9a5c67bd4db69519ee63f5a5567b58fd69459ec63f1a5167b19a167a59ea68cda636799a2b69699e568b1a62678d9e267919e36899a3c67859e1689d9e16771a5b67799da676d9dd6751a58675d9d669599d76751a56675d9f2694d9d16719a5367459be688d9d06729a5f67214b567c59a052d59f066814b566c99a052d59b166794b5667d99e63eda5166754cd695199c63c1a4f666daa46b7999967f1a596661aa76b7d9976635992665d9d8682d9956765a5b6651a9c6b5d9916a71ad666459966b819906659ac6664198d6aed98f662dabb663d98b673198f661998c663d9855b2d98e674da57660d9d3675598365f59cb660997266a19826749a4e65f181462d597b6715a0465dd993687d97665d1a0c65d9974681197667099c465d997065cd97566f5a1b65a59bc686d9696689a1b65a14b466c596452d59b1658d9896af1962663d9e0658998f677d962658167c65859c9687995e65e9a0565799a3687595a659da036569967680995a659d9c165694976529942525d94965094b466c593752cd9b164dd9366735935643530464d190d4c1193363c930264c94d04bbd93163c530364c18f14c0993063c530164c18f14c0992f63c530164bd8ef694192e63bda0964b94c967f992d63b52f664b18ee4c0592b63b52f664ad8ed4bd592b53312b664ad8eb682592a63b1a0a64a54c7682192963b1a0764a54c7681992953199ff64a14c867f5928635d8e563998d663858e462f58e2638d8dc636d8e063698d9637d8d163658df63418d9637d8d163618df63798db63798dd636d8de63698d963698d163658da63458d863698d363498d5634d8d2635189163218cb60498c263114f3633d8c153158ce63054c563398c053118cf62fd4c363298be616d8bb62f185f61858b9616d8bb62e185a62dd8b861658b762e18b263358b462c98cd62cd89162858b160c58ba62c13fb61818af60ad8ac62b582a62a98ab62a18c962a583162e98a560c18ba629577e626589753098c662557fe62518935fe988f62417c8623188d5f2188b623588962d988a62198a2621d82f62b98825fe988f61f57fa623987d5fe588e61f57c8622d8795e0588b61e577d626186c53c988060d94f261fd8365e2583560d151761f1833545d87b60cd4eb61e983353ad87a60c94f261f982d53c987e60b14af615982952b185660a54ac615582952bd856609d4ad615982752b5855609d4f26205821530585e608163a616181f45d9858607d172615d81f45c9828607d176615d81e52698526075172615d81c53c18c7606d4c0631581b52fd8c36069888629d81662258a6605582e629181361e18a3604587761d581061dd875603d80b61d180f602d873603d80e61d180d60157e2602580362158025df18985ffd4f161f97fd52ad8565fe17ed62117eb52958535f354905ed57b4567d89a5ecd77b626178e45d58575e214a45fd97823e397cc5e08eef5f2d7823bbd7c75e013f4620d77f45c98575de91715fd177945c98545ddcf7a5f197763bb97c75dd4eee5f1977545c57f35dd0f795dcd7723ddd7735dc94ef627d77053b989f5dc14ed627d76e52e989e5db54b9626d76c9332f315d8a4ccbc297629332aab5d864ccbcc57609312f315d824ccbc297609332ee95d824c6bb957609312ee45d824ccaab1760931297d5d824c4a5e976093125d55d824ccbb9d75f7b32ed15d7e4ccbb3175f9332ecb5d7deb4bb2975f7a36eca5d7e4ccbb1975f7a36ec55d7de8dbb1175f93227e05d7e4c89f2975f7a6691c5d79e9c9f7975e7a727dd5d79e9c9f7175e7a665be5d7a4c8a2dd75c780a4075d6e4c6929975a9336efd5d664c85d917589332f315d5e4cdbc297579332f0a5d5e4ccbbc57579332f315d5a4c4bcc57569312f125d5a4cdbc2d7569332f0a5d5a4ccbc257569332f035d5a4ccbbc57569312eee5d5a4cca599756933275f5d5a4cc99a575693326685d5a4cc999175589e27565d524c4bc497539312f0c5d4de99bc297537b96eb45d4e4c8a5bd753931296f5d4e4c4a5b975378aa96c5d4d6f3a5b175378aa96a5d4decda579753931291e5d4dec3a3e57537ace8f65d4dec3a3cd7537ace7db5d4deb39f257537a667925d4de99997d7537a665d95d4de99976175392ee5d15d4de9997257537a665c65d4de9996a97537a3e0885d4de8f7f3d753797a7c75d49a9f6b6d7516a79abd5d45a9d6ae9750662dab95d3d872628174e603980c5d3578c5e2d74c5d0d6ee5d2d69c5b6174b5a716cb5d29e8896e17497a225975d25e888f097497a21f745d21c49bad57475cfa8ed5d1d96f66a174761b98705d1de9fa5b97465cfa8d05d1973e916d7465a7245a5d1968b91697465cfa4585d1969c91617465a716975d1569c5b597445a716955d1169c916173f5a2e42d5cfdbf59f1973b5122eb15ce5e8aa2397135cf6f0a5c4973dbc257127a2ae845c35e8aba1170a7a2ae785c2973d92f56fc7a7eed85bc1e99a4196f07a669055bc1e99a4116f07a7e5cf5bc1e9f97396f07a7e5cd5bc1e0eba716e0783aa9b5b7de9997516de7a425ce5b79e9097356de7a665b25b79e9991f16de783ae9c5b75e0eaa796dd77fe8bf5b75dffa2f56dd78063fb5b75e018fdd6dd78063f65b75e018f3d6dd77fe12c5b75e0380bd6dd780e02e5b75e037efd6dd780dfb85b75df577e16dc590d8655b09e99bc296c17a2af0a5b05e99a5f16c17a6a7965b05e9a9e256c17a6a5c65b05e8a93016c17a6a1035b05d77bc396c057f6f0e5b015fdbc016c05a09d755af568975d16bd5a09d6b5af569a75b16bc5a09d6b5af167f75a96bc59fdd5b5af167f575d6bc59fdd455aed67f574d6bb783ae9c5ae9e0eba056ba5a64ff15ae56993fd56b8783aaa25adcf3a3b296b63ce8ec95ad8e8f3b1d6b67a2af0a5ad5e8abc056b57a7eed75ad56dda5116b57a7e93c5ad5e9fa4ed6b57a7e9335ad5e9fa4bd6b57a7e92b5ad5eb3a3e56b57ace8f75ad5eb3a3d96b57ace8f35ad5ee5a3116b57a7e5dc5ad5e9f97596b57a7e5d35ad573d97456b57a6a5ce5ad5e9a97356b57a6a5c65ad5e9a970d6b57a6a5b75ad5e9c96d96b57a665b25ad5e8f96a16b57a265a85ad5e9995ad6b57a6656a5ad5e9f92a96b55d7a4aa5ad5e99925d6b57a664965ad5e9991f16b57a7e47b5ad5e9991dd6b57a2646f5ad5e8f91b56b57a2646c5ad5e8f91ad6b57a264695ad5e8991a16b57a3e4615ad5e8989a16b57a262675ad5e8989996b57a3e2285ad5e9984956b57a661245ad5e99848d6b57a6a1035ad5e8f83f16b57a7dfd05ad5e997ed16b5784dfb15ad5e7e7f356b479aa22b5acde6a79b56b379ade695acde5f68056b3797da005acde9abc296b27a66f0a5ac9dffba816b2783ae9c5ac9e0eba516b277fee835ac9e0eb6356b27a6aaa85ac9dffaa856b27a6697c5ac9e99a5ed6b27a669765ac9e0ea2d16b25a0a8a15ac9e9999816b27a6665f5ac9e9997796b27a3e5ce5ac9e99971d6b27a3e5c55ac9e8f96c96b27a3e5b05ac9e8f96bd6b27a3e4975ac9e8f91dd6b27a3e46a5ac9e018fed6b278063c95ac9e0e87d56b2780dfc45ac9e037ef96b2780dfb85ac9e8f7ed96b27a3dfb45ac9e017da96b27805ddc5ac9e0177616b27ba12fc5ac9ee74be56b279852fb5ac1e564bed6b0783a0125abd9896a6d6ae66219845ab998760296ae65e59c75ab596665956ac656d98a5aad978671d6aa65c99c55aa4f3a3b216a8600586d5a9d7f15fc96a65fb18005a957ea60016a475deee65a8d5fda5b16a357f696a5a8d61aa5116a3586a93a5a8d618a4cd6a35cfa91b5a8d6f496a56a35bca4aa5a8d6f092a96a358664aa5a8d61892a96a358624a75a8d6f692756a35cfa47f5a8d73e91e16a35cfa4675a8dd7791956a3711a4645a8dc4691716a35bd24515a8d73e84d96a35cfa1045a8d73e7ec16a35cf9a0d5a8d73e670d6a360198715a8d6c861ad6a360198075a8d7435d056a35a663c15a8969c8f016a25a663bf5a8969983e96a25a25d445a8969c88956a15a720f75a856897d116a15a6ddbc5a8568975056a15a71a9a5a8569c66b96a15d0ef0a5a81743b6256a07a7e96e5a81e89a5b96a05bda8f55a816e1a3d56a05bda8de5a816f6a3756a05b868dd5a8161ca3496a077fe8b65a81dffa2d56a03e1a8a15a80f85a26d6a03d7e8995a80f45a2656a03e1a8985a81dffa2596a05d0e66c5a816f496a56a05b965a35a81e8992b56a05bc24aa5a816de92a96a05bc24a35a816de928d6a05bc249a5a816de92696a05b7a4995a816f692516a05bc247b5a816de91ed6a05bc246e5a816dd91996a05b4e4485a81dff90116a05a064035a80f988f916a03aee3e45a80f988f8d6a03e623e25a80ebb8f816a05a663df5a80f988f796a03e5e3d55a816998f396a05a663c65a80f978f0d6a05a063b05a80f928eb16a0568e3ab5a80f938ea96a03e4a3aa5a80f928ea56a03b323a05a80f908e796a077fe1c95a816ef809d6a05b8e0225a816de7f0d6a05b75fb25a8173e7e756a05b45f9c5a816997dd96a05689f615a815a37d756a03e5dde05a8169977716a05a65dd85a8168177256a05a05dc35a8167f769d6a05ca99bb5a816e966e56a05b1d9815a816c766016a05b3597f5a816cc65c56a05a659595a8168165516a05a259475a816c861a96a05b198695a816c561a16a05b118675a8174361756a060198515a816c05ff16a05a257e15a8167f5ef56a05a056d75a7d6815a5969e5a28f8f5a7968b3e0969e59fcf815a7967f3e0169e5a056c95a756815a5169d59fe4035a7167f778d69c59fddc75a70fbe778d6995a65dc15a4568975756915a25d5c5a455f175796905a65f7d5a3d6995f9568e77fe8b55a0ddff900d68377fe0f95a0dc0d874567b6581a4d59e995f679d67a65819ab59e995f66ad67a5f4d7d459e56755ee967665759a759b195d669966c5f4984759ad7d2606166b797a7c75975e5f4be965d79752c159756eb913565c586e44d597161b911d65c3e4a39b5970f928e6965c3b023975970ec08e5965c599a25e5971727882565c5c9e206597161b7e6d65c5689f6159715a27d7d65c5689dbd597172a66d965c5ca92ca597171c4b2965c5c9d2c5597172a4b0565c5c9d2c1597171c4b0565c5c612c159715f1575165b57c55d2596d5f1574565b3d015775968f3055dd65a5fd573559654a35fd965852897f65960f928e656573e4a38c595cec08e316573e42385595cf8d76816573e35d925958e6c76456565b0d9b4595965e5fdd6565afd2c959596be4b216565a812be595968c4af165659392b859596414acd65639add8a59016a08ddd6357a2e86b58d24c3bcc5633930ef1258ce4c3bbfd63377faea058c9dfeba0d6325a61d7058c573dbc296305a6237558bde8ab98562e7a2ae6058ba4c3aaa962d77fae9258b1dfeaa6962c5cf694658ad73da51562b5cf6f3158a573da5f56295cf697858a56808dd56287a2a86c589d743a1b16277a2a85f589d73d92f56265a01f4d5894fbca2fd61e3ef28bb5879e8abc296187a2a9465861743a5196187a2a4be586174391816187a2a903585d743a40d6175d0e460585d743917d6177a2af0a5859e8aa5196167b968c45859ee5a3056167b968c05859723908561658d9e4a5859e26a3dd61578128f75855e04a35161578128d35855dcea3496155d1eed758516c0a4ed6147a324aa58516c092a96145b0247b58516c084e16145a81fb1585180661d96145a668a7584d6c0928d6135a8e4a3584d6a392696135a8e498584d6c091ed6135a8e47b584d6a391d16135a82466584d66790e1613599e436584d66790c9613599e425584d6679089613599e420584d6998f116133fde3ad584cff78e7d613599239d584d6997dd96135685e49584d69977296135a65955584d5f0758960f57c15d658395f0573960d930ef3158324c3bc2960c930eefe58315fb256d60b77fae9c5829dfeba4160a77fa8a75828f25242560957e4fa858215f9257960857e495c58215f93ea1607930e66b58195f9256d6053c9090858108ad241960422b490558108ad21b5604bc9ef31580ef27bcc16037a2af0a580de8aa5196035d0e946580de8aa4f96035cf65d1580d6ea912d60277fa0875806d07bcc5600b33ef315802c8dbcc5600b232f3158024edbcc56009326f315801edbbcc56007b6af315801e87bcc5600b41ef305802ccfbcc160093b6f3058024c9bcc1600b41ef2f58024edbcbd6009326f2c5802c8dbc456009326f115801edbbc45600b232f0a58024c9bc296007b6af0a5801e87bc296009326f035801edaa5296007b4e9465801763a519600601986f58017425d01600bc9ef3057fe4edbcc15ff9326f3057fd6c0928d5ff5a8e47a57fcf988f915ff3aee3e457fcebb8f815ff3e623de57fcf988f755ff3aee3dc57fceba8f495ff5a263c457fcfae8e995ff598e39c57fd6a384095ff5a25f7657fd68977215ff5a8180857fdee64be55ff7a223b457f9743bc295fd5d1aee257f5746bb7d5fd5d0e94657f573fa4015fd5d0e5d257f561c91555fd257634c57f495d8d295fd256a34357f550387515fd3c1df4057f4f067d015fd3c19f3e57f55037c695fd242dd6657f54976e215fd525db2557f597e6af55fd568d9a457f55f065395fd5d0d85c57f5806610d5fd567d83f57f4f945f995fd52595fa57f55a34a8d5fd5a716da57f16a0a2355fb57c237257ed5ee8dc95fb57c236357ed5f075a15fb57b9d6857ecf3a75a15fb3c8dd6857ed5ee755d5fb57c194e57ed5ee65395fb3ce9d6857c4f3a74d15f13c8dd3457c573aa20d5ec59c59e757b167166695ec59a57ee578173a57855de51095da576cd7057655db5241b76573549065055cc3c915345720f2454cd5c83c915325721e5e9ed95c7797224f5719725892d5c65c5dbef57196eb91355c33e4a39b570cf928e695c33e4a397570cec08e5d5c33e4a396570cec08e595c33e4a395570cf928e515c33e4a393570d6eb89915c3599a25e570d66676f55c35995dab570cf8d76595c35995c00570d6656ffd5c35995bee570de5c4b055c3586e44d570948b88b55c2522e22c5708f0688895c2522e2185708f067ced5c23c19f3a5708e557ce95c25689dbd570950375015c23c19d2f5708e5574bd5c2522dbdf57094976de95c2525db7957094906dd55c25241b7457094906dcd5c2525db2457094906c815c25689952570950365355c2525d948570949765195c25241940570949064f95c23c097b2570949657d95c252415b9570948f56e55c252415b8570948f56e15c2568924b5708f2523f95c15241b7657014906c855c05241b0f56fcf928e595bd3b0238c56f4ec08e255bd3e4238456f4f908e0d5bd3e4238256f4f908e055bd3e41f5456f4f907d4d5bd3e41f5256f4f8d76915bd3e35da156f4ebf763d5bd3afdd8e56f4f928e355bc3e35da256f0e6f76455bc3afdd9056f0f067ce95bb567624556e8f0289115ba3c0a20e56e8f0288355ba3c0983b56e8efd60ed5ba395183b56e8efc60e95ba3c0983956e8e5460e55ba394d83956e8efd60995ba3bf182556e8e535ec95ba57bd5cf56d4f2e55d95b53a1157656d4e9255d95b13a4957556c0f3755715af3c9152d56b8e6b76295ac514d66d569d45274d55a636cdd0b5698efe761d59e3a10e70566568173b95885a02318561968073b95845a01cc35611e87bc295837a1af0a560d689ba715835a26e97560de87b3695835a26ca3560de86a52d5837a1a7df560cddf6c7d582377db1e5608f2454d15723a1153455c8e8354d157222ad53155c889f54c557222b553055c88ab54c157222ad52255c548a56e5570377db1d55b0ddb6c7156c376d7a055a8e4f60dd569393d82255a4d996f7955a394a20c5564d936f7154b54eef0854f5582a52153d54ee94454f48b4106153c54eeee05499525bb8152654ee8035499525a3f552354967fc548d78d5cf151670719ba545190d66e151364352c7544990d4b1951163c92c654417e05fed50f5e11783543951564e950d5f7980454354e066dd50c51228c354294ae4ac950963c52c354214e6882150753819b5541d4ce4b1150753612c2541d4d84af550752c99b154194a766c550652c52b754194a749dd506529927754194a649815066fd62605414f785dcd5023bf182453fd3f360f94fe54055f653f950057d94fe52555f653f950157d54fe52395b953f948e56e14fe3bf182353f4efc5ec14fd393579c53d58ed4b014be52a52b252a94a84ac94aa63a92f852858ea4bdd4a163b52bf528541f6f454a0532d2bd528149f498549f527d260527d6885e2949424dd499524c94f52614932539498524c94d526149324dd498524d448a30949263a92b952354bb4a7148d63a52b552318e94ad148c516225152254b9627148852e584a52214b9612548863a12bb521d8e84ae5487511e42452198e7331948553b0ca952158e84ae948463a12b952114b94a5d48452e1296520d4b84a5548352d8ca3520d4b72f9948352e129552094558939481515624d520549e2f954805278be4520149d2f6948089beeb251fe26a5ce147e6fd224a51f5446a03947c511a42351f1454892547b515224851ed4625cdd46e51a2eaf51b477b70fd46c50b943a50d1bcc88154225071bce50848c05055414503d4135041405501940445793fe4ff115e4ff53fc45793fe4fe93f84ffd3f936693f54fd93df4fb93ef4f0d3ed4fbd3df4fb13ef4efd3ec4fbd3b84fa93eb4edd3ea4fad3d54f953e94f513e54fa53c24f913e94f553e34fa53d44f8d3e94f4d3e34fa53bd4f8d3e94eb53e04fa13ac4f813e84f553e64f9d3d44f993e74f4d3e64f9d3c24f993e74ef53e64f9d3ad4f853e24eb13e14f893ab4f853e24f753db4f793dc4f6d3de4f753da4f793b64f613d94f493d14f5d3aa4f393d64ea93cf4f413934f2d3cc4e493cb4f313c94f213ca4e453c44f1537e4f013c14e9d3cd4ef93a94f3d3bc4ee53bb4ee93b34ed53b44e993c64ec938f4ec13b14e393ae4ebd3a74f3d3a84e993c74ea13764e8d3a44dd53a34e9137d4e853a24df13a14e8937b4e853a24e793a04e7d3754e8d39a4dd13a34e693a54f193904e2938c4e2d3894e3138b4dfd39b4e213844e753854e0d39d4e153824e753854e0939d4e1138d4f1d3804de93984de53734e8d3714dc93994dc53874e1936c4e0939d4da93684d9d36a4de13984d953604e5d3644d9939c4d893604d8d3614dad3994d7d3704e5535b4e053944d653553f9d3584da53674d5d0e244713564d793964d453394d3534e4c8934d4d393394d3134e4ce134a4d2d3194d2934b4cd53424d253184d053484ccd3404d1d3214d153464c5d3454d193214d113464c5d3444d1922d4d0d3464ba133c4cfd3204ced33f4c5133b4cfd3134ced33f4c8133a4cfd3144ce933f4c8133d4cf93144cf533e4ba133d4cf93164cd933748b13314cc922d4d0d32e48b13314cb51a34cc132c48b53434cad22c4cc532a468d3304ca522a4cd132848ad3314c9d1a24cc132646813304c992284cd132548a53314c912274cbd3234b6931e4c7d2cd4c7931f4b3131e4c7d1bc4c7131d468931a4c6d28a4c453124a2530f4c412884c3530e468530a4c312804c213094a293114c152844c2d3004a0d30b4c012824c2d300468530a4bc11a14c292ee468130a4bb91a04c292ed467930a4bb519d4c292ed48993154bb119d4c292eb48952dd4ba919c4bf92e949992e64b9d19f4b892e54a352e34b912854b8d2e449952de4b7d2db4b852dc49a52e04b652644b592d7496d2d14b492824c2d2b14a052ff4ac51ac4b55290466528f4a391ac4b5128746b12d44a1916c49fd27d46312af49f116c49fd27c458127e49f115f49f927c45b127f49ed16049f927b46712fe49e919b4bf927a46692fe49e91984bf9279 else
    if i < 8192 then 0x6e56b19ad5dab3ac62b57aa36b51ad4aa8cad3eb50a7a2b4fad429e7ad3eb50a6aeb4dad3a9a1ad2eb4cad26b48ad2ab47ad22b4aadaab68ad16b6aad1ab45ad12b40ad16b42ad02b45ad12b3fad16b3cacfeb45aceeb3fad16b3dacfab45ad12a7bad16b63ad8ab38ad8eb39ace2b32accab33acc6b2eacceb31acb6b33acc6b2bacce165ac9eb28500ab17ac9ab24ac92b25aa52b21ac96a93ac86b25aa42b21ac96a8bac56b16a79ab15ac5a9d2ac56b16a556b15ac5a9aaac4ab13a6a2b12ac4e911ac4ab13a636b10ac4698cac3ab0f9412b0cac364afac32b0dac1ab08ac2eb09ac1eb0ba916aaeabeaa90ac86af8aa4aaf7abe2a8bac56aeaaa2ab15abaaa89ac56aeaa74ab15abaa9d1ac56aeaa556b15abaa9d1ac52aeaa796ae9abaa928aba6aeaa4a2ae8abaa57bab96aeaaa22b12ab8e9a8ac4aae3a446b12ab8e9a9ab8aae3a632b0eab728dbab6eadca36aadbab7248aab6eadc9222adbab72487ab6eadc9462aadab3ea8eac86acdaa26b15aafa954ac56abea442b12aad24f9aa16a869222a82aa0e446aa02a819116a80aa070fec442a7dc397110a9f70fec442a7cc3a3110a9f30e3c3e6a7aa9c30f9a9eaa70c3daa7ac443088a9eaa6cc202a7aa93f081a9e6b3aad02a78c3a310ea9df110c436a77c3fb110a9db0e8c442a76c397110a9db0fec43aa76c44310da9db110a9f6a75c3faa7da9d70fda9f6a75c443110a9d30fec442a74ac92b24a9ceb44a9eea73c443110a9cb0fec442a72c397110a9cb0e4c442a72a9c3110a9caa6cc442a72a9af110a9cb0fec402a72c3fb0ffa9cb0e5c3eea72a9b30fba9cb0e5c3d6a72c36b0dda9caa72c376a72a9b30c0a9caa6bc302a72b646d90a9caa72adeea72aa1eb78a9cab44ad12a72ad0ab43a9cab2aacc2a72aca6b2ea9caa70acbaa72a9c2b2da9caa72ac8aa72a9cab1da9cb110c442a71a9b30c0a9c6a4fc302a71a93f0bda9c6b37acdaa67a0770ada99b069c1f2a63c13b07ca98ea70c226a5fa9c3089a97aa70c442a5dc3670dda976a70c36ea5dc1a707ca972a6bc442a5ba9af100a96f0e3c442a5aa9c3110a96aa48c166a59a923023a966a43be9ea59a90e9f3a96652393aaa5893324e8a9624cc939ea589331ed7a9630e4c442a57c1a707ca95b04ec1f2a56c14305ba95b050c096a56c1a6a63a95706f95a2a55c1a6568a957069c1f2a54a9c3110a94e10a939aa52a9c3110a946a6bc442a51aca6b32a946b29acc2a51aca6b2ca947110c442a50a9c3110a942f7cc42aa50a9270c0a9429d8c2eea50a75f0bba9429d8c2eaa50a7630b8a942f7cc2dea50aa3f0b6a943069c1f2a50c14307ca94304ec1f2a50a93707ca942a43c1f2a50bdeb078a943069c1caa50c1a7071a94304ec1baa50a93706da942a4dc1aea50c13b067a942a4dc176a50a93705aa942a4dc0eea50a90f03ba942a4dc0dea50a90f037a942a43c0d6a50a49f033a942925c0cea50a49f032a942a4dc0c2a50a93702fa942f74c0b6a50bbaf02da942a4dc0b2a50a90f02ba942a4dc0aaa50a49f01fa942925c07ea50a06701ca942a43c05ea50a90f013a9427eeb49aa50b436d1ea942a6cb0c6a50ad0ab41a942a6cacb6a50a9c2b24a942a70ac8aa50a762b20a942959ac7ea50a9c2b1ea942b23ac72a50ac26b0aa942b29ac0ea50a936b02a942a4dac02a50a922afba942a70abe6a50a866af7a943052c1f2a4ec13b07ca93b04ec1cea4ec13b06ca93aafdabfea4e94a3013a936a4dc1aea4ba917066a92ea4dc0a6a4ba917029a92ea07beaaa4ba90afa8a92ea4dabf2a4aac16a3fa8faa3cadeaa3daa12b77a8f6b05ac16a3da426af5a8eaaf2abcaa38a7470a8a8ce9cbc2a2a33a7470a4a8ce9cbc28aa33a7470a0a8ce926c042a33a493010a8ce926c01aa33a493006a8ce926c006a33b07ec2aa8ce9d0ac56a33a796ae9a8ce926aba6a3395eeae5a8ce3f3ab86a329246a31a8ca8f1bfbea30a3c2fefa8c2488ab6ea2f921eadba8bdc4cbfa2a2da9af110a8a2553c1f2a27c392fe3a8830e3bf8ea20a9c2fe3a882a50bf8ea20a932faca8830e4bf8ea1fc38efe3a87ea70bf8ea1fc38f110a87b04dc1f2a1ec38f110a876a70c442a1da91707ca876a6bc442a1cc38f110a86ea70c442a1ba9c3110a86aa0bbf02a17a82ef8da85ea06be36a17a81a9eba85a5197b62a157a65ed6a855e9978f6a157839e3ba8570e3c442a14c13707ca852a0d7c56a13a82df15a84ea70c442a12a91707ca849e997b56a11c38f110a842a70c442a10a9af110a842a6cc302a0f954f07ca83ea43c0dea0fa9c2b24a83ea70ac76a0fa9c2b1aa83ea71c442a0ea9c3110a83aa6dc442a0ea75f0bba83a9d7c2e2a0ea49f033a83a925c0cea0ea48f033a83a927c0caa0ea49f02ea83a925c07ea0ea48f01fa83aa06bf4ea0ea80efd3a83aa06bf22a0ea82efc1a83aa0bbefea0ea81afa0a83aa03be82a0ea81af98a83aa0bbe5aa0ea82ef8ea83aa06bde6a0ea81af76a83aa70ad06a0ea75eb1ba83aa19abdea0ea81aad6a83aa0bab52a0ea9c2acea83aa0bab2aa0ea94307ca836a43c0eea0da80efd3a836a03be82a0d9492fa0a836a03be6aa0d9492f6aa836a03ab5aa0da80af95a826a05be52a09946af6aa81f0c7beeaa00a7dafb2a7fe909abd29fec33f0d0a7f6a35a7f29fba7eb0c5a7e29f6a7de9f594628b1a76e518a2c29db94628afa76e4c67b2a9ce7b26f9da731ec9be729cca7430a8a72e9d0c2929cba7430a0a72e925c0ce9cba49b010a72e924c0429cba48f010a72e926c01a9cba493006a72e923c01a9cba49b001a72ded2bda29cb7b26f68a72dec9bd9e9cb7b26f5ea72dec9bd769cb7b26f5ca72ded2bd6e9cb7b26f5ba72dec9bd6a9cb7b3af57a72decebd5a9cba54ec30a72e926b0aa9cba492c2aa72e9d0ac569cba54eb15a72e9cfaba69cba54aae9a72e926aba69cba49aae7a72e57bab969cb95e2ae5a72e9bcaaee9cba8169efa6e2a02a7be9b8946e951a6de51ba5ca9b5a48ac2aa69e727abce9a5a43eb12a69290eab8a9a4923eae0a6923f3ab7e9a4a68aab3a69248eab7a9a0a3c6fefa6628f0ab76998a3beadda661ec4aac29987b12997a661ec4a65a998921eadba62e484ab6e98b7b06985a619e7ba5fa97fc38b110a5e6a6fc442979a067018a5d5e8aa2b695d7a2a8aca575e8aa1f295c7a2a87ba571e9a78d2949a6bed19a51d705bb769465c0a8faa3f1e815c2e8bea9bf110a2f2a6ec4428bcc37f110a2130dfc432879a9ab10ca1e70dfc416879a9a710ca136a68c43284da9a710ba136a68c2fa83ba0b30bfa0aa84ec2aa827a0b30aaa09e82cc29e827a0af0aaa08e824c2aa823a0930aaa08a82bc29e822a09309da085ecfa6568207b3e987a07d6a08daa80d89b6a65a02e272c26a80a5196981a01946bbcde8057a723769fe944ca04a7f951328129fe144ca0467f851328129fdd44ba0467f651328109fce7ec9faa7ed9fa6ce19fade9c90367d09ebaca59f09e5e9f9a7c0797a7e69efdbf59f8e7be6fde7e49ef5bf59f8a7bd794e7e59ef1bf59f8e7bb51667da9ee945a9f4a7ba6fdeca19ede7a19eb67ac9e7a79c9e7e79aaffa79d9e6653e9e6de028dba78f6f6678e9e2dbd99e3678b76667849e16777af3a7816f667839e01bd99dfe77c6f5a7749dd62009dae76c6f2e76b9db27649da67686efa7639d89ec4a65675e7b129949d79ec4a64e75e7b129899d75ec4a62275d5c068cb9d726ab9aa275b9d567529d567549d4a7559d4e7529d567509d3e74e9d1a7479ce67389d127379cd67429cda7459d067339d167479cca6479b827319cbe5139cc1701a32a7269c967229c967249c8a7259c7a7229c967259c867259c967209c967249c827259c8e7209c967259c7e7259c9271f9c9671d9c6e71d9c7671a9c7671d9c6671d9c767189c767179c4671d9c5a7119c767179c4271d9c5a7109c767159c4271d9c5670e9c7670f9c3a71d9c5e7149c5e7169c527179c567149c5e7179c4e7179c5a7139c5e7159c4e7179c5e7129c5e6f29c4a7179bc67129c5e6f09c4a7179c5e7119c5e7169c467179c567119c5e7179c427179c5a7109c5e7159c427179c5670e9c5e70d9c3270d996e70a9c2e70b9c2670b9c2e7089c2e6059c1a70798127069c1e6059c1670796027059c1e5f69c0e70496067019c0a6ff9bf67009bfa6fd9c026fa9bf67009bfa6fc9c026ff9bee7009be66fb9c026f69bd66f79bb66e99bde6ed9bb26ef9bb66eb9bbe6e69ba26ee9b8a6e19b8e6de9b766df85926ad9b7e65a9b6e6dc99666db9b726129b666da6aca69a9b614019a666d8980e6d69b5e6579b566d7972a6d59b5e57f9b566d795fa6d59b5e6569b4a6d397ce6d09b465eb9b3a6cf96ce6ce9b3e6539b2e6cc969e6cb9b325719b2e6cc95ba6c99b2a6c79b1a6c89c7271b9b0e71c9b126c39b0a6c19b0e6b49ad66b69ace6b59ada6589aae6ac984a6d99a8a6119b666a2995e6d59a825ca9b566a0980a69f9a825c19a766a095ea69d9a826569b4a69799566d29a5e6549b4a69796d26d29a5e5f39b4269697ae6ce9a525b39b3a694940e6cd9a5249c9b3669495d66939a525749a4e694921a6939a524859a4e69495c26919a4a6539b2e69095ba6c99a3e56d9a3a68f83ee68c9a35de99a3268d77a268c9a35de79a2a68b95ea69d99d26549b4a671911264e993e443993a64f992a6fc992e6e59ba2649990e6e899266429b9e6499b926bc99266489b826489b966ec99126439bb2644990e6eb99126439baa644990e6469912643991664499066d4990663f9b1664098fa6c599026c2959663d98ca6bb98f26329ae663c98ea6b798f263b9ac263c991e6af98e26ab9aae635990a6eb98d26329afe63498ca6be98d26159aae63498be6a998d262e98da63398ba63198ce6119b6662b980a69f98aa57d9a7662a989e69898a25f59b4a62697ca6d098965029b3662496ae69398925749a4e624926e65098925709a46623911264e988a443993a62283ee68c98860fb993662183d66209885de7993261f9876689987a61c9a1e61e986a685986e6199a0a61b9862682986e6139a0261498426d9983a5189676600970269d97fa5799a765fe97ea67397fa5f19b425f096ae69397a25749a4e5e895ce69397a25709a465e0910e64e977e442993a5df7a2a59c972de68979e58379965e7960de5a979e5835cc25ad95db069c1f2568c13b07c95a3069c1ee567a923073959aa45c19a564a942fda9592526beaa564949afa9958ea45abf256298e66b8958706fc1ea560c1430369583069c1f255fc13b07c957f069c1ee55fc1bf07a957f069c17255fc12704b957b05295a255da936568957706fc1f255cc1a707c9572a48c1f255ba75f033956e9cbc04255aa72f005956a6ab9aae559c1a707c9563052c1f2558c13b07c9562a46c1f2558c13b07b9562f7ac1e2558c1a706c9563069c1aa558c12704b9562a46c0ee558955b03b9562554c0ee55895530379562554c0d6558bdd302d9562eebc0b6558955302b9562819c072558a0730189562554c04e558955300f9562a3cadea558a012b769562556ac0a558a916b019562a45abfa558955aafe95627349d6a5589b0a6c2956262d9afe55898b66bd95625569af655898b66ba956262c9ae655898ee6b2956262f9aa655898be6a695626ab9a9655898b267a956255698da558955a630956255494fe558955a53d956252694f2558a94307c955e554c0ee5579553037955e554c05a5579553013955e553c04e557949b013955e51cc04e5579553012955e6379aba552712efe89542a45bf6e54aa916fdb9526a45beb2549a91707c9522a48c1ca547954f07c951a553c1b2546a82efd39516a0bbf32545a82efd3950ea03bf4e543a80eada950deea99d65427b926759506a3bac16540a91707c94ea51bbe32538946ef7594e251ba7aa538946e9b694e251ba6d2538945e97194e251aa5c2538945e94d94e251792ce538945e94c94de5179776537a82e54e94daa0b7c56536948df1594da5237c4e536a82efd394d6556c1f2534a82efcc94cde9978ce5327a65e3294c9e0e78be532a92307c94c6f7bc1e2530a86703a94c29d7c0ce530a75f02e94c2f7bc0b6530a86702d94c2a8ec08a530a86702294c2a0bbf4e530a80efd394c2a06be3a530a81af8d94c2a06be2e530a82eb8194c2a0bab62530a82ead794c2a06a7a6530a75f03394be9d6c0ce52fa74301094be9cbc04252fa74300b94be9cfc02e52fa74300694be9cfc01a52fa72f00594be9d0c01252fa73f00494be9bcb09252fa742af194be9cfaba652fa6f2abb94bea0bab2e52e7839e2e94b661c9a1e52c98426a194ae60f9a8652b97ea67394aaa45c1f2529954f07c94a6f7ac1e2529a8deaf294a662d9aae52998b66a994a662d9a9e529a94307c94a2556c1f2528a48f03394a2923c0ba528bdd302d94a2eebc0b6528a06701c94a2923c042528947300d94a2923c02e528923b00794a2923c01a5289472ff194a2a06bf4e528a80efd394a2a03bf32528a80efc994a2a06be96528a80efa594a2523be96528945efa094a1ec9be76528948ef8e94a2523be2a528948ef8994a2523be22528945ef7794a1ec9bdca528948ef6c94a2523bdaa528945ef6a94a1ed2bda25287b26f6894a1ec9bd9e528945ef6594a2517bd82528945ef5f94a1ec9bd665287b26f5894a1ecebd5e5287b3af5694a2554b4765289f62d1394a2554b0b2528a48ec2a94a2526afe2528a82eb8094a2554abda528a48eaf194a2923aba6528a48eae794a2729ab9e5289ca6ae694a2578ab92528a80eada94a2a03ab5a528948ead594a2a0bab32528948eaca94a2523ab1a528948eac594a1ec9aaf2528948eabb94a2523aace528945e9f194a1ec9a7c25287b269e194a2523a77652894669cd94a2517a73652894669c694a2517a71a528948e9c594a2517a712528948e9c394a2517a67e528945e99b94a25259f9e528948e73f94a263b9ac652895526aa94a25789a8e528955a69e94a25bf9a76528923a69c94a25239a22528948e68694a261a9a1252898b668194a25239a02528948e67f94a252399f6528948e67c94a252399e6528948e67894a1eea99d65287b9267594a252399ce52895f267294a248e98a6528948e60894a251b98225289466521949e5177b1e527945dec6949e517a7c6526a80efd39492a03be825249466fa09492a03be5e5249466f6a9492a01ab025247bda9f1948de9fa67a5237a7e99b948e523be5251f931e94f947e523a6fa51e948e740947a523982651da002b75944672f9cfa5109cba73e9442617944a50f95b2759943a50d97de50e9cb273d942e923c032501931e4ae9401e9090324ff97c669593fa5849a564fea48ac2a93f6923b0a64fda48ac2993f68efab764fc9212adb93f1ec4a65e4fc7b1299693f1ecfa6564fc7b1299593f1ec4a6524fc7b1299393f25739a4e4fc79a25e793f1e65979e4fc796a5e793f1ec1979a4fc95be69193ee553c1f24f7a916f3693d2a46bc824f4a916f2093d2528bc824f4948af1893d2a45bbca4f4a916f3693cea46bc824f3a916f2093cea45bc7e4f3c13707c93caa02bf4e4f1a80afcc93c6a45c1ee4f09462fcc93c2522a5ce4ef954f07c93ba553c12a4ee9462aaf93b1ef4bf4e4e9a91707c9392556c1f24e4a91704b9392f7ac1e24e2a863078938a539c1e24e2949b05e938a51cc17a4e2933296793764c6a58e4dd931a93693764c6a5864dc931a4b293724c692864dc931a935936e4c6976e4db931a931936a4c692a64da931a4a1936a4c6927e4dac13707c93664cc7b8a4d8933176593624cd5d924d893317649362a02bf4e4d7955b04b9359e8b5c0e4d55a656fe935169958aa4d4a80aada934e518ab6a4d25a656fd9346a45c1f24d0954f07c9342a45c1ee4d0954f04b934262d9aae4d098b66a6934262d9a924d0a86703a933e526c0d24cfa75f033933e9d6c0ce4cf949b033933ef74c0b64cfbbaf02d933ea19c0b64cfa81302d933e51cc0b64cf949b028933e51cc0a24cf94a3027933e977c0864cf933b01e933e819c0724cf933b01c933e4cec0624cf9553014933e9afc0424cf947300d933e9afc02e4cfa6bf005933def4bf4e4cf7b42f68933e9aeb4724cfa6bad1b933e9aeb4664cf9492d11933e4e0b4464cf9382d10933ea19abc24cfa73eaef933e9cfabba4cfa866aed933ea19abb24cfa73eaeb933e9cfaba64cf946eaca933e9adaaee4cf97fe69d933e51b9a024cfc1a307c933aa4cc1f24cea91707c933a557c1f24ce955b07c933a556c12e4cea8df045933a555c0ee4ce7b26f729339ecebd464ce931af0c933a4ccbbf24ce9332efb93396f3bb764ce5b7aedd93396f3bb5a4ce5b7aed69339eccbb4a4ce937ec23933a4e3aba64ce938eae2933a51baaf64ce937eabb933a4dfaade4ce937eab3933a4dfaaca4ce931a96e933a4c6a5b64ce9332964933a4cca57e4ce931a91f933a4c69cee4ce98e66c2933a4e19a764ce955a69b933a62d99aa4ce7baa606933a4cc975e4ce94a2fa09336517bdaa4cd9312f0c93364c4bc0a4cd931296e9335e99a5ba4cd7a2696e93364c4a5b64cd93129419335e9aa4064cd931273b93364c5a4f64cb93169369329e8ca4024c7a8d2ee392fe4bc96d64bf92ee5b592fa505bc924ba942a4b992e2507c1024b694164b592d1e8a8db64937a2a36c924de8a8dae4937a2d6f19205699588a4807b4af6891f56f3bb7647d5b7aedd91f56f3bb5a47d5b7aed691f56f3bb2247d5bceaa491f5ed2a7c247d7b469f091f5ec9a7c247d7b469ed91f56f3a5ae47d5b7a96b91f56f3a5a247d5b7a96891f56f3a45247d5bca90b91f56f3bb5247c5bcaec091f1704bafe47c7b0aebe91f16f2baea47c5bcaeb991f16debae647c7b1299791f1ecfa65647c7b1299591f1ec4a65247c7b1299391f1ec4a64a47c5bca8fb91f16f8a3e247c5b8a8f891f16f8a3d247c5b8a8f491f16dea3b247c5bca8e891f16f8a39647c7b0a8e491f16f8a38e47c5be28e091f1ec1979247c79a25e391f1e59978e47c5cbe5ad91f24c592ae47393164a891ce4c3902a4727a3e40a91c9e02902a4727a3e40991c571a84ba4627b96eb49161ee3bace4565ba28cf91596e8a33a4565ba28cd91596d5a3364565b528cd9159e7a9f864565c065a491596e7914e4565c0244f91596d4913a456796e8c891056e7968a4415b9e44091056e790fe4419462ea3907e519a2ea41e94628ba9066a45c1f2417a91307c905a523bf4e416948eacc90597438db63f55a623698fd56808da63f55a623688fd56808da23f55a023158fd16808c523f45a696248fa8fa4a2323e6711a45c8eccf9f8e1e3885a80fa78df6a41c1f237ca9070798df2a41c1e631ca9030798c72a41c1c231ca90303a8c4aa40c0e63128b6303a8b5a31bc0562d18b630158b462d7c0562be8aff0158afa2d7c03a2bd8afeff38aa22bfbfca2a879925e78a6de64979e29a79825e78a69e54979e29a79525e58a6972d9e4e29979925e38a65e54978a2995cbe5ad8a6572e96b62995cba5ad8a6171e969a2975b9e4548a59448bac629451228c68a4d448a3162933e8238e8a44f45737a28e89b25518a2e271bfaa28a51924fa8a1946abcde28579368c789f144890be27b5a71ced89e944ca04227988f2ca48971e5e9f9a25b797a7e68969e5e9f9a2596fd67e38961e4e9f3625751667c5895945a897e2565a71d73895564b898a2546fda7cc89494578942242515a24c890a23388ea23853aa78c88b97209e22221593e22788814e89e1e21f57c5ce2887564c889e21c53aa78288694e9886e2199ddabcd885d4209df621250822138849bd89dfa2115076210882941e883e20a87f21fe87f5c3987ce1f270e61f087c5c3987be1f170e61f387adc3987c21ea70e61f3879dc3987c21e670e21f38795c3787ba1e470be1e98775c2f87b61dc70be1e28771c2f87861dc70be1e08771c2a87b21db70be1ed8769c2f878e1da70be1e28769c2a87b21d970be1e88761c2f877e1d770be1de875cf9f8e1a1d3814a090874a1c787121c7871a1c4871e1c587121c7870e1c0870e1c287021c387061c0870e1bd86e21c386fe1be86fe1bd86ee1bd86f61ba86f61bd86e61bd86f61b886f61bc86e21bd86d61b386de1b286b61b686c61ad86da1b286b21b686ca1ab86da1b186ae1b686c21ab86da1b586d21b586ca1af86ca1b186be1b286c21af86ca1b286ba1b2869e1a586aa17186a21a985c21a6869e16f869a1a785b21a3869213b868e1a4867a19c867e19d867219f867a19b867e19d866e19f865e195866a197865a19885ba1908646128863218d85b61838612133863e18284ca18e860612985fe18184c618e85d5c36861e16b83fe162858e1a1868a161857a1a0858215f866615f864e194857e192862a15f864e196856e15a865a15b856a15d856e15a857215b855e1898566154855a158853e186854213e860e14d83da14b853215e85fa14a857a1998526142861614184f217684f6130863a13a84be18084e9c3585e6127854a17c848a14f861a121854e18b848211f85561208521f0f8472151862211b84661cc846a119851211a818a0a0846a14e85e21167fd609e845614286161148442112844e10e7a1610f850a185843213f85de10c8446176842610086020fd83fa17483f60fe85ce0fd83d20f383d20f283c20f283c60f083ca0f283be0f283ca0ee83ca0ed83a60f283220e983ca0ed83a20f283220e883ca0c783a20f2831a0e883ca0c883ae0ed831e0eb83b60c683ae0ed83220ea83b60ed83a60ed83220e983b60ed83a20ed83b20e883b60c883a20ed83220e783b60e383820e6838a0e0839a0e183820e683620d683960b7835a0e582de0d583960de83720e483760dc83920de836e0e483760db83920de83660e4838e0e0838e0e283820e3838e0df838e0de83720de83760dc837a0de836e0de837a0da837a072836a0de83620d783620b7835e0d883520d383520d183420d281b20cf834a04283360ce801a0cd833a00583360ce709a0ca832e0c383060c983120c183160c383060c582fa0bd83020ba82e60bf82ee0b982f20ba82e60bc82d60b482da06882720b281aa0b082c600c82ba0af67a204182b600b82ae0ac819e0a882a6008829a0a7828609f828a068827209d817209282759e8810609b802e0ab826a00a82ae09a8012099826a004826208d70d20cc8215c34833208370ce0cc8209c3282aa08170c60978201fd881f607e7e6207b81f1400810207a7ea607681ddfa881da0777e9e07681de0b882e607181c20b981c606d830a06e81b606f81ba0b382d206b81ae0b481ae06982c20697e660658199f9981920667c8e064819a05e828e063818a09f818e060827e063818a0a5818605e829205f802a0ab816e059825a05a7c8e0648151fde81fe04c80260ab80fe003826203f7eb607980e1dd781da03579e205580d5e778156035708e033801dc2380ca00779560347ff1c30822dffb81760957fd9ff27fd1ff381620967fc5ff18259ff17661fef7fc1d977fb9ff0762dfec7fb5fea81d5feb7faa0537fadfea8251fe97f960937f9e04e8245fe77f85fe87f9a0098261fdd7eb20797f65fac81e1fd97eb20577f65fac8159fd979e5ffa7f65c2380cdfd765b9ff97f5de8a7d29fb970820317e996807d25f82649dfd27cad72880a5f2a5c6a0297ca571980a5f295c7e0237c9971d7e95f26591dfa47c9971d7e95f255921fa47c9571d7e95f24649dfd27c899277f49f215c6e0237c8171b7e95f205909fa47c8163b7e5df1f45cdf977c7d1777e59f1f649dfd17c791777e59f1ea82efd37c52a0bbf4df13a80efd37c4ea0bbf2df12a82efd37c46a01ab49f10a822f177c39e9c9ca9f0d931e94e7c32a06a7b9f0ba836fc47c2aa087c55f09a836fd37c22a0bbf4df08a82efd37c1ea03bf4df07a836fd17c1ea03bf15f07a82ef8f7c1e9aebe49f06a6baf827c1a9aebd49f06a6baabb7c1a60c99d9f05a80efd37c12a08be95f04a80efa57c12a03be81f04a486f927c1281abdb9f049236f537c12921bd49f04937ebf77c12a0badfdf04a486b797c12a0bab31f04a82eac77c12577aad5f047bd69f17c1248da785f047bd699f7c1251b99f9f04a3baab17c0e58299c1f0395ca66e7c0e48397d1f03986a6837c0a2849d61f0184f21767c0210585edeff84161467bfe1188741efe852217d7bfa0528239efd7bde53b7bf1ef79481efc7a71ec57bf251899e5efb945a6787bee5169709efb945a5bc7bee51696edefba80efd37beaa03be95efaa80efa07beaa03bde1efa7bdef6c7be9ef5bd95efa7bd6f4f7beaa01ab45efa9462ac97bea518ab15efa7bdeac57be9ef4a67defa946267f7bea51899f1efa7f7e08a7be9fe28145efa7f7e02a7bea528be81ef97bd6f647be5ef5bd19ef97bd6f457be5ef5bd0def97bd699b7be5e9ca66def97a4299b7be5ef5a669ef97bd69907be5e9c7a5def87a429807bd9c4abd05ef37eae0377bb996d7fddeed9462f187b82518bc61edf9462f167b7e518bb85ede7bd2fd37b75ef4bf4dedc9462aaf7b65ef4ab59ed49332f317b2e4ccbcb5ecb946ef707b264ccbcc5ec89312f317b224c49ca1ec8943273e7af9c2e8211ebd70b20457af5c2580e9eba9462fd37ae6518ab61eb99462fd37ae1e8fa589eb57a3e4b17ad5e8f9281eb57a264087acde8c9019eb37a264057acde898fbdeb37a263ee7acde8c77b9eb37a3e4757ac9e8f91c1eb27a263ed7ac9e898fb1eb27a657647ac64ccbcc5eb09332f0a7ac1e995d81eaf5a656237ab96995885eae5a656207aba518bf4dead9462fca7ab6528be4deada6baf927ab6528be49ead9336f4c7ab64cdbd2dead9336f4a7ab5ef4ab69ead948ead07ab6523aafdeada6baabb7ab69adaaedead948eabb7ab6523a781ead948e9cb7ab6523a6fdead982e6767ab6523bf4deac9386f927ab24e1be45eac9386f837ab24e1be09eac9386f637ab24e1bd85eac9386f557ab24ccbcc5eac9312f317ab24c4bcb1eac9312f127ab24ccbc29eac7b32ed17ab24e1ab4deac946ead07ab24e1ab21eac9386abb7ab24dfaaedeac9386aba7ab24e1aae5eac946eab87ab24dfaaddeac937eab67ab24e1aad5eac9332aa77ab24ccaa99eac9332aa57ab248da789eac92369e17ab251ba781eac937e9e07ab24dfa77deac946e9cb7ab251ba70deac946e9c27ab251ba6fdeac937e9bf7ab24dfa6f5eac946e9b97ab24cda6cdeac93369b27ab251ba68deac931a9647ab24c6a581eac931a9307ab24cc9d81eac93866727ab24df99c9eac93326697ab24cc9999eac93326627ab24cc9985eac937e6017ab251b97f5eac931a5db7ab24c69769eac931a4a57ab248ca701eab937e9a67aae483a675eab920e98e7aae482a629eab92327987aae4de9e5deab937e5fb7aae48397d1eab920a5ed7aae48297a9eab920a4fc7aae4cc9995eaa841617a7aa61058515ea97f1a1437aa20fe84e5ea75a6561f7a99fce80b5ea57f2604d7a91fc181d1ea37f060737a8dfc08125ea37f020487a8dfc78475ea29462fd37a86518bf29ea17bd6ac47a85ef5a71dea17bd69c17a85ef599edea194266777a85ef597f1ea17f820917a85fe0823dea17f81fe47a85e9c9e55ea07a665ba7a81e9c96e5ea07a665b87a81ef7bf4de9f94a2fa07a7def7be7de9f7b36f507a7de90bd15e9f7a42f447a7e4c4bc49e9f931af0c7a7e4c4bc31e9f9312ef37a7de99bb05e9f7bdeada7a7e517a7c9e9f7b269f07a7ded1a7b5e9f7b269de7a7decda771e9f7a429997a7decfa655e9f7b0e9957a7dec3a651e9f7b0e9927a7de9ca63de9f931296f7a7de99a5b9e9f7a2e96e7a7de89a5b9e9f5bce96b7a7d6dea5ade9f5bce9687a7d6dea5a1e9f7a669647a7d61aa511e9f586a9427a7de99a501e9f7a6693f7a7de99a4b9e9f7a6692d7a7de99a4b1e9f7a669207a7de89a481e9f7a6691c7a7d6f3a45de9f5bce9137a7de8ba3f9e9f5be28f87a7d6f7a3e1e9f5b8a8f87a7d6f8a3c9e9f7a268ed7a7d6dea3ade9f7a268ea7a7de89a3a5e9f5b7a8e67a7d6f8a38de9f5be28e07a7d6e2a381e9f5be28df7a7d6f7a37de9f5b7a8d67a7de89a341e9f7bd67e87a7de5e9f99e9f5cb67937a7e4c49cf1e9f7a666637a7de999989e9f7a7260a7a7de9c97f5e9f7bd65fb7a7dec09785e9f5bce5cc7a7d72e96b5e9f5c7a5a67a7de8992b1e9f7a664a47a7de999279e9f7a664957a7de9991f9e9f7a2e47e7a7d72f91d9e9f5cba4767a7d71e9175e9f7a2645b7a7de899161e9f7a264577a7de9b8995e9f7a661ca7a7de998405e9f7bde08c7a7dfe08225e9f7bd604f7a7debc8129e9f799e0477a7de66811de9f798e0477a7de588119e9f795e0467a7dee98111e9f798e0437a7de62810de9f795203b7a7de9980b1e9f7a6602b7a7d72880a5e9f5c660297a7de8f8051e9f7a65fca7a7de897f09e9f5cb1fbd7a7d71e7ef1e9f7a3df747a7de8b7a59e9e7a416db7a79e895b61e9e7a2debb7a75e8b7a55e9d7a256d97a75e89a5b9e9c7a264ac7a7173f92b1e995cfe45b7a656a0916de99784e45a7a656a09169e995a824587a65e8f8fc9e94780a3f27a51e8f8fc1e94780a3f07a51e028fc5e937a664757a49e9980c1e9189fe7577a1210e85c9e8384361377a0e10884d5e807eba02679fdbf59f39e7d7b96eb479d1ee96869e747809de679cde027795e735a2dd7279c9faa80e5e717ca203679c5f2780d9e7179d9ff879c196d7fdde70707dfd379bde767fe1e6e79d5fd679b9e757f55e6e5b525a579b5f2780dde6d5b9a02479b56e68009e6d5b9200179b596d7fdde6d65b1fd579b56467e91e6d5b49fa379b5e626865e6d5a29d7179ad448bac5e509462ea37921e9fa2e9e489462ea3791e519ba15e47a80afd3791aa02bf15e469462fc279164c3bcc5e45930ef2c79164c3bca9e45930ef127915e98902de447bd2fd3790def4be7de437bd2fd37909ef4be7de427a628b878f9ef4bf4de3c else
    0xc7ab1eac7ab1dbc7ab1eac76b1eac7ab180c7ab1eac5ff1eac7ab17ec7ab1eac7ab1e9c7ab1dbc7a71eac7ab1e8c7ab1eac79f1eac76f1e7c7ab1eac79b1eac5bb1e5c7ab16ec78f1eac35b1e2c7aad5fc78b1eabc971e1c7aad74c7871eabee71e0c7aafb9c77f1eabee71dec7aafb9c7771eabee71dcc7ab1eac7431eac7ab1cfc7ab1dbc73f1eac7ab1cec7ab1eac7371eac7ab1ccc7ab1eac72f1eac5bb1cac7aad30c7271eab4bf1c9c7aaceac7271eab34f1c9c7aacd4c7231eab3531c7c7aacd1c71b1eab2071c5c7ab1eac7131eac7ab1c3c7ab1dbc70f1eac7ab1c2c7ab1eac7071eac7ab1c0c7ab1eac6ff1eab0fb1bec7ab1eac6f71eab0ef1bcc7aac3ac6f31eab0ef1bbc7aac04c6ef1eaafdb1bac7aabf5c6e71eaaf571b8c7aabbbc6df1eac7ab1b6c7ab1eac6d71eac76f1b5c7ab1dac6d71eac7ab1b4c7ab1eac6c71eac7ab1b0c7ab1dbc6c31eac7ab1afc7ab1dac6bf1eac7ab1aec7ab1dbc6bb1eac76b1aec7ab180c6bb1eac7ab1acc7ab1eac6af1eac7ab1aac7ab1eac6a71eac76f1a9c7ab1eac6a31eac7ab1a7c7ab1dbc69f1eac76b1a7c7ab1eac69b1eac76f1a6c7ab1eac6971eac7ab1a4c7ab1eac68f1eac7ab1a2c7ab1eac6871eac7ab1a0c7ab1eac67f1eac7ab19ec7ab16ec67b1eaadfb19dc7aab7dc6771eac7ab19cc7ab1eac66f1eaadd319bc7ab1eac66b1eaadd319ac7aab60c6671eaadb7198c7aab60c65f1eaadb7196c7aa751c65b1eaad83195c7aa74ac6571ea9bd3195c7aa651c6571ea9be3194c7aab60c64f1ea9d33193c7aa6f4c64f1ea9d2b192c7aa73ac6471ea9d2b190c7aa1cfc63f1ea849b18fc7aa73ac63b1ea85a718ec7aa74dc6371ea9be318dc7aa652c6371ea9be318cc7aa16ac6331ea9bd318bc7aa651c62b1ea85a718ac7a9b96c6271ea859f188c7a9ab5c6231ea67af187c7a9ab4c61b1ea67af186c7a9819c61b1ea500f185c7a99ebc6131eab6eb183c7aae70c60b1eab9af181c7aad9fc5f71eab7cf168c7aad58c59f1eab563166c7aadf3c5971eab8af135c7aae56c4cf1eab8a3133c7aae71c4bb1eab8c3125c7ab1eac48f1eac5ff123c7ab1eac48b1eac35b121c7ab17fc47f1eac5ff11ec7ab1dbc46b1eac76f119c7ab1dbc4571eaacd70f4c7aab35c3cf1eaacd70f2c7aa749c3c71ea9d270f0c7aa1cec3bf1eac7ab1eac76f108c7ab1dbc423123c76ee6ac5131d7c5db151c75af26c5471d6b8b3147c756e2ac5131d4b83f135c74ee72c4bf1d2b8c7126c7471d9c7ab17cbf3f1eac5f317ac793178bca31e4c5e2e45c543177c5db151c5d6e1ac51f174b83f136c5cee75c503172b8cb127c5c6e8dc53b170b90f14ec5bf16dc5af16dc5b316bc5b716dc5ab16dc5a7164c5a70cec57b163bed3158c58afb4c55f162bed3156c58b0d5c583161c33b15ec57efb7c57315dc31315ac56efb4c56715bbed3158c56efb4c55f15bbed3156c56e7ffc553155a7d3153c5570acc52314da07b14bc5330acc52714ac27b139c50af48c4e3142a06f13ec4fe817c4f313dc27f13ac4eef49c4eb13b9ff712bc4c6982c4ab131a60f12cc4b67fec4b312dc76f1eac4931dac7ab124c7ab122c4831dbc47f120c76b11ec4831dbc46b120c76b11ac4831dbc467120c76f118c4831dac45f120c76f116c482b7cc453120adcf113c4831dbc253120c76b090c4831dac23b120c76b08dc4831dac233120c76b08bc482b6cc22b120c422fe2c46f0e3bf8711bc38efe0c46f0e3bf7711bc76f1eac44b1dac7ab112c6031eac44b17ec7ab112bee7111c44ad28c40f112b0cf101c44ab35c3cf1129bcf0f2c44a168c3bb1129bcf0edc44b0d2c21f112ac13065c44ab04c1931129b03063c44a743c18b1129d0f061c44a1cdc183112859b05fc44aa0ba89b112a82ea25c44a72da88f112c7ab1eac4431dbc7ab110c76b1eac443180c7ab110c4431eac4431dbc6d7110c76b1b5c4431dbc6d3110c76b1b4c4431dbc6cf110c76b1b2c4431eac493110c76f124c4431dac493110c76f11dc4431dac473110c3fb110c4430fdc443110c3a3110c4430e5c443110c393110c4430e1c443110c3fb10fc442f7ec42b110bdfb109c4430fec413110c3fb102c4430fec403110c3f7100c4430e5c403110c3970fcc4430fec3ef110c3f70fbc4430e5c3ef110c3f70fac4430fec3e7110c3f70f9c4430e8c3e7110c3970f7c4430fec3db110c3f70f6c4430fdc3af110c3a30eac4430e1c303110c38707fc443110a9f7110c3faa7dc4430e5c443108c443110c3fb0e5c4430fec397100c3fb0e5c3e30fec3f70f9c3b30e3c3e70ecc383085c3b30ddc3770dec3370ccc362fb4c30b0d7c353160c3470c9c3230cbbedf15cc31afb4c30b0c389bb0abc3069dac2ef0bca75f0bbc2f295bc2ef0bca76b0bac2f29dac2e70bcbdf70b7c2f2a91c2db0bca7670b4c2d69d9c2cf0b5a7670b2c2d69d9c2c70b5a56b0b0c2d6f66c2a30a9a7530a8c2a69cbc2a30a9a74f0a4c29a9cbc2930a6a55f0a4c29a950c2930a6a74f0a3c29a9d3c2870a6a74f0a0c29a99cc26f09ca3ff09bc272814c26309989cf096c25f1dac7ab095c3f7086c24f0fdc217093c443088c24aa70c213092a9c3083c24aa70c20b092a9c2fe1c24aa70bf7f092a9c2fdec24aa70bf73092a936fd9c24aa45bf6308fa916fd7c23ea45bf5b08fa916f35c23ea45bcd308fc41f1eac2271dac7ab07ec5fb1eac1fafb8a99307eb47ea62c1fac2da98707ea936a60c1faa39a8a707ea82ea25c1fa616a89307e872ea22c1fa147a88707ea81a54dc1fa523953307e847a54bc1fa4cc93db07e93324f5c1fb107c7ab07dc39f1eac1f70e4c44307da9af110c1f71dbc7ab07cc76b1eac1f317fc7ab07cc4431eac1f30e9c7ab07cc1f31eac1f31dac6bf07cc76b1adc1f30e3c44307cbdfb10ac1f31dbc25707cc76b095c1f3180c25707cc443095c1f31dac24707cc1a707cc1f3050c1f307cc13b07cc1f2f7ac1e307cbdeb077c1f3069c1cf07cc143073c1f304ec1cf07cc14306dc1f3069c1b307cc13b06cc1f3069c1af07cc1a7066c1f3069c16b07cc14305ac1f3050c0c707cc443110c1bf050c1f306fa93b07cc1bea47c0ef06fc13f06bc16304dc1af058a91f03bc1470dcc36f04cc32b044c122fb3c0fb047c34f160c11b042a8db043bedb15cc106fb3c0fb03fa93efadc0f6a4fbc7b03ca916f1cc0f2a45bc6f03ca916f1ac0f2a069513038a76b0bbc0d69d7c2ef035a76b0bac0d6f7dc2df035aa470b6c0d69d5c0cf035a49f033c0d6925c0cf035a49f032c0d6f74c0b7035bbaf02dc0d6e08c0b7035c13f029c09b04dc0a7026c136faac09aa48beaf024a75f0b1c0829d9c2bf020a56b0aec082958c07f020a4ab01fc082927c07f020a49701fc082819c07301da42701ac06e819c063019bd9b0a8c0469d4c2a3011a72f0a8c046926c043011a493010c0464b0c29700aa74f0a4c02a9cbc29300aa74f0a3c02a9d3c28700aa7470a1c02a9d3c28300aa7470a0c02a492c02700a9243009c02a48dc02300abd37006c02ae06c01b00aa6b3006c02a926c01b00aa493006c02a91dc01b00aa067002c00e926c0070039246fffc0023f3bffb000923effebff6819bfeeffc9246ffabff23f3bfe6ffca066ff7bfe248dbfdaff8a062ff4bfd6991bfbeff0a3c6fefbfc28f0bfbeff0a366fefbfc2489bfbeff0a362fedbfba47cbfb6feea056febbfb1c4cbfa2fe9a04efe6bf9ea50bf6afe4c1d71eabf6e9f9953efd5c1d71eabf53055c7aafd4c4231eabf4f057c7aafd3c15b1eabf4efd3c7aafd3c3a6fe5bf4d475bd02fb151cef3fbec2526bc76faf9462f15bebe518bc52fae9462ea2beba518ba86faec1531eabe9a52493aefa2c1d31eabe86fd0c7aafa0bf0f1eabe7efd0c54af9fa067018bdbded0bd6ef4d51d2f3abcee5067b86f33c7671eabccb1d9c7aaf31c1db1eabcc4d7bbac2f2394a2f17bc86fcdc7aaf19bcc31eabc4efcdc7aaf0dbefb1eabc36fbcc7aaf0dbefb1eabc32f2ec7aaf0cbef7152bc32f05c53ef0ac15af22bc2a37abbb2eeaa067018bba235bbb56ed357f6965bb3e3bebb1eec98ec6ec2bb0d6f2baeeebd57f64a2baf235bbadeeb88d6eeb7badb1d9c7aaeaec7631eababb106c7aaeaec1d71eababafcfc7aaeadbf3b1eabab6ea8ba7eea67902e9fba99e08ba7eea6c7631eaba7af30c7aae9dbcbb1eaba76ef5c51ae82395dd85b9bcdc4b9b2e6dc5eb1eab9a717ac7aae68bcaf152b99f17bc792e5dc5eb1e4b9770e6c792e5dc14f1e4b976f29c792e5dbe1b151b976efac546e5dc5eb1e4b973179c792e5b55ee867b9615eeb966e4fb866e59b939527b966e4eb91b150b92ee46c542e4ac5e71e4b907176c792e41c5e71e4b903176c792e40c5e7151b902e0ea106e3d5462841b8f4e81a106e3ab83a841b8e4e0ba106e39c5db150b8dada7a0b6e35b8b7150b896e2dc542e24b8b7150b88ee45c51ee22b8b7147b88ae2dc51ee21b8b7147b882e2dc51ee1fb8b3147b87ae1ac51ee1db6922c0b872da271e2e1bb8b3147b85ae1ac51ee16b8b3147b856e1ac51ee15b8b3147b852e2cc4dee14b8af136b84ee1ac51ee12b86b137b84ad9c8a72e11b86b136b842d9a714ee0db669c54b831c44a8aae0b51dae09b82af06c51ae078d3ee03b816352a356e045a2e463b809c46917ae01711a45cb801e9fa2badffbe1ee86b7f8f85a26adfd3d7e898b7f4f45a262dfd3e163fdb7f0f5f8ff6dfc3d163fdb7f0ee5764edfb21f2329b7e893fa14adf9b8bce5fb7e2e2f3922df7b8badf5b7d94fc93e2df48d4a816b7c95df90dedf17116431b7c0d7cb7aadef70f2dedb7b94f9909adec710e426b7aee75c506de9ba03130b7a2e75c506de73fa23b9b798fc48ee6de63efa3b9b798febb792de53b9638bb78eed0b932de224fa344b7849428cc6de02462331b77cf288caadde2082324b77487e8c8eddc1e46325b76c7f87406dda3652dd8b76626ec2aedd789cf09ab7594f6b74add353dadd0b7454f6b73edd13fa6dcdb738fc4b736dce3f0edcdb7387848a42dcc1e0a28fb72ee33c4a6dcab8cf128b724941747adc8245dd16b720eed740edc7206558cb7188175636dc5b9d2e34b712e2f5582dc389bb0abb70a273c26adc13959c4db700783710adbf1e1558eb6f8786563edbd362adbbb6f0352b6e6db8a030e45b6dc351b6d6db61e48e47b6d01730052db3362edb1b6c87873ba6db00d46daeb6be28c391adad05d0033b6b147a2206dab0d26da9b6a834cb69ada805d80b0b68c096b682da1025ad9db67802705d6d9b004406cb66400e0066d9851c6f3eb65d472bce6d9651bef3db655470bce2d945196f3cb64d46bbcded9276b2a2cb632295a8aed8b949a8b9b6296f2a4e2d885a82932b6216eca35ed87512242eb6196ffa326d8558de435b611682a262d83ba3f14eb60ae8fc53ad813d163ffb600ee4a21ad7f3e8e3fcb5f8f458ff2d7eb91314eb5f6e42c53ad7db91314eb5f2e8bc51ad7b512a430b5d543eb5cad737946802b5c5e4ca006d70792e801b5c144db5bad6f5b8e43ab5b565f90aad6c5412434b5ad61d90ced6a3e35ddeb5a0f45776ad683d15dd9b5a0ee28e2ad673b8638ab59cf27758ed663c05d10b5954438a4ad6035aad5db57887a741ad5c56aa282b56d4fb8a06d5a53ea281b5694f88a02d5935aed56b55d4435ccad523bedd9fb544d6e7622d503ba9d84b54087b741ad4e3be9d0fb5347f75642d471ea95a4b518772564ad451e99594b5107f65646d449fc8e5eb50ad3f389ad401dc94f7b4fad3a208ed3d1ea945db4f1c073926d3b50f4816b4e41e61edad38079478fb4dc1d91e42d36b4d039bb4d41c80d5ed33b4cad31b4cad2eb4b2d2eb4b6d2cb4bad0fb4a6d2ab4aed2cb49ed0eb492d25b432d22b48e9cbb48ad239f5ed20b486d0cb48ad1aa72ed22b46a487b45ed18b432d22b44a459b42ad0b77aea2eb426526a5d2d08be1714fb41af05c53ed05be6f14fb4116f2a39ed03bbd314fb402edcc50ecffba3b145b3f8fa3a222cfcbbeb14fb3eeef9c53ecfbbbdb14fb3eeef6c516cfaba3b145b3e6cf6b3cacf7b3d6cf2b3decf4b3c6cf7b3dacf3b3dace9b3cecf6b3dacf2b3dacd9b3becf09f66cefb3c27d3b3b2cedb39ace4b3aece7b396ce8b39ace5b3a2cd8b38ace39f5ace2b38e7d5b37ece09f52cddb379e7cb372cdb9ec2ceeb354399723ecd2793e7d1b34166090aeccebb67143b32ee7ec50eccab9ff143b324f978f52cc83d163d0b31eedbc50ecc6bb6b143b31ae7fc50ecc5b9fb143b316e7dc4d2cc4b957134b30ee54c4d2cc3b923132b308f278d76cc03c9a35db2fc90a7592cbe22d1d64b2f48148ca2cbcb2e6cb8b2e6cb7b2d6cb9b2a6cb5b2e6ca9b2dacb7b2decb5b2deca9b2d6cb7b26ecb3b2d2cb1b2c2cb2b2c6cb0b2c6c99b2aecafb26acacb2b67b0b2aaca088faca7b27e23eb29ac9e9ec2caeb2767afb2a2c9c9f06c97b262263b256c968986c93b2516629f2ec926fdecd7b245bf7b35ac916fdecd6b241bf7b28ac8f3e7dda3b224ef9761ac88b927132b21c877741ec862055d07b216e47c4cac8488f6c83b209435890ec805915c01b1fc3995522c7d2219595b1d43d55522c749eaac6fb1c27a8b1aac6d9ea6c6bb1b27a4b1bac6788d2c69b19a7a3b1a6c659e8ac68b192234b18ec626fca7abb185bf19eaec603931bebb17d42f6fc2c5e1ef5beab174d7150e6c5c363dbe8b16e237208ac586f9081eb15ec551fe6c5688c6c53b15222fb13ec5288c2c50b14542ab136c4e50b2232b1314296f8ec4b1dd142bb1283eb359ac490f94d63b121427b11ac47358a7a0b11476f50a2c44b1083a0b10cd61b102c410cdc338b0fec3db0f2c3db0e6c37b0e6c38b0dec39b07ac34b0d6c1db0d2c35b0dac37b0cac1cb0bac2fa55ac30b0ae929b0aac2ba44ac2eb0a28dcb09ac27921ec26b09e926b0aac259166c21b08a953b0c2c20757e984b06de9ca2cac1abc1314fb066f04c53ec18bbe314fb062e96c53ec18bbe314fb05eef7c53ec173e5e887b056e95c53ec14b046c10b046c0fb032c11b03ac0cb046c0eb02ac11b03ec0db03ec0fb032c0fb03ac0cb03ec0bb00ac0fafd2c08b026790b01ac07b00ec01b016794b002bfd922ebfcaff6791affebfb77aabf9afeae7bc50ebf3b9eb143afcae52c50ebf123fdd51afbee7cc50ebeeb9eb143afb6e53c50ebecb94b143afb08a2739abeb0e5dc90afaa77baf9ebe6af96be4af96be3af86be5af72be1af96bdcaf8abe3af8ebe1af8ebdcaf86be3af7ebdeaf82bdfaf7abdf9de2bddaf6e229af66bda889abd7af615d59e2abd622d1d48af509077412bd32289cccaf4677baf42bcc9deabd0af2e779af3ebca880ebc9af22bc1af1abc7af02bc2af16bc0af0ebc49dcebbeaefe202aef6bbc565e20baee88f8565abb90f5154aaee03985526bb7aea6bb3aed276eaec6bb2aea2badaec276daeaabafaea2badaeba76daeaebac240d417ae9e767ae96ba29d9aba4ae86765ae8eba05035bc1ae7d40c6f02b9e0f61bbfae74773503ab9c6ef47fbae6eb980e52b9a0f10d5bae66761ae5eb9587eeb96ae521faae4ab9387e6b8dae421f9ae3ab8f87deb91ae3140987e2b8b6eeab8aae24d5487dab881da5408ae1cd53ae16b860cd8768ae12b32acbeb83ac8eb22ae0ab72adc2b72adcab6fadcab71adbeb72adcab6eadcab6bada2b6badaeb67adaeb6aad9eb6bada6b67adaeb6bad9ab6badaab66adaeb6bad96b6bad92b62ad92b64ad86b64ad7eb5cad7eb5ead72b5fad76b5cad7eb5fad6eb5fad7ab5bad7eb5dad6eb5fad7eb5aad7e74bacd2b5fad66b58ad66a96ad5ab57aa56b56ad5eb57ad56b57ad5eb54ad5e748ad4eb57
  z >>> (42*(i%2048)) &&& 4398046511103
def blob6 (i : ℕ) :=
  let z:=if i < 2048 then 0x1430a18ae857343415cc50c5342b9813050c57302495c8ae45dd15f15c80982862b914d364857129a69e8ae2868a1395c450c2862b88a0856e56e46022b4ad8c9c45395b118859e2b61a10b3c56c33e1678ad88ad2b615b0d0c56c2b619fcad856c33e15b0ad86732b615b0cd656c2b6199cad856c2e815b0ad85bd2b615b0ada56c2b615b0ad856c14c15b0ad82802b615b03223312b60c7863c56c14c0a60ad831b0ff95b0ad656b2b59594aca56a18d0a60ad428f14c15a8ad25692b4a4211e856733519a8ace6802cf159cd005932b3a2b4ad856733395b0ace56c2b6159ccfe5672b3999cace5672dd959cace59e2b3959cad85672b3959cace5672ab959cace2982b3959c5005672b3959cac85672ab955cace2802ab959c5302982b38a3c5305671430a60ace5662b31598ad45652b29594aca5652b39728ac85672b3959113a89d2b1a3791bc56146e22d4ac268c3461584d166742b09618b0c5612b3959cac2558d411574ab17012ae956285655d2ac433caba55862e95759388a72aea29d14e55d456a138aba55d2d19574aba59e2aea2b4aba55d3291574aba59e2ae9574ad855d2ae9574aba55d2ab9574abac5862c1570a9e55b2ad95a4ab455a451a28cab2c604471564ab08752ac9564b46559456a138aae2802c6955d15a55d2ab99a4aba5573339574aae65f2ae955cca455d2ab997caae5572b3955caae5572ab955ca9a5572ab89d4aae5572ab8a64aae5522a91558aa45522aa847caf055408cea00aa6c596481540ab655b2a7b15911a54e2a71678a9c5572ab953409804c2a5812409254a4441524a925492a495259125482a41520a90548643151ca8e5472a3951d9065452a29514a8a545640150ca865432a1950ca825412a09504a8254063b14f0a7887929e14f0a7853c29e09a8a7853c13494eca7612129c94e424228e29cb0d586a537605b024a6ec5762b94cc24253129884844c0531618b0c4a5829829494a4a4a5252938a00a485262939494a4a52414c9491802bff28f003908651d28c9464a3229828b9460a2851428a144ca265132889444a225102881440a1e50f2878a60a1a50e14c142ca185062831418a245082819424a105032841420a06504282940c9f85022808a60a0250127c13f0a0229828093fca1450727f13f09f84fc27c13fc9f029827993d05304f027893b49da4ed27613b09d84eb27593ac9d24e92748a609ca4e8273939c9ce29827293985304d427213889c44e227013809c04de26f13789ba4dd26e936c9b64db26d13689b429826b93649b04d826c0a6098e4d626a93549aa29826a93545304c426993489a44d2265932c9964c926493249904c82640a609764c626a935498a4d226a931498a4d5262931498a4c514c131498a4bf25f92fc97e4bd25e8a609784bc14c12b09749b147792e498a4c525c92e49724b92c9a3bc97097323b12e09d44cd25b138499a4b6267933496c4df26612d49b84cc25a93409984b5267133096a4c226512d49824ca25a92f89944b525a930496a4be26012d49684be25a92c497c4b525892cc96a4b225912c85304ae25712a89544aa254916c95228f47792a053045c25292809624a4227928c94644e25112888a44532508a6094e49f24f127893c49d24e927488a44824e0a0088e49b147925493028f24a125c92c49624b124c926493050923091c0a1246123491648b245922891448a24412209100a1243121c90a48524292489204832411208904491247920014247a23f91e48f247b16011d88f445f23f11e48b447923c85b88f247922b917c8f22aa0bf11e43f41d923b0a5c8f24750b691e48ea2a80be11d48e447223904848de47223891c48e246e23711b8912484236921090846d24092108da46d24211b4894460236076864c46b0e291dc8d446e23491a45304ab2340c5839246814c11e48ce1c51ab919839247423287248b24650e491cc8c81c123a118c38247323104848de46123691b48c045423411808c046023011508c0460196916c8c046014c11808c01c923011248be45f14c11708bc09f22c91748b646a22d916c8b645b22d11d48b445a14c116855017822d0a3c2f045a14c116c8b229814c11648a445322a99fcad845423411508a846022a11508a845422a11508a045418b07248a8453229914c8a644e229914c53045333915b08a21c60e491445541c42288a5c8f844f22791d889e44f227913c50044f227911c88e44f140111c89e280223113c38a2c82278a6053044f1400a0089e44e2271138530315227113853044e140113489a28022291305004452258a6053044b0e4117c89244922b9124382459223913c88e4472238a6488e121146111050c28f22184a451c4421430a3c882129092910487643d21e828c87a43d21d10f087808b21e10f014643b21d8a6086443a05190e487243621c10e086a43721b90d086843414c10d08680a321a10d08664332198a6086643304590cc86629821810c085e42f21790b885c42e21590b08580a321210b085242a21510a085042814c10848500a321090a084a4272138288840427051107884c0a220e109483a41f20f828c86241b20c106883441720c906482c41620b0a6082c416051905882c41520a905453041520a828882a41520990508280a2209904c1464112089040820410206103481a0a2204102c87a43d203908c87640720e90e480e405203901c87843c203101080c406202906c80a0a3209100c7d040320182888044021ff10048023fd20010007fc3ff1ff90d08683fc21810d07f842121a0ff082c4341fe0ff082c3fc1fe0ff07f83e41fe0ff01463f81fe10cc8663fb1fd8fec7f62981fd8fec1443fb1fd8fe87f43fa14c0fe87f43f91fc8fe45303f91fc8fdc7ee3f70510fdc7ee3f61fb0fda2d2dab1fa90a08503f31f90fc87e42981f60fc885842c1f890a08503f014c0fb47da3e81f50fa884e4271f4907884c3e920490947d23ee2098fa47ce3e91f4828c81e3e81e60fa07d03e72010f9c7ca3e61f30fe07f83e41f20ff07c83d61f20f907943e41f2028c7c83e420a90547c641020a8f8c7f64151f18fec8163e31fb90207c63e31fd8f8c1443f71f18f247c63e314c0f8c7c63fa1fd0f887d83fa1f10f887c43e214c0f887c43e11f08f845303e11f08f807c03e014c0f807c03e21ee8f747b83dc1ee45a5b563db8a836607b71696898f6e2a0cf91edb3fd35a3db4da25f87b6cff4b10f6d2d29011edc5a5b383da8b4b44c7b4cff4d68f699fe9621ed164d2103da4b424047b45934808f68f007021ed1e04e023da37f9c007b46fd3800f68da27001ed1c00db03da3699b607b46d836b8f68dfa6d31ed1298da63da3689a687b47023070f687b460e1ed1bfc6d63d91ec8dac7b20a31ef8f607b03d81ec0fd87f43d71f90fc87ae3fa1fd0f547f23f91ea0ef07a63d31e48f247a42981e78f3c79c3ce1e70f247963cb0518f287940a21ef0f247923c91e48ec87923c90510f247923e21f10f2079e3e21e40f207ba3c81e40f207903e11f08f1c7b83e11e38f1c7c23c71e38f7078e3c71e38f1c7c03e01e30f387c03c614c0f1878ccff4778f14c1c58d1e2964d2103c32c9a404786cff4778f0cb268ef1e19d8ce023c33689c007866cd3698f0c9506d31e19b44d343c336c18387863c33070f0cda236b1e11b446ae3c21e10d5c7843c01e08f047783bf1df8ef477c3be1d98ef07783b21dd8eec7603c41dd10b47e83b92070fd07722981db8edc74c3b31db8ed876c3b61d68ed876c2981db0ed81443b61db0e947643b614c0ed476a9684778ed12865f01d98ec47623b11d80ec07609674778ebcb268ef1d787dcbc63af1a8163475e5e71948ebc3ee3291d78eb875c3ae14c0eb875c28f47a0eb051e8ef1d60a191de3ac143164c75828f4708eac51e8de1d58c787483a814c0cd07502981970ea05303311d3828c7663a61d30e9874c31e18f0e9874a3a51d28c6c7463a31848c2474428f1ce8e8051e39b1cf8e7873c39e1ce0e707383971cb8e5c72c3961cb028472a39504f0e5472a0891ca8e547283941ca0e4c7263931c88e447223901c80e4071a38d1c68e3071838c1c50e287140a11c40e243923871c382847023861c28e1470a0a11c20e101383841c20dfc6fe37f0448e046fa0a11c00df06f437a1bd0df46fa3781ba8dd46ea3731b98dcc1423701b902706e037204e0db46e409c1b68dc413836c1b60dcc7063691b90dc86d03681b40da010235b1b38d986cc3661b20d906c839a1c70d8873238b1b10d846c23610508d686bc32d1968d705302cd1ae02706a835b2c996346b21f61938d6451e2981ab87f457c35614316346a66131ab8d4cc1c3551a98d4c65a3531a98cb06a628f1948d4cc1c2df1a98d4c5883530fd07646a634d1a68d346983671a60e4871634b1c78e2c69638b1c58d2c71037b1a58de46f634b1ba0dec6965c91660d2814432a1a48d0c6863481968cb46902aa0a30d1c68c3461a30ddc6ce3451c90e2c68808c15f0d0824234f1a08d0468234103e8d386803401a00d0024234f19f8cfc67e33f03e8d3867c33e19f0cf867633b19d8ce867433a1cc8e2c6703981c58ce072438b19a8e486ec33519a0cd066831e19a0cd039233419a0c5862c33419a07246683151960ccc6ce3671980d8c6ce3301a60d9c6603301a60cc063234c1980cc06603301948ca46600811930cc06601c91980a602d43301c20de465c37e1bc8cb86f23791970dd06f232e1ba0dd065c3651ba0cb86c03741970d7c6e832e1af8d8065c33819c0cb814232619711808b632d1ae0cb465a3481968cb45542c61968ccc66632c1478a606582ad0bb8cb065632b1958cc065232915405106502981930c981381d91930cf467a3251920a3c6483511918c8c2423231918aa0284321143161864033c19e0c8022a322190028c66831e14c0cb863c3a418f0c7866831e18f0c7863c31e14c0c7863c3041820c7856a2b618f09a053031e0fa8a6063c3160b70c7863a31d18e8ad456a31d15785ac63a2a50b58c7453032e18e0a6063831c0510ca863631e18e8c6c74631b18d8a0063631b14b0a5863627d1400c6c4c428018d85b82dc31b15285ac63631409f0c6c61a13e18d872c27c31b2b50a606343391b38c6463234c18c8c6468a31918c8cd863234518c8c6466c31918c8c6463231914c0c646323190e48c641421c918c8cdc63031819c0ce062e30a19a8c5c50031018b8a0061431714c0a6062e1c90e48c5c3921c718b871465831614c0c5862c1c51630c5850028018b0c5462a31518a072062a2aa0b58c5462829818a0a605303141400a0062827d13e8c5056216b1898a006243121400c206242801400c485003151888a0060e31004f871062009c0e20c4038c13f1880ab02ce30f1918c3861c1211870c3861a28f1868a0050030c18c8c2c61655d2cf0c286683141848c246123091828c2461227d1848c244ea2801848a00b1a3071400c1c60e27d1838c1c60e29918389d45003071398a0060e1211460c186123091828c7860830414c0a606062801400c0c4c4262181879c2d63021400c206021540aa0c005fe2fc17e0a605f02f80908bd45ea2e61758bac5d22e917480a45f62e71630b9c5ce28614c0b885302e017002885c02e00e10b945b204c16d0b605b02d816c01305b42d716b8b5c5ae1c21710b545a82e216a0ac058e2d30260b685a42d21690b485842cf167848459e2cf1588ac459c2cc1660b3013a2ca1658b285b22ca1650b285942b214b8b244f417716484ac5362c81478a6059028614c0b2050c2981638a3c58c2c60a00b1858c0291630b1851e2981630b105882c403c0b105882661470b0c51c1251618a1851e2c10908a3c58229109e8b0451e13d160845451e2bf13d04f457e28f1478af824228f15f045451e2be1478a3857c28f09e8af84f413c15f07641062be1430a1857a2861430af009828615e01302c62bc15485845782d616b0ae850c28615d013050c2ba1428a1457204c08a8ae422a11515c027458e2b415b0ad856427a0b58ac855e2b115889e85302b118985ac5622b01638ac0d005931578ac45622af1578abc55e28f1578abc4fa2af1578aa85542af1578a6055e28f14c0abc5002801578a602d62af03c0afc55c07815f0ab8b3a2ad15685b05902ac1968b185542aa1478aa8554167155160857c2a809d0ae855027d1400a9c4fa27d15381e02ec2a614b8a6054226714b8a8450c29814f84ac52e29f1478a4853c2861478a744ca12514ec54a2a429867fb510530d026810a611e891c14c23bd230298477245c5308fd47c8a627c48f414c42791e829847a23d05308f34798a60bd25f914c16a0b5e2982c996785308f42c98a60d2e59314c1724b262982d5964c5305952c98a60b2659314c15b0ad829844f959c5306632b38a60a5252914c114c8a629814c0eb85303261d60a6065833314c0cb06582981930c985302981930a6063c31e14c0c7063829818c8c6453044e18a8a605302d514c0d7059a2980518b185302981598a6053029b14c6ed0530298d930a6053174a14c0a628ce29814c43d853029847a0a605308b114c0a6115a29814c228853029844f8a6053089c14c0a610d829814c1a5c53029833c8a605305ee14c0a60b9229814c164c5302982b60a6053056714c0a608b429814c11645302982278a6053031714c0a6062c29814c0c505302981818a6053029814c0a6051829814c0a185302980e28a605302981478a603b828f14c0a0050029819805a853031b14b0a5800029314a8484278290147e3b051ec1dc6f8a3d9d8cec147b3b99d428f2c3338c51e28f64d8a3d1bc918147a1311de28f348a3bc51e4a84778a3c7588ef14788091de28f470a38451e3ab46f0a3cb0c8dc1478a3d13428f2c3177851e5b62db0a3cb0c59e147964cb2628f0fd164c51e1f02c98a3d0bc586147964cb0c28f2c3161851e8502b08a3c65a31614785b059028f0510b1851e2ad1618a3c6582b21478ac456228f1558ac051e28f1570a3cb2629814795a853028f2b38a6051e32c14c0a3c55e2981478a6053028f1478a6051fa191478a3f2bc28f147e3b851e28fba48a3c51f4661478a3d9c228f147b26c51e28f4308a3c51e5931478a3cb0c28f147960051e28f2af8a3c51e2981478a3c51e28f1478a1851e28f08a8a3c51e08c1478a3cb0a28e14789e827a28f0db04f051e1110908a3c242351147048464628e29c8a3851c28e0908a384cc1211471618b0c28d2ba637850c286c6e0a190b36951433022c84286468d09850c8d18658a18ae8cd31430a199342861d623bc50c5744668a18ae88b31430a19132286468a1a050c5744340a1850c66214315d0bb42862c9964c50c3ac2c98a1864058614315d0ae828614315c450c1152b88a1850c55e1432118a3e2861960cb050c31f18f8a185a22d11430a185742861688aa050c8f414c0a191e629814317b05302862c98a6050c59214c0a18ace2981430cb05302861648a6050c29814c0a191e828f143164c51e2862c30a3c50c3241478a1851e28f143071851e286a160a1850d0d01430a199a2286143255450c2864680a1850c8ca1430a18ae828614315c450c28615d0a1850c2861430a18274286143013050c28614294c050a2851428a144f2115142813022a28508a845450811508a8a0c5059881410a0b192282141631c50456e15b8a0851e28f141003850428213b04445026632b38a00cc6557140159caae280293149050044f2238a008a83161400c1c60e28018e8ac85003151590a0089e2a7140113454e28018a8a9c5003121538a00ad8298140114c53028018b8a605005671400a0089e2801400c6c50028018b0a005003141400a006242801400c405002801838a005003031400a006022801400abc50028014c0a005002801400a002422801400a004fa28013d04fc5001b609f0a0024212114009fc4fe27f09089fc4fe27f09089fc4fc12013f844022027f09084844fc27f09009f824212013f0c2461227d1838c1c4fa31515909f462a29813e8c5053027d1578a604fa31b14009f460e28013e8c504fa27d15389f44fa28013e89f44fa27d13e84844fa27d08809f44fa0780b389f424212113e845424227d0265bfc4f831514c09e84f428613d045422a2782ab955c4eac8d2a609d4a9854c13a89d453227513a8a604ea30914009d460e28013a89c84e42741838a004e627309189cc21a10d138813009827102481244e05442a209b4a8454213614fca7e26b13589ac4d653c29e09a8a7653b1348c7853026802609904c811412f8990098263131813022826318d8a004c43031310988500280130812ad2625d12e09704b851c28e096424225112a04844a2252127893c49e24e127093849a24d126848448e24c125892c49624a1250928242248124891448a245120090048012111e88f847423a11d08e047023811b88dc46e12111a88d848623f119890847e23311f88fc46623b11f88cc47223f11988cc47223311488cc46612111808c448e241117891048222f09088b445c12111108b845223211588a845422a11288a445222811408a0436227113886044e22710b886044e2281130898242220111887443a21d0e0886843a121112086843821910c848442621510a08504281211070844420210108083c41e20f090882841420810408204102091038848418206090881440a204102081041a20b10084843f41ff361979c3fa5932c987f46ac2be0fe8a3cb261fa23b07643f43530ec87e83f41c60fd07e82441fa090871c3f231e14c07d43921c90fa04843921f4090871c3e81bc0f987cc3781f20f907043821f1147964c3e01210e307c03f01ef0f784843de1ef09007ec3dc1ed0f687b437e1c00f687a83d81ec0f587ac3d61be0f487a42421c50f40c082d61e709084983cc1210d987940461e30f201f43c41e10f087843c207d0f107803c01e00f0008c3b81de14c0a3c3b807d0ec076c3be1df0ec87643be1d90ec87643b22be04187641140810ec875c3ae1d702607543ae1d60eb07583a81d40ea074c3a61d30e784f03a61b70e487480ee1d90e884803ba1d003e87603a01db0e807403a01d00e8071839e1cf0e3071839e1ce0e7073839a1d60e684843f61cc0e087303921c90e507243e81c90e487243921c90e087243921c10e0872404613c0e487242421c90408484392286147871838c1d90e3071838c1c60e301e838c12103c87146182800e087c43821c10e607043821c90e087043821c10e086f03821c109087043821c10de87043821210e086f02421c10dd048438212109087042201100e0857c0fa1c10ac81f438230c14006f80f207d0df0a9c5001bc09007743781bc0ec86f00fa1c50de07043821bc08806f03781100da86f00ee13d0de06f02461bc090848437811008806f02421210dd84403681b903b848437028014006c82421b10d8809035e1b00d686b835c1ac0d606b03541ac0d606943581ac09086ac3561210d486a43501a80d4069834e1a701206a834a1a00d2869433a1a50d286903561a409086903480240d186843421a10d0865c33e19f012067433a19c0d1067033819c0ce066833619b09086783321910cb866431e1970cc865c3301980ca065c32e1210cb065831e1940cb064c3261930c906483240240ca06443221910c8857c3221910af857c3221210ca86402dc1900c8057c31c19009085b83201210b486400481940c7864431e18f0c7863c31e15f0af863c2421340c6849c25018c02606203141890c486240461850c2808c3061810c006003001870c305e822a1210bb05ec2fe1740b985cc2e60230ba85c82e21710b88c6c2dc16e0c805b82dc16e0b705b82be16e0b7057c2be16e0af05b42da1700b805a42b416f0b4808c2c816908a84842ce131038059c2cc1660b304502cc1660b285942ca12109085942a01500b080902dc15f0c7057c2be16e0af857c2be15f0af84842be15f0ac84842be121090857c38207d0af84840fa15f09b04d82bc13203785782ba15d0ae84402ae15d08805302ba15709085742ba06f0ae808c0fa15c0ad856c2b615a0ad056822014f0ad04bc0de1580ae85742ae1570ab855c2ae1210ab845424215708804842ae058087855822014d0aa844022015518005502a81680ac854c2ce1580a905882a215102605442a204c08a85400d00680a7053029814c0a6048429811009085301f61100a5845424214a088044029405b07f052824206d0a500900d814a090816829410208105242861470a3848428e147026050028a13a0a005000981400a004cc26613f08a848427a04c08a84e422a11509c04b822213709701a826e13209a84d424213509a84c8242135090848426610b08804cc04813e099045426413209081bc26411508a84c0098115098013022a12f090048425418c094049c24212109233b19d812147e23e02428e14708484b0c5860909614b0a1212c30a3c242585147848461a28f0908b0c51e1211550a3c24229e147848451e28f0908a0050012113f89fc24253113304842421f809087c038c1210e087042421e50d984842ba15d0908a4027812101204f024218d09a04843cc1260908484248121ba4048424346509084861e8121090b23c2421212c3048424255d0908484aa41210908c9024212118784842422aa090848450012109089f824212113e84842421c1090848437812109086e02421210af848424213209084842421210908454242121088848424207709084844fc120090844022012108584402420fb08804842be07d09087140f212108801bc24214a036848429405a09081302cc1200900480240120025848000011608d09ec232119468a34422a286465045422a88a08a95d0ae811514315c422a1152a8845451e28f08a822851e1151430a1822a27d13e845422a27808a85942ca1150ab855c22a13109d845426613308a8a3c24211513e848422a121090845726e11508ad19022a115879845422a88a08a845450c11508a8a0c22a11513c045422a26408a845426011508a845422a115024845422a10c086045409816208a098c2281141478a3c22227d13e8444b0c121088961424211116084842222be090844451e1210888a382421110b38484222121090844401c11108889f44fa1100de06f022015d0ab84402ba14c08805782681100ab848422014c0908440220121088044023c11013f84402201c10880440378110088055c2201100aa844022015408804402941100880484220110088044022004c088044008c11008801100ea11002081d422003c03a844007007508804840de11001201ac22005b0300440220020088013021e10f026013021c10e02584382b0134086045421810c0860430218158090842c266110085848422010b0248124214109084842408d765084041c20e107083041820c1050828414208104082040c2061030a4840820410008004081f80ff080814407610102880e820210208004002000fd08001640960fe02301181fc10107f83f029611007d84842200fb02603e81f40fa02583e809804c07c83e40960f902603b41e80f307983cc0980ed07903bc1de0ef02603b41dc0ec07603b01d40ea07503a41d20e9073839c1ce04c06c83940980d8072038c1c60e302603601c40e107083840980d807003741ba0dd06e03701b804c06c836c0980cc06d81301b00da06b835c1ae0d606b03581a80d406a034c1a60d306803401a00cf067833c0980c906501301800c8063031818c0c3061830c0980bd05f03ac1cc0bc07403981780d207302f01b20d205e031c1a40bc06283481780eb07302ec1740ba05d031419c0b5061033816a0b705c82d41b00d105a03541a20b406883441680cd06882d01880cd05a02d81880b405b030416804c05682c41600b0058013015a0b005782bc15e04c05982b01700ab05582dc1720aa04c82641540a605b02a40980ad05402a01500a805382bc14e09f053829c13e09f053813015a0a504f827c13e0a404d826c0980a004d026813409a03d826013009f04b825c12e09704b81e412e09703c81e412e04c03b825c09809204a8250128094049824c1260910480238122090046824411e08d1a10af811828f147823022a28f045076410208a04501e411404c03c82200b007604381d00ea08600c82141080820410208102081040806410007f00c81dc0fe07903c81f80fa07d03e81d80ec07d03e80640fa07c03e01f00e207503e014c0ea07c03e01300f809703c81e40f207903c81780e607901180600f202300501e40fa07603b01300ec07603901300ec04c02601d80ea07c03a81300ea07502301bc0ea04602601d410c07503a00640ee07302601cc0e607302681cc09804c03981f00ea07102601b80dc06e00c81b80d606b035813009806b02601300d206900c81a429c068034019c0ce067026019c0ce067026019c0c604c033811809806702201300ce03c026019c0aa015033813c02a06702601300cc06600c819808c046032807c03206502301180c8067033818c0ac056031803809206200601240c404902481840be060030011808c06003001800be079039817809604b02e803807e05c00600fc0b814a07f016c22006002d83f80960590ab043c0b008703b016009e01502b818c0ac05603380540aa01b00a815408804902a01f00ea05302300540a410101d814420203a028812009605000700ec0a000e01d01400ce015027815c02a04f027003409c8d14688130ae857402609dc51204c15d0a18098286143013050a28502605402a004c143045409828508a8130220110026043c21e04c07d03e809808803c81300ec07602601d40ea04c03981cc09806e03701300ce067026518c09804c8790130098c8c0260130a9604c026043809804c07c813009807602601300e604c02601a409804c033013009804c026013008c04c026011808c04c022011809803c02301300ba04b025812c09604b022811409604b01b012c096035025845422a04903581ac09254a02481240c20490248140096048088044008c07503781180ea04c023019c098046026013008c046026011801c04c02303f808c046032811808c06402301180c0046023013008c046023011808c00e02301180180460230118088046029005408c04600a8118096045022803801c045007003408a11003a81100ce04c0220150092044026011808800c026010c00c043021810aee204208801d408203f01f810008003f01f80f807c03e01f00e407c03d01e80f407a03701e84400ea03c033813007804c02300f003803c01e04400ea03800700c406803301980cc01c02e01800bc06402d01600b005802a01580a401c028013809c04e027012009804c0240120098042021013009404a0250a501b004811003580900f201801181e4014023012808804406500c807c02c01900f003803001e007002803c01900c807407803c00e015402a01b00d002003401d00c806403201900c805c02e01900c803c032019004806403001800c006002001800c805c02e00e007005c01c00800b807803201600a005002800c00a005002800e00a0048026013006004c026013007004c02601300900380220111458a2001c111088803808c04c007018809200e023011801c05c01f80380a003b007014007400e00f006001c011008803808a00e007005c01c00e007003801c045006803803c00a007005c01000e00680dc01a00d006803408604c006018809200c023011801805c01f8030028014006004c02600c00600380180060060030017770005802801400a005001c0140080040020010007004047450e006021810c00c00c006001800c0060030016ede00508e04600080040020010004002001000eedc00108d845c002001000800400176d000000291400000044b800000066e80000008d60000000aee0000000a2800000008d00002341160000000000000 else
    if i < 4096 then 0x494a41d25259e48624a124c9254928a351ea92514623d524a90848e24911e891c492247123891ea1feabd2397b0bd824729e94f448e67aa31491cb5dc6292394088c5247231518a48e4629a6e91c8c234dd238db069ba471af0d3748e34dda6e91c68db4dd238d306982471984d2c48e3485a4291c48e2e01238a9754ba47158ca9248e2a4152091c547aa3d238ac64c0a47129e94f48e247124691c48e247d23891c48f24737b891c48e6cd123891cba6a47123918a48e247231291c48e443123891c86c2471238e8348e2471b6091c48e34dd23891c69b2471238d3048e2471a5e91c48e2dbd23891c5b62471238ac648e247158091c48e2a5d23891c54b2471238a7548e247130691c48e253523891c491247123891e48e247123a91c48e247123891c484247123890548e247120691c48e23d123891c353a47123890848424711e890848e23d11e891c4a69aa1238a92352a470bdc5f648e17a4be491c3401a0123691b2cea46c00090d48ca3bd1de9182f497a522e8ef477a454b2659348aa42121090a484242121343dd57a4212119e148442eb3aa90869be6b1210908c9c2421a6f6a148453729b8908a6ed365210908a3824229e318a484462a3149088c246112110608c22420f0718448445f22f09088be45dd2107808b62420f01169484130e2d290869bc27d21059384b24229e2d374844629a6e9088c234dd21118369ba42215ad3748434dda6e90869bb4cd210d30699a421a60d3248434c1a62908856b4c1210d766982421a60d3048434bda5e908690b48d210d2169124233a6d214845ac9a4290885db485210d37690a421a42d21484346da42908690348121105368da420f06d1b4841da1a36908382b46d2106de68da421202d18484346da2a908665b32d210d6b663a421ad0cc448433119889086b3b30d210d376202420b26c3448416398609085492a49210a97546a420958a89484168d50c9082c72a1921058d5432421552a6c48429b14d89084c0260121091c4bf242121094948424b1258908495a4ad21091c495a42151092748434dd23890869b2471210d3548e242152c91c484261123890848e247121090848524236649084846791210908c9e24212114c648424228e0908484350521090869ba421210d354842421a42908484348121090868da421210cc2484242152e9084842a592109085492421210a8f484242151090848429b9210908536a42121098648424212a0908484251921090848e242121090a48424212109084842415210908481a421210902484242120290848423d121090847524212107054842420d3e90848417c12109082cf24212105934842420b1c90848416352109082c324212104ad48424208b2908484348120e90848424152108f4481a42121090248423d11e8908477a3d121059347a2420ace8f4484164d0c09082f81a8521069f2fb2420bdc5f64841678b3e908484167921059e2cf2420b2659e4841618b3c9082c9964d21059e55ea41d8e6907483aa2d20e907538241d20e945483a41d20e907483a1d120e9072cf241d20e593483a41c8c0907483a2fd17e9072cf17d920e9072cf241cb3c59e4839618b3c907483967520e8fe68ba4199809064832a2920c9064b8a41920c9064832418b3c906483164d20c906167a41920c59e2faa418b2659e4832418b3a906690b48520ad1b68da41523891c482a42121090568db46d208d1b68da40da26d13481a4212109034842421204d2a6982405a36d1b480b30d98690163831c5202c6c6362405882c42480a9b94dc90168da4212029744842405288908480a50d21090148424212028ef481a405210901480c1e60f08ff6b5b31d1fed6b48e23f8b3c59e47f0a611f28fd090a3e11f8c5c62ea3e8ae1bb347bd25a26c8f62c3339d1ec96a2f623d51e9bba47a23d365e8f46816a811e90dcd4ca3d11e9a9347a454b50e8f46816a1d1e88f4ce823d1a0595a47a23d32348f48a95c0d1e8d02b81a3d1a6f6a047a23d28de8f48a950b91e8d02a1723d1a6f3e247a1e022d28f438045a51e918a8a923d121b14c47a164e28c8f447a442d1e8d02869a3d2314d3747a34c1a668f48aab4851e8760690a3d0da6d2147a08d1a428f43afb4091e828f67fa3d050ccff47a164d9f88f4147b3e51e828f67ba3d051ecf647a34c12448f469824851e891c490a3d1a5e92047a24b12408f48c524711e918448e23d1a6e91c47a34d92388f448e24711e8d3748423d1a4290847a346d2108f44bd24211e891c48423d121090847a346d20a8f468da40d1e8908481a3d121090247a6a891e88f4d4fa3d11e9a9447a23d32b88f447a5c391e88f4b8423d11e965a47a23d29548f447a47891e88f48a923d11e914647a23d1a828f447a34dd1e88f469b23d11e8d2147a23d1a048f447a33fd1e88f467e23d11e898647a23d12388f447a24211e88f447a23d11e88f247a23d11d28f447a23a11e88f42f3a3d11e859347a23d0b0c8f447a0a691e88f414c23d11e828f47a23d050c8f447a23d11e68f4479a3cd1e829a477a3d05328ef47a0a3d1de8f414323bd1e85ec2f723d0b2659347a1618b268f42ba164d1e82982c9a3d053029847a0a185308f448da46d1e6907483a3cd2da8f3479a3d11e68f3479a3cd1e6592479a3cc5308f3479a3cd0be8f3479964d1e68f32c923ccb265924798a185308f343523c91e490648323c51e2592478c5762ba8ef69834c11ded13689a3bd50ad13477b4c12428ef694a4751de29848c23bd210908477b44d2068ef480a40d1de90847a23bd1e88f4477a4611de8ef477a3bd1de299477a3bc51e8ef4778a191de8ef14c164d1de28f2c9a3bc50c593477a45d2368ee483a3cd1dc8f3479a3b92008ee4771710bce8ee45c6edd1d8cabba623b1210908475b46d2108ea48424211d48ef477a3a9210908474a3d11e88e967fb3fd1d090848423a11e88f447423bd1de8e82f717d91d05e92f923a051e29847423985308e614c0a611c82982c9a38c51e8ef471161b5028e12c365651c2586c9aa384b0d700470961a8548e12c344d91c25868672384b0cce747096198b68e1690a4211c290848423852108f4470a3851c28e12ef23851c2121470a3842268e1470a570bbe8e12f097791c25862c32384b0a5de4701784b0a8e046fa37d1be11346fa37d1de8ef46f23851bc8de46f23791bc11546f237822a8db46f04551b48de4b1979d1bc1212c3237824258646e9618b0c8dc1478a3d1b112f89a2348ae9a7f4688a1b4f48d11435bf91a2286a13234450d0cb4688a198a68d147a23d11a28d1468a34422a8d146881311a28d114321a11a2286143234450c28646833e59f28cf67ca3bd19ea7e477a33c09857446795d0bb48ce0260a1919804c143232c50c286465045422a8c914169e118ee7465b231118894f46232d91888c4659a311188a7946223114cc8c4462298d1888c449e23111888c44622310ad88c446215b11808c41d51a991886883442310d0c4b0462175895e8c44ce25311869984a6230d32294b461a9791828c165b32c518094d484230123890846023111888c0658a301180a5f46023014bc8c0460250d1808c049b230118090846023011808c046016791808c02b623011808c045ea300ad88ad4600ea4bee8c045fa2fd17e8be45f22f94bea6e45ea6612988bd460251117a8c0485a2f526e8c045ea9fd4d28bc67fa3d117896747a22f124a8f445e24711e88bc47a23d11788bc47a22f11808c045e23011788bc45e22f117859345e22f0ace8bc45e22f11788ba45da2ed1728b945ca2e51616b0458a2c27e48b145842d91628b0638a2c543e9e3458a8793c68b14cca535162c1b458a2c51888b1458a2c51628b12da96f91625b42de22c4ad856c458a26f7648af52ba2b915c568b57a2b5124a5645695b12028ad48e231115aa5e45722b59628ad456b29515a8ad650a2b515ac9f456a2b58588ad456b06915a8ad52f22b515aa5b456a2b54b08ad456a95d15a8ad48422b515a8ad456a2b51248ad456a23115a8ad2b622b515a55d456a2b5124892456a2311248ad2aea24915a55d42722b4aae84e45696d4b7c8ad2ae957515a5572aea2b51228ab455a2411548aa832c18d152c9f456a2a52668ad454a4c915a8a94c8252914a9904612290ab28a34518a62d3e8a214c30791448f447a22891e88bc45122b515a8a247a22891448ad45122891448a245115a914c8a0477a2e913e8c0456a27d15a8a244fa28914489f477a27d13e8ac450a2791428a144f22a113c89e44dc3d513656244da26d8c4c9444ba25912c89661da2b51248ad456a24915a892449318992889145522a9120559480a23d15a8ad44622b512488c456a23111611508aa228092049444d18a8c2888d8cdd1510ec84442220d902882440a20110088063d21fd0f887f43fa1f0a7c87b43c94f50f487814c21d90ec28614321c5874c3a4381678aba86f2ae15710dcc5962ca1b453086c4360a610d686ca1dd0c10cfa9bb822198a74864432164d0c68632cf17d50c6119b4c21885305934300a3cb0c85e08921750b73d99ec216b30369442c0a3d1de8562b615b10a85282d1a14c242c0a428a1450a285102395d109e298295213451e8ef426212d09684b294212909404c600211d08e847423ce1e70c845c5162850888424212108b3c841421167907c83d41c20e507684041fa0e907083d41c20a906c835198a0d506a33141aa0cc440834419088105e831413a0a906082a41620b104e82a41520a105082940d20a905081741420a066882841420590348282cea0a104e333414209d05c823411979cd4682223c1a6904435834d2088b3c8174109678b3c82114c2091040820410208105a81e40f208904481d40ea08903a81c40ea07532694f40da3bd1de8193509a85030817413a05cb3c81740b917d02e8172cf167902e45f2cf205d03e81f40a96a0b5081547a23d102893b4a7a04d18894f409a9d1188813462231102659e462204cad88c44099a010248122b62031024811408a044b3c811408a30118081045e23d101e59345da03916294d40695b118880d406203101856c4062030aba66c406203101880b2ab955d0148a247a2024ace8bb40416791888072b6230100c2a02f62014b0c5934020a8053880440120090041fc4012008b3c7fb4011ffd0028013ff20010007fd3fe9ff4b3c7fd3fe8888ffa7fd3fe1ff0ff859e3fe1ff03f87fc3fe1fe0ff27f91109fe4ff21fc3fc9fe44427f83fc1678fe27f83fa9fdcfee7f43fb1fd8b3c7f33f98888fe67f33f91fc8fe459e3f91fc84427f23f907f0fe47f23f79fc0fe02223f81fc0b3c7ec3f71678f9c7ee2cf1fb4fda2223f69fb4b3c7ca3f59fa0fd07e83f39f9cfce7e63f31f98fc87e43f21f88fc47e23f01f80fc07df3ef9f7cfbc7de3ef1678fb27dd3ee1f70fb87da3ed1f68f767f03ec0888fe07d83eb1f60fb07b73ec1f610048023eb9f50faa7d53f99ff4fa67ed3fe9f4cfa67f33e99f28fb47d33e99f4cfa67b13e99f4cff87fc3e91f44fa27d12cf1f44fa27d03e81f40b3c7d03e81f3cf9e7cf2cf1f3cf9e59e3e41f30b3c7ac3e61678f967cb1111f28f947c93e49f24b3c7c93e48888f547c72cf1f18f8c7807151f14f7e7bf3df9ef8f7c7be2cf1ec4f7a59e3d51ef0f747ba3dd1ea8f747ba1111f34f6e7b53db9edcf207b73db9fe4ff27b63ed9fe0f6c59e3d61ed0b3c7913da1ec8f667b33d91ec8f6478f3d91ec8f627b13d89e38f627b13c31e4cf627863c71ec4fe47f23d81ebcf5e7af3d71eb8f5c59e3d71eb8f5a7ad3d69678f5a7ad2cf1e24f5259e3d41ea0ec0dff3d38888f0c7a62cf1e94f4b4d98fc9e922d2df53d23685bea7a43c037d0f491696d59e922d2d9c3d225d55e07a43c02bc0f487605781e90f42ac03d2368551e7a43c01c04f446d33809e88fa27c93d01ee4f927a03d79f24f407923e49e80f187af3d01dc0f507a03e81f40f3e7cf3e79e78f3679b3cd9e64f327993cb9e5cf2e7963cb1e58f287953ca9e4cf267933c31e38f262223d59e40f1c7903c81db4f207903b69dc8f2076e3c79e3cb3c78f3c79db4f1c78e2cf1e38f1c76d3c31e38ecc76d3c71678f1278d2cf1dbcf1a7703d41e30f1878c3c61dacf1878c3b59dd0f1859e3b81e30f5c7ae3c59eb4f5a78a2532b2cf127873c41e20f0c7863c30888ec87863549e14f0a59e3c29e14b3c76b3c29678f067842cf1da0f08d9a6fa9e0d574df53c1a421a60783484346cf06abe5781e0d574af03c1aae95807833c02b00f066915601e0d5749b03c19e0136078354325ccf067604b99e0ce007013c0964d21078055f1c0cf0078036c9e00efe77f3bf9aa4f0a77e3f29f00ef877a3bd1de8ef07783bc1de8eec7763ba9dd4eea2223c81dc8ecc76d3b91d98ecc7723b71db8edcd784bf1db44447863b69db4eda76d3b59db4eda7643b69db444476d3b69a84db476d3509aa4eda6a13509db4b3c7693b61a74eca76c3b81daced676b3b59dacec876b3b59a84ed676b2cf1daced66a13b21dacb3c6a93b59a78ec476a2cf1a8ced459e3b41da4d3a7613b49678d467693d19d9cece7673b39d9cb3c7673b39db4ecc7661111b64ecc1fd36c9d98ed87653b2964d2107602cf1a68ec058667f9d7cb3c7733af1a80ebc75e3af1d74eba59e3501d70b3c69d3ad9f8cf3875a3f09e70eb47c33ce1d68f8479c3ad1f04f3875a3e01e70eb479d3ce1d68f3879c3ad1df4f3475a3be1e68eb477b3cd1d68eb47983ad1d68ef875a3bc9deceb475a3bc9d68eb27793ad1d54eae75a3379ddceb266f3ac9d64cde7553ac999ceaa7592b615b0eb07563ab1d58ea87543aa15b1a267533379d54ea456c3339d44ea07503a8164ce9e7503a69d38e9c1793a71d38b267493a69d2ce9874c3a51d28e9459a3a51d282f274a3a5164ce8e7483a21d10e887433a19d0ce847423a11d00e8074039e9cf4e7a59339d1cf0e7673b39d8880e7473a0fb1ce8e7422039c9ce444073839c0880e4a73839b1cd8e6c73439a1cd0e667333999cc4e627313a71d38e605933951cbce9474a3971cb4e5a72d2301cb4e5a72c3961cb0e5672b3958cc0e5672b1979cace5672a3951ca8b3472a3950cb8e5472a10f1ca8e541f63951ca8e527293948a60e527292ce9ca0e506fd6fa1c94dfaaf03929b355e07253929c94e4a2203929c94b3a72439245a5bea7228a837d4e451696d59c899feaf039125a55e072237eabc0e446cd5781c884407223910880e0a72210f9c14e442983919c84e3e71f38f87d8e4c71d38e9c74e3471838c1c60e2c71638b1c54e2a71538a1c50e284603899c4ce247123890cbce247123889c44e2232e3889c44b2670a3881cb4e5a70f3941cb4e1e70f3969c3ce1e70f3879b88e1e70f1101c24e1e3203839c383b27073871c34e1a70d10f1c2ce1a1f63859c34e1870c3860cc0e1870c1979c30e183203831c303b27063861ca8e5470a3851ca8e145ee1c11c20e187063831c18e0c7064d437d4e0b1696d59c162d2d9c382c5a5a267054d42bc0e0a9675781c159feac0382a5a55807054b3ab00e0a6fd5601c14d9aac038291cd5807056d0a5f8e0a8264bf1c1504a97e38298512e670567fa5b8e0a90848e1c152109083828a18e0870437e9c04e046fd36b9c089506d73811298dae7021ed1838e04aba4fa1c015749b03801e013607004b9a5cce006d34b99c00b26908380164d20270055d1c0ce0070036c9c012ce6d63801b34da87004d81844e007003079c007b236b37f9c34e1a6fc37e1bf0df87273959bec3b26df37d9c44e226fa3959cacdf272a3951be0e5272937b870ce086f637a1bd0de86f13789bc4de06f03781c10e086ef37b1bd8dde6ef3779bbcdda6ed3769ba8dd46ea3749ba4dd26e83741ba0dce6e73738880dc46e43509b68dc697e2fb9b8ce1e70f3711b88dc46e23549b88dc46a13711b888be6e23711aa4d526e23509a84dc459e2fd1b88dc459e3711a58d4e6e12c99b78dc07123891b7ce1871236f9c18e246df3861c30dbe7063861b7cdca70c36f9b7ce186df36f9c18dbe6df36f9b7c3b26df36f91d951e6de23b25f8dbc4734bf1b788e297336f0b792e66de1101b88dbc21f36c9b784406d336f25ccbe66de11017c4dbc6d92f81b788ec59e36f1838b1a6de0e19b74dba09f36e9b7413e6d236e827cda46dc36d9b6cdb66d836c1b608be6d836c1678d406d81e19838db059e2cf1b6065a36e36c07f0d226d72ef8db8daa9084841b4cb3c908369964d2106d32c9a404da65934801b4c4406d33699b4cc1e6d310f9838da65932f99b4cb265f23698880be06d336997a0da65932cf1b4c8ec59e3698f086d66d11e10d5cda25df1b51b38ae82ef367250cbee6c93509a84d905c91751b1cb922e93639b18d8c6c63621b10d881fd2f39b0ce827323611cfce326c239f1c64d846eb3609b04d746c03601afcd7e6bf37d9b28d7c73e38c9af4e6a71935e9cf8e2e6bd39b9c5cd7a73238b9af4e3871735e9c6ce2e6bd38c9c5cd7a6f538b9af4de471735e9bb8e2e6bd3761bb8d7a6c23761af4d626ec35e99bcd626bd35e1af0d785931971ae45306cc35c1ae0d706b80e49b2cd6e6b735b9adc5306cc35b0a60d966b50e49b2cd6a6b23591ac8d606b03580a60d966ad0e49b2cd5a2984b01ab05306cb3561aacd546aa1461a64d5476b3b59aa4ed66a93549aa4d526a92301aa4d5245d3549aa4d306a13549a04d026a93549180d526a83541aa0d2e6a83541738d506a82ce1aa0d506953501aa0d5059e35419605a06a82c99a8cd4c6a622e1a98df66fb3529bccdf66a53529a94d4a3303529a94d3869c3528764d346a53499a4cd4a1d92cf1a94b3c33035296783fc6a53951c6cd4671e38d9a8c4447643508888db26a10fe9b64d4276b3509a84dc46a13509b20d426a13509a84d4269c3509a84b925f0350964cb3c6a12c9964cd4259e19a1a848be6d83501aa0d406a03501a80d405ff2ff9a80b265ce35017c0b3c6a02c99678d405862cf1a80d4059d350164cb266a02fb0b40d4069f3909a7cd3e69f34f9da8d3c69e3b49a74d3a69a34e9a74d2a69d34e99a8cfe69d2c9964cd3a6a13509a70d4a69c34e17105d069b2cf1a68d3459334d1a6843e5e334d1678b3c69a2381634d346a93509a60d3269834c1a60d306981461a60d301c234c1a60d2e69734b9a5cb2669714c164cd2e5f61661a5c53029834b9c80d2c6963681a58d2c29834b1a585305ed34b0a605306963541a80d2a29834a1a50d426a13499a84d306932e20b90d245c41701a48b0c8f43488a3d1e869114323d0d2228f4779a4451e5933488a18b266912c9964cd1e68e3471a3822668e3471a34d1a68d0899a34d1a57316d9a24b3c6a93441678d4c6883441a20d1066c3441a20b3c68834415b0d1068833619b0d1067933c9a1c4486a63431a20d0e6863431a18d0c59e2cf1a18ad859e3431a186686863420cc4d0c5d61989a18b3c33134319e059868637d9b28d0a6f13631a14d8c6c63429afcd8c6853429b18d0a6f03629a14d7c6c53429a14d8a6853429a14d0a71e38b9a10d626b334219bcd626842b619f0d0846022e1a1066045c3421a0cd066833439a00d006803401a00ba85d43400abcb2668033f917cd005d022f9a00b2659333f95b0ad867f35d9a08cfc56c2ea19f4b882e733e95b0cf867c22d8b38cf832d16619f0dde6c433d99eccf667b3551a60cf469834c19e8cf467a33d17306586792e48cb0cf267833c19e0ace56733c0a60b2867614c1644cec5932c999d4b6a5be33996d0b7867334299c4ce267033819c0cc26b13379974d6266f33399bccde65d33799bccdc66e33719b0cd866c2ae99b0cd85b52df19b0ad856c3359aa4cfe66a34e99fccd466a33519a8ace66a335197ccbe66a2b615b0cd46af33699a4d5c66c33499b0cd86692ab9574cd256c480999cad86673339574cce6672ab999ccce56c2d1999caba55d333955caba66732e1994cca65c32e1994aae56733299acccc6643341990cc85572ab99905308e83318a00ace663140155ccc666a32f997ccbe65f32f99a0cbc65e3329994cb865f32f9970cca65c32e197ccb865c32e1970cb866c330196c5008e832d197ccbe65a32f9970cb404c0261964d0a68532b95b0d0a6572b619a4cae6ef3621958d886c432b1af0d886563419b10cac59a3419958d3069832a95b0cd26542b615b0ca866e362194cad268332995a4cf66532b495a4ca655d32e9948aae65d3291574aba6522ab9574ca45572ab99445005573288484a6a6500cb193cc9e64d3269934c8064d3269930c9864c0b0192cc9459e324992432c64832417ecc9c6470b7191cc8e16e323991853063832118f4c7c63f30f18f4c7a0b231c98f066063b31d82c8c7263a32198e4c7264131c98e453063831c0658c8062c30498b0c5863c31e18acc5662b31598e8c7462a05918e4c5462a31518a815c63531418a0c506280b018d0c4c08931a1898c4c62631318e8c7462531518a8c4a626313188cc426213109864c4062030e9874c3e5f530f187832c61e30f17d0c3a61d2f597ecc3a61c30e1870b882f730d82d4c6a61a2f81868c341da30b9868b882f630d171030861a1511860c300b43191854b3c61530a8b3cc2a6150fb9838c2a5c417a18546a63573098cc8c306122e10bc4c203531aa9838b842f03070d4c5be60e2e10608c1c2c23069834b842ee30695c829060c303181cc1061c31b9814b842e03010484c166013009804c025ed2fe97f46605f72fd17a4bd25f92fb97dcbee5a82d417dd2f49072fb1678bea5f634b8b30bec59e2fa97d4b265f52fa851cbea5f52cf174cbea5862cf17d4b5a2cc2fa97ccbe65f32c997c0be02cf2f817c016a5f02f81a80b3c5f02c99634be01f623b17c03845ef2f7964cbdc5ee2f7164cbdc59214e17b85302982f7164c5905ec2f797bcbd45f92ff17a4d405ee2f497b8bdc5e9147964cbd22862c997a451e2e12f4976c58c5e9143164cbce2862c6979c51e2e02f387185c05e72e48b18bce28f0be979c5305c72f30500b225e62d416a0bc85852c29788bc02c32f10d485865e24709778bc28e02c29784b0c5862f01778b0c5df2ef9618bbc57215f1774bd22c62ed95d05745da1430a18bb21962fe175cad85d72eb98a4c085d63139810bac6243021758bac2cc2eb1760bb05d43401750ba81962fb974cb3c5f52e9964cba65d32b39678ba65612cf174cb3a2d02e997ccba45d22e517a4ba2a754841740c4e6042e80890b3c5d02c9964cba05862c31740ad856c2e817405985d014617a4b9e1c52f4973c3845e92e7a46cb9c5ce3439738b9c2982f597345302982e68a60b245cb35097c0b925c919617246942cc2e4979c58c5c92b30b14b905932c997191dc5e72e20a18a685c12b70504b8056c2b616fc8a856c2df959cace5bb3229910b7462230196e8c445d52dd0a00ace5b9140159cb701212ee16dcb6e5b72db9618b3c5ad1511674b5a12d2ce96b4b265952d59618b265a92d49648b5253a14e16a4b5e5b02d41a48b505a82f616a0b5057416316a0b2659e2d39618b3c5a72cf1678b494dca6e167a2d31af2cf53662d859e8b645b0b3cd1b6a2167ad64d212cf4fcda4259e85db484b3cd2169096791fcd0e2cf348521059e4a1a420b3c9084841678da69082cf23f91fc59e658a300b3ccaf46016791808c02cf167918059e656a2f8b3c59e3c11678d3a69d2cf1678d3459e2c69a68b3c8183401678dc45fa2cf1678b4c59e2cf1694b3c59e2d21678b3c5a32cf1678b4459e2cf1684b3c59e2d0167b79459e2cf6cacb3c59eba61678b3d4682cf1679a4259e2cf3480b3c59e6579678b3ccac2cf16798be59e2cf2420b3c59e4839678b3c8c02cf167904259e2cf1d70b3c59e2eb9678b3c5a72cf1678b4859e2cf1678b3c59e2c99678b3c5902cf1678b1a59e2cf1618b3c59e22c9678b3c1472cf1678b265932cf1618b0c59e2b615b0b3c6a119a1678d4a3302cf1a943fc59e2b31674b3a1c92ce967462a3152ce967452e59d0001658b362982ca96568e9b572c9c45768459365e6cd0b270b8cea964cb279ca2c9964f22e59383b63ccb26cf9c79164e2a51522c9c54e2a05932c9c40cb26cff6a2164d9fcd432c9b3e5a7c5938b4b484b26d1b68d964d80ed1b2c99d81a36593689b43cb2675f67f964cd9acff2c9964d956593610b070b2693449a164d1e891c2c9a3bd230593690a420b26c4c484164d2109082c988b5210593483a41cb26901481964d80e9012c9a4052025933802404b266d3480964c7b49012c98f0d202593cd5a3d0b273e247a164e13c8f42c9b0fd1e859348423d0b268f447a164c9708ef2c98f0d1de5931d7a3bcb268c0460164d2688bc2c9a2f1178593431a18cb26908430164cb1a6912c98a64d2259314c1a44b261fc348964cd6c67a2c999e8cf45932c999e8b266b433a964ccea6752c9964ccea5932f497e4b265f52fa964c6645f52c997bcbde5932f717b8b262992f3964c5305e72c99a80ba85932e9974cb265ca2e8964cb265cf2c99a80b9c5932d616b0b269082cf164d20e59e2c9a418b3c5934601678b266a02cf164cb3c59e2c9964cb3c59314c1678b27b2a2c9964f49e5932c9e738b26593c8c964cb2774b2c9964e2065932c9b07cb2659348a964cb269082c9964d1e85932c9a3bcb26593477164cb268b82c9964cd425932c999d4b265932f3964cb265c92c9964cb3c5932c9964cb265932c7164cb2658d2c9964cb0c5932c99164b2659314c964cb262982c9964c51e5932c98a34b26593143164cb261fd2c9964d1e65922c9964cb1a5931479618b26592164964cae82c62c994c85385930960a70b2659314c164c5302982c98a3c5305931430a60b2629837f16485306d02c921d8b2459234b1648b246772c91648b965922c91648b2459229b1648b242982c916483925922c90a605925922c90a60b2429814c164850c2982c91a50b225912c89644b222982c896442805912c88a605905912cf1678b2059e2cf163d1e88f42c723bd1de58e2c9964cb1c8fb48096351de8ef2c6964d17258d2c9964cb1a28c14c16345302982c59618b0c58a2c31618b125862c31620b0c5862c3a37b65a5866346a24b0c586d4216191c39cd2c3161b39258661f66b4b0c8e1c9a9618b0d8ef2c333b2e0058667650a8b0c8e1a1516191c31362c3161a2045866764338b0c8e18671618d9acff2c323d99ce586470b39cb0c586671961851ece32c31619954586470b16cb0c28f53e16192109082c31a451e858625423d0b0c4a647a16184588f42c3080d1e8586470a384b0c12146f1618b0c8dc2c30a3d1b85863471a38b0c2002f81618b0c5de2c31800b885866909678b0c9082cf161920c59e2c31678b3c586690964cb0c9082c996191e85932c31a5cb2658633c964cb0c59e2c99618b265932c364d8b0c586b839618b0d4342c3161a85a5862c344c8b0c5866761618b0cce32c316191e85862c32384b0c58646f1618b0c59e2c31618b265862c3161cb0c5862c31618b0c57a2c316185845862c30a3cb0c5860a19618b0c1212c3161822a5862c30454b065860908c94b0c2c1161961851e28f2c30a1851e5860908a3cb0c12109096182221212c316150d25852c91648b0a59e2c31614bc45852c29614b0a5851479614b0a585295961424228f2c2961451c5852b00a38b0a538147161451e28e2c29644b225840908a3cb06115147960c5502be2c1160cb065811478a3cb001151479600b0c5862bf9618b0c57e2c31618afa5862c315f0b0c5862bd9618b0c57a2c1960caf212109095e0ae99a82ba15d334a574143432cae828666995d050cc532ba0a1919a57414321a0ae88ce2ed15d11e85932ba23ccb265742f7164cae85ec2c995d0b265932ba164cb0c5742ba15d0ae82862ba15d022a5742ba0130ae85742d40b18ae859316315d00982bb2ba1768574574 else
    if i < 6144 then 0x6f036f5b7ae1f71036f1bbedbb6dda5d5b76dbb4c4aa65b76e1970836e9c20e106dd36e5b72db92fd36e5b726916d5b6e5a60d306dc9a41b70db834836a1b7076c6d5b6d9238d376db2611a6cdb654ab6d1b6891c6d9b6cdb64dbe6d934ddb7cdb26d936c9b64d376d936c9238db26d92a49b60db24c036c5b6297e6d8b6c4edadb16d8b6b1a6edb168da5f9b627726ddb6c0edadb06d834ddaf0db06d5b4ddb60d3769bb6c1238d376d84611a60db06d82a59b60dab54b36c2308a926d836c1524db06d825f9b60db04be36c1a366e26d82069b5edaf48e2471b5e91c6d736b94d69b76d6b3fd37adac535a5f5b58a6a4beb6b1b56dab6d5a379b56dab34536adb5694131b36ad2826366d53839c1cda946db6a1b5068a6d436a1a40da36d2b481a40da54ba368db469736d1b68d2e6d9e6d1b46da42da34843689b449086903688ed8dab6d0b46da42da168da5d1b426a96d536819749746cfa9ad35cd9e67525d1b3c5938b1b670af2da16ce3685b38d9c6ce3671b385936ce3670b26d986ce164d360d9c4a026b5b38940319b6712846166ce2500c66d9b65f259db2ccff6ca36512d0d946ca259db28d944b3b645b28cff6813651a02cfe6ca33fd2d0d944b5b655b26d024b4364d9fe9686c98a359fed904a0269db20940318b6412806316c78a617c8d8e672b3e1b1ace54b136359aa9626c6b350c5ed8d66a0be9b18d544ae36219d2d876c3a571b0ad876752575b0eceb4ae361d1c2ce96c233512b0d834678be5b06dd66bfb5fda94d4a6bf332da6ed7e6a52a81afc82b3b935f9bc6de36be35f1af8d7c68db46daf8cff67fb5e91e88f46bd2471a6ed783b6a5f9af0dab6d5b5d9c1ce0e6bab6a1b50d756b8b5c5ae2e026eab5c1c04d7e6b836edafcd706bf35f9ae0d7c6be35bdaf6d7b6b7332d996d6d6b5b5adad6da86d435a9aead756b535a9ad4d6a2cf3661ad2d696b4b5a4b3cd986b43595acad652cf3661ac6d656b0b585ac2d616b0b581ac0d6048e34edab48f3680b55851a8f46aaa3819d6d5366aa33daa4cd5467b54783dc1e6a55f42fa0d4a690dac9a95a24a8c352adb75186a55462a30d4aa8c4691a951a48d23529a94f856a53529aa0d4a8c5353da951a46a6b529a94d4d6a56feda94d4ada1b529a955186a5352a8e6d4a6a550e1a94d4a8d23529a9519b6a53529ed6d4a6a53da5a94d4a7513529a94e076a53529b82d4a6a535f9a94d4a6a7b529a94d4e6a53529a98d4a6a5352da94d4a6a53529a94d376a53529a68d4a6a534cda94d4a690b529a94cc46a5352953ed4a6a51dcda92d4a69bb4dda94d2169bb529a42d216a535f9540d4a890b521a90d356a43522246d476a3848631cd4600034f1a8ad1b68db51153881b6a22421210d4147a23d1a82576d55b4fd1de8ef69ed446a1cd39a88c66da7350e8cdb4e6a0f19b69cc692336d398cdc66da72d378cdb4e633718469cc62a308d3969bc611a72d218c234e5a6ed3769cb485a6ed39690b485a7291c48e34e521090869ccf36336d38907466da711a48cdb4e233719b69c34de336d388cdc65da711a48c234e231518469c34de308d3869bb4dda70d2169bb4e1a42d2169c2421210d3869be869a6f1a4cea34dda439d369ba3d33a2d3748466b1a6e8f4cd5b4dda6f95f69bdec2f60d37bd8deb5a6ed37ba934dda436b269ba3d2d62d374845a85a6e8f4b5034dea3151869bd446a22d379cad445a6f511a87b4dea1150469bc66ea08d376a55411a6e7a4a78b4dc9a34f169bc6927e8d37690cfcda6e9089f1b4dd1e93e269bd44634cd378d24699a6ed4a8d334de3491a569bb52a34ad37a8c4691a6f5118d234de7d91a469bc692348d376a54691a6e7a78d234de3471a369bd422336d378cdc66da6ed4a8cdb4dda6f19a69bd422332d37a844661a6f2118cc34dda9519869bc66e32ed376a5465da6f18a8c634dda6f18c69be7aa314d37b5dc629a6f1a48c534de31518a69bc626312d379cac611a6f18e8c234de15f18469b9e9e308d373c1c611a6e70a8c234de33718269bc612304d3769bc609a6f1848c0b4dda6f18169bb4de300d37484427da6e8f484f34ddd42ea169bba79d3cd373b7ba4da6ed37748b4dcdbce9069bb529b76d376db36d9a6ed376d834dda94d7e69bb4ddaf0d3769bb571a6edb06acb4de348d4a69bb529a94d3769bb529a6ed306a534dda6ed3a69bb4dda72d3769bb4e1a6fb4169bb4df43ed3769be585a6ed37ba934dda6f1ac69bb4de348d3769bc689a6ed378cdb4dda6f18a69bb4de312d3769bc611a6ed3788fb4dda6eea269bb4ddd3ed3769bba75a6ed3774cb4dda6ee9669bb4ddd2ad3769bb711a6ed376df34dda6edb669bb4ddb60d3769bb5e1a6ed376a534dda6ed3969bb4dda70d3769bb4dda6ed3769a34dda6ed3369bb4dda60d3769bb485a6ed3768db4dda6e91c69bb4dd210d3769ba3d1a6ed373d3b4dda6e78369bb4dce14d3769b9b79a6ed378c4b4d9a6ed3769b34dda6ed3469bb485a68d3769bb4cda6ed3769934ddd26d3069bb4c1a60d37690b485a6ed1b690b4dd210d2169bb32d996d374843101a6e97e54bb4dd52a98469ba49d258d3769ba471a6e91c48e34dd21091c69ba3d1238d374842421a6e8f448434dd1e88f469ba471de4d36871b4d9a6ce9769b34d9a6cd3669b2471a6cd3648434d9a6cd36697b4d9210d2069b3329994d3647a30fda6cd3648e34d91e891c69b34d9236d364c2246da6c8f447a34d920317669aba51a6ad356d734d5a6a91c69ab4d5210d3569aa3d1238d35690b485a691848c234cda6ed37699b485a42d3368db46da636d0a0f34c232719b69845f22f0d306a24381a60d306d5b4c2308d3769834dda6ed3068db4cda60908699b4c1b72d3069835d9a60d3069bb4c1a60d3069834c1a36d306982421a60d30535a5f1a60a9240db4c14d46df69834c0d4ad309e24611a5cd308c234b9a3717c69746062f4d2e8bd45e9a5cd1b68db4b92109086974756300d2d8cdc601a5b1848c034b61790bc696c611ab2d2d69bb565a5b12069bb4b5a60d37696b4b5a5ad2d68db46da5a90868db4b5210908696a4062ecd2c8913529a58d7d69834b1a34d2f6960485a4ad2b689b44da50d21690b489a43bcc690b48767cd21a6e6a61a4316cd4c3485a439e6690c6933a6d21690e4f5a42d21ba8b4869b9709690c5b2e12d218d25ac9a42722a78b486a314dc690a42299cd21690d1c9a431a49f9b4852111ed690d37a314d215604629a427a48c53484f0718a6909c16314d2111e4629a4318a8b63485a950e0690c66da9ed218cdb539a435186a53486a22d4a690c691a94d216a53529a431a469bb486314d37690b529a6ed2169bb4dda4318469a3485a6ed34690c611a66d21690b48da42908691b485210d22690eb2da42d21d63b485a43aa6690b48723cd21690de2da42d21aaeb485a434dc690b48699cd21690c6b1a42d218d23485a4318a690b4862d8d21690b529a42d2169bb485a42d22690b485a42d21690b455a42d214843485a425a4690b484b3cd21690964da42d212c33485a425a468db484b46d1b6909619a36d2147a3409a4290848434851e89086909679210d212c9a421a4259e2cf3484b0c59e690b481a40d204843481a409076903480b3cd20690241d2f4d206902421a409084843480ece908690348120ed20484241da4059e2cf348121b4d468f34d5a6ad1e690b485a3cd1068f3479a3c90768f1679a3ad1d68e3471a388fe68e3470b1ad1768e47e69c8d1b8fe538da371eea65346ece719268dc5f22f8d1b749c5f1a36e8f8be346d6d117c68dc5a62c6d1b8b1c58da36e8d8b1b46df86fc368dba2dd16d1b56336ada36abf6ce346e324d4b68d9679a88d1b8c234dda36d3769bb46e2f8d3368db4c1a66d1b69bb485a36d21690b46f3aad1b68dbf0da36d1b7dc346da36e8c68db46da6ed1b68db4c1a36d1b690b46da36d1b68db46cb20d1b68d9639a36d1b2c3346da36d1b68ab46d210d1568db3fda26d1b2c9a421a36586484346d1e890568da3d1206d1b484350da3459e6a1b468d42d1a68d34b5a32d19a6ad355a31451a28b4629ab16668c3461a42d1869ab479a30d1e68f3460b2690868c1635a1cd1769bb4dda2cd3769bb455a42d2168ab4dda6ed14690b485a26d3068db44da36d1b689b395a36d13477b44da268de4b7344d1de903689a378dacd139d3c211a2257268734451b8c4c6881619a12d0e2c9a421a1c576686b434b06d09685160d1f0d0a46433c5a10575ddb341cb2659368396191ded062c32379a0b49789bb410b0ccea68223d3540d0247a6a1da048f4a57b40a1bb15068123d229ad0269bb409a04d0268134092ced026810a61a04d02680b3fda04d934b434092d89676811678b3cd022c9964da04c6a67f34051e6967680a5b11e6d018be45f19ff1638b1b3fe2c715d67fc5422a0cff8a8452d9fe5936a233fc530d4467fb485a42cff745346d9fed1b689b3fd512d1367fb409a04cff74433fd9fed0267fb3fd9fecff67f8a3d9fecff14333fd9fe28f67cb3fc50ccf967f8a3d9eecff1eda5899fe3da4b133fc5348f467f8a611e8cff1e2a3bd9fe3c3477b3fd210d1a67f1a85a34cfe147b3dd9fad0067e33f19fecff67ca33d9f2cf9467b3e19f28cf67a33e519ebd967ca33d2c8cf9467a58d9f28de4b133e519e96267ca33d1decf946f1b3d9f28cf30833e519e5e967ca33cc20cf867e33f19ec56f679b3d4ade8e767a95c91cacf4147a3799e028f673b3bd9b313567744be268cee147b3a99dc8e1d42b3b0b0da81676161ae00cec2c350a99d8cec89eb3b1a42d216766d599d8cec67633b19d812167633b12b695f67623859d6ceb8b1c58d9d514b8a5b3aa296d90675458da36cea744b46d9d4b6668db3aa296cff6753a1d9fecea090a3859d490868d33a4d42d1a674b1a52b8ce909096199c85862c3338c51e28f670b3659cccd92ba69fd9b0d0268133619b0cd866c452e296cd768134099af14b67fb35d9aecd766bc51628acd58a2c50d9ab129894b355aa48cf66ab35119ecd446718299a88ce176b35050c2866688a0b4f0cd06eeb5f199ad7e69bb32d99ccce665c441996ccb7dbb32d996fb6665b32df6accb665b9e9996ccb6bc332d996d6d665b32da6eccb665b32d996ccb48424219971116643321ad6d6b663bed5996cc7665b32d98ecc7663b31e21acc966331b18d8cc5690b485988cc46623311210cc46622301988cc468db46d986cc4662330d986cc3661d3ea98ccc2a2a5141985450a283309a30d18661513e89ecc12bb6a5597ed1868c32f19f8cfc65e23185d8cb97263749970dbb6b832e1afcd7065c3599acccb865c3595970ca56b2b2e1952ca965c3285942cb86dcb5bd96f3ba9dc32da11f3b865b4eca762cb6847c21d96cccb843b2d9fb6fce65b4031eb8cb67e4bd7196ce857ae32d9cfcf5c65b332deb8cb67f7bac596cfef75832d9fc0eb065b3ad1d60cb67403ac196cfd2757b2d9f92e7e65b32d9cfccb67e839e996cfcd73d32d9f92e7a65b3f1dcf4cb67dcb9e996ceb273d32d9d04e7a65b39e9cf4cb669bb9e996cccb73d32d9cece7865b39c9ce8cb665b39d196ccb173a32d9162e7465b22c5cdccb6652b9a996c8b1734b2d9c98dd165b3889ba2cb66ec374596cd736e8b2d9b76d7065b3595acccb665c359596ce7565b32d994acb665b328596ccb6458b2d996cca5654b2d9162ca565b22b594acb6650b28596c8ad650b2d9d34e7d659ba11cfacb373eb9f5966cc773eb2cd98ee7a659b2bdce6cb36dcb5bd966d6b6b6b2cdbb6d6b659b6e5ad6cb36d5b5ad966d646b232cdac4d64659b2bdac8cb3663b335966cb3666b2cdb56cc7659b5d998ecb3698331d966cc7663b2cdce8cb6659b2d996ccb3659b2cd966c9f64fb2cd15ac9f659a2b918acb3456a2b5966d7966632c8b3d0776589679a26cb1690b311962cc466232c5210cc4658b4dd96ccb1658b2c596310765a32c1a42d21657b46d986caf661b30d95e908661b2bd96ccb1657b2c5962caf68db2bd95ed1b46032be20acb5657329594aca5652b2859430fc651b281962ca164fb295942c9f650b28593ec9f64fb27d96aca464f327d93ec9d65432a1932ca7653b261948ca464ab2a1946c9265232919225522a9323c22a1156470130098c8c0248125917743ba1322762b7416446c46e80c86d885cfd90bb0cb9f320f61773d6416c22e78c80d83dced8fec7e63f31f98fac7d63eb1e98f4c77d825cd98ed738b9b31da8bd73663b43a68b8c7663e43998ec87e63cb1db60773563adcdee6ac75a2edcd58eb0e8a2db1d58f70e563aa1f58f0c752cf31cd8e68d1633b1c8af0c6b6369618b0cc691430a198cd40287cb1922190f963244121f2c649fac2f98c90bf85f3191944ca26322261944c6448e22c58c8908456b18d1808ad631a2b515ac632cf317d8be286143316ae2570562cd1a1920c59a1cb2418b343264831661eec9062cb2b1920c5964e32418b2c90648316511ec9062c9541920c59632b1858b259e2aeb164ad855d62c9574abac592a722358adabad45b1544f027862a24718a2c5147a24718a2298489b140b06c4f627a1dd89cc4e2c9a42189886c625b12e7f13f8623b11588ac432cf242188059347a3100b268f461f8a60b26c3f850c28187a89462230f11248ad61dcf827c0c3812e30e586f69bb4cb0da13109761b096ed2cc33cc6e62d86459368db0c0b269086181679a26c2f484230185f06e61730b9858c2c615cebe746c2a659c2198553a5837b0aa0f506f61522b585ac2a456a2c58548ad456b0a91808c0614b01d820c282b9309d84e11346f30885310646103081840c202cf215d830c30834305cb2690160b3051828c1442ab04d824259608b0460b505a606c1660b2c0c614304180e593480b01e71b38d6020961806c022d527cd7fc91c5fcafe57ecbf85fbafd97ecbf6e6a73517eb81ac3eafd2a835e75f9c6d24c0bf227cafc17e25de5f7afbc6a0bef5f7afb57dabec6a538097d4be85f42f897d6be05f02f797bebdf493a4b17b8bdb5ed2f6851abda5ed35c9b00bd766234857aa5ae4bc2f5054696b5e98a610e6bd25e8af457a24fb5e8af449f4bd15e892b57a2bd15e82f417a04ac5e82f4179abcf5e7af3179cbce5e5af2d79691c5e5af2c9f6bcb5e593e9796bcb256af2d796bca5e52f29238bca5e512b1794bca5e8af45792bc75e4af25764bc95e4aeb1792bc927daf257924ad5e4af2578cbc85e412b1790bc85e1af1578abc25e22f11796bcb5e0af05796bc15ddaf2d782ba55e0af049f6bc15e0af01780bc048e2f017804ac5e02f00958bba5e02efd77ebbf48e2efd77ebbc5df2ef972cbbe5df12b577cbbe48e2ee97744ac5dbaee9772bb95dca471772bb95e8af4576cbcb5e5aed5768bb45da247175abb45e8af45764bb05d8aec5796bcb5d7aeb975cbae27daef9758baa5d62eb171cbac5d62f417a0bab5e42f41756bab5e42eac958bbd5d5aea5756bab5c6aead756ba65d42ea174eba75d3a47174eba75d32e9974c91c5d32e99794bca5d22f01794ba45dd2f29748ba45e02e9173cbae5d22e91748ba45cf2e91748b895d22e91706b895d22e8d746ba348e2e8d746ba25d12e89238ba25d112b1770ba15cf2e85742b785c6ae85238b9f5cfa47173cb9e2562e6d73cb9d5ceae75238b9d5cea471738b9c2562df573691c5cd2e69238b995cca47173eb985dfaee572ebad5dcae5d722bb95cbae4d72ab955c5ae9d728b8a5d32e4d706b895c912b1740b8d5c4ae3571ab735c6ae356e6b785c6ae29718b8c5bb2e2d71691c5c5ae2d714b8a5c52de9714b8a5baae29714b7a5bd2e296deb7a5c52e25712b895b9ae25712bb45d9ae21744ba25c32e3d744b865c32e8970cb775ce2e1970cb865c32dc170cb8648e2dc9708ba35d1ae0973aba35c12e1d746b825c12e41704b715c3ae09704b825c12a75702b8148e2e0570291c5b5adfd238b6b5bf2df16f8b7c5b8ae1d6f6b7a5bd2de96deb7a5bd2db56f4b7a48e2de96f4b6c5b9ade16eeb775bbadd56eab752562e0d6e6b735b9adcd6e0b735b9aa4d6e6b735b8adc56e2a9e5b8adc5528b715b8a4716e2b715b82dc16e0a935b82dc16deb985b7ae616deb6f5bd2dbd6deb6f5b7adbd238b6f5b7a471238b6f48e2db16d891c5b5adad6e2b6a5b512b5512b672562a256ceb655b2ad9476eb655b28ed96cab655b22d916c83b65b22d916beb635b1ad796c4b625aead856c2b605b02d808fab605b00d756c0b604842d656c03b75afad7c76cb5e5af0edd6bab5d5adad716b8b5a5ad2d69238b5a5ad12b16b4b5a23ead696b435d5ad2d696cab655ac2d916c8b575a9ad596ac47d5ab2d596aab5f5aaa42169eb535a72d756a4b505a82d409f2b4f5a792a169eb4f27cad3569ab4b5a5ad2d694b4a5a52d25692b495a42d21690b465a32d1968ab455a2ad0d686b435a12d09684b415a0ad0567eb3f59facf967cb3e59eacf567ab655b2acf16c0b6059dad696b4b3a59cace567291c598ace5670b3859c13dd65eb375982cc16604a8597acbd6c8b645972d516bcb2e5b02d8165ab325ab2cb5210b265962d696b4b2b5a8ad69656b2a5952ca9238b2a5952ca5652b2948e2ca5652b285942ca0d48b285942c9d64eb27351ac9964c4a65932c9964ab25592967964ab2540dac916486a95922c91646b235919e85f02b213d0bbe964278077d2c84f00ef5590ac85642b21351ac856424a6590ac84d52afe59053665fcb1f8b4cbf963f16992bac7e9b320e58fabb5deab1f55d3bd563e7a177aac7cf00ef558f9a8d63eb1f2532c7d63e780579ac78ec0af358f2c71638b1c37ebd91636b1958cac6562cb1658b2c51628b14589ac4d626b125892c49622b11588ad696b4b10587ac3d61e6a4584ac3d61cb0e5872c3561ab0d48e2c2161a4a65842c35236b065861a95614b0a584ac256126a4584ac25210b00583ac1960cb065692c1960cb3959b2c11606b035819a95606b035812c096046a45812c0894cb0158112995f2b022532be5600aff57fabfcb3caff57fa46d5fcafe354abf95fc81a57eabf5672b3657dace566aafb349abc95f516990a2be1b3f21457c346e41caf86f83e015f0da17c02be22a0f6457c26a1ec8af86d0bbe15f0d9a7622be22d2ec157c37c1d82af86d0bb055f0d9f760abe1b34ec157c346dd82af8577bb055f0abe760abe0f42ec157c33fdd70af84b3bae15f06fd75c2be0f00e0257c1d81c04af8540b7e55f06cd6fcabe15f0af857c1a8d5f0af82c32bdd5ee8f457aabd8f42af357a9e015e6af537eabcd5ea7a15622bd4dfaac457a9b35588af53c026c15ea7604d82bd4b3cafc57a1a9d5e6af348446115e116975c2bc22a0eb85783685d70af067fbae15e11696fcabc1b42df95782bb5bf2af055f37e55e0a816fcabc12eadf957825a5bf2af03d0b7e55e07806fcabc0ec0df957812995e0af03d0a6cd5de7804d9abbcda69b0577ac09604aeb2532c015d4aea5752ba961ab0d574abf960cae85692c195d0b23582ab9d652b225732ca1650ae557d2be95caae5572ab9561ab085722c85600ae458fac015c8af85802b91596b005722c9564aae322c2bdd5c432557bab895c4ae25712b895c4adf56fab7d5beadd56eab755b4ada56d2b655b2ad934c3a695b04a65662b515a4ad25692a855a4ad254bab495a481a5692b49542aa15692b455a2ad15502b455a291a568ab45540aa0568aa31540ad1545aa7d5a0908565ab3d606b035672b39606ace5672b3959cb0f587ab35612b09566ac09604acd572ab3559a5ea561ab34d30e9a5659a45b72acb2532b31596a99565ab2cd22ac356591e1586acb57fabfd594458564ab25238ac85644611b56ac768db6ad58cad25632b19238ac6563242158cac6354aa5d58c91c5492b192389815632b1558aac540d2b1558a91c54b2b1523891c562a471238ac448445f15809a875c2b012ceeb85603669bf2ac055d37e5580aba6d82b0150cdb05601a45b56ac048434dd5809086982b00d22ac356025d5584ac02532b05580acb5602b01238ac05601a8d580ac068db67157e7804d82af8f0070355f167957aabd2cf2af15785934d82aecb2663355d964e2c6aba2c9b67957459368daae8e0070355d2b8156eab748e2b1956aadb5592ac968eb15558ad1162aab15a02c55562b1a58aaac562eb15558ac5562aab156f2b79562adc56f2ac5550adc558aac1560ab04841a8d55eaad556aab48c0ab9555aaad556aab2302ae5554aa7553aa9d54aaa5552aa91548aa4553aa8d54659e55eaa8951aa97550aa81540aa04a42a8154091a5502a816e0a9d54eaa41520a9a354a06d534a8f547aa64d4681b54cab4952ea97550aa5d52ea9754baa5d51aa9754ba47152ea974842a5d52e908546aa5d1e890854baa48d4aa9740d2b1552c91c55a2a59540a9654b2a5952ca962fba61152c97e48e2a5923891c54b2421238a9647a247152c9084842a593085fe54b25d0beea9654aabd152aa9554aaa556e2a9454a12b16d2a93549aa4d526a8f549aa4d238a93549a421526a9327e2a4d5269085492a49210a895492a49032a925491a9552491c352aa49520a905482a1d520a90354a06d5204a8548aa3d51ea8f547aa1951ea8f4842a3d51e9085432a3cd4681b5479aa5032a8f3549a9551e918351aa3cbf06a3547aa3951aa8d546aa3551a456546aa355109085462bb9516a8b2cf2a2d51659e4bcaa2cb3c59e5459679514a8a67fb44d5125936ce2a18b0cd21543164da36a862c9b44d50c5936892a18b26974543164d2dea862c9a42150c5864842a191ded13542aa011e8a835412a0950428d5412a085328f45408a651dea812c9aa6d50069d5442a0119e8ef53f23d1500a7d34aaa014fa91c54ea9ed4f6a7b53da3114f6a7b46229e94f491c48e29e94ee6a653cac7562aa7753d29d54eaa7553aa9d52a295153aa4712a2a752e824214ea5f7371a9d54ea6a853aa3d11e8a7446223114e891b2ff29d155aa73539a9cd4e6a73538a9c54e259e48629bcb3c906537ab35564a6855baac94d0ab255929a155aab253429cd4f0a6853229e14d0a6453229a115c8c553422b515aa685a02b794ceb1a56f299d630ade533ac555bca675762b794ceae156f299d5b8ade533aacd5b8a675542b714ceaa656e299d596ab1533aaa1550a67533aa994cea5c553299d4b8a5c533a311188a6646223114caa73539a9914c8a735322a914c8a6453229914c8a5e531a98d162a625312ad94eca6148429c54c08c0538a9811808c053022b515aa602cf344d4ba9085362975180a6c52ea301180a5d456a3014ba56c460297515a8ad52ea96d4b6a5b52d29694b4a5852c2960ad8d1352b15b1508a5652c29614aca5852aa95521090852a23d11e8a5489135294a6d7d698294daeed30529a49d258a53887332d4a4d6c663a949ad6cc75292ab94e6a52539a9cd4a490848429491e88f45292b7d56ca515582ad94a28ef477a94551aa8d528293d49ca4e146a93949c8ae462a9354c8a7352623114e6a4c458a9654988ad459293115a8ad5262ad94eca4b55629c9496be15eb2929162a5952522b54b2a4a44c296549489252ca92915aa5652522b5162a4a456a2b5494892456a928530873524a919490a48523a91d48e45c523a91c76ca46523290d486a455212909488a43521a90c76ea435218ed9486a4352129094843b65212909480a40520a90d486a40520290d480a40520290145aa405200edd480a4051328cd480a4252128fd47ea3f51f8ed947ea3f1dba8f547a3b751da8ec76ea3a51d0edd472a39521a90d470470517a8dc6a0a2f51ba8cd46ca3651928d546aa3251928d145aa40519a899466a3351928c94643b651928c9460a3051828bd45ea2f51f291945ca2d516a8b541ea2d5168edd45aa2d5212909458a3f52128b1478a4251628b147ea2c512a8c9458a2c51628b076ca2c51628a5452a2b51428a1454a0b514a8a540aa135148ed9450a28513a89d44e470513a89c6a0a27513a47144aa251db289544a9d8518a89076ca245120ed9448a235102881440a47523a871458a3250da829450a1a5022849434a1d50ca865426a1750ba84942ca16507a8b542aa0e516285141ca0e507274941ca0e505a82d41aa09505283139ea0b505a7093b2a0a4e6a8254123b7504a8253829d85049a95410a08508281d40ea07503a81cbeea07503a81940ca062cd281940c5995032818b3ca035018ed9404a024c52845402334500a804b629fb4fd8cd14029fa477a7e53f25fd4fba7dcd4e9fb4fb0a3d3e29f11dba83d3da9a24f6a7b48e09fe4f611c13f09ec4f627b13d822c4fba7ac6a09fd4f507d93f89e94f427a13d028f4d3a79d3d49ea4f327a53d29e54e6a8253c49e14f0a784d449d54f09a893a89e04ef27793bc9c34eea7753b29dc4ee27613b69db4e0a7613b06a54eba75d3aa9d54eaa74d3a69d32fba74d3a69d24e927493089d24e90ed93a49d24e627313a29cd4e727413069cd4e68edd39a9cd4c127313989774c52731400a084e5a72d4109cb4e5a72d3966a54e5a72cbd49be4e527213909c84e3a71d38e6a24e3a71cd209bb4e397953769c7503a81d38c4784df27185c69bb4e30b8d3749c6190271538a3204e227112389c14e096c53829c1175a7053829cb4dfa6fd2826364dea5045fc9bd4de26f13789bb4dda6ec180a224dd02fd3ee9ba1ac26f93748ef4dea6e92389ba4dd23bd3749ba2fea6e93742eb4dd26e85c69ba4dd0b793609ba4a08e0d3748f331aa6e51e62fd4dc8ae93709b82e298d536c2864daa6d4d4e9c14d992e51de9b14a018cd3626cd36ca6c0e006114d823d13569ac47a25b5356940318a6a4bda9f24d417b53509a814c26a1350298318a6a051e9a74d3a3785e69a746f0bc134e8d14ab269533e9a04d0a80141099e4e9a74d33a9c54e2a67133899c4ce271138899b190271133699b4cda66d37a9bd4cd281d40e9994dc26e1330a06503265d36a9b54cb2500c2c9954e2271132899b4cda6513249924c9265932c990167a6bd31e9794c62630d4a9864c49a9505698947a23d130c6a94bf26152109084c2b6d9a6c9844c226113089834c2261121091c4c234d92369844c21aa13089742fba6113069834c1a47130698327e260d3063b64c1a60c5489834c1a47123898347a24713069cb4e5a6053129cb4c0a6053029814cd26013009e14f0a5fd3be9e14bfa71d3c097f4de27552fe9bb4e3a5fd2fe9c74bfa5fd37697f4bfa5fd2fe5ea4bf25f85bc9734bf2a5923897e2fd1a8d2fc6e32fba5f921097b4bd97d920e97a2cf25d92ec58648425d0b266164ba2504be097447797c12e89864b9a5cd2109434b9916cc2c97325c11d92e645b1b7a5cc8be9724b91678b3c9722cf25c52e28b62f825bd1bc36f4b7179d2d096d479a3cd2da96d2f725b5a049674b634051e696c1dc260d2d696b4b5a5ad1e496b4b58a312d696b47a97b12d496747a25a07688ef4b40b992ce9674b423d12ce3af477a59c5306104b38a605e496714c18392cc298178a59919e6104b2233cc1c964467979d2c88b42f3a59119e2f24b22378bce96346f0dad2c48ce3072584b8660e4b08a3cc1c9614670bc52c28b72ef257c2268e14af17792ba95d470977d2b88b4306a56851e28f4aba55118c9541dba62d2a68c44a9a54d18091c4a8242121095046223112a03b640da5412365fe4a8206c9609504c0a53d29e9444ba253923891c4a693f523894d27e247129a8c048425351e88f44a6a470d5094d477a3bd2964564ba2524b3c59e4a3a4212109462cf241d28a908484250cb3c9084a19b24bee9431d997c12861154aca4fd19c2dd49f23385b893e50fa79127a9be4c9a4ed37c94f49da4ed27693b49d24e9274a214f224e543e9e349ca8793c69394cca53527297e4a6a4e529a94d49ca66d2a4938460230126c2984b024d526a93549a8a612c0934 else
    if i < 8192 then 0x48447e647c59e8f6c8f4b3cfd791ec90a48523c91c48e2470a9c91748dd30f22d91b26264412354c3c88246b23491a48d24352339199c4655323291948ca46521991948ca45f22f917c8aa45522a48c48aa45491491548aa453229914a452453229913c89e44f1a4913c89e44f2259139c464cb226913489a44d222913489a3492269133aa244d2265bd489a44d1b48da489a3491b4913462a3692268c5469244d26493848924c12229112b564452224eb488a4449d3911488a443221910ca164d72209104882440a9c9104881313220910261a441220543483a440a8590fc87d50b20b90fc85a34921b7504866432d4a90cc865a9521890c36f66012176dec96242eb7492ac85e42f22490bc69244921790e487242f1a4975c859b7b2dd90b544642f2166dec85a42d21b8d2485a42b22390ac692447215a88d5e2429511a88c8522d351190a3a2aa1b2148b4cb7242915096b4851a9523090a544642f2146ddc85a4291a490a4851d1521490a36ee4292144e848524289c990a485241d1a490a4692337214550c84e426d4a909484a4d9221907c88644320f907c88641f19b910c83e50b2209074a0644120e92ec88241d20e9074839a3720e90733fe41d20e67e483a41ca89907483931320e907259e41d20e67fc7f241ca818fe483a4291a4907346dc0520e6ba27fe41c967906c8364d526a9064a1245920b53f482e416965905c82e313189904c62a40f2074e1c81e40eb6e925c819b6320690336c6401206902c81a40b2039034816315206902b6c640b205901c61240b1896db4816406db2902c629b6520569bc812409169bce480e3094ef901c6129d52038b4d38e40691c918480e9e3203901c816407203901c80e407184901c80d6d9203901c6123f92038c247e64071698fcc80e9e3184901c816309203901c61240718a8c2480e3091849019c2a309203382c58e4072056d9480e406db2901c629b652038c236c2406e936d8480db64db0901b6c1b612038c236b2406ebe6d5c80da6f20290134da40520269bc806403184bce47f22d379c8fe45a69c71fc68dd38e3f9184901c7f12111fc8fe346e3f31fc48447e63f91848c247f12111848fe45a62f91fc68dc5ea3f8d1b6fcc7f2308db08fe346e9c91f9477c7e63f2cff6fac7e59fe9f98fcb3f1bf31f767e2fba3ee9414fbc7dd2829f78fb47d5b4b1f56d1c7d23e8da38f847d23152058f9b68e3e71f38b5b6963e679090a47c96d92038f945b23e51f26d247ca3e4da48f747ca2d31698f91c162c71f269047c63e3169a6547b9a374ca8f7164e3dd1ee2d1c5a63dc5938b4c7b9a36d9c8f71679faf1ed2c9c5a63d85938b1c7b22a51508f545422a11ea8f3b65a3d51e56cb47aa2a51e98f4c5422a11e98a836423d2d018f447a1a0514f8f3361a3bf1df89e36223becbb8ef47797d2b798edab556f31db90fc87e3b5511a88c766a1d50e8ecc83e4431d78cdc8863af20e907475e41d1d78ebc75e3af1d793549aa3ad21f90fc7523b51da8ea475e3af1d28eb475a3a31d18e8c745a031518e436923dd1c16d245ae3825a3690c7013591518df26b229f1be680c54637b12b66bc6ef8a3c518da6976fe31b4bf8dfc6369a5da97c6d2fe352f8da5fc2a5f1b48da4cce3691b48dd46d23691b98da54623711b4a97c6da3691b48db46d386f1b48da6d623691b4bf8c6d23697e78da46d2b1b1b48da54be3691b4a9346d236947f8da46d28ad1b48da4c263691b497646d23692eb8da46d244d1b48da46de3691b48dac6d23691b48da46d23491b48da46763691b48c546d23691a48d246d23151a48da462a3151b48d9c6ce3671a28d9c6ce3431b28d90486a391b100046a23612218d7c6be4411af8d7b485a431ac68db46e357511a88c69a3495118d3462aa231a669bc62a34cd3769bc699a42d218d35446a231a5690b48634bc1ee0f469383fc198d246937ff1a48d26d523491a4d284692a5f9eb8d246d33d71a4690e7a2348d21ce9c6923498468d25936fcf1a43e2df423487c5be6c6909c77cd8d254bed7b1a4690daca3497e7a97c692a5f52f8d25462a5f1a48da5496349518a8d469234951a8d2352aa351a4d1254623496aba8c4692a5f5188d25462a311a49f6d446349396a88c690f595118d25446a1f1a48d2543e348d4aa87c692a2350e8d24692a1d1a48d4d4363491a4a22c6926c93648d246924291a438548523491d98ecc692a5f1b48d246d23691a48d246d234918a8da46923491a78d2352a34f1a48d2469a3491a48d2c6937ff1a48d26d523491a4d2bc6923495398d24692a5f1a48d254623491a4a88c69234947d8d246925c91a48d24b763491a496e46923492308d246924331a48d2485e3491a490ac6923491d98d246923691a48d246963491a48d2469234919d8d246923371a48d2462a3491a48c24692348d4a8d24691a6f1a48d234863491a458046923487a78d24690e151a48d2469233f1a48c5467e3491a48cf469234919c8d2462a3151a469bc62a3491248924691a94d4d8d23529a951a469bb52a348d216a54691a6ed378d23485a6f1a4690b486348d026814691a9532b8d1d14a3471a3971468e346d216a5468e3491a48d14b7e3451a2909468a344d216a5468a3431a18d0dbbaa4119ba84541633719ba82466e4432218cdc97644119b910488233720e910466e3372208cdc69234919b8c24676336d378cec66e41f19b8cdc83a33719b8ebc66e3371c48cdc66e33719b8cdb52a33719b69bc66e336d378c2466da88e9d8cdd446a231988d2544633119ba88c662a2350e8cc5446a111988d2542233119ba8446623095088cc543aa0f1988c2466e3311848c24661a6f1848cc34dda6f198690b486331511a86c65ea231c58cbc69238b1978cdc71632f1848e2465e3b119b8cbc6923371978c2461232f1838cd465aa035018cac682341194b70547a32717c8be4641a36d1b8c85cc2e5518fa7d53ea31f4ee8c24639a6f1848c7462b7c918a8c56d463157b0d54c62a9e9aa98c5462b44118aa97e7aa3151b4cf54629a439e88c5340b3c718a47a678e31518acb1c628e717cd8c55fc6f6118a3e25eb631518abd14629a6f7a28c5462aeab18a8da5aee3148f4b5d4629a6f5648c55ecaa3118a57c5462314725a8c462aa5f4f48c554629e918a3d253d2314246a7a462aa5f1b48c546d236918aa97c6923155188d2462a3691a48c5469234918a8c54692314d4a8cec62a31518d8c5462a31918a69bc632314d378c5c62b7c918a8c56bb231518ad73c62a315ace8c5462b28118a8c560fa31518abd1462a31571d8c5462aa7318a8c554be31518aa7a462a3152308c5462a36918a8c5469231518a8c5462a3151888c5462a2f918a8c534de31518a5b7c62a31491c8c546292391898c5480e30918a8c2461231518a8bf4629a4316c8c5340a2a518a47a454a3152056d9462a406db28c53529a9f18a69bb4de314d2169bc629238d378c52421a6f18a48e24723148f448e462a3131898c4b4de31318969b46263128f48a8c625a6cdb68c4c625a6f18969bb4de312d3769b462523891c8c4c6223111888d1461e30f1878c3c61d2391868c32436f511858bb461630b6cebdf46129e379e8c24932f39184befd49a309685a904612b275208c25602a41184abfd47e309508a84461241d5088c253c69e3184a78d3ae3094eba75c6124074eb8c246129d71848be53ae309172a75c611d774eb8c2480e9d5184901d392309173a7246122e54e48c23afa9c718492ec88230917b9004611b592008c236b23ff1845b747f63089c08fe461137b1fc8c22dba3f518448e46be308d4a8cec61234918a8c2462a315184cf6c6123093c98c246124071848c247f23091848e1c6123091a48c246123371848c2462a3091848c2461230917c8c24611d711848c236ae3091848c245f6308d378bec61121117c8c242be18f1848c2420e30917c749c612308db28c247f1b61184563b6ae3091846984611b60d308c23a4d5251846d82a4a30891c8d7460e3351838c1c6263071838c1c60e306a928c1c60e32f1818c0d41ea0f18048445f23009018bb45fe3491848be462a30917c8c246122f917c8be45f1a3717c8be33fe2f917c477c5f22f88ef8bd45f19ff1748be33fe2e717c67e45ba2f8cff6d5c5f19feda78be33fdb4d17c68db4ce2f8a814dbc5f2ce13d08bd48aa43d17a90f487a2f4cf98be45ea32f17a8bd46062f517a67e45c62f48de7e345e91bcfc58bd23797f917a67e2f9e2f49414dd45e92829ba8bca504c6d17990ec8762ee8de5f3c5de30b17f8bb23722bd17546f45ce2e88de86245d11ded268b822d62db16f690eb262d8d21bc8c5b354d4d98b650fa9b316ca1ed3662d916ca6cc5b287b4d88b634869ad16c8b647ce2d916c8f945b234916c8b645a62d316c690b4862d8d206d2c5ae40779c8b4c7f2f39169a0dd4222d33cda8445a68374ff8b4d3ae9d716996ad3ae2d32d4a75c5a63f94eb8b4cf269c7169901d38e2d31fca71c5a69b34d98b4d3669a71698b4d34e2d3163a69c5a62c74cb8b4c5769971698add32e2d31eea6545a52111af8b4967a35f169be246922d31fc8c245a5ecb1848b4bae63091698fe45f22d2d588b5c5a755f1698b4ea962d31698f9c5a62d31f28b4c5a62d91698b4c5a62d31698b1c5a62d31628b4c5a62b71698b4b67a2d31696ce45a62d2d1b8b4c5a53651698b4a5d22d31696ac45a22d31638b1c5a5a371638b4b44e2c716968dba362d316374545a5d72dab8b49e91b39169382b6722d2da2690c5a4e0ad1b8b49691a37169829b44e2d2705689c5a47b6d138b48f69a27169544c5a22d14d6a6b459a9ab16c8b334622d51668b3459a2cc8f4690c598b46d188b245a62c716368dc58e2c6cff8b1c58d9d51638b1b35e2c71632c9c58e2c6cea8b1458d9d51608b1b3fe2bb16367545762c6cff8ae458d9d515c8b1a3862b916346f45722c6cd78adc58d9d4fc28b1b3a9b3d16367536722c6cea68dc58d1bcd138b1b3a936316367525d22c6cfc8ad45859d4fc18b0b3a1f83161467bf062c2ce77e045859d4d978b0b3a1b2f161673b65e2c2cfc688c58519ed118b0b39da21161673afee2c2ce75f2c5852809ad8b0964da271602c9b42e2c09404d6c5812806338b023d1a4315f2c734622be8ef8aec5751ded988aea33da2715d467b4322ba8de685c5751bd07d8ae160e2b715b477c55a2b28f4690c5619c54be8aba3d1a43156a60d3322aa8f4690c554b0cce78aa44be91d153a4c44e62a6586675454e2a5ac38a9454a9691528a852d22a5150a58c54b6e71528a9462a2a51528a9454a2a4d926cb4549a031518a8c53d9fd1518a86a862a14eba75c5429d34eb8a8534e9a7150a66d34e2a14b4a5a45429694b18a845429631508a5d2c62a0cf9a56c5422a14058a852d23d5150a75c6122a13c98c245423f91848a83ae2309150a69c5a62a14cd8b4c5425a71698a84b4a2d31508f745a62a0f638b4c541d6f1698a850122a51508a8454a2a191b8a845423d51508a847a62a11508a845422a114f8a845419ff1508a825a22a11508a8453e2a092f8a7c5419ff14b8a833e62971508a8452a2a0cff743c5419fed948a8453da071508a7340e2a0d57681c541570d028a80f6d9f315069bc60e29e76d8c1c53e1bb14f8a7b40a29f14f67fc53e29ea818a7c53e29ecff8a7d32e99714b89cd29a296cea8a5c52d9af14b8a5b3aa29514b66bc50a296cea6c8c52d9d4d908a5b35db1914b6ceb46e296cea67fc52d9aecff8a5b3a935514b65d26aa296cea4d4c52919efbd8a4a33d9e9149467afea2928cf5ecc5252809a78a4a50134f1484a018c62908cf5f1c51d19ebd88a38a691df146899d2b228b129a50c5159ab1458a2b35628714566ac50a28acd58a0c5159ab1408a2b355b1914566ab62e28acd56c545159aad898a2b35534f14566aa69a28acd531845159ca6308a23354c6114467298be2888cf5ecc50d19e9628a1b33e93d13f669527627f16c8b644fa27d13e89f44f627b13e89ee46227b4d3a69c4f62d916c89ec7ba2d313d89ec4f627acea6c3c4f6276ced89eb1d19db13d49733b627b4cba65c4e69974ca89cd2b695b139a56d2b2273494a4a44e695b1e389cb675a371394d533fe2731bc67544e4b0c586899338b73d13146944d225f12c89644b62a5152896454a2a112c89644b2258cd7c1b44ae95b4ac895d21e90f12ba43d2162571528a844ae376cd7895b35934912a66b268e255129cb844a625383a894b35706f12966add9a252cd5addc4a59ab483894b35690512966ad206252cd594a44a59ab246894b3563b912966ac4a6252cd5893c4a59ab126894b355c4b12966ab79a252cd56f2c4a59aad82894b355b0312966aa7be252cd54f744a59a862e894333f465125667e51624b3629b144923a71d3892466e3371228e9448a2451848c244811ded2688f6ffaeb111dbe0dd6223b50cbac44763454d588eb4de2d511d8b3459a23ad21690c475a3cd1e88e5ed6eaf11b68c3462236cdcddac4699b7ba088cb36b74911866cee8e22ecd9bb9445d9b349088bb46da3711466a18ba226cd4316c44e6eb2f58894c9e5eb11297b4bd62252cd966c44a2152cc8894a4647511294748ea22523b91d444a3a11d0889442a39f1129b4cb3e2212d1967c44259d2cf888469259f1108914b3e22136896744425972cb8884b2a5971108874b2e22129091cc4423b31d3888474a3a7110907474a2211ce8e7444239b1ce888483a2451108cdc48a2211228914442221110888441a2211108d2444a21f1a4887c43e22110e8874406203101880440220110887ec3f61f90fa87c045422b0f302601321e50ef877c3ba1db0ed87643ae1d70eb87543aa1d50e7873c3912390e3871b1ba5930e262ec37a1c25862c3436d2390d886c21ca1a50d72c1960e1a85862c3434450c28686822561b30cd449b24e198d3786543291df0c7864a421a610c648434c218b0ab8564309210d2185ea3d11e90bd2cf2422176908ceac2ea2ff16485cc41620b0b7b6043e616b40f87cc2d62190f985aa2619450b514c314a1656a8b5242c6d493ee858960215d0b08c2431e15e90869842b61850ac855c2ad89b0ab147c2a615428f624c29e14d0a48520a311d10a22c9a3d213c29847a427988d0a384e8a1850d09c296da6a13628f2c34256129092849164e2c70912c8346e12229a67b424211f08e8470a359ed08d845c22e115089844c226ccf3b8842ceea10f085845c21e10b65d9d6c2091bd082841420a0f707b2c9e3ce0ed08783ac1d20ff3a4839c14a0d30728384e7a0e305f838c1c4b2716383822c585b06db294e720d65209cd41a8a4306a8350a3d849067835419a0cc59e60cc1862d3081830414984d06082ec1760bac1582e416ca4705a82d0a620b305908ab03a0b1644b21c15cae457282b45a5a27053829303e0a58abc54c141254df282716c9be504e3d0c11608c780821c110f430418211e0207f0403d0c0f607c78081dc0f0f4303981d37c209b0396d0c0e207103781bc0de06d03681b1e860990353d0c12a06b03481a40d2067033819c0ca06503281840c206102f817c0be05d02e81740b605b02d81640b2058df0824c0acf0102a8149bf60550296d0c0a605278081440a4dfb028814b68604f0296cd409e04e9a8813c09e041020810407603b01d80e4072039cd4e6a406b03587d80cc12e09701880c4062031025814c05e02f01780bc12202d01680b405a02d01480a4051b3501480a26a20290142d23f0e0225907e1c044b1cfc38089691a43011813406202101880c404204b017807c05e02f00f80bc03e01f01680b403a08f00e807403a01d00e80a405201b023806c03602900d806c03601b00d2d23f0a0145a4690c028b48d1b8051641f870092c73f0e0125907e14024b20d218049639a430092c8346e013008804401cf010008009bf60010017ffbffdffe7607ffbffcd9afff7ff9e01ffaffe37ebff5ffc7607fe3ff0d9affc7fe0f09ff8ffc3c03fe9ff66fd7fd3fedff2ff97fcbfe1ff0ff87fbbfddfeeff67fb3fd8f4304a7fa9e86050ff57fa3fd1fe8ff37f9bfcdfe4ff27f93fc1fe0ff07f73fb9fdc7808143fb1be10277f6368604efec3c03fb5fd87807f53fb12cefeb7f59b35fd6feb4b3bfa1fd67607f43fad3510277f4b465fd0fe84b3bfa1fd0fe67f33f98dfb0157f29bf6026fe57f23f91fc8fe17f0bf84ec0fdd7eea59dfb6fdd6cd4051fb89a88093f71fb6fdb7edb465fb6fdb366bf6dfb63c27edbf6d2cefd97ed9b35fb2fdb1e13f65fb6fe77ef3f55fbcfde7eabf75fbafd47ea3f51fa901480a3f4dfb8fdc7e9bf4dfa6fd37edbf6dfa4fd27e93f4a024fd17e8bf41fa0fd07e93f49f9d00d806bf29fa6fd37e53f29f94fca7e4bf25f9300b7e43f21f90fc87e43f1df8efc77e23f11f86fc47e1bf0df86fc37e19639f86fc32c6bf0df865797e1bf0cb48d217e19691a36fc37e23f0df84fc37e1bf08b20fc27e11641a36fc214d3409f7e28d6813efc534d027df0a699fefbe14d23d1f7d0088043ef1f9efcf7de3ef1f78fbc803c01df76fce7e73eedf78fbc7ddbeedf76fbb7de3ee9f74fcd7dcbee5f76fb97dcbee5f72fb92c73f09f710048023eddf98fcc7dbc009f6afb47e5bed5f68fb37d9becdf54fb37d99dbdf66fb37d93ec9f6476f7d93ec9f5efb17d8beb9f60fb07d6beb5f5afa77d6beb5f40fad7d6b529f5afad3b7beb5f5afa07d3beb4edefa77d6beb1f58fac6a53eb1f5876f7d63eb1f56fab7d5b529f56fab7d43ea9f54f8d7d53ea8edefaa7d53ec9f64fa97d3be9df4ef897d3be9da94fa77d39dbdf40fa77d63eb1f4cfa57d2be95a94fa57d2be91f48fa46a53e91f48fa07d1be8cedefa37d1bdc9f1afa36a53e85f42d4a7d03e80edef9b7d03e7df3ef9f6a53e7df3e7a17cd3e71a94f9b7cdb529f0ef9b3b7be09f36d4a7ccbe64f00f977cc3529f42f966a53e59f2c7a1795be595daefb7cb1e85df6f966a53e51f28d4a7c13e50f00f927c9be41f22f917c7be3df1ef877c7be3df0ef897c79dbdf44f8d7c4be35f1af6e7b93e35f16f8c7c63dcdee6f8a7b5bdcdf14f897c4be25edcf897c4bda9edcf897c43e21f10d4a7c3be1df56f9f7c33e95f3ef867c73e7df0cf887cfbe19ee0f9f7c33db1f10f867c33e19f0ceaa7c33e19a94f857c2b529ed0f843b7bd95f08d4a7c1be0da94f827c13e91f3cf7d80e3de9ef501b7bcbde79a9cd47bc73539a8f77c0d61f5eed541af3bdd5ee8f747ba3dcdee6f737b53db9ee4f6f7b7bdbdd44ea27b79dbdf0ef6e7b73db9edcf6c7b73db9d44f6e7b73a89d54f6e74cba89edcd4a7b7bdb5ed8f6c7b63a89ed8f6c7b5be59ed6f967b5bdadee6f6b7b5bdaded6f6b6a53daded6d4a6a53dada94f697b4b529ed0f686a53a75ed076f7453d9a00cf5f7afc015ebcf5e7ad3d69eb4f597acbd65eb0f587ac16798def552cf3179ea8f537a9bd4de76f537a99dc9ea6f537a93d49ea47717a93d49ea2f517a88f35ea2f517a83d41ea06e47a83d41e9af4f7a7bd31e9cf4e7a5bd2de96d4a7a5bd2cdc8f4b7a58f35e96f4b7a53d29e94d4a7a53d28edef4a7a51b91e94f4a3b03d25e927727a43d21ea4f527a3bd45ea2f467a23d19e8cf177a33d1879af467a33d41ea0f457a13d0de86f4b7a5bd05e82f4b7a0bcdde96f41786bd05e826e47a0bd05e94f4a7a03529e80f4079fbcfde7ed4a79fbcfde7cf3e79f3529e7cf3e79ebcf5e7ad4a79ebcf5e78f3c79e2a65e78f3c3b03cf1e78f3779d3ce9db6f3a79d1b91e74f3a3b93ce5e72d4a79b3cd8dc8f3679b2639e6af356a53cd1e68d4a799bccde64f327991d81e64f326a53c0de626e4781bcc57baf027983525e5ef2f6a43cbde5e98d797bcbcf00f2d7979bf5e5af2f6a53cb5e5af2c7963cb0ec0f2c7961e85df6f2a55d3be1e5491c7973ca5238f287943c9de4ef277933c99e4caed97f3c94f43028792bc91e48f24791bc8de46f227913c89e42f21790bc81e40f207a53d29e3ef1e78f3c7931af1478f3c75e3af1d6a53c4de3aa99789bc74ec0f1378ea635e14f1c78dbc6de36a9a783bc6de30f1978c3c11e30f1878b3c59e2cf0378b3c59e14f1e78a3c4de26f137653b75e246e479d3c45e1af11788bb59e22f117873c3de1ef0c7863c31daaf0c7863b21db4f0c7643b55e18f0a7853c29db2f0a7853b4de14f0a4c6bc29e14ed976cbc29e10f087843c1de0ef0754d3c1de0ef067833c19e0af05782a471e0af056a53b41e06d4a780bc05538eff77fbbf9dfcefe54d3bf9dfd4d997f3bf62d32fe77eb6865fcefd746c95ddfaaed92bbbf557525777e9e86050efd3c040a1dfadf0813bbf5b4302777e9e01fd4efd3c03dfddfa78077abbf5a94ec777e3529d88efb3723b11df67a177c3be8f00ef877d1bf5df0efa3d0bb11df46fd7623be9a94ef977cb529df0ef854e3bdddeea9a77b3bda2d32fe77ac5a64aeef53c03bc5de6aed6febbccf42dfd779bb51da8eef79a3c25ddcf3d799bbb5e64f067763cb1e0ceec77ebc19dd8f3f7983bade2af30775bc2de60eeb7683c01dd4ea77803ba91e8ef47749a61de8ee9772bb95dcafdf7723b91dc8ee47723b8ddc6ee3e6a7351dc4ee1770bb85238ed8770c6d24c0ee048e3af5dbeedd76f3b75db8edc76e1b91e20eda76d3b69db4ec876d3b69db2ed976cbb39a94ed7766b529daeed576abb55da0ed576aba79daaed53723b55daae9e753bb55d2aea776aba55d3ced5769bb4dda6ea9769bb4da90ed3769baa5d52ed374c3aa5da6e977543b49da0ed07683b39d9cece78ebc69d98f1a7833b3150cec27663529d44ec76a53a85d8cec5768bb15d3eed1762bb15d8aec56a53b15d8ae9e7683b11a94ec47622a7dd88ec46a53a6dd88d4a6a53b11538ec3761bc6dd9cec2783bb39d84ece7673b09d84ece7613a75d9cec28b4cb71d82da192bbb05d15214760b68604eec16cd4051d831697b3bb05b34f67760b67dd82ec1782bc15d808f475fbafcd30ebf75fc6129c6ebe69bba4dd7c76f7453afa406dab75f3af9a6eebe48e3af5d7ad376d83af1a6ee9075d9b91d20ebb48e3bc1d7491c75d3aea2d2dab75ca422308eb874ebb3dd6ce9d7673ad9dc2ecb75abafdd7eeb534c3afdd6aeb575abad5d60eb07583ab5d5aead7563ab1d5891c75ebaaded8eaa7553b51d54eaa7553aa9d54e997513aa9d52ea9754ba9dd4eea774aba79d4e76f7b43a89ed0ea27513aa9d44ea27513a89d44e9d7513a89d32ea27513525d44ea269bba89d449867513a89a6ee9975136ddb6eea26a53529d44d376a53a89a6ed3775136ed540ea2754ba85d42ea1750ba85310ea1750a619b80ea174e3529d42d216a53a85a6ed37750ba81e52ea07503a81d40d4a74fba7da6ee9f74fb4ddd2ce9f7623a79d3ce9e74f3a79d36e9e74f34ddd3ce9e3723a79d3cd3774aba79d36d4a74f34dda94e9e690b4ddd3d2209103a7641d22074ec66e388e9d8c246bdd3ad4a8cdba75d84e9d74eba75d3ae9d6a53a75d3ad3774eba75534e9d74ebad5d34e9a74d3a69d34ea274cba65e50e9774ba471d2ee9748e2471d2ee9f74b3a59238e9474a346e2f8e9374cba65d26e9d749ba4da6ce93749a471d26e9354936c1d26e936983a4da6ed30749aa59d24e9254baa49d229088be3a4121117b74825f952ee9068dc58dd1ad20690ba34b46d1b746aa31a42e8c68db46dd1858e745ba2cb1ce897459639a42e8b36f346dd1658e68dba2d9fed1b745164e2c6e892c9c589d12e8e745ba24b1ce897449639a42e892c9b46dd1258e68dba25506d0274433fd9fee8867533fdd0e986569ba19d06d36741a471238e837423a05d02e7b73fb9fdcfee7b73dc00dcf8e7a80139e9cf4e7a73d39e9f96e7a73cbed5cf4e7973d39e9cf2e7773bb9ddceae7573ab9d5ceae7473a39d1ce6e77738b9c5ce2e71738b9bdcdee6f8e94489cdad1b68db9b1fe6fe0735bf6df9ce6b818bd81cd70247b039ae042f60735c07dec0e6b7be3d81cd6f7b7b039adec4f60735bd81ec0e6b7aebd81cd6e807aeb9adcf0f5d735b9d9ebae6b8113d71cd701e7ae39ae018f5c735c01deb8e6b7ddbd71cd6f617ae39adeb8f5c735bd6deb8e6b742bd71cd6e7e7ae39adcf4f5c735b9e1eaee6b65c3d59cd6ff1758b9adfdeeb1735bf8dd62e6b7f13ac5cd6fe0758b9ade46eb1735bc89d62e6b7743ac5cd6ee7758b9addcceb1735bad1d62e6b758bac5cd6eb0758b9add00eb0735b9e1d60e6b73b3ac1cd6fd2757b9adf9ceaf735bacdd5ee6b757babdcd6eae757b9adcf4eaf735bf25cfce6b7ddb9f9cd6e7a73f39adce8e7e735b2a5cece6b652b9d9cd6e7473a39ad96ce74735b295ce0e6b654b9a9cd6ca565b39ad942cb6735b29594ae6b650b285cd6e6873439a0dcce687343995ccee677333999ccc76f7333998ee2e65732b989cc4e64730b985cc6e627313989cb6e627313961cc4e623b93989cc4e61730b984ee2e617309b99cc2e6173439a1cbce5d732b975cb6e5b72e396dcb6e5b71e396dcb677272db96dcc2e6172d3969cc2e5a366b965cb23c272cb964ee4e5872c3529caee5770db981cac6cd72ab954ee4e5472a0f45cace533b03949ca46cd7293948d9ae31729370dcbee51366b8adca03b7728b93dc9ce4e7273935c9ae4d7263931c98e4b725b92dccce66724b921c90e4848e38f9c9098771d391dc94e467233915c8ae4548e38e1c8a77271b3911238e33721b8f1c78e3d71e38f1c78e1771e38f1c36e4071db8e9c74e3a71fb8e5c7298671cb8e5c70e3871c2471c70e3871bb8ddc6e91671bb8ddc6ce3671b3725c6ce363b938d9c6c77271ab8d9c64e327192619c62e313b938b9c5e77271a38b47a0e3b7161881c58e2c3b038adc566cd70138ada36af17149d81bf2e28366b7e5c505936f6b898a00e317121401c56e247123891c486fd809b88dc42e21710aa61c34e2070fb87dc3ee0b70eb875c0ee1b70db865c32e1948c3865c326a570cb865c30e1870c2451c30e183513861c30e1770bb85db82e1770bb6ddb92e1770ab855c2cdc1704385530ee1470a2619c28e144b8380dc26e127093848ec0e127091b35c24e1225bb849c244b77013849c20e107082055c1ee0f27bb835c1e470706b83dc1ce0e7073529c18e0c6a53705c18d4a7053828ee4e057049dc9c10e083b93815c10d4a703b81d25ae07703a0e5c0ee072d9b81dc0ed4a6a5381d538e06702b811c08e04544b811c0897570238112cee0470225d5c04e044b3b809c0915096b38095031fc70126a2024e024b3bf65c046cd7ecb808198e50701032dc56e026a53809c04d197013809318e027011881c04e02722b8e1c02e42708b805c60e11700a3bdc00e00349b801c005de70038006a0dff7001a4dbeae002ef37d5c005866ff37f953ee076feb4ddbfadfd48e37f1bf8d1b578b7eda36af16fd346d584dfa68daa45bf47806fcb7e4ec0df96fcb46d51edf92feb89dbf0cbd4fcb7dd2829f76fab481be2df33b9b81dbe4d1f6f937c92f2df06f81865be0df02cf37c1be059e4fab7c1210def6f7a421bdcdee2c9b7b5bda5936f637b4b26d9c6f6a3cdbd6deb147b7a9bd4e127093791230e106f1b78dbc6de3707b83dbc4e0f6f13789c64e146f0b851c28de17093849bbee02709377dc04e026efb77dbbeddf7183845bbce3771bb775c00e006ee9a4dc00ddd7003775bba5936ce3768b26d996ed164d7ccdda2c9a6c1bb428f6c83765bc8de46ebb77dbbedd56eeb775ba8dd46ea3751bb8ddc6e9b775bbadd06e7b73db9edce6e7373b9a9cd46e697f5bf0dcc69037c5b96dc96e53725c2edc96e4b6d5b90dc87093711b88daf6e1b70dc18dc16e0b709b82dc16e0b705b82d376e0b705b82dbe6e09dc9b7adc169bb6ddb82dbe4c4b705b7edc06e036e5540dc054fb6fdb7ed216a536fda6ed376dfa6195a6dbf6df3851b7cdbe6df36f9a6edbe6df2619b7cdbe else
    if i < 10240 then 0xe65732ae5dcb5e5adcb7969cb4b9650dae3f72ba6e5c6ee52d4ad6b5c7aead719b8c5c62e31718baa5c5ee2d710b8c5c40b0c586b868a1850d70cba75c56e168ef477dc28b0c586b838a1850d7061430a1ae057f1c045bf6dfb6fdb7edbe2df56fdb7ddbeedf73f0d205beaa5f6fab7d5086a4d6f69f85446ded184b795bca2d36ebb7942af46d6f08635bc2de10c2b785bc1a377d3b77d446f8d6eda1c5bb6ddb41da88dbb6a2341db76d07683b6ed8c25efadd90c2b74dba7489a38b7346d2fdb6e6bf2dbdadcd6f6b7b5b9ade9526b72dbcea496e4d2168dedc70abb755b892316dfb70c69344f6daa78d3d2daf0c6b785b51a376ccb69cfaede36d148c5b42da1511be35b3e3097beb674fae8396cd8c25baed970c6b74db258956c9b64c362d916c84845052d8f6c6b635b1b3f19f5b625ba2dbd6bfb6edb76d7f6e7b6e5afadb96dcb5f5b0edb36bdb715b62d796c2b6c5af1a4316cb5da3d22a56bbb60db06d73184b65dade7d7419b5b23bd1df6b447a23d2d6659e690dac8b3c908b5967c33c16aeb62e782d5d411b5c5ab85313f0b56daa6d536a9432da8ed519c8ce45a9f3899c4b53670f3876a52cf2422d4259347a5a845308f4b5066d736169eb5566c2d3d3e8cd85a7a7cf6a2b4f096e7b5697b485a42d21689b46da42d1d68eb474e6329f68db465a36d1b689b46da36a5f52fb46d49afbf687a935a1ed0d511be35a1272d4ebb426536d176838b4da0ed07511a88da0f29968ab40e55729768069be506cff05fb3ed9fa0a367db3f41fecf967cb3dd9eecf4918b3c59e2a2350eb3bb46eceb675612d9d2ce94f1a7559cace3671b38a462cdf67182fd9b6cdd07fb3659b2cd566ab3559eecd366882fd9b6ccb05fb36d991847661b30d9a2cd1660c85e426cbf90ac84d97ecd7909b2fe41720765f9ddd99acbf08c9dbd97ecbd65eb2f245acb965ec7e63eacb68f447a59691de8efb2cc17ecaf65882fd98ecad8e8c7459571c78e3b2a594eca76532cf5946ca65932c9d940b3d398b27592ec9764bc696346c9164cc68d922c958d1b244e52c936482905916c8f646b23591b1818beb20c71ab916406af5722c817e1b1d58eafbf63ab1d5ef6f7b639acfd8e2c71541b1bd8de369532b1b46d28996356a5511ac68d4aa1bd8cec65632b1958c6c65632b1558cac64f72b1958cb9a9cd4b18d866c636317b958c6c63631b16d8c79a9cd4b1873539a962fc3fe226c5fcd4e6a58bb035ca0b1761f710f62c8da58aec5761ab0d58aec2961ab15bdcac5562aaa0f1eac53234b1458a236962bb13bdbac49624913d856c471b4b11588a369621b10d462c1f61d90dd83ec39cd4e6a586ec3561ab0d54bec33619b0cd85ac33618b0c5862a5f618b0c5506a83618b0bd89ec2f61ab0bd85ec2f617b0bd88ac296148da5852c291b48da58523697f1b09c6d2c25612b0854bec22f6eb08d83aa5f52fb07545ec1b60dc0354bec157bdb04d826c11608b045802c11608af95822c10f72b045821ee3608b043b6ec1160870f5822c115f2b005822c0f607b03d7c6c0f607aa0d81ec0eedab03d81dc3b607b03b872c0f607b03581ac0d5feb03581abe1606b035506c0d606a9dd81ac0d230b035819611606b031ee2c0d606af857fac0c7b8aff581ac0b605b02b876c0b605b025812c09541b025811617604b022862c09604b01d80ec0753bb01d80e461603b01d80ac056028da580ac05601b00d80635f601b00d802c01600ad55802c015a2b005801ee5600b003b6ec0160070f5802c015a2af95802b555aab0073539a95ffaffd7febff5a1affd7fddb55ffafff3539a95fec0d7282bfd606b0357fabfd606aff57c2c0d5feaff57fabfd5fbaff57fab3f5feaff5506bfd5fea9dd7fabfd230aff57f96115feaff1ee2bfd5fe3dc57aabfd59fad3d7fab1d5a7aff563ab3f5feafed7f6bfb5a2afed7f5c3d5fdafec6d2bf95fcafdd812bf75eab0257ec815604afdd7eebf75fbaa0d7eebf75faafd57ea4635faafd580ebf35f9afcd7e6bf353bafcd7e64615f9afca77abf15f8afbd7debef1b4afbd7debed5f6afb46bebed5f6afad7d6beb1afafad7d635b5f5afad7d2be95f48d7d7d2be95f3af9d7ce35f5f3af9d7cabe55f2aa0d7cabe4f72af957c9ee55efaf95506c0f5f1af8d7c6be3541af8d7c5db55eeaf8d5078f55f0a9dd7c2be1230af857c2a835eaaf82c22bd55f03dc57aabe07b8aeb57c0f715d1af83b6abdd5ee76d57a6bdd5edaf6d7b5c3d5edaf6d506b455edaa0d506bdb540af657b24695ecaf6387abd95ec8da57f2bd71b4af5d7ac813604af557aabd55eaaa0d7aabd553baf557aa5df5eaaf548cebd55ea8e3d7aabd4f73af557a9c3b5eaaf5357ebd55ea916d79ebd55e8af457a24635e8af4579ebcf5e7a9dd79ebcf233af3d79e4615e7af3c8b6bcf5e770ed79ebce0f1af3d79c1e15e7af3b726bcd5e6af2d796bcb5e4af2579235f5e4af2578ebc75e38d7d78ebc75e2af15789d495e2af15786bc35e1af05782bc11afaf05782bbf5dfaefb512bbf5dfaef577abbcd42aef5779edd5daaee9eb2ba35db7b75752bb4f6eae95769dab5d3aecd4babb15d8913d762bb0e17ac857625df5eaaeb54bebad5d6a93575abad2eaaeb575a4455d6aeb54beb175d6a93562ebacb08ac5d758f5958baeb1eb2ae35d68da5756bab223ae9574a9b361fae8d746ba35d1a935746ba3222ae8d746b9f5cfae7ba9ab9d5ce9115746b9b1afae6d736a315caae65462b955caa8bd71ab92f73af55722a315c8ae43daeb915c8a8c5716b8b511ae2d7164355c5ae2b82eb8b5c5a88d5e6b8b511abc5716429578ae2c692b895c48d2570eb874f2ae057023135bfadfd372ac15beb0257aab735a7af556e6b3f5eaadcd506bd55b9af3d676b715e5acdd6deb9f59badbd626b375b7af0d65eb6dcd4e6a56d79a9cd4ada46b6b495b3ad956cab64d44aca56c9a89593ad8b50ab255b0ad556aeb55591ad556aab535a9ad4d6a2b515a8ac7d6a2b50b08aff569cf715fead3d69eb4f5a7ac7569eb4f58eacfd69eb4b5a5ad2d68ab455a2a97d68ab4552fac8d68abd95a1ad0d686b435a1a97d686b4352fac85686a31541ad0d682bd75a0a975682b407b8af5567ebd559facfd67eb3f59faced67eb3f52facfd67d61159facf9ee2b3f59faa0d506b3f52faa0d67ea31541acfd462a5f59facf567ab3d59daced67645b59daced672b3959ca975672b3959bacdd66eb3559aacd5666b33599acc5662b31594aca5652b27593ac9b512b27593ac9564ab25591ac8d646369591ac8c6d2a5f591ac85642b211b4ac8564236952fac846d23695908da563eb1f1b4bf8d63aa5f59fac7563ab1d58e8da563ab1d5e8acf5636b3d59eac6d636b3d58da97d67ab1b58dac6d636b1152fac6d4bea5f58d8da54beb1b58bac6d631dab58cac63b56b0f58ca935f96b174d9b06562ec075e7ac5d7e6bcf58bad3579eb17541af3d62e4455d1ac5c6d2b4d58ba97d676b1758bac5d62ea5f58bac5d49ab1758b911562eb171b4ac5d62e44130cac5c881dad58b6e4d62ab15602af2d626b1359bac4c6beb9d586af2566ab0d59aacd561ab0d59aac3561ab0d586a936156b0b1afbf0d61635f7dfac2d49aba5585af1d666b0b1afac35615d4d586ac2d616b0b5858b4d616b0b166ac2d615d1b585ac2b686b0b5858b4d5c6b0ae8dab8d616309260ac2d612b09584ac0d606b03518ae455f5edd588abe4842af157c7b555d6af8ec9abad5f2ae3511abe5446af957b76455d2af756ea8c55eea2f518abdd5e2a2357bab7543aaf71a4abd55ea349517abd55baf9b578be6df2eaf1511be5d5e2a237c6abc483ab8b5786a5569aaf15e7aced5e2a23579abc55baaf1578a8c55e2af1511abc55e2429578abc483aaf1578a88d5caaf07acab8d5e2bcf52fabc5676a5f578a97d4beaf1518a88d5e2a23511abc2c02a235783d65446af07a7a88d5e0f594ebabc1e9e9d7578a88c83aaf120e764d5e1b83517abbd796b37576af1d666ae3511abc55c65bd578ab8c85aaf157190a55e2ae319bab8d5c62d3571ab8ba76ae3571accd49aae3511a88d5c62d3257ab8d446429571af0d65eae0e8aab7d5bda3763bab7346eadd56e68dc94eadcd1bab6d5b6a3157bab553d29e956aa7a53c6ad54f1bd2d5a4f6f58bab4ae16af1569a7955aead34f4ab4d5a6411569ab4c822acb5693d3d3aead318aab455a2313568ab4462aacf567a78de7aacb184bcf55962d379eab2c5a6f395658c2558aacb169ab0d5962d34e9ab2c5a69c75658b4d38aaca908a75d58a2d755faafc5b29b155e8a8d572ab91e6aadd56e3c955baadd61ab35558ac2d562ab1526a935562c035e0aabd7e6ba3556ad35746aad59dae8d55aa5f58baab46d2b17556bf3d4beaad58ba97d55aaf152faab54bea5f556a8c54beaad555aaad556bc7526aaad616a4d555a93549aaab511a935556bc3597aaa5662a49554a925492aa95e0acb554eb07523aa9c6d2a9d54e96f5462a9719ba88d52e2a34b5aa471eb8f5541e3d68a2a83808d145506a835f1aa0d506a8b541a97d516a83541aa25506a83543aa0d506a85541e3d5506a83c79aa0d5078c5541aa0edd6a83541c045506a837ffaa0d506bd5541aa0d506a83541a97d506a83518aa0d506a5f52faa0d462a5f541a8c5462a83540aa055002437f3a9e54e2a71538e297146a5fc51e28d4bf1adc4aa979fab89552f277712aa5f52fe1f54bea5fb72a97d4bf5ab52fc04689aa5f541d1354bf4bb7f1a97e6f6fe352fbf8dfc6a5f7e5bf2d4beab37e4a97d4bee4552f9f85bdaa5f398b43d4bcf7158ea979ee2b1752f3d6562ea5f541aa0d4bea31541a97d4bea6352fa97d4c2a5fc3ea97d4bf6e552fa97eb56a5f52fd2ed4bea5f811a97d4bf01152fa97dfc6a5f52fbf3d4bea5f764a97d4beb4d52fa97d646a5f52fac6d4bea5f58ba97d4bea8352fa97d4bea5f52fa9354bea5f518a97d4bea2352fa97c6d2a5f52f8d254bea5f18aa97d4bd60152fa979eb2a5f52fa97d4aaa5f52fa94d4bea5f528a97d462a3152f8d25462a5f1b48da54be3491b4a97c62a36952f8d24692a5f18a8d254be2d916ca97c54a2a552f8da588aa5d1b4aebd4bae5f52ea975852a5d52eae854baa5d52ea9754ba34952ea97462a36952eb0954b6a5b514a96d4b63151b4a96c62a34952da9654faa5952fa97d4b2a5753da95e18eff5526af1d666a4d599accd49aa5f52fa935446a4f5268d2549ea4d586a93549aa5f526a93549aa4d526a925492a48000a8dd48b0517f8a90a456a3b51de3d707aa307e9e0cd460e8bc19a8c5463815518a8c6dc2a31c1ed69d462fa1ad3a8c54635a7518a8c6966a31541d125461a43a1ea8c4693093518e125fc6a30b21bf8d462fe37d0a8c1f16fa151839c5f42a30250be85462a117c7a8c5506a83518a8c5506a31541a97d462a3152fa8c46d2a5f5188d254bea311a4a935462a3151aa8c4692a35518a8c5466a311a4a8cd46383d518a8c702aa31518d7b5462a31ad3a8c54632d9518a8c6046a31518be85462a31720a8c5462b4d518a8c5506a31518a97d462a31518a8c5462349518a8c352aa31518a8c542aa31518a84d461a434dca8c46923495188c54692a30d4a8d25461a6f1a4a8c3529a95518690b52aa3150ce04d45ea197c9a8bc692aef517a8bd45ea2f1a4a8bd45db81517a8bb52a3495176a5352aa2f516a8b545a3537e3a8a541aa295148d15452a29513a89d44d21bc11a895406a25512d0270e6a23578dfed446ae3bfda88df9efff511c31dfeaa23585bf0d446f9b7cda88df36f8f511ab8df1ea23508be3d4464b37c7a88c95ef8f5119085f1ea23c08be35446d9f7c6a88d5e2f8d511a845f1aa23507be35446af17bfa88d5c6f7f51192cdefea23259bdf54462d3682a88d78eb33511accd666a23508ab8d446a0f571a88c83aae35118cdd5c6a22dbeab8d445d9156ea88c5a6adb5116a554eea237ffa97d446ffd52fa88df9ea5f511bf2d4bea2352fa97d446a3152fa88c692a5f511ca6d49aa23864a935446ff9526a88dfeea4d511befd49aa235e3a935446b33526a88d49aa4d511a88d49aa231a4a93544744f511a88e03aa23511ab8d446a2354ca88d446a31511a88d446a23511a845446a234ffa88d44679d511a88c852a235118cdd446a23169a88d445d89511a88d41ea1d511a88d426a231a4a84d446349508a88bb12a11511a0ed076a2320e96f5446a23217a88d5c6429511a88c852a2319b90a5446a2319ba88d07633751190a466ea2320e763d446a237caa885432f935108c95f12a1d50ea87543a336e9ba875f2aa2350da86d446a1b196a86d435d1550da86b506a1950ca88df1ea11511be35422fad521a845446a2350890bd446a11508a8454222d3508a843486a1150868dd422a10cffa8454222d3507a8445a6a0d50868dd41aa10cffa8354222d34ffa8445a69fd5088a853faa11169a7ed4222d320ea84346e41d5088b4c82aa11827a90541efa9520a83d652a41507ac0d482a0f520a90541ea0f507a83b46ea0f50767fd41ea0f1669b3d41e2cd04fa83c599fb75076ba380aa0ed1ba8154199fefdba81b4dea0d5026a0d40aa04d37a815409a37502a813462a05502689d40aa04d378cdd409235501a80b4275df5008ac5402a00d0ea805402a23511a7fb3fe9fd4ff477d3f69fccffa7bd3f99fefdba7e33f1fb54fc67fb80a9f8915a7d53e9a6f19ba7d5306f6f4f6a60d4029ecd378cdd3da9e3184a7ab4de3094f58c56fa69e918ad7553d359b7ada7a5eb6f5b4f4b8e5eb69e94f4bd6d3d23157aaa7a55aa9e94f4a8c53d29e94f4a7a53d29e94f3a7a55aa9e34f4a79c8269e9189ab453ce313209a79d3ce3154f3a79c6269e7565df0d3c6de97e1a78da1afc34f1be3df1e9e3571be3d3c6d9d7bfa78d5c6f7f4f1be15efa9e3676bdf53c6ae37bea78deb6f5b4f1bd6de9e9e34ebbd3d3c649f7a5a78d3aef3f4f1a71de7e9e3565bcf53c69d579ea78d38ef3d4f1927de7a9e324cbcf53c630979ea78c5a6f394f1927d58e9e324fab153c5a6f53ba78a472a774f1bf2d4be9e3571a88d3c64af511a78bda2a234f1ab8d4229e32fea8453c5ed1508a78bb1ea114f1a78d3d29e3ad6a78d3c759b4f1a78d5aa9e34f1ab2d3c69e34f1a78d3c69e14f1a78d3ae9e34f1a7553c69e34e4a78d3c69c74f1a78d38a9e34f1901d3c69e31fda78d3c63f94f1a78c7e69e34f18e153c69e3184a78d3c62f94f1a78d3c69e14f1a7853c29e34eba75d3c69c94eba78d38e9d74f197cd3ae9e31f9a75d3c63094eba78c5f29d74f1b3953aa9e324fa7553c62d34eaa78c5a69c74f18c24b569e34f0902d3c6407203a78c5a63f94f18b4c7e69e354a8c553c640918aa78c80e3094f18c246129e27a78c253c4f49184a789e9e2c74f13d2458e9e2d21690d3c63134f3a7853c69e14f08c548169e14f08c4d3c22f54eaa77d3c6f494eea76de8e9dd4f1a78d3ba9db4f0a77463a3094eea8653b69dad2ca76d3b5a42d37a76d3c69e34eba78d3ae9d7169a75d3ae2a14eba75b3fe9d74eb48453ae9d6cffa7553ad9ff4e9a75c5a69c94eb8b4d38e9d7150a71d3ada374e3a75b46e3f94eb68dc7e69d71698fc53ae2d3184a75b3fe3f74ea8a853ae9d2cfd7ecd3a12114e7a73a3d22f34e767fd3ae9c8cffa7553919ff4e9a72346e9c94e467fd3929c8cffa71d3919ff4e2a7233fe3f94e467fc7e69c8cff8fc53919ff17ca7233aa2f94e467fb7da9c88efa71538d1e91f7a71b3fe3ed4e367fc5ea9c6cea8b9d38d9fedf5a71d38a9c54e2477d38a9c48ef9b353899fafd9a70b3f1fb14e167e3f169c2cfd6fcd3859f8bfda70d2f69cd4dfa60d3969bf4d9bcb537371d4dca6e54629b94dca6dc7d69b8d21690d371a42d21a6d53675954d9be3df1e9b37c2be3d366f4f7a7a6cde82f4f4d9bcb5e5a9b3796bc9d366f1f78da6cd366dad4d9a6c5b5a9b3683a88d366ae3511a6cc95ea234d977c54469b37a0a78d366acb4f1a6cbdfa9e34d9b6ad3729b34d9a6e53669b14dca6ce4fe9b34d9ab053669b34d9a6cd3662d34d9a6cc58e9b34d9a6cd34e9b3169a69d3662c74d3a6cc5a65a74d9690b4869b31a4a88536287d4d8a6c45b29b14d86d1d3629b116ca6953622d91f3a6c45b23df4d8690b4869aed21690d359a314d5a6ab4622cd4d5690b4869ab79fbcfd34e2a14d3a69c4f69a74d38a8532a9a713da64d34e2a1169a69c4f62d34d38a8458e9a7150a69d3462a1169a68b46e9854d06753f5a99ecea7e0d33e2a14d3a6745422d34ce8a8534e99b1508b4d3362974cba65c4e69974cb8a5d32a997139a65532e2734c8a65c4e698b4cb89cd31299712ba62532e2734c3a65c4e63d74cb675458e996cea8aed32d9ff161a6533aa2c14ca6753f0a994cea6ce53299d4fc1a63b39df814c7675365e98ecfca5fd31a267784a62c4a69814c58aad3329834bd8b2d2f59f549ca5e33ee9494bb674529697513aa4652e59bd48ba5cc4f69234b8898523e971499a49d2de25f48ea5bd3d296d4b6a5a52d296d4b4d0dd2d296993ba5a5e9ef4f4b4a58ddfa9694b0bbed2d2acb4f1a5a49329e34b4d0dd2d29694f4a5a52d29694b4a5a52ca9694b4a58d2d29694b0a5a52d237f4b4a5a45429694b48a5d2d2968d94a5a52d29694b3a5a45429634b48a5d2c6968d94a58d2d29694b0a5a45423d54b4a58d2ce967152a59d2ce2a14b3a59c53e9674b388b52ce966d94a59d2ce96314ba59de7ef3f4b1bcfde7a96378ebc752c6f1d78da58ddfaefd4b1bbdddee96377bbbd52c69694b4a58d2ce9674b18ff46129635478a852c696714ba58c4e695b4ad895d2b695b139a5652b62574aca56c4e69574ad89cd2a295b139a53d2b62674a7a56c4ae94f4ad894d29e95b139a5352b62534a6a56c4a69414ad89cc78e95b1398f0d2b62731e0a56c4e5bd54ad89cb7a695b1396f452b62729f1a56c4a693f4ac89c27c69571384f852ad1a54a9a4dd26693349aa4ad2569354dca6e52651ed136a4b5e3af1b495bbb5dda92b776bbad2569b94d9a4ad51a27b49589ceea2929139dd3d252273ba6a4a44e774b49489cee8a92912bdd0d252273a66a4a44e707949489ce0ee929139bba5252273773a4a44e6b7b49489cd6f2929139a4a5252273295a4a44cf73f48da4452229134b6a5a522296d4b1a4444af731487895ee5e90f12bdcb521e257b95a43c4af2e7487895e5ca90f129cb8d21e25783aa43c4af073487895e0e290f129c1c521e257837a43c4af06d487894e0da90f129c1ad21e257769a43c4aeed1487895dd9e90f12baddd21e25755aa43d2d2963487895d21e90f12ba42d21e257484a43c4ae48f487895c91a90f12b8eed21e256e25a43c4adbcf486895379690d12a4f7d21a2535baa42c4a7467483aac549a901526a935202a23511a3f54468fd47ea86d4368fb508a8451eea0f507a3d51f28f9479a3cd1e68f28d7a7cd1e29c7477a3bb38294747666fd28a8ea593dabd1d1a42d21a3923651b3471a3751ba8dd46da36d1b4242121a32845422b46402601328c7460a3051828bf45fa2fc6d28b545a86adc3e8b0918a24d15522b448a2a167a88f4536a5514a8a50d5a20513a2a543ca26d112a09444a2151e688491cd57d0fe8d5469a1d352a8714382c3161a86828614350ccb0c586a168a1850d42cd5e6a36853714d46d0a68d9a8da14c3fee0b42964bd0c6853abbd4650a2e27a8ca1451aee0942887f50be850c9686d50a2315425a12d44683b41da88c66e83b41d8cdd076167184a0ec5a69ff41bb69d082836cffa0ad06eda541fa0d431add3418624db2a830908a0a505521117ca0ad03a81d40ea93549a81b524a925036a23511a06542ea1740ba09d06e815412a0c5025a6f9eda03d01e80f4078b4c5b280d410a01d00a18d6c9a002396d6b4008c2505e8013eba0b500218d416a0023b67fb4008c2431e7ff0ab8644ffa7d50c69fe430a18d3fc639cfee7f6c5f9fd4fe8b270c39fc964e1833f92cd4fde7f13f69fb4fd9a42d219fa23d1a053f42cf34867e79f0cf04fc73b99d79f8c4268033f165343ee7e2298859cfbd0ed3e99f4cf9a7cd3e62c1960e7c859347a4f885308f49f166d73613e1852cf967c252f9ee4f833459a29efe67b33d3deccee6767bb3d69eb4f54b20d1b9ea1639a373d49e7466e79f1699ebcf3b24b3d29e6c66e79d3cd67fcf3679b9249e8cf320a91639e545a69c73c98c246127925938b1cf2279b3cd9e3cf1e78f3c79e5cf2e78ccff8be4f0d21191f9e14f1678b3c183fcf027813d69e04efa7ad3bf9de9641a373bc9dccee677307f9e04eda2d33d79dac1fe7813b5603598a7693b39d9cece7753b09d8214a7593ac4244eb27585938404eacb2707e9d58a3e0f93aa2cd4ea67533a89d44e9a2d33ce9d141fe76d3a282fce92745169849ce8a0bf3a09d0c5a610539fc8263ae73b8f6c754e7596f0889ced94eca539b2c3161a73259e8314e5e7273939c9c17a725391c5fe2fa7218bbc5dce3f16f8b79c70a6271938dc5962c27162589c44e25ab72979c2a4c249f384576cdfe70137f9bfcdfe6fd37e9bf2aea6fd37e3c04dfa6fcaed9be4df5b4337b9bdb4866f537a9bccde66f33789bc4de15db3839bbabb67033779bb4dda6ed3759bacdd66e93749ba4dce6e73736d0cdca6e4d9a9b94dc95753729b91e026e53726d0cdc26e4aba9b84dca70536f9b7cdca6dd36e9b8cdb66db36c9b64db26d736b9b5cdaa6d536a9b4cda66d25a48b4cd94b211699b29691a43365a71538a6c72659b0cd852390df9b046d26bf35fe6a73526bd81ae504d7aa83c7a9af46d26b735d8da5fc66b91a4971cd6a3152d99aca4721ad3589abcd5e6af3489abcd5e67d3579abade66af3579ab4d5a6ad3479ab4d5a67b3569ab2de26ad3569aacd566aa7919aacd566a93549aa4d1a6a93548da4d526a8ad49aa4d510793549aa1e466a93549a8cd4e6a73509a94d4a69f34f9a7c6d269f34f3c8cd3e69f34e9a74d3a68734e9a74cf269d34e8da4d3a69d1af9a74d395a934e9a720f269d34e3c8cd3a69d34b9a6cd3669934c9a646d269934c9a54d2a6951b49a54d28f2334a9a54d266933498d7cd26692b799a44d2261f31d9a42de268f3479a1cd1a68d31a9a34d1a62f3469a32b5268d3463c8cd1a68d3449a2cd163693449a24d0e68734398bcd0e6871b49a1cd0d5a93439a19e46687343986cc6a68730d98bcd0e6853429a146d26853428d7cd06682ea59a04d0267f33f99fb52a67f33f8da4cf2678ad499e4cf0f2333c99e46ce67533a576ccde674d4a99ccce636933899c4cde66f3378da4cde66f33699b4cda66b33599aba9666b3356e24cd666b1b49a24cce369333999ab526133328d74cc6662dc6998ccc55db32d998352a67332f8da4cba65d1b4996ccb665932c9963a9665932c6e24cb2658d4a995ccae69933b9954d2a66f3299a14cde65331999bcca65dd337994cd2666b3289934c9a64dcd4e6a4c979a9cd4992606b941324e6a7352647541e3d4c8f0fb88799157aac093219904c82640dc4988cc8263b31f98ecc7263d31c98e4c7263930e98e4c715a934698d1e4668d31a98d4c6a63530d98d4c6a63131898c4c4e62f3179744c5e62ead498bcc5cf2331798bcba25dd3179704bba62f2e09744c5e5c72f098b4c5662b315977cbbe62b2e2977cc56627313989cc4a625312751cc4a62530e999cc3a63130e98746d261d30e8da5fc661b1ae9864c31b8d30c986372661730b6e34c2e6172e998a4c2a61530a98546d261530a8da4ba66152e8989cc26613309984c6d26133099a4ccd66113089844c21b893089844bf63493056a54c0e6071a496e4c09a95301980ba8a60930099b4c4a5ff335988cbfa65931197f4c226232fe972cc465fd15097f4bf9b772fe97f462a5b32fca78d59a5f74f1ab34bea66b2e597c4cd26212f797a4bd25e9cd4e6a4bcdd452e497936fa5bd2f26ddcb725e32f09784bc25df2ef977cbba5dd2ee9704bba5dd1a4a97cbb1b892289764cc25d72eb9784bae5d72eb975cbae3492eb975c6d23692eb8c546d25d72ea997cbaa5d52ea9754c2a5d32e9972cba25d0ad49744ba23492e097446923692e8995cb8a5c4d4a9714b89a94d4a9714ba65c32e18d246925c2d4aa8c4b825d12e0970352a5bf2df8cd4c025bcdbd9804b7a5c92ec96f46925bd2de8cdc8525bd2da8d24b79b812dd96ecb725db2dc9904b965b91a4972cb725b92dc96e36edd372dcac9d4825b67838b1cb6231318a96bb6da3152d73c4c58e5ad3129734b46b275209684b225912c84ef4b225912c7963cb1e5752c7963ab5e58f2c74eecb1e58e9da963cb1e58d2c69634ae658d2c68da4b1a58d1af9634b18f232c69631c4658d2c61f5cb1a58d2c3961cb165852c49624b0a5852c4961cb0e5872b6961cb0e5572c3961ade65872c34ef4b0e5872c29614b0a56b2c29612de25852c256bcb0a5849dd9614b093b52c29614b065832c18d7cb06582711960cb047d72c1960cb025812c04ef4b025812bf95fcafe5672bf95fa77a57f2bf4eecafe57f2bd95ecaf635f2bd95eaaea57b2bd95e4af257883795e4aee5752ba95d4b1a58d2b995ccb1a5732ac9634ae65692b995cc9fa5732b9939cae65731b495ccae4e232b995ccada56d2b895acad656f27595b4ad96f32b695b4ad656b2b593fcad656b27495acad56f12b595ac9a64e92b5960cb065692b3959cace4fb2b3959a77a5672b393ec9f656727c95f4aca5652b295927765652b2958cac6562dc5958cac657b2b09584ac25612b06e24ac2560aba9584ac255f2af957a63a55f2af9574aba55cd4a9574ab96f12ad956c6d25592ac388caa65592aa9554aaa4692aa95546d25552aa5bc4aaa554d4a9544aa24e32be9538fbe5652a795eca9654b2a5952ca9635f2a5952b71254b2a555d4a9654a98e9524a90e2329f9512de25432a18da49965403ee9594a7dd5129f94fb72253f29f6aeca7e53e9dd94fca7e53b29d94eb72253b29d55d4a7653a71192bca71d5129f94dba8253729b8c54a6253518894bca5e527293949abb6703292948ca4652328f947ca3e51b28d946ca3251928c6e2c9ee515289944ca25a89278944ca225112886a549da51128b943ca1da8926c9432a724d9286942ca1650ad42935ca156f1266941ba924c528275249865052c296149fe4ff27f93fc9a64e927f388cae64fd27e93f49fa4d127e93f4afe57f27d93ec9f64fb27c95949f24f927c93e49964f927c9374abe4f327793bc9dda7d27793baa624ef27793a49d24e922793a49d24e927293a489e4d3274939c9ce4e7226939c9ce433226939c9964f9271937c9be4df26e93749ba45f26e93748be45f26e6a249b24d8a9c93649b1a8526b935c9aa4d526a5bc499e4d31b4932c9956f5265932a4c64cb2658da488a4cb1b48da4995b8b29e93249924c92646e2c9924c8da1931c98dd49262930ba924c32618b4d5c64c0e8dab8c981b4337093053665fd2608b4cbfa4c12bd952c9801bf29d930037a53b26093049824c0ad693049813bb260930275a4c1260746c95e4c0aba92bc981a8925f92f497a4bd25e6a2497a4bca9c92f497a4bb25d92eb46e4bb25d54349764ba83792e497550d25392eadce4b525aabc485e4b551890bc96a34925992cc6924292595b9c8524b271190a49662a12fe92bb6ee4af2578b4bbd64ae98c92b4959a8925492a346e4a925468dc94e4a6d1b77ac94e315251928c62a4132518c4c9364a14f1bd2c93e9e379e927d3c6ac724fa78d58a49f4f1a77c93e9e34ea927adea4cb24f8c5493e49f188927c93e9e31fc9279c2a3f924f8c25e72498db594b493138724c92624223f924a68db7e64945938f749262a51ea9244a9a4e1245952c9be48926f937c9124c126f9224a8e4db24392ec90a4852bd952c90656129d920c98244524192bc88a482d1b907c901a3720e91faa2641d23f else
    if i < 12288 then 0xa9bf1938c9534e32719387fc3fe32718f8c7c63a9d718f8c7536e31f18ea67c63e31f18b8c5c62a9cf18b8c5535e31718b8c3c61e30c6d38c3c61e2af1eb8bd726e3c71778dfc6de2e71738b9c5c8d7f1738b9c5ae2d716a35fc5ae2d71678b3c598d671678b3155e2b71638afc57e2bb5078afc57e2a71538a8d41e2a71539a9cd4e28d4bf9a9c51e5072838a3c9ae507146bfdca0e28cd1b941c5195cf2838a2f46e507145793ca0e289feb941c51e3d71eb8a3c71e3d71472a1c7ae28d7c38f5c517d1f1eb8a2bbde3d71479a9c51e28f1eb8a3c51e28f1478a3c50e28f14789bc51e28f12b8a3c51e0f71478a3c19e28f1477e3c51e28e18b8a3c51c30f1478a3826e28f146c4bc51e28d7778a3c51a8c71478a318ae28f1478a3c4ae28f137895c51e25712b8a3861e257146bb7c4ae28d75b895c51951712b8a3c19e0f7147821c19e28efc77e3c51bf8f1438a11a9e34f13f9a9ca0e277283941c4ee66726789dc99e4cf139a83c4ee27732f931c4de4c726389a90de26f13762dc4ce266c4f627c4ba97f3278951b4e64f12b48bc95e2571bf8dfc4aca7f1bf8955eae37f12b8d3c68e2569038d1c4aca7f1a3895c7ae28f12b8a3c51e25712b8a3c4ae217147895cc9e25712b8f5c4ae257147895c4ae25712b895c42e25712b873c4ae2570e3895c4ad2af12b895862e25712b049c4ae255777895c4aaee712b8955dbe25712abadc4ae254a83895c4ae20f123895c39e24712b873c47e2570e788dc4ae27f10b8955dbe21712abadc42e254a7f885c4aca4f1078955dbe20f12abadc41e254a83883c4adc3f067895bf1df8f12b4abbf1e2570e70b7c4ac29e16f895852c2df12b0a7859e25614f0b1c4ac296163895c7ac04712b8df808e256023011c4abf8e023895518c04712b0bd7f1e256176fe3c4aaed5fc78955d9bf8f12a53f7e7e255462a31c4abf8f127893c39e257123883c48e245f9f891c47e22f11788b523e22f116a477e4e22f12b8a3c42e1d7147885c4ae25710b875c4ae215f87885c42bebf10b885c68bfff10b895c48e20f123891c41e1cf123883c39e237106fbfc46e20f12b883c41c2ff1078837e1e20f106fbfc41e20df7b883c41beb71078837d5e20f106b0bc41e20d60b883c41a78e24b8834f1c48f10787385be20e14f0b3c41ac16157883526c2af1069e3854e20d3c70a3c41c2e5f9f883853aeb7106a31518e20df9f88fc40bf2711f881523e22f0fb97bc8ae1e72f3913c3be17712b875c4ae2470e7883c48e1cf10788dc39e20df9f873155e1a70d9a83c35e1a803b847c33003708b864004e10f0c4005c20e18000383fc2fd896c4b85a8d5e1470b11a9c27e15a34f84dc2a4697097853c7ae3d707abe1c7ae0f4ab38f5c1ee6a707b83dc51e0f707b83dc1ee0f706783dc1ee0c707b83dbf1e0f707ab99c1ee0f707b833c1edf6f06783d5cce0cf07b7e3bf4e0f6f5b7afc1e690ef5f83dbc7de4f07b9a9ca0e0da437823c1be0d706b835cc9e64f066349cc9e0cf1bf8dfc19e3771bf833c69e37f06729fc6fe0cd7ab8dfc1999e71bf832f38e37f0678a3c51e0cf12b895c19e21f12b83385ee257066badc4ae0cbe77895c19e28f07b833c1ee0f7067833c1ee0cf04383dc19e02707b833c10e0ef0678a3c19e0cf07b833c19e0df067833c19e0cf067831c19e0cf043833c19e027067833b87e0cf0674b5c19e0ce583833c19be8706783361ee0cf066aa1c19e0cf04382fc19e0f7043833c19e087067823c10e0cd72f81dc19ae4703b833bf1df8f0674abbf1e0ce5977e3c19cb06fc7833a55df6f0675d3aebe0ce94b4a5c19ae55f43833808e377062fa1c18e0c5f3f831c18be6f0438317d0e07f062f9bc0fe0c5efb82fc17a8c546382f1a48c5705ef9bc0ee0b7117829c14a86f0538297cde077052f9bc04e0a5f37809c138d4df8f826d41e09704b885c42e087017833c10e0cf05f821c19e087042f7fc10e0868774b5c10d2ae957821a21d2af04343ba52e08701382fc0ebe3705781d7bee07703af7bc0ee075edb81dc0e8d2703b81d511e05f03aa23c01e076d9f703c0e6a534df81d511e06f036a23c0ce06df36f95c0dbe55f2b81b511be37037817c0be05d41f817c0ba83702f81750de0a702aa237c6e055446f8dc08e03f01f80ed40e03f01f81dc17e025423809c04a84699f809184e00f00ea23c02e0134df805c02a83df1b8054fee00f0069fbc01e00c62b803c018cdf0038031a48c57005a83bfedff53c77f9bfba78efef7f7155be06fea983bf9dfc81337ebbf84696fdb7efc1edfa6fd37e9bf4dfa6fc77e9bf4df86fd37e9befdfa6fd1a43bd7dfa340b793bf447a6f277e890847a6fd2f5fbf3df9a4377d1bf2e25712b7e35d6e256fc6541c4adf8efd37e9bf1df8efd37e3c19df8efc77e9bf1df8efc77e3bf1df86fc77e3beddf8efc77d9bf1df8efaf7e3bf1d7fefc77e3965df8efc72c1bf1df8e08b7e3bf1bd86fc77e3bf4df6efc77e5beddf8efc77dbbf1df6efb77e3a55df6efc77cfbe7df8a3d3791bf1d72ebaf7e37b0df86fc2f5fbf0df85eb37e1bf0bd6ef9b7ddcc3e61efb7885c42df6f043821beddf8efc77dbbf1df6efb77dbbeddf6ed9f703bedd10e9577dba1dd2aefb7437a54df6e4ff2cbbedc9de5977db93fcb06fb70ad7e7df6d71ef9bbeddf6deb77dbbf1bd3efb76cfb7fdf3ed336c3be56966f8f7c7b66dbf6f87683b63df06d036c5bdfdeeef777ba8d2ded6f6f7b3bd9dec8a59a49bd9d93ec9f7b1ae6df16f5b83dbd6deb70677adbd6debef5b7adbd6deb6f5b7a5bd6deb6f4af31bd6bcb6f3f7a9796de7ef4f821c10de9704380bbd2deb6f5b7a5bd5deb6f4b833bd2de96fc77a5bd2df6ef4b7a5bd2de96f4af27bd2de9164f7a5bd2de96f437a5ac6de5ef4b43ba51de9686f4a3bd2c9fe5837a593bcb06f4b7a5796de96f56f27bd2484167b7a48f42c36f4af27bd1de8f2ef973bd0df8efb77a1bf1de86f4343ba1dde8679f43bbd0cf168777a1bc7de3ef2778bbc5de4ef1f78fbc8de2ef17791ae4d726f237e3bc7de3efb778fbc7bbf6f1f78f77dde3ef1cb0dbc7de3ddfb78dbc747a23d378e59314c6f1cb0c286de3ddfb78dbc6bbeef1b78dbedde2ef14b26593de2f2cb963bc0da46d2377db47da3eef765fb2fddd6cbb65dbb814c0a6376829414a6ec775bbaddd86eb3759bb0dd56eab761ae1dd66ebcb0c586dd7eb07755bae470a38775c5862c36ebb7adbd2dd6ef5b7a1badde96f1775bbd2de86eb37a5bc5dd66f1f78bbacde96f07759bc7de0eeb378bbacdd6161b759bacdd4eea7753b9adcd6e74ae8574dce0a1850db9c1430a1b737bc7de2ee6b78fbc1dcd6f17783b9ade0ef07735bc5dd66e6850c115dcd6f17783b99dc96e4b7282821416e4c222049dc90447723b91bfa6e33719744dc56e28aeb7d2dc4d462a31b88e08703770f518a8c6e1f70db86dc34692315b868cdf00370bb84dc26e1234918adc1d4329dbb8269bee3f703beadc0ee05a6ed37dc0b4df701b8048e6df76fa908dbdededa42908dbd23bf6f3b79dbc6de36f1b76dbb6dd852804cdbb6dc76e3b71e69727b6df18adb76dbb6dbb6ddb6c5ff6d9b6cdb5edaf6d7b6adb56da92374fbdb56da76d3b69a706da76d2570a7c6da37dbb81db3ef9f6ffb67df6ed9f6cfb66db36d9b6cbb65db2b49e9cfb6548424236c9bcedb0ed85a43b60db03485211b6048424236c1b5fdafed7d1d9b5fdafb4651e9b5fdaf6d7b6bdb5ddaeed776b9b5cdae166a97fb5cdaded6f6b7b5adad6d699d8cecdab33a99d5b55da9ed4f6a691b8c8ed4f6a5b52da9247231fb5248dc63f6a5b4fda7ed3da4f179da7a21b69bb4d643a21769bbe5db0ed337cbb4cda62423699b4cda5ed2f69659e2c9ed28b27b49da4eefb691b4847a23d368db45da2ed17689b44da26d03681b40878c3c367ec8ad9eecf7679b3cd9e6cef677b3b14b3423677c1cda76ce91e1bb4d9cece7673b392c9964f671b37d9becdcb18cf2d9becdb66db362a309bb66bb33d99eccc52c911d99ecc7663b31d986cc36608e5472ecc11d9b2ed9709bf659b2cd94eca7653b28d946ca023204cd946c9b64db2614c0a6364c29614a6c9851e28fd928484243b23d916c8b64411508aec8763db1ed8f6c76939b1ed906c7f63bb1cd8e6c73636289d8e0130099b1ad8c6c6363000e0076c5c00db14d8a0010009b0fd876c3b61db0dd86ec37615b0ad856c27613b09d836c1b60db05d82ec17035b02d81606b5fdb02b88ebe360144bd7c6c02f61aedd7febeb5f5afabfaebeb5f51b4d7eebdef9b7cdd7ab4dda6faf5d79ebcf5e7442a216bcaa0f507d78d10e887af069bb4df5d7c19d75eba7833ae9d74b4df5d3ae948424235d2d37d746ba37e3aebd72efc75cbae5de46b935c88f447a6b90b0c586d719618b0dae21430a1b5c02861436b7e885442d6f73539a9addd5f6b735b804cd6a6b6ee63adad6d5cc35b3ad9b8d6b635b0576b90eb5ea0dad1d68b485a37ad1a1b6b435a1acfd67eb3e9e34f1d66eb33599acc4842423599ac8d646b21a36d1bd62a3d11e9ac42c3161b5842861436b0050c286d5fd0d757babde6a7283573ab8d5c6ae0233aaad5ba42356dab6d5aead756bab4d5a6ad3567ab3d59f34b93dab2d58eac7562576a20eac22d3169d57b485a43aae68db46f55ad3fd566ab1a37aa8d546a9f54faa78b4c5a754a908d526a91a37aa3d51a3d11e9aa247a23d353e5932c9ea78b0c586d4e8a1850da9cd4d6a6b534d1c68bea6352fa97d4bea5b52da9647a23d35285932c9ea48b0c586d489618b0da901478a3f51fa8ed476a38b07a8ad4531b7511a882c6ea1b50c121090ea0f501a80d401574abba7e2a9e9f74fba7cd3e69f34f7a7bd3d8130099a79d3be9df4efa76d3b69da849a76d3b73539a9a75e5073534eba75d3ae9d74e7a75d3adbf34eba75d3769cf4eba74d3a69d2df9a74d3a606b941a73d39e9cf4e76fcd3969cf4e5a72d395bf34e5a72d3869c34e153bd3869c34dfa6fd37d4eb4dfa6faa0e0234dd6f9d36e9b6df37ffd36d4ef8d1a6ba9de9b34d7a6bd35e9aea77a6bd35e9ab4d5a6a8d7e9ab4d572fd34e9a6a9da69d34d1674d3a69b7b68eb4d3a68d3469a2a4da68d34549b473a68d3969a74cb81ad34e996a83a69d32df9efcfa64d31e98f4c6d44d2f698efbfa5fd2fd4bf4c3a5c690de634b7c4ae0ce96b833c10d2d712b4b5a5aa88d4474b0d21bcc69591e9782d2b70677dba55e0869574abbedd2ae956f5b7add2ac6134a7a53e0ce94b4a5c10d29694b7dba52d290a3c51fa4ed26e93749ba4cd26693348da4cd266907499a4ca11e9334993f0d2669327e1a46d26692f497a4ba11e92f4973ebd24e92b491a48d2446bf491a48d23e91f48fcd4e6a691b499a4cd23691748da46b7ee91b48d6fad23691a7e1a46d234fc3481a46d226913489423d2269127e16f6d2068f747ba3d8d7e8f747ba3cd1e68f235fa3cd1e3513477a3bd1ae8d7477452d1a68d3489a38d18dbdadeda319f5e8db4613ebb78e8c345fa2fd17f3539a9a2ee6a735345a28fd15e8af9a9cd4d155b82dc1a29690d37344917c8be688da434dcd1123d296da22e086957443bedd2ae8877dba54d10c612309a214842423443c10d2968777dba52d0eefb743ba1dde9687743bbd0d0ee8769b34d9d0ea421211a1d484167b43ad1bd0e6870b27a1cd0e164cb0da1ca5a52d343628f147e867431a18d0c42d3431a18d0be85f42f1afd0be85e167a17d0be85b42da16489e85b42da14d0a6857429a14d0a42d3429a14d09684f4273ebd24e84b423a11d08b507423a11489e8434210abd07683f42fa17d06cfaf487a0c855e82b416c49d0468267d7a3ed03cfaedeba05871e80f4073ebb78e80a7d76f1d00e803401a00cffe7ff3ff9fecff67fb3fb9fdcfee7f33f99fcd0b685b3f7a11d08e7eb421a10cfce7e33f19f86a0e7d33f19f7cfbe7dda899f3cfbe7db3ed9f66a0e7cb3ed6d0cf8e7c7459a25cf7689744b9eecf7e7bf3dcd1b68de7b1a4316ccf5b485a439eb690c5b33d48f48a967aa2f99e9cf4b4c18839e9de868773ce8f446f6794b26586cf2ef4343b9e2472e77b3bf9ddceee7779a9ca0cedcfe33b59da863c3033b2908484676051f9d6ceb346da379d5690b4873a8908690e7511e8d02cea23d11e99d42cf34873a659e484674d2119d2ce9161b39f9cf2c9964f39c5862c3673051e28fce5e7233919c82976723390298ce1671f38b9c6ce367133899c4432e71338852ece1e70c5319c0ce08a62d599bfcde66f33799bbcdde6ef3759bacdd66e73739b914c66df3719b6cdb66dad516a8cda5a92d499b4477a3bf3670ae85466c91df9b1cd8b12335f9af47a23bf35c59e48466b0b268f4cd5a36cb079aa2c066a735228608ae69c22a115cd366873459a212f667334599fcd0668333d99eccf14bf33799e12f666b33b69db4ee664a5b69cccc4f8332f99784d426732cc37ccae6550c4862cca2173327993cc7e63f32204ccc766427b798ccc630cf31598a08ae627312049024e61f307985cc2803b30598412ee603301cd4e6a65ff2ff97fcbfd9e72ff97fe6a73532fdca0e6a65fb2fd97ecbf65f32fd97eb47e5fb2fd979cbe65fb2fb97dcbed4ef2fb97dc0472832f997ccbe65f2d1f97ccbe54ef2f797bcbd65eb2f553bcbd65eaa83808cbcda2f2f1978cbbe5df2ef53bcbbe5dea777ffcbbe5db2ed976cbae5d72eb1afcbae5d72e9974cba549b2e9974a935f9f2e996ecb765b9a8996acb765bf2d796baa0e5d32d397dcbb65a32f5976cb4604b2ed968beedf772cf1a4cb6e59b833c19cb2f0677e3965df8efc72cb7adbd6e596309184cb16fc77e396008a84572ba5862c3656f2b1958cac4ebb2b1958cabe55f2af953cabe55e7a7957cabce632af957ca8654f2af398ca9e55f2ad956cab4f4f2ad956caae5572ab1afcaae5572a9954caa73539a9953b46e54f2a7398ca9e54e73194fca9c6bf2a59528d7e5472a3398ca3654329b94dca6c6bf29b94dca6653329994aca56529a8994aca54e62d07948a935a2328fcd4e6a65139a9cd4ca1e55b29d942df6e59727fbedcb064ff7a5960c9fd3669b393f690b48727dbedcb2e4ef7db960c9def4b2c193b2c98a6327428f14364e422a115c9b9618b0d93682fe4cf269932c9964cb261930c9841b3261930c97e4bf25f1afc97e4be0ab92fc97e4b725b92ec96e4b725b06cc96e4b60a392bc9664bf25f92ac9464a3251927c93e49da89923c93e49b24d9266a2648b24d678b3c64879a9cd4c90164cb2791d8adc56f2391508a8646cb26593c8dc17f22b91682fe44f22905fc88e44a0bf90fc8864cb21d90ec98e43721b90cc86643180d907c84641b20d906c81640b204c05c81640b201901c80e3ff1ff8ff6a263ff1fec05c7fe3ff205902c7f63ff1ff8fdc7e63f31f8d44c7ce3f10918f8c7de3df1ef8f7e6a73531eb3a99d4e3d1202901c789618ae98f01478a1b1e028f147e3b850c286c76e3a71d38e9424e3a71d38e8c7463a0a458e8c7463971cb8e7c72639b1cd8e5c72e3950938e5c72e38f1c78e32cf638f1c6522c71e38f1d38e9c7163971cb8e1613b09f1c011508ae374b3d8dac6d967b1b18d92cf593f1b38d5c6ae3571a98d4c6a634f1a78d382d416b1a105982ce33cb06583c6730458238cd2b915cb198111024e32cae8574c6501240938c814c631718c298c61e3131858c2c6163071838c1c5d62ef17625ac5b62ec51f8b4c5d62e31738b9c5be2df16e298c5ae2dc4b58b5c5be2cf1678b39c6ce3716204cc5662bb15b8adc56ce2a7158aa601300b1518a4c52629801d8a3c529474a3b8a0c3fe27b13d870c4ee276a9d860c4e553b0b789b8e5e16f137cd4e6a626b941cd4c4d71eb9a989ac0d6267133541c4b625aa4d855c49e06b03d890aa0e02b11f541b94623a369723c46f3539a988ce50735311988cc46623310588cc464c6f11988c940623311927fc4662339a9cd4c45f1eb9a988bc45e22f117881c45e22f0eb88bc45e06b11788b98d622f11727fc45e22e4fd88bc45e22b11588ac3a622b115541c45622a5dd88ac4573539a9889c44e22711387fc44e2270e7889c44d69b113889ad26227112e41c44e227111888c4454ef111888c43e21f10f5a6c43e21d669887c43accf10f887211e21f10f886c43621aa83886c43621710b885a9de21710b884c426212a77884c42620f107883a9de20f107882c41620b035882c414a03105882c0d606b10581ac45e207103881c40e06b103881c0ce207103808c40e206b53881c40cc6b10388193fe20710331ac3f6207011875c40e06b035881c04606b1037f1c0d6206a8388ac406203101880c03e203101541c406203035ca0c3f9f6f11387fc3fe1ff0ff81ac3fe1ff01187fc3fd86b0ff87fad461ff0ff5a6c3fe1feb4987fc3fd53f0ff87f93fe1ff0ff81ac0d61fefe381ac3fe1f710f87d211621f0fb887c3ee1f70fb87dc3ee06b0fb87dc0461f70fb5a8c3ee1f6b4d87dc3ed6930fb87dad1e1f70fb54fc3ee1f663987dc3ec9ff0fb87d93d61f70fb1ccc3ee1f44a787dc3e83db0fb87d07ae1f70fb87cc3e61f2a7787cc3e54eb0f987cc3de1ef0f753bc3de1ef0f3879c3cc6bf0f3879c3c61e30f11afc3c61e30ef877c3bc6b70ef877c3ae1d70eb807c3ae1d6a83875c3ac9d30eb87598be1c70eb541c0461d6a83874c3a55078f5873b0d61ff0e759dc39e1ceb33873c39c9d30e787378961cf0e759dc3861cea83541c39cc5f0e387198be1b30e3541c43e1c2b5187dc3861c30e1870acee1c30e1599c3861c2a6d86ec3748bb0dd86e91761a70dd541c36e1b6a7786bc35dfff8df86aa9df1a30d553be3361aafff872c3556770e186aa9de1af0d586ac3561aaa7786ac3554eb0d586aa9ce1ab0d5230c3561aaa7763ec3554eec4d86ac34e1a70d353bc34e1a6a67869c34c8b70d3869915e1a70d322dc3461a235f867c33e1930c98648d7e1930c97f1c31618aa5f85dc30dfc70c1860b0a61830c1269c306182b1785bc3049a30af85fbf0616f0bd52fc2ee176a5f7f0c2edf9f88385b8da621f0b731cc3ee16f0b785bc2ddfc70b785bac7e16f0b758bc2de16eb0b85bc2dd60b0b785b987616f0b758bbf8e16eb177e7c2dd616fcf85bac1575b0b752fc2d616a44f85ac2d385efe185aac5e16f0ab855c2ae156b17855c2ad6170ab855a9361570ab2e7c2ae156445855c2ad62efcf855a935f9f0ab2e7bf3e156a4d620c2ae1530a9854a9361530a9526bf2e15235f852c294612c7f852bf8e17b09e7d8c38613974385bc275f4309d84eabf613b09d57ec25e13aa3184dc26d45f09b84da8c6133099511c25e12ea2384ac25541f09584abd7611708b7b0c226112f61841c225ec2f61844bd85eb30897b0c21e10ef5d843c21deaf087843929610f087252c1fe10e9e7842c2153d2f59840a59e0f707b887c3860d30fb870c1a606b0e1834c0461c3069541c3860d38df808c1a61c3011834c0460230697f1c0460d310d86dc19e2170d5832c355fff065855bffe0cafcf7ffc1961a6ffd831c0d60bb05d82cc1660b1a8980cc16550705782bc14e0a7052dc7bfde0a704f827c13b512fed827a256be30474b3bc06083941ca0c0d72834c581ac0d620703581ac0ee06b01181dc0d606b03981ac0d606f035ca0c0d606b92581ac0d6e4303581ac3ee06b03581ac0d606b01181ac0d5fc703581abe8606b0357b0c0d606b011808c0d5fc701181abf8dfc7035798bcc606af2d798c0d5e06f0581ac0ce067033818c0c6060243c7cc0a71ef8f5808e3d71eb0119bee3d60231afc7ac041fb38f5808c0471b3011808dc6e023011afbc0471eb4c1808c0d698301181ac0d6023011809c04731f011808e506023011c7ac0460238d9808c046e37011808d7de023011887c046023035808c046023011808bf8e023011541c046022a5f808c045463011808c046007011808c006022fe37f1c0454befe3808aa0d50701152faa0e022a31541c0453d2a83808a97d4bf011518a97e0229b94dcc0452da96d808aa0e1d300f86fc03e01f00f807c03d506a83807a8c550700f806c03601aa83808c02e1b700b805a8c550700b1a9e39e012a5b53fc025452a5b804bffdffefff7febff5ffaa6d7febff5ff2ff97fcbfddfeeff7422bfddfeeff37f9bfcb512feb7f56a0dfd6fea915bfa5fd38a7c7abf8f2838a37f1e3d7146fe2b4ce28dfc4fd5c51bf89d1b8a37f128af146fe24eee28dfc44abc51bf8dfc788f7f1bf8ee2efe3c51d7cdfc6fe3af9bf8e06b4bb7f1c0d606afe381ac045fc6a5f808bf8d4630117f1bf8dfcafe352fbf95fc798f7f1bf8f146fe37f1e23dfc6fe3af9bf8dfc710f7f1bf8e06afe37f1c045fc6fe37f1bf8dfc6a5f7f1bf8d462fe37f18da5fc6fe318abf8dfc6fe37e2bf8d4bea5f7f1a8c54befe31b4a97dfc634952fbf8d462a317f18da46d2fe318a8da5fc63691b4bf85fbefdf7efbf75fbafdd7edbf6dfb6fd97ecbf646a78d37ebbeddfaefd7803c0b5fab011808bf55faafd57ea486f136fd3802c0adfa6fb57e9bf4f32b92f7e8d2071a2fcfc4ae255f9f895c42bf3df878857e7ae8f10afcfc44e20df9efc3c41bf3df5f8837e7aeb70eafcf5d1e1d5f9f40dc39bf3e2170d57e7c3e61aafcf813c355f9ea8386abf3df870ab7e7bebe156fcf7d6c2adf9eb05855bf3d49b0ab7e7973e156fcf263c2adf9e4d1853bf3d3c70a37e78da604efcfc6fc045f9f8db808bf3e0230117e7bf8e022fcf52fc045f9ea31808bf3f1a2fff7e7e335ffefcf86abffdf9efff7ffbf3df9efff7e7a97dffefcfa61bf3df9f04b7e7bf3dfc6fcf7e7bf3df9efcf7e1bf3df9efaf7e7bf3df5afcf7e7b435f9efcf5afbf3df9eb5d7e7bf3d636fcf7e7ac65f9efcf58bbf3df9eb0b7e7bf3d60afcf7e7a935f9efcf309bf3df9e4457e7bf3c6d2fcf7e7bf0df96fcf7d6bf2df9ea4d7e5bf3df9efc57e7a97df8afcf5d1bf0df9ea5f7e1bf3c996fc37e7b7b5bdefcf526b7b5f9efad58bbf3d60ab177e7bf3d4befcf52fa97df9e36952fbf3d462a317e7c4261a6fcb812c34df96a83869bf2e1a6ffd7e5bf3df9efcb2e7bf3df96fdb7e5bf2df96fcb7e5a935f96fcb1b4bf2df97107868bf25f92fc97e4bf3f10afc37e7e20df8635f852bf0f172ff97e1bf3df9efc358cbf3df86fcf7e5bf0df86fc37e18c25f86fc3169bf0df863097dfbf0c612fbd7e18c258f6fc3184ac2df86fc3526bf0c8a2fc97e0e20f11afbf1afc28df7f0cb7fbbefe192ff77dfbefdf7efbf1afbefdf7e3097dfbefc612fbd7df8c25f72fbf7debef5f7a2cd7debef46aafbb7dde5af20afb5cb4e40df640017d1bec5f9efcf7d7beb5f5afacd1bbeb5f5b833c19be85f438337d0be7f062fa184fbe85f42fa17d0be8613ef9b7d0a8c5462fa1518c26df3efd97cebe768ff8d17cde21710af9ba38e1d5f36ba3c3abe6e51b8737cde0cf066f9bc19e085f370a1c10be6df1f8217cdbdff042f9b7c7e075f36f7fc0ebe6defb81d7cdae2f016f9bc13e025f36f7dc04be6d7238097cdae2f012f9b5c2e025f36537c04be6cc1b0917cd92de122f9b4f1c23df36349813be6b52b0277cde37e022f9bc6dc045f37011808be6d4630117cde335ffef9b977bffdf370d57ffbe6e156fff7cdbf3dffef9b52fbffdf3728d7e7be6df9efcf7cdae8df9ef9bc3dbf0df36ba37e1be6d62efc37cdd2d5f42f9b7cdbe85f375fb7cdbe6ebd2f9b7cdbf3df36f9b7cdbe6df36f997cdbe6df1ef9b7cdbdfdf36f9b7bdbe6df36b957cdbe6d5e2f9b7cdab8df36f9b54dbe6df365377cdbe6df1af977cdbdf5f2ef9b7c7be3df36f7f7c7be6defaf8f7cdbdedf1ef9b5c5be3df36af17c7be6d5baf8f7cda88df1ef9b508be3df365377c7be6e4a6f8d7cdbe35f1af9b5c8be35f3660f7c6be6c966f8d7cdbdf55e2f9bc6da97df372ef52fbe6e1aaa5f7cdc0454bef9b7ffa97df36fe352fbe6df9ea5f7cda97d4bef9b526a97df36a3152fbe6d6b6a317cdad65462f9b57aa8c5f36a31518be6d5e2a237cdab8d446f9b511e055f32a237cabe6543af957ccbdf703af977bee06df2ef7d84bbe5d41f0957cb907e12af97976bff5f2f0d37febe5e152ffd7cbbf2dffaf9752fbff5f2ef7d7cdbe5defaf977cba83df1af977beabc5f2f00d52fbe5def70977caab75f36f9550dbe55f2af9b511be55f2aa237caa86d446f951a9a86df22f9bc10be3df3781d7c7e2e5ff2f8f7cdbe6df1ef7f7cdbe3df1ef8f7c7a7fdf1ef8f169be3df1e3097c6be3c5a6f8d7c7a78defaf8f184bdf5f1e2d37bebe3c5a6c797c78c255c6f8f169ab8df1eff9526be3df86a4d7c7a93549af8f511a935f1f81dc15be353f708f7c6905611ef8d7cdbe5df1af9b7c6be3541ef8d7c6a7f5f1af8d20ebe35f1a2d37c5be34612f877c68b4da4af8d169b41df1a2d3682be345a6c797c68b4d5c6f8d169ab85f1a2d356dbe365d6a4d7c6c32549af8d7fba935f1afc3526be35446a237c6a7ddf16f8b20ebe2df163377c5be2d3c6f7d7c5a78defaf85169bdf5efe2d37bdbdfdf36f977be68ddef6f7cd1bb48def9a3763bbdf45a6ad97be68dd8eef7ad1bb05def5a377babde4612f737b98b3dee6f734c1bdbdede2b17b7bdbd3c6f777b5a60efe6f694c1d775ed29e37bbbd9d3c6a0d7b3df8efc6f61cc7bd85ec30897b0bd85f42f617b0c225eb2f61c42e215eb787bc42bd6f0438217ade037042f5bbf1df8deb77e3bedbd6deb75d77adbd6e95af5b946bf3deb6ba37e7bd6ccb6fcf7ad798df9ef5bc06be6deb6b8b7cdbd6be56f9b7add2adec2f5b7adbd85eb6f597b0bd6e592f5b7adbd6deb6f5b7acbd6deb6f577adbd6de9ef5b7adae0deb6f5b4f4bd6deb69e37adbd6c72af5b7adbd6deb2f5b7acbd65eb77d17a7bd6deb6f4f7adbd3de9ef5b79ebd3deb69e37a7bd6d3aef4f7ad94cde96f5b251a7a5eb6a5f7e6bd653cef5f7acbd6deb2f594f4bd65eb29e77acbd653d2f4d7ac6965ea6f53c05e02de9ef5b7a7bd3d38ef4b7a56965e86f434b1bcf5e7e96379bbcfc5f2f3d79e8b95e76f3b494bccde722ab4ecbcd5f42f31798486de3ef2fc10e085e5b821c05bcb5e4f7a5796de9ef3ef2d796d295e5af2d960bcb4a6ef9b796ae2df1ef2da52bcb5e5afa1796bcb5e5af2d796bcade5af2d794bcb5e5af27796bcb5ca6f2d796aa4de5af2d4d9bcb5e5a8af796bcb4726f2d796bcb5e4ef2d4d9bc9de5a9a7793bcb701780b793e02f012f27be7df3de4f7cfbe6bc9ef4b7a5793bc76f4af27bd0de85e4f7a1bcfbc9d36779b7938b4ef36f27796bcb5e4ef2b796bc9d366f1b793ab9d446f2724ea78de4f0434d9bc9de5a9a7793bcad34ef274d9bc6de4a9b378dbc8d366f1b790a6cde36f1f495bc6de3a92b78abc745a6f1378da4a5e1af1ad1bbc45e311a5787bc2d266927783a4cd24af0777ebbf5e0af61781bc0de06f03781bbf5e06f0377dbc0de06ef9781bc0d2cef01780bbed2daf0177da585e0121b4aebbfef9f7cd77ede3ef1eefd77ede3ddfaef7bc7bbf6f1778b77ea58ef16efd4b1de25dfb78bbc2bbf5e06f0377ebd6ddfaefd4b1bbf5dfa96177ebbf52c6efb77ec0fd2d2efd4b1de1ddf696177dbbec79eefb77dbc052daefb780a585df62a177cbbe52c777f77ba58eeeeef74b1bbd5dee929bb9bbcdddeeef778bbb5ddaef1798bcb5dde92bbabbbb525774d776bcb5e4eeed495bbaddda92983bbbaddaeed776cbc0ddfaed7781bbdddaeefd77bbb55f86ec7763befdd8eec7c6ae0a5d8b00bc14bb15507829762e31702aec51b4be75d8aa31518bb15456a2b761e307022ec1195be2dd7ea1b50dbaf71537f775da81540aebb4bdd77dd722abaefbae52f75df75ba5eebbeeb54bdbdc5d69211b74baca3791bd753ba85d42ea174fba7dd3c242121ba4045422b7470260132e8d73ab9d5ceae73739b9cd506e69734a1b6b4ae6491ab92dcc522b724b9846d2e5f72f else
    0x1cd4e6a73539a7cd4e6a734b9a9cd4e66f3539a9ccbe6a7353995cd4e6a73279a9cd4e5a73539a9ca7e6a735394dcd4e6a72979a9cd4e5273539a9ca3e6a7353945cd4e6a72879a9cd4e5073539a9c7ae6a735383dcd4e6a6fd39a9cd4df373539a9bd2e6a73537a1cd4e6a6f3f9a9cd4dd673539a9b80e6a73536fbcd4e6a69db9a9cd4d2673539a9a18e6a735342fcd4e6a685b9a9cd4d0a73539a99c8e6a7353385cd4e6a66939a9cd4cd1f3539a9992e6a735330dcd4e6a65639a9cd4cabf3539a9930e6a735325fcd4e6a640b9a9cd4c74f3539a98e8e6a73531cbcd4e6a636b9a9cd4c62f3539a98bde6a7353179cd4e6a62bf9a9cd4c53f3539a988ce6a7353117cd4e6a622b9a9cd4c1873539a982fe6a7352c65cd4e6a58239a9cd4b03f3539a9606e6a7352aa5cd4e6a4d5f9a9cd49ab73539a9355e6a73526a9cd4e6a4b1f9a9cd496373539a8fb3e6a7351f65cd4e6a3d4f9a9cd47a973539a8f51e6a7351ea1cd4e6a39a39a9cd473373539a8bd1e6a73517a1cd4e6a2d979a9cd45b273539a8b60e6a73516b3cd4e6a291f9a9cd4420f3539a8802e6a7350ff7cd4e6a1d439a9cd43a7f3539a851be6a7350a35cd4e6a13db9a9cd427af3539a849ae6a7350881cd4e6a10ff9a9cd421f73539a83a1e6a73504afcd4e6a085b9a9cd40c5f3539a80f8e6a73501efcd4e6a025b9a9cd4e56f33b9a9ca9e5873536efca6e6a7283941cd4e3d72839a9c7ae3d735395bc70e6a6fd37e9cd4df8efd39a9bd6debf3537a5bd7e6a6fb77a5cd4de96f439a9bc7de4f3537a5bc7e6a6f17759cd4dd66e6b9a9be6db3f3537bdb50e6a6fb75d3cd4de96b979a9cd4e6a734f9a7cd3e69f27f9a7cd3c0d734f9a7817e69f34f9a5cd2e6972b39a5cd2e55734b9a5ca7e69734b94dcd2e6954f79a5cd2e68f3479a3cd0e68734399fccfe67d4e799fccfe66f33799b1a9e66f337999ccce663507999ccce65f32f996912e65f32d221ccbe65a43f997ccb487732f99690de65f32f995ccae651663995cca2cbf32b995cd4e6a7327993cd4e64f30f9a9cc9e64f327993cc3e64f32798dcc8e64731798bcc5a9cf31798bcc4e627312369cc4e6246a7989cc4e5df353987cc9e64f30f987cc9e61f2ef993cc3e61f30f987cbfe61730b973cc3e60f2c7977cc1e607303981539e60730397dcbee5f46d397dcbee5ef2f797ad41e5ef2f5225cbce5e2443979cbce5df353977cb3e6a72ef965cd4e5df2ef987cbbe59730f977cbbe5df2ef96dcbae5d7307987cb9e5872e7971caee58f2df96bcb5e5aa45796bcb52cc72d3968597e5a72d3781cb1e596f0395fcb2dde72bb963bbbe55f2bf6f9ca8e5773539a9ca0e66f353941ccbe6a728394fcd4e5072839a9ca0d267353941957e6a7283117cd4e50622b9a9ca0c0d7353941606e6a72826a9cd4e504b1b9a9ca07d9f353940f51e6a72817a3cd4e502f439a9ca05b07353941cd4e507283943ca0e507283941ca0e4ff283941c9ae507283931ca0e507257941ca0e4a7283941c8de50728390bca0e5071eb941ca0e28f283941c1ee507283603ca0e50691b941ca0ce07283941953e5072831b1ca0e506207941ca0c17728394181ae507283011ca0e5058c7941ca0b0072839415ffe507282bfdca0e504d23941ca09a3f2839412b9e507281e91ca0e502d3f941ca03f8f283940749e507280a2fca0e5013cf941ca02797283940499e507280865ca0e50728392bca0d2372579415fee4af2838f5c7ae5060238f5ca0e28f147941bf1dfa728303581ae506023035ca0bf8e06b9417d0c0d7283011808e505fc7011ca0bcc5e63941c9fe4ff27f035c9fe4fe02393fc9fad4f27f93f81ac0d727efe381ae4ff27793bc9de4e7273939cd4e6a726f99fccfe4df26f99fc9be3a733f93781ae50726f937c9be4dd4e7937c9bbf66063937ccde66f26b935ccde4d46a799bc9ae48726b935c73e4d726b02fc9ae4d46a7935c9abf5e013935c99e4cf265a83c99e4cf32f997c98e47f26393090de4c72636b7b5be4b7283941c95e46f28392b82de507257941c95e4af25792bc95e43725792bc85e4af257909c95e4ae1eb92bc95c09f25792b813c4c7257927c93e49e043927c93c07f24f92780ee49f24f019c93e49e02f927c93ad2724f9275a3e49f24ea73c91e48f313989c90090f1f391dc88e50723791bc8de46d4ef91bc8dd7e727f919c8be45f22f019c8be45d4ef917c8ba9bf22f91753bd38f22ea7789fe45d4ef12fc8be5ef2f7915cbce5e722701bc9fe43f21b90dc868d7f21b90d155e40f20f901c80e403507901c80daced678fe8f8e3ef1fb9a9cd4e3d73379a9c7ae3d73538f5808e6a71eac0fcd4e3d581b9a9c7aaa0f3538f5354e6a71ea58dcd4e3d3d479a9c7a5e8f3538f4803e6a71eb941ca0e3d7263941c7ae3e72838f5a46e5071eb2a7ca0e3d57fb941c7a7d572838f4bc8e5071eb935c95e3d691b92bc7aca9f2578f5cd4e3d71eb941c7ae3d71eb8f5c7ae3cf1eb8f5c71e3d71eb8dfc7ae3d71a38f5c7ae2e71eb8f5c51e3d71eb83dc7ae3d70678f5c7ac3af1eb8f5874e3d71eb057c7ae3d60ab8f5c7ac0471eb8f562ae3d71eabe5c7ae3d57c78f5c7aaf871eb8f5551e3d71eaa83c7ae3d54638f5c7a956f1eb8f52ace3d71e969bc7ae3d1fb38f5c7a3a3f1eb8f4516e3d71e89e1c7ae3d13bf8f5c7a12b71eb8f5c68e3af1eb8f5c6fe3d71cf8dfc7aca871bf8f55f0e37f1ea553c6fe3d71eb8d1c7ae28f1478f5c4ae28f1eb83dc1ee3d706783dc7adf8efd38f5808c0471eafe3808e3d5507011c7aa97e0238f5541aa0f1eaa31541e3d71e78f3c79c0471e78f35a1e3cf1e6a83541e3cf1df8efc77e3b71db8edc74e3a71d2a73c6ae3a46a7935c73e3071cf8e753fc0271cf8e5c72e3935078e5c72e2ff1c78e290de38f1c7011cc9e37d507993c6fe3d71eb8dfc68e3d71bee67c7ae37f3278dfc6fe3d71bf8dfc73e37f1bf8dfc6fe37f19b8dfc6fe2e71bf8dfc5be37f1bf483c6fe37e1db8dfc6fc3af1bf8df866e37f1befffc6fe37d7c78dfc6faf7f1bf8df5eee37f1bebd5c6fe37f19b8dbc6fe2e71b78dfc6fe3471bf483c68e37e0238d1c6faf571a38df7ffc4af1befffc6fe3771b78dbc6dbfc71b78db7ffe37f1b38d9c6ce365ff78d9c6ce35f1af8d7536e35f1af8d5c6ae3554e78d5c6ae3d71eb8d1c6fe3d71a38bdc7ae3471eb8ebc68e37f1bf8d1872e37f1a38d1c68e3454ef8d1c68c3960238d1727e3c719f8dfc6de3371738dbc66a9df1a38cdc66e33719aff1c66e335fdf8cdc66acaf19b8cd53be33719aa77a6ce3354ef129c66e32f1978cb53be32f196a73c65e32f1938c9c64
  z >>> (39*(i%2048)) &&& 549755813887
def blob7 (i : ℕ) :=
  let z:=if i < 2048 then 0xff8e3f8ffff8e1f9ffff8e3f87fff8e0f9ffff8e079ffff9e3f85fff9e0f9dfff9e0f99fffae3f8dfffae1f9dfff8e3f8dfff8e1f9dfff8e3f85fff8e0f9dfff8e079dfff9e3b87fff9e3387fff9e039ffff8e3b87fff8e039ffff8e3b85fff8e039dfff86079ffff9e0f9efff9e0f9cfff9e0d9ffff8e059ffff9e0d9efff8e059efff9e0d9cfff8e059cfff9e099efff9a0f9dfff9a0b9ffff9e0f997ff9e0f9c7ff9e0f987ff8e3f847ff8e079c7ff9e3b827ff9e0b9a7ff9e33867ffae3b867ff8e3b8e7ff8e3b867ff8e0b9e7ff8e3b827ff8e2b8a7ff8e0b9a7ff8e039e7ff9e3b807ff9e03987ff8e3b8c7ff8e3b847ff8e3b807ff8e039c7ff863f867ff863f827ff86079e7ff86079c7ff8e059c7ff8e019e7ff8a079d7ff8a039f7ff9a0b997ff9a0b987ff8e3a84fff863e86fff9e3087fff8e3887fff8e3883fff8e009ffff9e3085fff9e009dfff9e3081fff9e0099fffae288dfff8e388dfff8e3885fff8e089dfff8e3881fff8e2889fff8e0899fff8e009dfff963487fff863c87fff860c9ffff863c83fff86049ffff863c85fff863c81fff86049dfff86189ffff861893fff86009ffff863c82fff862c8afff860c9afff8a029ffff8a029efff9a029cfff8a029cfff92069efff82069efff9a009dfff92049ffffae28847ff8e388c7ff8e38847ff8e38807ff8e009c7ff9634827ff863c8e7ff863c867ff860c9e7ff863c827ff862c8a7ff860c9a7ff86049e7ffa62c847ff863c8c7ff863c847ff863c807ff860c987ff86049c7ff86189e7ff8618927ff86009e7ff823e8f7ff823e817ff8a029c7ff82069e7ff8a009d7ff92049b7ff82049f7ff9204997ff82049d7ff92049a7ff9204987ff843d80fff801f9ffff803f87fff800f9ffff803f83fff80079ffff803f8dfff803f85fff800f9dfff803f81fff802f89fff800f99fff80079dfff801b9ffff803b87fff800b9ffff803b83fff801b93fff802b8bfff800b9bfff80039ffff80039dfff801f9efff801b9efff801b96fff800b9efff80059ffff80059dfff80099bfff80059efff800d9cfff80059cfff80099efff80019efff80059c7ff80019e7ff9e0f9fbff8e079fbff9e0f9dbff9e0f99bffae1f9dbff8e1f9dbff8e0f9dbff8e079dbff9e039fbff8e039fbff8e039dbff86079fbff9e0f9ebff9e0f9cbff9e0d9fbff8e059fbff9e0d9dbff8e059ebff8e059cbff9e099ebff9e039e3ff8e139e3ff8e039e3ff8e039c3ff86079e3ff8e059c3ff8e119e3ff8e019e3ff9a0b9b3ff8a139f3ff8a039f3ff8a139c3ff9e009dbff9e0099bff8e089dbff8e3881bff8e109dbff8e3085bff8e009dbff8e0095bff863c83bff863487bff86248fbff86049fbff863c81bff861c81bff86049dbff861883bff861881bff8e109cbff8e009cbff86348ebff8a029fbff8a029dbff82368fbff8a029ebff9a029cbff8a029cbff8a109dbff92049fbff82149fbff8e38803ff8e30843ff8e009c3ff860c9e3ff863c823ff86349e3ff86348e3ff8634863ff86248e3ff86049e3ff863c803ff861c903ff86349c3ff8634843ff86049c3ff8634803ff8638823ff8618923ff86089a3ff86009e3ff8618903ff8618803ff86009c3ff82368f3ff8236873ff82069f3ff8236853ff82069d3ff8206953ff8236813ff8a029c3ff82368e3ff8236863ff82069e3ff82369c3ff8236843ff8236803ff8a009d3ff82149f3ff82049f3ff823c893ff8234853ff8214963ff9204983ff82149c3ff800f9fbff803787bff80079fbff803f85bff803f81bff801f81bff800f99bff803785bff80079dbff803781bff800799bff803b8fbff803b87bff803b83bff801b93bff800b9bbff803387bff801397bff80238fbff80039fbff803383bff801b91bff801b81bff803385bff801395bff80039dbff803381bff800399bff803786bff803f84bff803f80bff801f90bff80379cbff803784bff803780bff800b9abff80059fbff803d89bff803d81bff80359dbff803585bff80059dbff803581bff80398bbff803983bff80099bbff803985bff80099dbff803981bff800999bff80019dbff80059ebff800d9cbff80059cbff80099ebff80398abff803982bff800998bff80019cbff803b853ff803b813ff803f803ff801f903ff801f803ff800f983ff8037843ff80278c3ff80079c3ff8037803ff803b823ff801b923ff801b823ff802b8a3ff800b9a3ff8033863ff8013963ff80039e3ff803b843ff803b803ff801b903ff801b803ff800b983ff800b803ff8033843ff8013943ff80039c3ff8033803ff8003983ef883f823ef880f9a3ef8837863ef88079e3ef8837823ef8817943ff803d813ff801d913ff800d993ff8035853ff80059d3ff8035813ff80398b3ff8039833ff8019933ff80099b3ff80318f3ff8011973ff80019f3ff8031833ff8039813ff8019913ff8009993ff8009893ff8009813ff80019d3ef88059f3ff803d803ff800d983ff8035843ff8015943ff80059c3ff8035803ff80398a3ff8039823ff8019923ff80099a3ff8031863ff8011963ff80019e3ff8019903ff8009983ff8011943ff80019c3ef8805803f784079d3f7843b833f7840b9b3f78413973f784039f3f7840b993f78433853f784039d307fc3f803ff800e98bff80009fbff80009bbff80009dbff80009ebff80009abf784029fbf784029db6fc8269e3ff8e3b0c7ff8e080bfff8e380dfff8e1011fff8e0019fff8e0011fff861c1ffff860c1bfff860c09fff86080bfff8e0018fff8a0218fff8e001f7ff861c017ff8e001c7ff863c0e7ffa60c127ff861c127ff860c1a7ff86141e7ff8634167ff8614167ff86041e7ff861c007ff8634147ff8614147ff86041c7ff8604107ff8610167ff86001e7ff8610147ff86001c7ff86000c7ef8e041c7ef8e040c7ff823e0f7ff82161f7ff8216177ff82061f7ff82161d7ff82061d7ff8216117ff8216167ff82061c7ff8216107ff8206187ff803f0ffff801f1ffff800f0dfff800f19fff800f09fff803715fff801715fff80071dfff801b1ffff800b1bfff803307fff801317fff80031ffff803b01fff801b11fff800b19fff803305fff801315fff80230dfff80031dfef88071ffef88071bfcf980f1ffef88070dfff803f0cfff801f18fff801f10fff800f18fff803714fff80071cfff800718fff80031cfef880d1ffef88051ffff801f117ff801f107ff801f007ff800f187ff800f087ff8037047ff8017147ff80270c7ff80071c7ff801b127ff800b1a7ff800b0a7ff8033067ff8013167ff80230e7ff80031e7ff803b007ff801b107ff801b007ff800b187ff800b087ff8033047ff8013147ff80230c7ff80031c7ff8003047ff8033007ff8003187ff8003107ef881f127ef881f027ef880f1a7ef8817167ef88071e7ef8817027cf980f1e7ef8817147ef88071c7ef8807007ff801d117ff800d197ff80051d7ff8005197ff8019137ff80091b7ff8031077ff8011177ff80011f7ff8039017ff8019117ff8019017ff8009197ff8009097ff8011157ff80011d7ff80010d7ff8001057ff8001197ef8815177ef88051f7ef8815157ef88051d7ef88050d7ef88011b7ff800d187ff8019127ff80091a7ff8011167ff80011e7ff80011a7ff8009187ff80011c7ef880d1a7ef88051e7f7841b117f78413157ff801e1ffff801a1ffff801e00fff800e18fff80061cfff801a02fff800a1afff80021efff801a10fff801a00fff800a18fff80021cfff80081bfffe0001ffffe00007fff80301ffff803007fffc0200ffffc0001ffffc0000ffff80200ffff80001ffff80000ffff800007f3f800007fff80001bfff800013f1ff03803f1ff0001ff1f800003fff801811fff800801fff80001dfff80000dfff800005fff803019fff803009fff803001fff800019fff800001f1ff03801fefc8041ffefc8040ffef88241ffef88240ffef88041ffef88040ffef880407fef88041bfef88040bfef880413fef880403fcff80c1ffcff80c07fcfd81c0ffcf983c1ffcf983c17fcf983c07fcf980c1ff0ff83c1ff0f980c07f0ff83c03f0ff8041ffef88041dfef88040dfef880419fef880401f0ff83c01fef88001bfef88000bfff80081afff80001efff80000efff800006fff80001afff800002fff80001cfff80000cfff800004fff800018fff800000f3fe03018fef88041efef88040efef880402fef880400ff784021fff7840207f37e4321fff784021bff7840203f17f43a1fff784021df37e43219f17f43a1dfe78c0607f27ec361ff07fc3e1ff07fc3e1dff784021ef37e4321ef17f43a1eff784021cf07fc3e1ef07fc3e00f07fc3a02f07fc3c1ff07fc3c06f07f80e1ff07f80603f07f80e06f07883e1ef07983c1ff0788041ff37800006f37800004f37800000f17900804f17800000f07980c06f07880402f7fc0201d76fc8241f7ef8804077ff80000077fc0201076fc8241e7ef8804007f784020177bc2211df6bca251ff03fe3f1dfff800003b1ff03803b0ff83c03bff80000036fc824123ff800003dff800001dff800002dff800004dff800000df7840205df7840201dff80000391ff038039ef88040190ff83c019ef8804009ff80000012ce9b0c650cf9b8c25ff8e07df8ff8e07c38ff9e0fdd8ff9e0fd98ff8e07dd8ff8e03df8ff8e03dd8ff9e0fdc8ff9e0ddd8ff8e05dd8ff9e0ddc8ff9a0fdd8ff9e0fc50ff9e0fc10ff8e07c00ff9e03de0ff8e03de0ff8e05c10ff8e05dc0ff8a03df0ff8a03c30ff9a0bda0ff8a02de8ff8a02dc8ff8206de0ff801fc38ff801fc18ff8003df8ff801bc18ff8007c28ff801fd00ff801fc00ff8007dc0ff8007c00ff8003de0ff801bc00ff8003c00ff8e079faff8e0783aff9e0f99aff8e079daff8e0781aff9e039faff8e039faff8e0383aff8e0381aff9e0f9caff9e0d9daff9e0d9caff8e059caff9e099eaff9e03872ff9e0b862ff9e03862ff8e03822ff9e03802ff8607822ff9e09872ff8e059c2ff9e09862ff8e01822ff9a0b872ff9a0b832ff8a03832ff9a0b812ff9a0b802ff9e0287aff9e0a86aff8e0083aff9e0081aff8e009daff8e0081aff860c87aff86049faff860481aff8e0082aff8a029faff8a0281aff8a029eaff8a0282aff9a0284aff8a0280aff920686aff9a0085aff8e00802ff860c862ff86049e2ff8604822ff8600822ff8a02802ff8206822ff8a00812ff9204832ff8204832ff9204822ff80079faff800783aff800f81aff80079daff80039faff80039daff80059faff800583aff800581aff800582aff800d84aff800580aff800f982ff800f882ff8037842ff80079c2ff8007802ff800b9a2ff8033862ff80039e2ff80039c2ff8003982ff8003802ff80059d2ff8005812ff8019932ff8019832ff800d982ff8001822ff8009982f7840b832f7840b992f7840283af784029daff8e0703eff8e0701eff9e0f016ff9e03076ff9e0f046ff8e07006ff8e03026ff9e09076ff8e05006ff8e01026ff8a0202eff8a0200eff86141e6ff8614166ff86041c6ff82161c6ff8216146ff82061c6ff8214156ff801715eff80071deff80171ceff80071ceff800503eff80151deff80051deff800501eff8017146ff80070c6ff8007006ff800b1a6ff800b0a6ff80031e6ff80030e6ff8033046ff8013146ff80031c6ff80030c6ff8003186ff8003006ef880f1e6ef88071e6ef8807026cf980f1e6ff8015156ff80051d6ff80091b6ff80011f6ff8039016ff8015146ff80011e6ff80010e6ff8039006ff80011c6ff8001046f784031d6f78403056e78c071f6ff80001feff80000feff800007eff80001beff800003eff80001deff80000deff800019eef88041feef88040fecf980c1feff80081aeff80001eeff80000eeff800006eff800002eff800818eff80001ceff80000ceff800018eff800008eff800000eef88041eeef88040eef7840203ef784021def7840205ef7840201ee78c0607eef88040faef880407aef8804072ff9e0f9f8ff9e0f878ff8e07838ff9e0f9d8ff9e0f858ff9e0f998ff9e0f818ff9e079d8ffae1f998ffae1f898ff8e1f918ff8e1f818ff8e0f998ff8e0f818ff8e07818ff9e039b8ff8e0b9b8ff9e0f848ff9e0d858ff8e05808ff9e0f9d0ff9e0f990ffae1f990ff8e1f910ff8e0f990ff9e0b870ff9e0b830ff9e03870ff9e0f9c0ff9e0f980ff9e0f800ff8e0f980ff9e0b860ff9e0b9a0ff9e0b820ff9e039e0ff9e03860ff9e039a0ffae1b920ffae1b820ff8e1b920ff8e1b820ff8e0b9a0ff8e0b820ff9e0b800ff9e03800ff8e0b9c0ff8e0b980ff8e0b800ff860f9e0ff8e05800ffae0a8a8ff8e1a828ff8e0a828ff9e009f8ff9e00878ff8e08838ff9e009d8ff9e00858ff9e00998ff9e00818ff8e089d8ff8e08858ffae08998ffae08898ffae08918ff8e18918ff8e18818ff8e08998ff8e08818ff8e009d8ff8e00858ff860c9b8ff860c838ff86049f8ff8604818ff8a02808ff8e08990ff8e009d0ff96049f0ff860c9b0ff9e00980ff9e00800ff8e08980ff8e009c0ff8e00800ff96049a0ff9604820ff860c9e0ff860c860ffa60c820ff861c820ff860c9a0ff860c820ff86049e0ff8604960ff8604860ff860c980ff860c800ff86049c0ff8604940ff8604800ff8600820ff8600800ff820e9b0ff82069f0ff820e990ff82069d0ff8206850ff820e9a0ff840d828ff800f9f8ff800f878ff80079f8ff8007878ff8007838ff800f9d8ff800f858ff800f998ff800f818ff80079d8ff8007958ff8007858ff8007818ff8003878ff8003838ff8003818ff801f9a8ff801f928ff800f9c8ff801f888ff801f808ff800f988ff800f808ff8003868ff8005818ff801f800ff800f980ff800f800ff8007940ff8007800ff800b9a0ff800b820ff8003960ff8003860ff8003820ff801b800ff800b800ff8003800ef8807820ff800d990ff800d810ff80059d0ff8005850ff80099b0ff8009830ff80019f0ff8001870f78402858ff8e0703cff9e0f014ff9e03074ff9e0f044ff8e07004ff9e0b064ff8e03024ff8e05014ff8e05004ff8e01024ff8e1009cff8e1001cff8e0001cff8e1008cff8e1000cff8e0000cff8a1209cff8a1201cff8a0201cff8a0202cff8a1208cff8a1200cff8a0200cff8e10014ff8e00014ff8e00004ff86041e4ff8614124ff8614024ff8604024ff86041c4ff86040c4ff8604104ff8604004ff8216034ff8206034ff8216114ff8206014ff8a02004ff8216024ff8206024ff8216104ff8206184ff8a00014ff8214034ff8204034ff80071dcff801711cff800719cff800711cff80031fcff80030fcff800313cff800303cff80031dcff80030dcff80071ccff801710cff800718cff801503cff800503cff801511cff800519cff800501cff801502cff800502cff800500cff8017104ff8007004ff80031e4ff80031a4ff8003124ff8003024ff8033044ff80031c4ff80030c4ff8003044ff8003104ff8003004ef880f0a46fc8271e4ef8807024cf980f1e4cf980f064ff8015114ff8005194ff8005014ff80091b4ff8009034ff80011f4ff80010f4ff8011134ff80011b4ff8001034ff80011d4ff8001054ef880d1f4ef880d074ef880d1b4ef880d034ef88051f4ef8805034ff8015104ff8015004ff8005184ff8005004ff8011024ff80011a4ff8001024ff80001fcff80000fc7fc0201fcff800007cff80001bcff800013cff800003cff80001dcff80000dc7fc0201dcff800005cff800019cff800009cff800011cff800001cef88041fcef88040fc6fc8241fcef88041bcef88040bcef880403cef88040dcff80001ecff80000ecff800016cff800006c7fc02016cff80001acff80000acff800002cff80001ccff80000ccff800004c7fc02014cff800018cff800008cff800000cef88040ec6fc8241ecef880406cf7840207cf784021bcf7840203cf7840205cf7840219cf7840201ce78c0603cf7840204cff80001e4ff8000064ff8000024ff800000427ec361f4ff8e00000ff8614000ff8604080ff8604000ff8600020ff8600040ef8e04020ff801f018ff8007098ff80070187fc0231f8ff8003038ff8003058ff8013018ff8003098ff80030187fc023118ef8807038ef8807058ef8803038ff801f000ff8007040ff8007000ff8003060ff8003020ff801b000ff8013140ff8003040ff8033000ff8013000ff8003080ff8003000ef88071e0ef8837020ef8807040ef88070006fc827100cf980f000ff8039010ef880d050ef880d010ef8805010ff8039000ff8011000ff8001080ef880d000ef8805000ff80000f87fc0201f8ff8000078ff80001b8ff8000038ff8008198ff80001d8ff80000d8ff8000058ff8000098ff80000187fc020118ef88041f8ef88040f86fc8241f8ef8804078ef88041b8ef88040b8ef8804038ef88040d8ef8804058ef8804098ef88040186fc8241180ff83c1d8ef8800038ff80000e8ff8000068ff8008188ff80001c8ff80000c8ff8000048ff8000088ff8000008ef88041e8ef88040e8ef8804068ef88040a8ef8804028ef8804048ef8804008f78402018e78c061f8e78c06038ff801e000ff801a0007fc0201f0ff80000d07fc0201d0ff8000050ef88040f0ef8804070ff80000c0ff8000040ff8030000ff8000180ff80000007fc0201003fe0301803f80000001ff0380001f8000000ef88040e0ef88040606fc824160ef88040206fc824120cf980c1e0cf980c0600ff80c1e00f980c0600ff83c0200ff8041e00ff804020ef88040006fc8241008fb81c0c00ff83c1c0ef88000206fc820120f7840201077c42211037e432190e78c0603027ec3603007fc3e030e78c0601067cc2611007fc3e1d007fc3e01067cc22130f7840200037e432180e78c0602007fc3e1e007fc3e00007fc3a02007fc041e007f80603007883e1e00788041f037800000007980c060078804020fb82010087bc2211086bca251286bca250286bca251086bca25008f38603018e38e0703863ce2713863ce271181df1009c42de9348040df93c8040df9049c41cf180dc40cf9b8c240cf980de41f7e7f3ffff0e4323fff0e4321fff1e432771f7e7f3c7ff1e43267ff0e43227ff0647227ff1e49267ff1a4b2373f7e7a3df3f7e7239f3f7e7a3cf3f7e783dfff1e4021fff0e4021f1f7e783dfff064421f3f7e783cf1f7e783cfff0a4223fff0a4221f1f7a7a3dfff1a4224fff0a4220fff064c267ff0644227ff0644207ff0246227ff1244237ff0244237ff1244217ff1244207ff004f21fff004721fff004323fff004521fff004520fff004f207ff00472071f707f3c7ff0043267ff0043227ff0043207ff0045217ff004d207ff0045207ff0049227ff0041227f7044b237f70443237ff00402ffff004027fff004023f1f70783ffff004021fef084423f0f787c3ffff00402efff004026fff004022fff00402cff7044227ff7044223ff7044221f1f7e7f3fd3f7e733f53f7e7b3e51f7e7b3e51f7e793e53f7e7239d3f7e7a3cd3f7e783dd1f7e783dd1f7e783cd1f7a7a3ed1f7a7a3cdff0644225ff0644205ff004721dff004720d1f707d3ddff0047205ff0043225ff00432051f707b3c51f707d3d57f40603fdff004027dff00403bdff004023d1f70783fdff004025dff004021d3f607039d6f48643fdef084423d0f787c3fdff004026dff004022dff00402cdff004024dff004038dff004020d6f48643edef084426df7044227df7044223d3764723ddf7044221d17747a3dde70c4623dff0040265fb024120d3366733fdff0047299ff0043239cf184f261ef084d271ef084d231ef0845231ff00402b9ff0040259ff0040219ef0844279ef08443b9ef0844239cf184c279ef084c219ef0844219cf184c219ff00402a9ff0040229ff0040249ef08443e9ef0844269ef0844229ef084c209ef0844209f70442219674c66339ff0040241ff00402017f40603011f70783c1ef0844221cf184c2610f787c3e1ef0844201cf184c201f7044221177446231137647239117747a3d1e70c46271e70c46231276c763b1c71c4e271475c6e371077c7e3f1e70c46211674c66311276c763a1077c7e3e113767b3d9e30e47239fe0ec065ffe06c467ffe06c465ffe26c4667fe06c46e7fe06c4667fe06c4627fe06c4647fe00c767ffe00c763ffe00cf65ffe00cf61ffe00c765ffe00c761ffe00c367ffe00c363ffe00c764ffe00c366ffe00c565ffe00c7647fe00c3667fe00c3627fe00d5657fe00c56d7fe00c5657fe00c9637fe00c1677fe00c067ffe00c063ffe00c065f6e48e47fffe00c06effe00c066ffe00c062ffe00c064ffe00c060f664ce677ff206c365f1e7eff63b3e7ef261b3e7efa64b1e7ef861b1e7ef860b1e7afa60b1e76fc7c3fe00c761b1e70fb7fbfe00c361b1e70fb7eb5e50ed7cb1e70fd7cb7e40e3723fe00c36037e40e37031e70fd7c31e70f96231e70f863b7e40e071b3e60f079bee08c463b0e78fc7fb1e70f87ebfe00c060b1e70f87cb5654ea7fb1674fa7fb1674fa7dbfe00c06037e40e07037e40e06033e60f0783de10c86431e70f87c3ee08c46236e48e47236e48e46232e68f47a30e78fc7e3ee08c46036e48e46032e68f47830e78fc603f604c26137644e27133664f2793d614ca6535654ea7531674fa7d3e60cc6633664ce6733266cf67b3266cf66b3c61cce673067cfe7f3e60cc6613664ce6713664ce6613266cf67931674fa7c3266cf66a3c61cce6633266f379b1276fb7db226ef77bb1276fb7d32c69f7fa77c41e0fff3c61f0fbf7c41e0e1f3c61f0f9f6c49e4fff2c69f4fbf2c69f0fbf7c41e0e073c61f0f871c71f8fc72c69f4fa70c79fcfe76c49e4f076c49e4e072c69f4f870c79fcfc72c69f0fa73465f2f971475fafd7644de6f37246df6fb7047dfeff7644de6f17246df6f97047dfefd7246df2fb77843e1fff7843e1fdf7843e1e0f684be5f2f684be5e2f7047e3f1f3067f3f9f1077fbfdf604fe7f3f206ff7fbfc01fcfe7f803fdfeff007ffffff007fffeff007fffe7f007fdff7f007fcfe7f001ffffff001fcffff001fcfe7f007fffe3f000ffffff000fc7fff000fc7e3f007ffffdf007fffedfc01fcfe1f007fffe1f007ffbfff007ffffef007fffeef007fffe6f007fffe2f007ffffcf007ffbfef007ffbe2f007ffde7f007ffde1f007fcdfef007bcfe7f001bfffef001bcdfff001bcde6f007fffff7007fffef7007ffffe7007fffee7007fffe67007ffffc7007fffe47007ffefef007fffe7b007fffe6b1f7e7f3f81f7e7f2381f7e7f3c01f7e7f2003f7e723983f7e7a3c83f7e723881f7e783f81f7e782383f7e783d83f7e703981f7e783d83f7e783881f7e783c83f7a7a3983f7a723d81f7a7a3d83f7a723c81f7a7a3c83f667e3f03f667e2703f767e3e03f667e2603f767c2703f667c2701f7e783c01f7e782003f767c2603f767c2203f667c3e03f667c2601f767c3e01f767c2203f727e2303f72762701f727e2303f72762603f72763a01f727e3e01f727e2203f72743b03f72742301f727c3f01f727c2301f707f3f81f707f2383f607f2181f707f2183f607f3881f707f3c83f607d2581f707d3d81f707d2183f607d2481f707d3c81f707d2081f707f3c01f707f2003f60732601f707b2201f707d3d01f70793f03f607d3801f707d3c03f60792201f70793e01f70792201f70783f81f70782381f70783d80f787c3f8ef084c218ef0844258ef08442180f787c3d8cf184c2183f60703e83f60702681f70783e81f7078228ef0844248ef084420817747a218e70c462583f60703801f70783c01f70782000f787c3e00f787c220ef08442000f787c3c0cf184c2000f787c20037647239037647221017747a3d017747a210e70c462101e7eff63a3e7ef261a3e7efa64a3e7ef865a1e7ef861a1e7ef860a1e7afa60a1e7af86121e70f96321e70f96221e70f87c21e70f86020e78fc7e20e78fc602067cfe7f23266f379a3266f378a0c79fcf9e2c69f4fceec09c4e062c69f4f860c79fcfc60c79fcf86246df6f96047dfefd6007fffffe007fffefe007fffe3e803fdfede007ffffdec01fcfe1e007ffff9e007ffffee007fffeee007fffe6e007ffffce007ffff8e007ffde3e0c79fce64007fffe7c007ffffbc007fffe3c007ffffdc007fffe5c007ffbe7c007ffffec007fffeec007fffe6c007ffffac007ffffcc007fffecc007fffe4c007ffbe6c007ffbe2c007fffe64007fffe24007ffffc4007fdff44007ffee6c007fdfff8007fffe78007fdff68007fffe28007fdff28007fffe48007fffe08007fdbf68007ffdef8007ffde38007fdfff0007fdff60007fffe20007fdff20007ffff80007fffe00007fdff00007fc7fc0007ffbe20007fdbf20007ff3e60007ffde10007fddf10007ff9e30007ffde00007fc5fc0007ff9e20007ffee48007ffee08007fdef08007fdee08007ffce18007fdcf18007fdce18007fc0ff8007ffce08007fc0e00007fc07fc007fc06fc3c61ffc1f3c61fdc4f1c71fdc0f1c71ffc073c61f1c771c71f9c271c71f8c3f1c71f8c2f3465f2c7f1475fac3f1475fac1f1c71f8c070c79fcc273465f2c171475fac17007fffc7f007fffc3f007fffc1f007fffc6f007fffc2f007fffdfd007fffc2d007fffc0d007fffc45007ffec2d007fffc29007fffc09007fffc01007ffbc21007ffdc11007ffec09007fcf983007fc99b3007fcc99b007fc89bb007fc21ef007ff007f007fe00ff007fc01ff007fc00ff007fc01ef007bc203f007ffbc20007fe00fe007fc01fe007ff0000007fc0000000bfa1c000003ffff00000dfbf00003fe000000001ff000000000 else
    if i < 4096 then 0xff8fbf3f9ffbfa7319ff9fb7399ff8fbf3d9ffbfa3339ff9fb33b9ff9fb73a9ff8fbf3e9ff9fb7389ff8fbf3c9ff9fb3389ff9fb53b9ff8fbd3f9ff9fb5399ff8fbd3e9ff9fb5389ff8fbd3c9ff9bb33b9ffbfa3301ff9fb3381ff8fbb3c1ffb7a7321ff97b73a1ff87bf3e1ff9fb1391ff8fb93d1ff97b53b1ff87bd3f1ff8fbd3c1ff8bbf3d1ff9bb33b1ff8bbb3f1ff9bb3381ff9fb0399ff8fb83d9ff97b43b9ff87bc3f9ff87bc239ff87bc3d9ff87bc219ff87b83f9ff87b0379ff9fb0389ff8fb83c9ff97b43a9ff87bc3e9ff97b4389ff87bc3c9ff93b63b9ff83be3f9ff83be3d9ff83be3e9ff83be3c9ff97b43a1ff87bc3e1ff97b4381ff87bc3c1ff87bc381ff87bc201ff97b03a1ff87b83e1ff87b83a1ff87b0361ff87b0261ff87b83c1ff87b8381ff87b0201ff93b63b1ff83be3f1ff93b6391ff83be3d1ff83ba3b1ff83be3e1ff93b6381ff83be3c1ff83be381ffff0f67fff9f3f7ffffff176ffffbf377ffffff076ffffbf277ffffff0767fff9f377ffffff0763fffff0f65fff9f3f7dfffff0f61fffff0765fff9f377dfffff0761fff8f3f7dfffff0b67fffff0b63fffbf237ffffff0367fffff0363fff8f3b7ffffff0b61fffbf237dfffff0365fff9f337dfffff0361fffbf2371fff9f3379fffb7277fffff70767ffff70763fffb72773fff97377bfffff17647ffff076c7ffff07647ffff07607ffff0b627ffff13667ffff036e7ffbf237e7ffff03667ffff03627ffff03647ffff03607ffb7277e7fff707667ff97377e7fff707627ffb727727ff97377a7ff873f7e7fff707607ff8f397d7ff8b3f7d7ff8b3b7f7ff9b337c7ff9b33787ffff0a65fff9f3a7dfff9f3a79fff9f327dfffff006ffffbf207ffffff0067fff9f307ffffff0063fffff006dfffff0065fffff0069fffff0061fffb7247fffff70467fff97347fffff70463fff873c7fffff70461fffe70c65fff873c7dfffe70867fff8b3a7ffff833e7ffff8b3a7efff9b327cfff9b3278fff8b3a7cfff833e7efff833e7cfff9b3079fff93347ffff93347bfff8b387d7ff833c7f7ff85197e7ff85187efffff1f6fbffbf3f7fbffff0f67bff9f3f7fbffff176fbffbf377fbffff076fbffbf277fbffff0767bff9f377fbff8f3f7fbffff1f6dbffbf3f7dbffff0f65bff9f3f7dbffff0f61bffff176dbffff076dbffff0765bff9f377dbffff0761bffdf1769bff9f3779bff8f3f7dbffff1b6fbffff0b67bffff1b63bff9f3b7bbffff0367bff9f337fbffbf2373bffdf136bbff9f337bbff8f3b7fbff9f337dbffff0361bffbf2371bffbf2361bff9f3379bff8f3b7dbff97377fbffb72773bffb72763bffb72761bff8f3f7ebff8f3f7cbff8f3b7cbff8f3d7fbff8f3d7ebff8f3d7cbff8b3f7dbff8b3b7fbff9f377d3ffbf27713ff8f3f7d3ffbf23733ffef0b673ff8f3b7f3ffff1f683ffff1f603ffff0f603ff9f377c3ffff07603ffbf27703ff8f3f7c3ffff1b623ffff0b623ff9f3b7a3ffbf33763ffbf237e3ffff03663ff9f337e3ffff03623ffbf23723ffdf136a3ff9f337a3ffef0b663ff8f3b7e3ff8f3b763ffff1b603ff9f337c3ffff03603ffdf13683ff9f33783ffef0b743ffef0b643ff8f3b7c3fff707663ff97377e3ffb727723ffd7176a3ff97377a3ffe70f763ffe70f663ff873f7e3ff873f7a3ffb727703ffb727603ff9737783ff9737603ffff01613ffdf11693ff9f31793ff8f397d3fff705633ff97357b3ff873d7b3ff8f3d7c3ff8b3f7d3ff8b3b7f3ff8b3b7e3ff9b33783ff8b3b7c3ff9f3a7dbff8f3a7abff9f3278bffb72660bffff1067bffff006fbffbf207fbffff0067bff9f307fbffbf2073bff8f387bbffff006dbffff0065bff9f307dbffff0061bffbf2071bffbf2061bffdf1069bff9f3079bffef0875bffef0865bffaf2875bff8f387dbff8f3879bfff7046fbfff70467bff97347fbfff70463bffb72473bffd7146bbff97347bbffe70c77bffe70c67bff873c7fbff873c77bff873c7bbfff70461bffb72461bffd71469bff973479bff973461bffe70c65bff873c7dbffe70867bffe70c66bff873c7abff8b3a7fbff833e7fbff833e7dbff8b3a7ebff8b3a7cbff833e7ebff833e7cbff9b3079bff93347bbffb724613ffff00603ffbf20703ffbf20603ff9f30783ffef08643ff8f387c3ffef08603ff8f38783fff704623ffb724723ffb724623ffd7146a3ff97347a3ffe70c663ffa72c763ff873c7e3ff873c7a3fff704603ffb724703ffb724603ffd714683ff9734783ff9734603ffe70c643ffa72c743ffc71c6c3ff873c7c3ff873c783ff97307a3ffe708663ffa728763ff87387e3ffe708623ff87387a3ffa728743ffe708603ffb326733ff833e7f3ff833e7b3ffb326713ff833e7d3ff833e793ff8b3a7c3ffa32e763ff833e7e3ff833e7a3ff9336783ffa32e743ff833e7c3ff833e783ff8b387d3ff93347b3ff833c7f3ff9334793ff833c7d3ff833c793ff83387f3ff93347a3ff833c7e3ff9334783ff833c7c3ff813f7fbff813f7bbff813d7fbff813d7ebff813d7cbffbe3ffffffbe3ff7fff9e3ffffffbe3ff3ffffe17effffbe37ffffffe07effffbe27fffff9e37fbfff8e3feffffbe3ffdfffbe3ff1ffffe17edffffe07edfffbe27fdfff8e3ffdffffe03effffbe23fffff9e33fbfff8e3bffffffe03edfff9e33f9fff8e3bfdfff8e3bedfff863ffffff863feffff8e3ffcfff8e3dfdfff8e3dfcfff8a3bfffff8e3fff7ff9e3ffd7ff8e3ff57ffee0be77ff8e3bff7ff8e3bf77fffe03ed7ffbe23e17ff8e3bf57ffbe3ff07ff9e37f87ff8e3ffc7ff8e3ff47fffe13e67fffe03ee7ff9e33fa7ffee0be67ff8e3bfe7ff8e3bf67ff8e3bfa7fffe03ec7fffe03e87fffe03e07ffbe23e07ffee0be47ff8e3bfc7ff8e3bf47fff607ee7fff607ea7fff607e27ff9637fa7ff863ffe7ff863ff27ffe60fe47ff863ffc7ff863fe47ff863bfa7ef8e37f47ffae29f57ff863dff7ff8a3bff7ff8a3bfc7ffce1aeefffce1aecffffe00effffbe20fffff9e30fffff9e30fbfffce18effffce18ebfffce18e3ffffe00edffffe00e9ffffe00e1fffee08e5fffce18edfff8e38fdfff8e38f5fffce18e9fff8e38f9fffce18e1fff8e38f1ffff604effffb624fffff9634ffffff604ebffff604e3fff9634fbfffe60cf7fffe60ce7fffa62cf7fffc61ceffff863cfffff863cf7fff863cfbfff863cf3fff8634fffff9634f9fff9634e1fffe60ce5fffa62cf5fff863cfdfff863ce5fffe60ce1fffa62cf1fff863cf9fff863cf1fffb620f3fff9630fbfffa628f7fff8638fffff8638effff8638e7fff8638fbfff8638e3fff8638edfff8638f9fff8630f5fff8630e5fef8e3cf9fef8e34f5fef8e34e5fff8e38fcfffce18e8fff8e38f8fffe60ce6fffa62cf6fff863cfefff863cf6fff863cfafff8634fefff863cf8fff8638fafff8638f8fff8a3afffff8a3afdfffa22ef7fff823efffff823efbfff8236fffff8a3afefff8a3afcfff823efafff8a38fdfff823cfffff963ee77ff863ce57ffb620f37fffe00e87fffe00e07ffbe20e07ffee08e47ffae28f47ffce18ec7ff8e38fc7ff8e38ec7fff604ea7fff604e27ffb624f27ff9634fa7ffe60ce67ffa62cf67ffc61cee7ff863cfe7ffc61cea7ff863cfa7ff863cf27fff604e07ffb624f07ffb624e07ff9634f87ff9634e07ffe60ce47ffa62cf47ff863cfc7ff863cec7ff863ce47ffe60ce07ffa62cf07ff863cf87ff863ce87ffc61ce07ff863cf07ff8634fc7ff8634ec7ffb620f27ffb620e27ffa628f67ffa628e67ff8638fe7ff8638ee7ffe608e27ffa628f27ffa628e27ff8638fa7ff8638ea7ff8638f27ff8638e27ff8630fe7ff8630f67ffb620f07ff9630f87ffa628f47ff8638fc7ff8638ec7ffa628f07ff8638f87ff8638e87ff8638e07ffa620f47ff8630fc7ff8630ec7ff8630f47ff8630e47efbe24f27efae2cf67ef8e3cee7efae2cf27efae2ce27ef8e34ee7ef8e34fc7ef8e34ec7ffe20ee77ffa22ef77ff823eff7ffa22ef37ff823efb7ff823ef37ff823ee37ff8236ff7ff823efd7ffa22ef17ff823ef97ff823ef17ff823aff7ff8a3afc7ffe20ee67ffc21eee7ff823efe7ff823efa7ff823ef27ff823efc7ffa22ef07ff823ef87ff823ef07ff9232fa7ff823afe7ff823afa7ff8a38fd7ff823cff7ff823cf97ff8238ff7ff8238fb7ff823cfe7ff823cfc7ffbc21fffffb425fffffbc21e0fffa42df6fffb425e0fff9435e0fff843dfcfffa429e6fffa429e4fff8439ecfff8439f8fefac2df6fef8c3deefefac25f4fef8c35fcfffe03ffffffe00ffffffe00fe7fffc03ffffffc01ffffffc01feffff803ffffff803feffff803fe7fff800ffff3fe03ffff3f800fe7fff803ffbfff803febfff803ff3fff803fe3fff801ff3fff800ffbfff8037fffff8037e7f1f8007e3fff9037e1fffc03fedfffc01ffdfffc01fedfff803ffdfff803fedfff803fe5fffe00ff9fffe00fe1fffa02ff1fffc01fe9fff803ff9fff803fe9fffc01fe1fff803ff1fff803fe1f3fe03ff9fff8037fdfff8037f5fff8027fdfff8007f9fff8007e1f1ff03ffdf1ff03fe1fffc01bfffffc01beffff803bfffff803beffff801bfffff803be7fff801bf7fff800bfffff803bfbfff803bebfff803bf3fff803be3fff800bfbfffe003fffffe003e7fffa023f7fff8033fffff8033effff8033f7fff8033e7fff8023fffff8003fffff8003e7fff8033fbfff8033e3fff8003fbf1ff03bfff1ff03be3f1ff003fff1ff003e3f1f803bfff1f8003e3fffa02bf5fff803bfdfff803bedfff803be5fff803bf9fff803be9fff803bf1fff803be1fff800bf9fff800be1fff8033fdfff8033edfff8033f5fff8033e5fff8033f1fff8033e1fff8003f9fff8003e1f3fe033f9f1f803bfdf1f8003fdf1f8003e1fefa82ff7fef883ffffef883feffef883ffbfef883febfef883ff3fef883fe3f6f881fe3fef8837fffef8837f7fef8807fffef8837fbfef8807e3f0ff83feff0ff81ffff0ff81feff0f980fe7f0ff807e3f0f883ffff0f883fe3f0f8807e3fef883ffdfef883ff9fef883fe9fef8837fdfef8837edfef8807fdfef8837f9fef8807e1fef883bfffef8833fbfff803ffefff803ffafff8037fefff803ffcfff803fecfff803fe4fff800ffcfff803ff8fff803fe0fff8027ecfff803bfefff803bfafff803be2fff802beafff800bfafff8003e6fff803becfff803bf8fff803be0fef883feefef883ffafef8833eefff803dfffff803dfbfff803dfdfff803de5fff800dfdfff803df9fff8035e5fff8039fffff8009fffff8039fbfff8039e3fff8009fbfff8001fffff8001fdfef8805fffff803dfefff800dfef3fe03dfefff803de2fff803dfcfff803de4fff800dfcfff803de0fff8039fefff8009fefff8039fafff8039e2fff8031fefff8001fefef8805e2fef8805e0ff7840ffff37e43fffff78407fff17f43fffff7843fe5ff7840ff9f17f43ffdff7840bffff7843be3ff78403fff07fc3ffff07fc3ffdf07fc3ffef07fc3fe0f07fc3be2f37e431e4f07fc3de6f07fc05fef37e00bfbf07f80ffff07f807e3f37e00be2f07f80fe6f07883ffef378039fbf07983dfff07883de3f37800de6f37800de2f17900de4f178005e0f378009e6f179009e6f178001e2f378009e4f07980de6f078805e2fefac2de67ff801bff7ef883fe97ff803fe07ff8037e47ff801bfe7ff801bf27ff800bfa7ff8033e67ff8003fa7ff803be07ef883fe27ef8837e67ef883fe87ef883fe07ff8001ff7ff803de07ff8039e27f7840ff97f78403ff7f78403e37ff801afffff8018fffff8000fffff8000fbfef8804fffef8804fdff78402ffff78402fbff78402e3f17f43afff17f43ae3f07fc3efffef8804e07ff8007e3bff803fe5bff800fe1bff8037e5bff803be7bff803be3bff8003e3bff803be5bff803be1bff8003e1bff8037e4bff8033e6bff8005e2bff800de4bff8005e0bf7840fe5bff803fe03ff8037e43ff803be23ff803be03ef8837e63ff8035e43ff8005e03ff8039e23ff8031e63ff800363fff80037efff800362fff80057c7ff8001627ff80007dfff800362b1ff03d603ff8001623ff803be3dff8039e3dff803de4dff803de0dff8039e6dff8039e2dff803de05ff8039e25ff803be39ff8033e79ff8023ef9ff803be19ff8033e59ff8023ed9ef8837e79ff8031e79ff8039e59ff8039e19ff8033e01ef8837e61ff8031e71ff803de01ff8039e21ff8007bffff800fb9fff8007bdfff8003bffff8005bffff800dbcfff8005bcfff8005bc7ff80033bfff803325fff80232dfef88073bfff80033efff800336fff80013bfcf980f3e7ff80013b7ef880439fff8003a39ff8003a19ff800723dff800336dff8003239ff80032a9ff8001239cf980f201ff8001231ff86b8a5aff87bc218ff87bc200ff87b0260ff87b0240ff8f3b7faff8f3b7e2ff8f397d2ff8f387daff973e7f2ff973e7b2ff97367f2ff97367a2ff8e38fdeff863cffeff863ce3eff863ce1eff863ce2eff823ee3effa22ef6eff863cff6ff8e38fc6ff863ce26ff863ce06ff8638e26ff8630e66ff8638e06ff8620e86ff823ee36ff823ee16ffa22ef66ff823efe6ff823efc6ff803fffeff803ffdeff803be5eff803be1eff8033e5eff8023e9eff803ffeeff803fe0eff8033feeff803be7aff803be5aff851860cff9f3f7f8ff9f3f678ffbf377b8ffbf376b8ffbf27738ffbf27638ff9f377b8ff9f37638ff9f3f7d8ff9f3f658ff9f3f798ff9f3f618ffbf37798ffbf37698ffbf27718ffbf27618ff9f37798ff9f37618ff8f3f7d8ff9f3b7f8ff9f3b678ff9f337f8ff9f337b8ff9f33638ff8f3b7f8ff9f3b618ff9f33618ff9f3f7d0ff9f37790ff8f3f7d0ff8f3b7f0ff9f3f780ffbf37600ffbf27600ff9f37780ff9f37600ff8f3f7c0ff9f3b7a0ff9f3b620ff9f337e0ff9f33660ffbf33620ffbf23720ffbf23620ff9f337a0ff9f33620ff8f3b760ff8f3b660ff9f3b600ff9f33640ffbf23600ff9f33600ff8f3b740ff8f3b640ff9737620ff873f760ff873f660ffb727600ff8f397d0ff9f307f8ffbf206b8ffbf20738ffbf20638ff9f30638ff8f387f8ff8f38778ff8f38678ff9f307d8ff9f30658ffbf20698ffbf20718ffbf20618ff9f30618ff8f387d8ff8f38758ff8f38658ff9734678ff97347b8ff9734638ff873c778ff873c678ffb724618ff9734798ff873c7d8ff873c658ffbf20708ff873c768ffbf20600ff9f30780ff9f30600ff8f38640ffb724720ffb724620ff97347a0ff9734620ff873c7e0ff873c760ff873c660ffb724600ff9734780ff9734680ff9734600ff873c7c0ff873c740ff873c640ff873c780ff87387e0ff87387a0ffbe3fffcffbe3fefcffbe3ff7cffbe3fe7cffbe2fffcff9e3fe7cffbe3ff3cffbe3fe3cffbe27ffcffbe37ebcffbe27e3cff9e37e3cff8e3fe3cffbe3ffdcffbe3fedcff9e3fe5cffbe3ff1cffbe3fe1cff9e3fe1cffbe27fdcff9e37e1cffae2fe1cff8e3fe1cffbe23ffcff8e3be3cff8e3be1cff9e3fe6cffae2fe0cff8e3fe8cff9e3de7cff8e3de3cffae2de1cff8e3de9cff8e3de1cff9e3de4cffae2de0cff8e3de8cff8e3de0cff9a3fe5cffaa2fe1cffaa2be2cffbe3ffd4ff9e3fe54ff9e37e14ff8e3fe54ff8e3fe94ff8e3fe14ff8e3be74ff8e3be54ffbe3ff04ffbe3fe04ff9e3fe04ff8e3fe44ff8e3fe84ff8e3fe04ffbe3be24ff9e3be24ff9e33e64ff9e33e24ff8e3bf64ff8e3be64ff8e3bfa4ff8e3bea4ff8e3be24ff8e2bea4ff8e3bfc4ff8e3bf44ff8e3be44ff8e3be04ff863ffe4ff863fe24ff863fec4ff8e3de14ff8e39eb4ff863de34ff8e3de04ff8e39ea4ff8e39e24ff8a3fe14ff8a3beb4ff8a3be34ff9a3be24ff8a3bea4ff9a3be04ff8a3be84ff9e32e2cff8e3afacff8e3aeacff8e3ae2cff8e3afccffbe20ffcffce18ebcff8e38fbcff8e38e3cff9e30e1cff8e38fdcff8e38f5cff8e38e5cffce18e9cff8e38f9cff8e38f1cff8e38e1cff8e28e9cff863cffcff863cefcff861cffcff863ce7cff863cfbcff863cf3cff863ce3cff8634ffcffa62ce5cff863cedcff861cfdcff863ce5cff863cf9cff863ce9cff863ce1cff8638efcff8618ffcff8638e3cff8e38e2cff8e38f8cff8e38e8cff8e38e0cff863cfecff863cf6cff863ce6cff863cfacff863ce2cff862ceacff8634fecff8a3ae3cff823efbcff8236ffcff8a3ae2cff8a3ae8cff8a3ae0cff823efacff8a38e9cff9234e7cff863ce34ff9e30e04ffae28e44ff8e38fc4ff8e38e04ff9634fa4ff863cfe4ff863cee4ff861cfe4ff863ce64ffc61cea4ff863cfa4ff863cf24ff863ce24ff862cea4ff8634fe4ffb624e04ff9634f84ff863cfc4ff863cec4ff863ce44ff863cf84ff863ce84ff863cf04ff863ce04ff8638fe4ff8638ee4ff8618fe4ff8608fe4ff8638fa4ff8638e24ff8630e64ffa628e44ff823efb4ff8236ff4ff823efd4ff823eed4ff8a3ae04ff823efa4ff823ee24ff8236fe4ff823ee44ffa22ef04ff823ef84ff8236fc4ff9232e24ff823ae64ff823ae24ff8a38e14ff823ceb4ff823ce34ff9234e14ff823cf94ff823cea4ff8419fecff803fffcff803fefcff801fffcff803ff7cff803fe7cff803ffbcff803febcff803ff3cff803fe3cff8037ffcff803ffdcff803fedcff801ffdcff803ff5cff803fe5cff803ff9cff803fe9cff803ff1cff803fe1cff9033fbcff803bffcff803befcff801bffcff800bffcff803bfbcff803bebcff803bf3cff803be3cff8033ffcff8033e7cff803bedcff803be5cff803bf9cff803be9cff803be1cff8033fdcef883febcef8807ffcff803ffecff803feecff803fe6cff803ffacff803fe2cff8037fecff803feccff803fe4cff803ff8cff8037fccff803be6cff801bf6cff800bfecff803bfacff803beacff803be2cff803bf8cff803be8cff803be0cff803dfbcff803de3cff803dedcff803de5cff803df9cff803de9cff803de1cff8035e5cff8039e7cff8039fbcff8039ebcff8039e3cff803de2cff803de4cff803de8cff803de0cff8039e6cff8039eacff8039e2cf7843be7cff803fe34ff803fe14ff803fe04ff8037e44ff803be24ff803be44ff803be04ff803de94ff803de14ff8035e54ff803de04ff801ae1cffbe2fef8ff9e0fff8ffbe27ef8ffbe37fb8ffbe37eb8ffbe27f38ffbe27e38ffbe37f98ffbe27f18ffbe27e18ffbe23ef8ffbe23f38ffbe23e38ff8e3bff8ff8e3bfd8ff8e3bed8ffbe27f10ff8e3fe10ffbe2ff00ffbe2fe00ffbe37e00ffbe27f00ffbe27e00ff8e3fe40ff8e3fe80ff8e3fe00ffbe23ee0ffbe23f20ffbe23e20ffae3bf60ffae3be60ff8e3bfe0ff8e3bee0ff8e3be20ffbe23f00ffbe23e00ff8e3be40ff863fe40ff863fe00ff8e3de10ff8e39eb0ff8e3de00ff8e39e20ff8e3ee08ff9e0afa8ffbe22e28ff8e3aee8ff8e3ae08ffbe20ef8ff9e30ff8ff9e30ef8ffbe20f38ffbe20e38ff8e38ff8ff8e38ef8ff8e18f78ff8e38e38ffbe20f18ffbe20e18ffae28fd8ffae28ed8ff8e38fd8ff8e38ed8ff8e38e58ffce18e98ff8e38e18ff8e30e58ff863cff8ff863cef8ff861cff8ff863ce78ff861cf78ffc61ceb8ff863ceb8ff863cf38ff863ce38ff8624ef8ff863ce58ff861cf58ff863ce98ff863cf18ff863ce18ff8638e78ff8638eb8ff8638e38ff8638e58ff8638e18ff8630e58ff8610f58ef8e34e58ef8e14f58ffbe20f08ff863cfa8ff863cea8ff863ce28ff8634ee8ff863cf88ff8630e48ff823ee38ff8236ef8ff8a3ae28ff8a3ae08ff8e38e50ffce18e10ff8e38f10ffc61ce30ffbe20f00ffbe20e00ff9e30e80ff9e30e00ff9e00f80ff8e38ec0ff8e38e40ffce18e80ff8e38e80ffce18e00ff8e38f00ff8e38e00ffb624e20ff9614f20ffa62ce60ff863cfe0ff863cee0ff863ce60ff861cf60ffc61cea0ff863cfa0ff863cea0ffc61ce20ff863cf20ff863ce20ff8634fe0ff8634e60ffb624e00ff863cec0ff863ce40ffa62ce00ffc61ce80ff863cf80ff863ce80ffc61ce00ff863cf00ff863ce00ff861cf00ff8634fc0ff8634ec0ff8614f40ff8634e00ff8638fe0ff8638e60ffa628e20ff8638ea0ff8638e20ff8608fa0ff8630ee0ff8630e60ffb620e00ffa628e40ffa628e00ff8638e80ff8638e00ff8630e40ff8610f40efae2ce00ef8e34e40ef8e14f40ffb226f30ffa22ee70ff823eef0ff823ee70ffc21eeb0ff823ee30ff8236ff0ff8236e70ff823ee90ff823ee10ff8236fd0ff8236e50ff8236e10ff823aeb0ff8236e60ff823ef80ff823ef00ff8236e40ff8236e00ff8409fa8ff803fff8ff803fef8ff801fff8ff803fe78ff801ff78ff803ffb8ff803feb8ff803ff38ff803fe38ff803ffd8ff803fed8ff803fe58ff801ff58ff803ff98ff803fe98ff803ff18ff803fe18ff8017fd8ff8037e58ff803bff8ff803bef8ff801bff8ff803be78ff801bf78ff800bff8ff803bfb8ff803beb8ff803be38ff801bf38ff800bfb8ff8033ff8ff8033ef8ff8033e78ff803bed8ff801bfd8ff803be58ff801bf58ff803bf98ff803be98ff803be18ff801bf18ff8033fd8ff8033ed8ff8013fd8ff8033e58ff8013f58ff8033e18ef883fef8ef883fe78ef883feb8ef883fe38ef881ff38ef8837ef8ef8837e78ef8817f78ef8807e38ef883fe98ef8807e18ef8833e78ff803fe68ff8037e68ff803fec8ff803fe48ff803ff88ff803fe88ff803fe08ff8037fc8ff8037e48ff8037e08ff803bfe8ff803bee8ff801bfe8ff803be68ff801bf68ff803bea8ff803be28ff803bf88ff803be08ef883fe28ef8837e68ef8837e48ff803de38ff803de58ff803df98ff803df18ff803de18ff8035e58ff8039eb8ff8039e38ff8039e58ff8039e18ff8039ea8ff8039e28ffbc21e00ffb425e00ffa429e40efac2de60ff801fff0ff803fe90ff803fe10ff801bff0ff803be70ff800bff0ff803beb0ff803be50ff803be10ff803fe40ffe03fe00ffe00fe00ff803ff80ff803fe80ffc03ff00ffc01fe00ff803ff00ff803fe00ff801ff00ff800ff803f800fe00ff8037e40ff8017f40ff8027ec0ff8007fc0ff8037e00ff8007e001ff03ffc01ff03fe001ff007e001f803ffc01f803fe001f8007e00ff800bfe0ff803bea0ffc01be20ff803bf20ff803be20ff801bf20ff800bfa0ffe003e60ffa023f60ff8033fe0ff8033ee0ff8033e60ff8013f60ff8023ee0ff8003fe0ff8003e603fe033fe0ff8033e20ff8003fa0ff8003e201ff03bfe01ff03be201f8003e20ff803be40ff803be00ff801bf00ff801be00ff800bf80ff800be00ff8033e40ff8013f40ff8023ec0ff8003fc0ffe003e00ff8033f80ff8033e80ff8033e00ff8003f80ff8023e00ff8003e001ff03be001ff003fc01ff003e00ef883fe20ef881ff20ef880ffa0ef8837e60ef8817f60ef8807fe0ef8837e20ef8827ea0ef8807fa0ef8807e200ff83ffe00f980fe600ff807e200f883ffe00f883fe200f8807e20ef883fe00ef881ff00ef8837e40ef8817f40ef8807fc0ef8837e00ef8827e80ef8807e000ff83ffc00ff83fe00ef883be20ef8813f60ff803de90ff803de10ff8035e50ff8035e10ff8039eb0ff8039e30ff8019f30ff8009fb0ff8031e70ff8039e10ff8019f10ff8031e50ff8011f50ff8001fd0ef881df30ef8835e70ef8805ff0ef8835e50ef8805fd0ff803de80ff803de00ff8005e003fe035f80ff8039ea0ff8039e20ff8019f20ff8009fa0ff8009e20ff8031e60ff8011f60ff8001fe0ff8001ee0ff8031e20ff8001fa0ff8001e20ff8039e00ff8019f00ff8009f80ff8031e40ff8011f40ff8031e00ff8001e003fe031f80ef8805e20ef8805e00f7843fe10f7840ff9037e43ff90f78407fd0f78407e1017f43ffd0f7843be30f7840bfb0f7840be30f78403ff0f78403e3017f43bff0f7843be10f78433e5007fc3ffd007fc3be2007fc3dff007fc3de3037e431e4037e00bf9037e00be2037e00be00378039fb0378039f9037800de00378009e20179009e60178001e20378009e00179009e40178001e0007980de60078805e20ff801ae28ff801ae08ff8000ff8ff8000ef8ff8018e18ff8000ed8ef8804fd8ff8000e28f78402ff8f78402e78f78402e38ff801ae00ff8018e00ff8000e00ef8804e20ef8804e00f78402e1017f43afd0ff80077c4ff800b784ff80097b4ef880d624ef8805624ff80007dcff80006dcef88047fcef880463cef880c62cef880466cff8000600ef88046001df100fc4ff8007bc2ff8003bc2ff8005bc2ff8009ba2ff8001be2ef88073e6ef880d3a6ef88053e6ef88043def784023feff8003a60ff8003a00ff8009a20ff8001a20ff800f204ef8807224ef880d200ef8805200ff80002001cf180fc40cf9b0e64ff9e0fdfdff8e07dfdff8e05dfdff8a03df5ff861cdfdff8618dfdff8e00dc5ff861cde5ff8206de5ff801fdfdff801bdfdff8003dfdff8e18d39ff861cd39ff863cc19ff8618d39ff863cc29ff863cc21ff861cd21ff863cc01ff823ec81ff823cc91ff801fd79ff803fc39ff801fd39ff801fd59ff801fd19ff801bd39ff803bc99ff803bc19ff8003d99ff803fc89ff803fc09ff801bd69ff800bdc9ff8003dc9ff803dc99ff803dc19ff8039c39ff803fc01ff801fd01ff8037c41ff803bc21ff801bd21ff801bd01ff8003dc1ff8033c01ff803dc11ff8039c31ff8019d31ff8031c71ff8031c11ff8011d11ff803dc01ff8039c21ff8031c61ff8011d41ff8031c01ff8011d01ff8000df9ff8000de9ff800b585ff800a58dff9e3f87fff9e0f9ffffae3f8ffffae1f9ff else
    if i < 6144 then 0xfffff3e60ffffe3ee0ffffc3fe0fffff3e20ffffe3ea0ffffc3fa0ff9ff3fa0ffefebee0ffefcbfe0ffefebe60ffefcbf60ff8ffbe201ffffbfe0fffffbf00fffffbe00ffffdbf00ffffdbe00ffbffbe00ffffebe80ffffcbf80ffffcbe00ff9ffbf80ff9ffbe00ff9fcbf80fffff3e40ffffd3f40ffffe3ec0ffffc3fc0ffffc3e40fffff3f80fffff3e00ffffd3f00ffffe3e80ffffc3f80ffffe3e00ffffc3f00ffffc3e00ff9ff3e00ff9fc3f803f9fc3e00ffeffbe40ffefebec0ffefcbfc0ffefebe40ffefcbf403feff3e401f8fc3e00fff7ffe20fff7dff20fff7cffa0fff7f7e60fff7d7f60fff7e7ee0fff7c7fe0fff7c7ee0fff7c7e60fff7f7e20fff7e7ea0fff7c7fa0fff7e7e20fff7c7f20fff7c7e20ff97f7fa0ff97c7fa0ffe7ffe60ffe7efee0ffe7cffe0ffe7cff60ffe7cfe60ffc7dfee0ff87fffe0ff87dffe0ff87cffe0ffe7efea0ff87ffe20ff87cffa0ff87c7fe01ff7fffe01f87c7e20fff7ffe00fff7dff00fff7dfe00fff7f7e40fff7d7f40fff7d7e40fff7c7fc0ff97f7fc0ff97f7e40fff7f7e00fff7d7f00fff7e7e80fff7c7f80fff7c7e80fff7c7e00ff97f7f80ff97f7e00ffe7ffe40ffe7efec0ffe7efe40ffe7efe80ffe7efe00ff87dff00ffc7f7ec0fff7fbe20ff97fbe20fff7f3e60fff7d3f60fff7d3e60fff7f3e20fff7c3fa0fff7c3e20ff97f3fa0ff97f3e20ffe7fbe60ffe7ebee0ffe7cbf60ff87fbfe0ffe7ebe20ffe7cbf20ffc7dbea03f87cbe20ffc7d3e607f87c3ee0ffc7d3e201f87c3e20fff7fbe00fff7f3e40fff7d3f40ff97f3e40fff7f3e00fff7d3f00fff7d3e00ffe7fbe40ffe7ebec0ffe7ebe80efffffe20effff7e20efefffe60efefefee0efefefea0efefefe206f8fdfe200fffffe600fffcffe00fffcfe600f9fcffe00f9fcfe60efffffe00efefffe40efefffe00efefefe80efefefe00efefcff00efcfd7fc00fffffe00ffffc1fd0ffffc1f90fff7c5ff0fff7c5f70fff7c5e70fff7c5fb0fff7c5e30ff87fdff0ff87cdff0ff87cdfb0ff87c5ff0fff7c1fb0ff97f1fb0ff87f9e30ff97c5fa0fff7c5e00ff93c7fb0ff83f7e70ff83fffd0ff83fbff03ffbfff80ff9bc7f80ff93c7fa0ff83ffe00ff83c1ff0ff83c1fd0ff83c1e00ef8bc5e2007ffffff007fffffd007ffffe0017f7f9e3037eff1e4017f7fde6017f7f9e6017f7c1fe017f3cbff017f3c3e3017f3cbe601783fbfe01793f9ff01783f9e30379bc9e00378bc9e001793cde601783c5e201793c9e601783c1e20ffffdaff8ffffd2ff8ffb7e6ff8ff8ffae68ff8ffae28ffffdae08ff9fcaf88ff9ff2e08ff9fc2f88ffb7e6fa8ff87fee28fff7d2f68ffffd8ff8ffffc0fb8ffefc8ff8ff8ff8e78ff8ff8e38ffffd8e18ffffc0fd8ff8fc0fd8fff7c4ff8ffb7e4ff8fff7c4fb8fff7c4fd8fff7c4f98fff7d0f78ff8fc0fc8ff97c4fa8ff87ccfe8ff93c6fb8ff83ceff8ff93c6f88ff8bc0ff81ffbf8ff8ff8bc0fd8ffffc0e00ff87ccfe0ffb7e4e00fff7c0e00efffc4e20efffc4e00ff83cefc0ff81f7e78ff81fbff8ff81fbfd8ef89ffff8ef89fffd8f785c7ff817f5ffff8ff81fbe00ef89ffe00ff81c0ff8ef89c4ff80ff9fce60ef89c4e00ffffcf784ffffc77c4ffffdb724ffffcb7a4ffffc37e4ffffcb784fffff3644ffffc37c4ff9ff3644ffffc3784ffffc3704ffffc3604ffbfe3604ff9ff3604ffefcb7c4ffefcb744fff7c77e4fff7c77a4fff7c7624ffb7e7624ff97f7624ffffc1794ff9ff1614fff7c57f4fff7c57b4fff7c5734fff7c5634ff97f5634ffefca72cffefca70cffefc873cffffc079cffffc071cff9ff061cfff7c47fcfff7c47bcfff7c473cff97f463cfff7c479cfff7c07fcfff7c07bcff9ff3600ffefcb640ff8ffb7c0ff8ffb640ffefcb600fff7c7660fff7c7620ffb7e7620ffe7cf660ff87ff7e0ff87ff6e0ff87ff660fff7c7600ffe7cd650ff9bf3660ff8bfb620ff87fc7f8fff7c4628ff97f4628ff83fe678ff83fe608ffffc0600ff9ff0600fff7c4620ff97f4620fff7c4600fff7c0600ff83fe670ff8bf8600ff86ffe24ff86fde34ff86fce1cff80f7e7cff80fffdcff80fbffcff80fbfdcff80ffe04ff80f3e64ff80fde04ff9ec3e60ff8ec3e20ff86c7e20ff8ac7e00ff9acbe20ff8efae28ff9ecaf88ff9ef2e08ff9ec2f88ff8efae08ff8ef8e38ff8ac0e00ff80fbe20ff80fbe00ff80f3e00ff80c5e00ff8ed075cff8ec07dcff8ac27ccff86c47c4ff8ac07c4cf98cf664ff86c4630ff80c3638ff80c06001df3c4fe40df9fce04fff7c7ba2ffe7cfbe2ffffcf386ffffc7386ffffdb326ffffcb3a6ffffc33e6ffffc33a6ffffc3326ffffcb386fffff3246ffffc33c6ffffc3386ffefcb346fff7c73e6fff7c73a6fff7c7326fff7c5336fff7c5236fff7c439eff9ff3384ffb7e7324ff97f73a4ff97f43bcff97f43acffffdf200ffcfdb280fff7c7260fff7c7220ffe7cf260ff87ff3e0ffc7df2a0fff7c7240ffcfda3a8ffcfda388ffcfd83b8ff9f73786ffb767726ff97777a6ff8b7f7d6ff9b737b6ff97747beff97747aeff837e7feff8b787d6ff9f73782ff8f7b7c2ffb767722ff877f6e2ff877f662ff97747a2ff817d7faff8e7afaeff8e7af8eff8e78fbeff867cffeff807fe3eff8077e7effb767620ff97777a0ff8e7be04ff9e4afa8ff9e42fa8ff8e6aea8ff8e6ae88ff8e68eb8ff8047fc8ff8e47bc6ff9e43be6ff8e43bc6ff8a47bd6ff9a4bbb6ff8a43bf6ff8a40bd6ff8045bfeff8e423eeff8e5037eff8e403feff8a423feff8a403d6ff80403beff8045a38fff7cf5bfffffc3d9dfffff3c79ffffc3d81fff7c7da1ffe7cfde1ffffc1d91ffe7cddf1ffffcb5a5ffffdb9ffffffda81fffffda817ffb7e69f7ffb5e79efffffff8fbffffff8dbffffdf9dbffffff85bffffcf9dbffffff89bffffdf91bffffdf81bfffffb8fbffffcb9fbffffdb93bffffdb83bfffff387bfffffb8dbfffffb89bffffdb91bffffdb81bffffcb81bfffff385bffffc39dbfff7ff8fbfff7df9bbfff7df93bffffcf9d3ffffdf803fffffb823ffffdb923ffffdb823fffff38e3ffffdb903ffffdb803ffffcb983ffffcb803fffff3843fffff3803fff7df923fff7f7863fff7d7963fff7c79e3ffe7cf9e3fff7e58f3ffe7cd9f3ffffff0ffffffdf1ffffffcf1ffffffdf13fffffcf1bfffffc71ffffffc717fffffc703fffffff0dfffffdf1dfffffcf1dfffffff01fffffdf01fffffcf19ffffff705fffffc71dfffffc70dfffffc715fffffe709fffffc719fffffc711fffffc701ffffffb0ffffffdb1ffffffcb1fffffffb0bfffffdb1bffffffb03fffffdb13fffffdb03fffffcb1bfffffd31fffffff307fffffc31ffffffc30ffffffc317fffffe30bfffffc31bfffffe303fffffc313fffffc303fffefcb17fffefcb07ffffffb0dfffffdb1dfffffcb1dffffffb09fffffdb19fffffdb11fffffdb01fffffcb19fffffcb01ffffff30dfffffd31dffffff305fffffc31dfffffc30dfffffc315fffffe309fffffc319ffff7df1fffff7cf1fffff7df1bffff7df13ffff7cf1bffff7d71fffff7d717ffff7c71fffff7c70fffff7c707ffff7c71bffff7ff09ffff7cf19ffff7c70dffff7d31ffefcfdf1bfefcfd707fefcfd705fefcfc709fffffcb18fffffc31cfffffc314fffffc310fffffdf1d7ffffcf1d7ffffc7197ffefeb077ffefcb177ffefcb077fffffb017ffffdb117fff7f7077fff7d7177ffffff087ffffff007ffffdf107ffffdf007ffffcf187ffffc71c7ffffc70c7ffffc7187ffefcf1c7fffffb027ffffdb127ffffdb027ffffcb1a7fffff3067ffffc31e7ffffc30e7ffffc3167ffffe30a7ffffc31a7ffffe3027ffffc3127ffffc3027ffefcb1e7ffefeb067ffefcb167ffefcb067fffffb007ffffdb107ffffdb007ffffcb187fffff3047ffffd3147ffffc31c7ffffc30c7ffffc3147fffff3007ffffd3107ffffe3087ffffc3187ffffe3007ffffc3007ffefcb1c7ffefeb047ffefcb147ffefcb047fff7df027fff7cf1a7fff7f7067fff7d7167fff7d7067fff7e70e7fff7c71e7fff7c70e7fff7c7167fff7f7027fff7d7127fff7d7027fff7e70a7fff7c71a7fff7c7127fff7c7027ffe7cf1e7ffe7cf167ffe7cf067fff7cf187fff7d7147fff7c71c7fff7c70c7fff7c7047fff7e7087fff7c7187fff7c7007ffe7ef0c7ffe7cf1c7ffe7cf147fff7d3167fff7c30e7fff7d3027ff87fb1e7fff7c30c7fff7c3187efefcf107ffffc11d7ffffc1197ffffc1017fff7c51f7fff7c51b7fff7c5137fff7c5037ffffde1ffffffda1fffff7de1bfffffde00fffffda00ffff7d606ffff7c61effff7c61affff7c618ffff7d216ffff7c20cfffe7da14fefefde16ffffff01fffffff00ffffffd01ffffffe01ffffffc01ffffffc00ffffffc007fff9ff01ffff9ff007f3ffff01ffffffc01bfffffc013fffffc003fff9ff01bfffefc81ffffefc817fffafe817fffefc813fffefc803fffffd801fffffe01dfffffe00dfffffc01dfffffc00dfffffc005fff9ff01dfff9ff005ffffff019ffffff009fffffd019ffffff001fffffc019fffffe001fffffc011fffffc001f3f9fc001fffefc81dfffefc815fffefc805fffefc811fff8ff801f1ffff81df1f8fc001ffff7e41fffff7e40fffff7c41fffff7c40ffffb7e40fffff7c417ffff7c407fff97f41ffff97f407ffff7c41bffff7c40bffff7e403ffff7c413ffff7c403fff97f41bfff97f403fffe7fc1ffffe7fc07fffe7cc1ffffe7cc17fffe7cc07fffc7fc0ffffc7dc1ffffc7dc0ffff87fc1ffff87fc07fff87cc1ffffe7cc1bfffe7cc13fffe7cc03fffc7dc0bfff87fc1bfff87fc03fff87cc1bf3fe7fc1bfffc7d40ffff87c41ffff87c403ffff7c41dffff7c40dfffb7e41dffff7c419ffff7c409ffff7c411ffff7c401fff97f419fff97c419fffe7cc1dfffe7cc15fffe7cc05fffc7dc0dfff87fc1dfff87dc1dfff87cc1dfffe7cc19fffe7cc11fffe7cc01fffc7dc09fff87fc01fff87c401f1ff7fc1df1f87c401ffff7c01fffff7c00fffff7c017ffff7c01bffff7c00bffff7c013ffff7c003fff97f01bfff97f003fffe7c81ffffe7c80ffffe7c807fffc7d81ffffc7d80ffff87f81ffff87f807fff87c81ffffe7c81bfffe7c813fffe7c803fffc7d81bfffc7d80bfff87f803fffe7c017fffc7d01ffffc7d007fff87f017fff87c01ffffc7d01bfff87c003f9fb7d81ff1ff7f81ff1ff7f803f1ff7c01ff1ff7c003f1f87f81ff1f87c01ff1f87c003ffff7c01dffff7c00dffff7c019ffff7c009fffb7e019fffe7c81dfffe7c80dfff87f81dfff87f805fffe7c819fffe7c811fffe7c801fff87f801f3f87c801fffe7c015fffc7d01dfffc7d005fff87f005fff87c01df3fe7f005f3fe7c01dfffc7d011fffc7d001fffc7c009fff87e019fff87e001fff87c001f7f87c001fefffc41ffefffc41bfefffc403fef9ff41bfef9ff403fefefcc1ffefefcc1bfefefcc03fef8ffc1bfef8ffc03f6f8fdc03f2f8ffc1bf2f8fcc03fefefc417fef8ff407f2fefc407f0f9fcc07fefffc41dfefefcc1dfefefcc19fefefcc09fefefcc11fefefcc01fefefc415fefcfd41dfefcfd40dfffffc018fffffc000ffff7c41affff7c402fff97c41afffe7cc1efffe7cc06fff87cc1efff87cc1afffe7cc00f1ff7c01ef1ff7c002fffe7c804fff83fe1ffff83fa1ffff83c618fff83fa02fff83fa00f3ffbf01ffff9bc01bfff8bc01ff1ffbf81ffff93c41bfff93c419fff83c01ffff83c000fef8bc402f07fffe1ff07fffe1df07fffe00f17f7fc1ff17f7f81ff379bc004f378bc800f1793cc06f1783c402f1793c806f1783c002fffffda007ffffd2047ffb7e6007fff7d2067ffffc00d7ff8ff8197ff8ff8017ff8fe8097ffb7e41f7ff87fc1b7ff87fc037ff87ec0b7ffb7e4017fff7c0097ffffd8007ffffc0007ffefc8047ff8ff8187ff8ff8007ff8fe8087ffb7e41e7fff7c4027ffc7dc0e7ff87fc1e7ff87cc1e7ff87c4067ffb7e4007ffe7cc047fff7c0027ffe7c8067fff7c0087ff83c4037ff83c81f7ff83c01f7ffb5e51ffffb1e71ffff81ff1ffff81cf1bfef89ff1ffef89ff1dfff81c11fff785c71fff785c703f17f5ff1ffff81fb007ef89ff027ef89ff007ff81c01ffef89c41fff785c21ff17f5fa1ffff81c0007ef89c4007fff7c7043ff9ff007bffffc003bffefc803bffffc001bffefc805bff8ff81dbffefc801bfff7c403bff97f403bffe7cc07bff87fc1fbff87fc0fbff87fc07bff87fc1bbff87fc03bffe7cc05bffe7cc01bffe7cc06bff87fc06bff8bfa02bff83fe04bff83fe00bff9bf005bffffc0003fff7c4023ff97f4023ffe7cc063ff87fc063fff7c4003ffe7cc043ffe7c8063fff7c0003ffe7c8043ff83fe043ff83fe003ff8bf8003ff86fc83fff86c49ffff86fc8dfff86fc81fff86c49dfff96f09bfff86f89ffff86f89bfff8ef09d7ff8ef09c7ff86fc807ff82fe807ff80ff9dfff80fb9ffff80ff807ff80fd807ff8ec083bff9ec081bff8ef881bff8ec081bff86c483bff86c481bff86c083bff86f885bff8ac282bff8ac280bff9ac085bff8ac0803ff80c7983ff80fb823ff80fb803ff80c5803ff8ec01d7ff96c4077ff86cc1f7ff86cc077ff8ec01c7ff86c4033ff86c4023ff82c6023ff82c4023fff7c403dff97f41bdff97f41adff87f81adffffc0039ffefc8059ffcfd80d9ffcfd8199fff7c40b9fff7c4039ffe7cc079ffc7dc0f9ff87fc1f9fff7c4019ffe7cc059ffe7c8039ffe7cc069ff87fc1e9ffe7cc061ffe7cc041ffe7cc001ffe7c8061ffe3ce071ff97745bfff977459fff97745afff977458fff87785afff8b7a5ffff837e5ffff9b7258fff837c5ffff8b785d7ff97745bbff877c5fbff877c47bff877c46bff837e5fbff837c5fbff837e5f3ff837e413ff9e70dffff8e78d9fff867cc3fff8678dbfff8670ddfff8e70d47ff867cc27ff8674d67ff827ec37ff827ec17ff877c5f9ff837c411ff867cc3dff867ccddff867cc5dff867cc1dff867cc05ff807dc05ff8e68c99ff866cc81ff8664cc1ff8047dc9ff8e409ffff9e4099fff8e409dfff86449ffff8a429dfff9a429cfff8a409d7ff80459ffff8045801ff9644075ff864c035ff8644175ff8644165ff8045005ff86440b1ff8644031ff8644021ff8246031ff8244031fff7c745afff7c7440ffffc38c2ffffc3842fff7c78e2ffffc70feffffc707effffc703effffc70deffffc705effffc301effefcb05effffc706effffc702effffc304effffc507effffc503effffc506efffbc705effffc3006ffefcb046fff7c7026ffffc1056ffffc1016ffefc9056ffffc001effefc805efff7c407efff7c403effe7cc07eff87fc1feffe7cc01effe7c807efff7c402effe7cc00efff3c603effffc005affb5e780cffffdb818ffffcb9f0ffffdb800ffffcb980ffffd3840fff7d7860fff7d7840ffb5e5810ffffdf1fcffffdf0fcffffcf1fcffffcf07cffffdf1bcffffdf0bcffffdf13cffffdf03cffffcf1bcffffcf03cffffd70fcffffc71fcffffc70fcffffc707cffffc703cffffdf1dcffffdf0dcffffcf05cffffdf09cffffdf01cffffcf01cffffc705cffffc711cffffc701cffcfdf0dcffffdb1fcffffdb0fcffffcb03cffffc31fcffffc30fcffbfe31fcffffc317cffffc307cffffc313cffffc303cffcfdb0fcffffdb01cffffcb01cffffc31dcffffc30dcffbfe31dcffffc315cffffc305cffffc301cffb7e71fcffffc31ccffffc304cffffc300cffffc500cfffbc306cffffdb1f4ffffcb1f4ffffcb074ffffdb134ffffcb1b4ffffc3034ffffdf184ffffdf084ffffdf104ffffdf004ffffcf184ffffcf004ffffc7044ffffdb024ffffcb024ffffc30e4ffbfe31e4ffffc3164ffffc3064ffffc3124ffffc3024ffcfdb0e4ffffdb104ffffdb004ffffcb004ffffc31c4ffffc30c4ffffc3144ffffc3044ffffc3004fff7cf1a4fff7cf024fff7d7164fff7c71e4ffb7e71e4fff7c7064ff97f71e4fff7c71a4fff7c7124fff7c7024ffe7cf1e4fff7d7044fff7c71c4fff7c7044fff7c7184fff7c5034ffc7dd0f4fffbc7014fffbc3034fffbc3044ffffca07cfff7c61acfff7c602cffffc00fcffbfe01fcffffc007cffffc003cffffc01dcffffc00dcffbfe01dcffffc015cffffc005cffffc019cffffc011cffffc001cfff7c41fcfff7c40fcffb7e41fcfff7c417cfff7c407cff97f41fcfff7c41bcfff7c40bcfff7c403cffe7cc17cffe7cc13cfff7c40dcfff7c419cfff7c409cfff7c401cffe7cc1dcffe7cc05cffe7c81fcffe7c807cfff7c402cffe7cc06cfff3c603cffe3ce07cfffbc202cfffbc200cffe3ce06cffe3ce04cff81fb0fcffffdf1f8ffffdf0f8ffffcf078ffffdf1b8ffffdf0b8ffffdf138ffffdf038ffffcf038ffffc71f8ffffc70f8ffffc7078ffffc7038ffefcf078ffcfdf0f8ffffdf0d8ffffcf058ffffdf198ffffdf098ffffdf118ffffdf018ffffcf018ffffc70d8ffffc7058ffffc7198ffffc7018ffbfe7118ffdfd7098ffffdb0f8ffffcb078ffffdb138ffffdb038ffffcb038ffbfe31f8ffffc3078ffffc31b8ffffc3038ffbfe3138ffdfd30b8ffffcb058ffffdb018ffffcb018ffffc3058ffffc3198ffffc3018fff7cf038fff7c7078fff7df018fff7cf018fff7d7058fff7c7058fff7c7018efcfdf0b8efcfd7058ffffc7028ffffc3008ffffc5038ffefcd078ffffc5028ffffc5008fffbc7018fffbc3028ffffc7030ffffc7190ffefcf050ffcfdf0d0ffffc3030ffefcb170ffefcb070ffcfdb0f0ffffc30d0ffffe3010ffefcb050ffffdf100ffffdf000ffffcf000ffffc70c0ffffc7040ffffc7180ffffc7080ffbfe7100ffefcf040ffcfdf1c0ffcfdf0c0ffffdb120ffffdb020ffffcb020ffffd30e0ffffc3060ffffc31a0ffffc3020ffbfe3120ffdfd30a0ffefcb160ffefcb060ffcfdb1e0ffffdb000ffffcb000ffffd3040ffffc30c0ffffc3040ffffc3180ffffc3080ffffe3000ffffc3100ffffc3000ffefeb040ffefcb140ffefcb040ffcfdb0c0fff7cf020fff7c70e0fff7c7060fff7c71a0fff7c7020ff97f71a0ffe7cf1e0ffe7cf160ffe7cf060fff7df000fff7d7040fff7c70c0fff7c7040fff7d7000fff7c7080fff7c7000ffe7cf1c0ffe7cf040ffe7cb060fff7d3000efcfd7040ef8ff7140ffffc1190ffffc1010ffdfd1090ffefc9050fff7c5030ffe7cd170ffe7cd070ffe7cd050ff87f91f0ffefc9040fffbc7010fffbc3030ffebcb070fffbc3000ffefca168ffefca068ffefca048ffffc00f8ffbfe01f8ffffc0078ffffc0138ffffc0038ffbfe0138ffefc8178ffefc8078ffcfd80f8ffefc8038ffcfd80b8ffcfd8038ffffc01d8ffffc00d8ffffc0058ffffd0018ffffc0198ffffc0118ffffc0018ffefc8158ffefc8058ffcfd80d8ffcfd8098ffcfd8018fff7c41f8fff7c40f8ffb7e41f8fff7c4078ff97f41f8fff7c41b8fff7c40b8fff7c4138fff7c4038ffb7e4138ff97f41b8ffe7cc1f8ffe7cc0f8ffe7cc178ffe7cc078ffa7ec178ffc7dc1f8ffc7dc0f8ffe7cc038fff7c40d8ffb7e41d8fff7c4058fff7c4198fff7c4098ffb7e4198fff7c4018ffb7e4118ff97f4198ffe7cc1d8ffe7cc0d8ffa7ec1d8ffe7cc158ffe7cc058ff87fc1d8ffe7cc118ffe7cc018ffa7ec118ffc7dc098ff87fc198fff7c00f8fff7c01b8fff7c00b8fff7c0038ffb7e0138ffe7c81f8ffe7c80f8ffe7c8078ff87f81f8ffe7c8038ffc7d80b8fff7c0098fff7c0018ffb7e0118ffe7c80d8ffa7e81d8ffe7c8058ffa7e8158ffe7c8018ff87f8018ffc7d0058ff87f0158efffc4038efbfe4138efefcc018efcfd40d8ffffc0008ffcfd80c8fff7c4028ffe7cc0e8ffe7cc068ffc7dc0e8ffe7cc048ffcbda0d8fff3c6038ffe3ce078ffc3de0f8fffbc2028fffbc2008ffe3ce068ffe3ce048ffffde000ffffda000fff7d6040fff7d2060ffb7e2100ffbfe01f0ffb7e41f0fff7c4030ffe7cc070fff7c4090ffb7e4190fff7c0030ffe7c8070ffb7e0190fff7c0010ffb7e0110efefcc0b0efefcc090fffff0180fffff0080fffff0000ffffc0180ffffe0100ffffc0100ffffc0000ff9ff0180ff9ff00003ffff01803f9fc0000ffefc8040ffafe8140ffcfd80c0ff8ff81c0ff8ff8180ff8ff01c01ffff81c01f8fc0000fff7e4120fff7e4020fff7c4120fff7c4020ffb7e4120ff97f41a0ff97f4020ff97c41a0ffe7fc060ffe7dc160ffe7cc1e0ffe7cc0e0ffe7cc060ffa7ec160ffc7fc0e0ffc7dc1e0ffc7dc0e0ff87fc1e0ff87fc060ff87cc1e0ffe7cc020ffc7dc0a0ff87fc0a0ffc7dc020ff87fc0201ff7fc1e0fff7e4100fff7e4000fff7c4100fff7c4000ffb7e4100ffb7e4000ff97f4180ff97f4080ff97f4000ffe7cc040ffa7ec140ffc7dc1c0ffc7dc0c0ff87fc1c0ff87fc040ffe7fc000ffe7cc180ffe7cc000ffa7ec100ffc7dc080ff87fc180ffc7dc100ffc7dc000ff87fc000ff87cc180ffe7c4040ffc7d40c0ff87f41c0ff87f4140ff87f4040ff87c41c0ff87f40001ff7fc1c0fff7c0020ffb7e0120ff97f01a0ffe7c8060ffa7e8160ffc7d80e0ff87f81e0ff87d81e0ff87f8060ffe7c8020ffa7e8120ffc7d80a0ff87f81a0ff87f8020ff87c81a0ffe7c0060ffc7d00e0ff87f01e0ff87f0160ff87f0060ff87c01e0ffc7d00a0ff87c00201ff7f81e01f87c01e01f87c0020fff7c0000ffb7e0100ffe7c8040ffa7e8140ffa7e8040ff87f81c0ff87f8040ffe7c8000ffa7e8100ffc7d8080ff87f8180ffc7d8000ff87f8000ffe7c0040ffa7e0140ffc7d00c0ff87f01c0ffc7d0040ff87f0140ffe7c0000efffc4020efefcc060efafec160efafec060efcfdc0e0efefcc020efafec120ef8ffc1a0ef8ffc0206f8fdc0202f8fcc020efefc4060ef8fc41e0efcfd40a00fbffc1e00fbfdc0e00f9fcc060efffc4000efefcc040efefcc000efafec100efefc4040efafe4140efcfd40c0ef8ff41c0efefc0020fff3c6030ff93c61b0ffe3ce070ff83fe070ffe3ce050ff83fe1d0ff83f6050ff83fa1f0ff83fa070ff83fa0301ff3c20301f83fa1f01f83c21f01f83c2030ffa3ea150ff83fa190ff83fa090efabe6150fff3c6020ff93c61a0ffe3ce060fff3c6000ffe3ce040ff83fe040ff83fe000ff83fa000fffbc0010ff8bf8010ff93f4030ff93c41b0ffe3cc050ff83fc050ff83fc010ff83c01d0ef8bc41f0ff9bc01803ffbf0180ff8bc01c01ffbf81c0ff93f4020ff93c41a0ff83fc020ff93c4180ff83fc000ff83c81e0ff83c01e0ff83c00003fe3f018007fffe1f007fffe1d007fffe00037e3ca1b037e3ca19037e3ca02037e3ca0003783f81b03783f8190379bc0000378bc80001793cc0601783c40203783c80601793c80601783c00203783c8040ffb5e5008ff85f90e8ff85d91e8ff81ff1f8ffb1e7018ff81db1f8ff81fb1d8ff81fb198ef89ff1f817f5ff1f8f785c71d8ffb5e5000ff85d9100ffb1e7000ff81ff000ff81c7180ff81fb000ff81db100ef89ff020ef89ff000ff81c01f8ef89c41f8f785c21f817f5fa1f8ef89c4000ff96f499cff86fc9a4ff86fc844ff86fc984ff86fc804ff86c49c4ff86f4984ff86f89a4ff86f8824ff86f09e4ff82fe994ff82fe804ff82fc804ff80ff9dcff80ff99cff80fb9fcff80fb9bcff80fb83cff80fb99cff80f983cff80ff804ff80fd804ff9ec0980ff8ec0800ff86cc860ff86fc820ff86f4860ff86c4820ff86f4840ff86c4800ff86f8820ff86c0820ff86f0840ff86f0800ff82f6850ff82f2850ff92c4830ff82c4830ff92c4820ff82c4820ff80f3858ff80f7848ff80f5848ff80fb820ff80fb800ff80c5800ff80c0808ff86d4164ff86d4144ff82d6154ff80c71ccff80c51ccff80c01dcef88c41fcff97745a2ff877c5e2ff9774582ff87785a2ff8778402ff837e5f2ff837e5d2ff8372452ff8b7a5c2ff837e5c2ff837e582ff93745b2ff837c5b2ff837c5d2ff837c592ff817d5faff8674d66ffe64cc46ff867cd86ff8674dc6ff8678da6ff8678d26ff8670de6ff8670c66ff8670dc6ff827ed96ff827ec16ff807bdbeff807bc3eff8073dfeff807bd9eff807dddeff807dd9eff867cc24ff867ccc4ff867cc04ff8678c24ff827cc14ff807dc4cff807dc04ff9e40d80ff866cc80ff8674c40ff8678c20ff8670c60ff8670c40ff8276c50ff8073c78ff8073c18ff8071c78ff8e409c6ff864c9e6ff86449c6ff86409e6ff8a429c6ff92449b6ff82449f6ff80459c6ff86441e6ff8644166ef8a461b6ff80411e6ff80401beff8e40800ff8644820ff8644800ff8640820ff86408001ff079020ff87bc3ffff96b0bbfff9fb3bd9ffbfa3bc1ff9fb3bc1ffb7a7be1ff97b7be1ff97b5bf1ff97b5be1ffbfa73fdff9fb73fdffbfa733dff9fb73bdffbfa73ddff9fb73ddffbfa731dff9fb739dffbfa33fdff9fb33fdffbfa333dff9fb33bdffbfa33ddff9fb33ddff9fb339dff9fb73edff9fb73adff9fb33cdff9fb53fdff9fb53bdff9fb53adff8fbd3edff9fb53cdff9fb538dff9bb739dff9bb33fdff9bb33bdff9fb33c5ffbfa3305ff9fb3385ffb7a7325ff97b73a5ff9fb13d5ff9fb1395ff8fbd3c5ff97b53a5ff87bd3e5ff8bbf3d5ff9bb33f5ff8bbb3f5ff83bf3f5ff9bb33a5ff9bb33c5ff9bb3385ffff8a25dffff8a21dff9fb03ddff9fb039dff97b43fdffb7a433dff97b43bdffb7a431dff97b439dff87b83fdff9fb03cdff9fb038dff97b43edff97b43adff87bc3edff97b438dff87b83edff87b83adff93b63bdff83be3fdff9bb23cdff9bb238dff83be3edff93b638dff83be3cdffbfa7339ff9fb73b9 else
    0xfffffffffffffffeffffffdffffffffdfeffffbfffeffffffcffffffbfeffffffffcfe7fff9ffffffff9fffe7fff9fcfffffffffffbfffffdfebfffffffe3fffffdfe3fffffcffbfffffcfe3ffffff7fffffbff7efffffff7f7fffffc7fffffbfe7effffffc7e7fff9ff7fffff9ff7e7ffffff7fbfffbfd7fbffffff7f3fffffe7fbfffffe7ebfffbfc7f3fff9ff7e3fff9fc7fbfffeffffffffeffff7fffefeffffffefeff7fffefeff3fffcfffebfff8fffe3fff8fcffbfffcfd7f7fff8fc7fffff8fe7fbfff8fe7e3f1ffffffff1fffffe3f1fffc7fff1fffc7e3f1f8ffffff1f8fffe3f1f8fc7e3ffffffffdfffffffedfffffdffdfffffdfedfffbfffedfffffcffdfffffcfe5fff9ffffdfff9fffe5fff9fcffdf3ffffffdffffffff9fffffffe9ffffffff1fffffffe1fffffcff9fffffcfe1fff9fffe1f3ffffff9ffffff7fdffffff7edffffff7f5fff9ff7fdfff9ff7e5ffffff7f9ffffff7e9ffffff7f1ffffff7e1fffffe7f9fffbfc7f1fff9ff7e1fff9fc7f9fff8ffffdfffafffe9fff8fdff1fff8fcff9f1ffffffdf1f8fc7e1ffffffbffffffffbeffffffdbfffffffdbeffffbffbefffffffbf7fffffcbfffffffcbe7fff9ffbfffff9ffbe7fff9fcbe7ffffffbfbffffffbebffffffbf3ffffffbe3fffffebebfffffcbfbfffffcbe3ffffff3fffffffd3ffffffff3f7ffffff3e7fffffe3fffffffe3effffffc3fffffffc3f7fffffc3e7fff9ff3e7ffffff3fbfffffd3fbffffff3f3ffffff3e3fffffe3ebfffffc3e3fffbfc3f3fff9ff3fbfff9fc3fbfffeffbfffff8ffbfff1ffffbfff1f8fc3e3ffffffbfdffffffbedfffffcbe5fff9ffbfdfff9ffbe5f3fffcbfdf3fffcbe5ffffffbf9ffffffbe9ffffffbf1ffffffbe1fffffebf9fffffcbf9fffffcbe1fff9ffbe1ffffff3fdffffff3f5ffffff3e5fffffe3fdfffffc3fdfffffc3e5fff9ff3fdfff9ff3e5ffffff3f9ffffff3f1ffffff3e1fffffc3e1fffbfc3f1fff9ff3f9fff9fc3f9f3fffc3f9f3fffc3e1f3f9ff3f9f3f9fc3f9f3f9fc3e1fffeffbfdfffaffbe9f7fcfdbf1f7fcfdbe1f7f8fdbf1f7f8fdbe1f3fefcbf9f3fefcbe1f3f8ffbf9f3f8fcbe1f1ffffbfdf1fffc3fdf1fffc3e1f1f8ffbfdf1f8ffbe1f1f8fc3e1ffff7ffffffff7fff7fff97fffffff97ffe7f3ff7ffe7ffff7fffbffff7ffebffff7fff3ffff7ffe3ffff7effbffff7cffbffff7cfe3fff97fffbfff97ffe3ffff7f7ffffff7f7efffff7f7f7ffff7f7e7ffff7d7f7ffff7e7efffff7c7ffffff7c7efffff7c7e7fff97f7fffff97f7e7ffff7f7fbffff7f7f3ffff7f7e3ffff7e7fbffff7e7ebffff7c7fbffff7c7e3fff97f7fbfffe7fff7fffe7cfe7fff87fffffff87dffffff87cffff3fe7ffe7f7f87dfe3f3f87cfe3f1ff7ffe3ffff7fffdffff7ffedfff97ffe5ffff7fff9ffff7ffe9ffff7dff9ffff7cfe1ffff7f7fdffff7f7edffff7d7fdffff7f7e5ffff7c7fdfff97f7e5ffff7f7f9ffff7f7f1ffff7e7f9ffff7c7e1fff97f7f9fffe7fffdfffe7fff5fffe7effdfffe7eff5fffe7efe5fff87fff9fff87ffe1f7f87dfe1f3f87cfe1fff87e7f9fff87c7e1ffff7fbffffff7fbfbffff7fbebfff97fbfbfff97fbe3ffff7f3ffffff7f3efffff7f3fbffff7f3f3ffff7c3fbfffe7ebeffff87fbfffffe7fbfbfff87c3ffffff7fbfdffff7fbf9ffff7f3fdffff7f3edffff7f3f9ffff7f3e9ffff7d3f9ffff7f3f1fffe7fbfdfffe7fbf5fffe7ebfdfffe7cbe5fffc7dbedfffe7ebf9fffe7ebf1fff87fbe1fffc7f3edfff87f3e5fff87c3fdf7fc7e3edf7fc7c3fdfff87c3e1f7fc7e3f1f3fe7f3f9f1ff7fbe1feffffffffeffffffbfeffff7fffeffff7fbfefeffffffefefeffffefeffffbfefeffff3fefefeffbfefefeff3fefefefe3fefcfdffbf6f8ffff3f6f8fdfe3fefefe7e7fefcff7eff6fcfc7effefcfd7e3f8fbfdffffeffffffdfeffff7fdfeffff7f9fefeffffdfefeffff9fefefeff9fefefeff1fefefe7e5fefcfd7fdfeffffbfffeffff3fffefeffbfbfefeffbf3fffffffe0ffffff7e4fffffc7fcffffffbe2fff8ffbe2ffffffbe0fffafd3fcf7fcfe3ecffff7ffe2ffff7f7e6ffff7e7eaffff7c7faffff7e7e2ffff7c7e2fff97f7faffff7f7e4ffff7e7e8ffff7c7f8ffff7c7f0fffe7cff4fffc7ffe8fffe7fbe6fffe7ebeefff87f3e4fff87e3e0fff8fe5fbf1ffffde3fffffc1fffffffc1fbfffffc1e3fffffc1fdfff8ff9e1ffff7c5fffff97f5e7ffff7c5fbfff87fdfffff87fde7fffa7ddfbfff87fdfbfff87fde3f7fc7fdf3ffff7c5f9ffff7c5f1fff97f5f9fffe7cdfdfff87fdfdfff87fdf9ffff7c1fbfffe7c9fffffe7c9e7fffa7e9f7fffe7c9fbfff87d9f3f3ffffdfcfff9fc5f8fff8fcdf8fffffc1e0fffefc9e4fff8ff9fcfff8ff9f8ffff7c5e2fff87fdfafff87fde2ffff7c5e0fffe7cde4fff87fdfcfff97f1fafffe7c9eefffe7c9e6fffc7d9eafff87f9fafff87f1f6fffe7c9e4fffc7d9ecfffc7d9e8f3ffbfffdfff9bc7f9fff83fffffff83fffbfff83fffdfff83fff9fffa3fbfffff83fbfffffa3dbfbfffa3ebebfff83c3fbfff83fbe5fffa3fbe9fff83fbf9fff83dbf1fff83c3e1f0ffbc7e3fff83ffe0fff83c7f8fff83fbe2fffa3d3fefffa3ebe0fff83fbe0fff83f3e4fef8bf7e6f0ffbc7fefff83c1fffff83c1fdfff83c1e1f1ffbfde2fff83c5e0fff83c1e0fef8bc5e2fef8bc5e0f07fffffff07ffffe3f07fffffdff787c7e2ff787c3e2ff797cbe4ff787c3e0f27eff7faf07fffffef07ffffe0f17f7fde3f27fffde5f07ffc1fff37ffc9fcf17f7c5fef27fffde6f37fbcbe5f37ebcbf9f17f3cffff17f3c7e3f27fbcffff379bfbfcf37ebcbe0f17f3cfe6f1783fffef379bf9e5f378bf9f9f1793fdfff1783fde3f379bc9e4f378bc9e0f1793cde6f1783c5e2fffffffed7ffffffe97ffffd3e57fff7ffe97ffffffec7fffff7e47fffff7e07fffffbe27ffefcbf67fffffbe07ffffdbe07fffff3e47fff7ffe27fff7f7e67fff7f7e27fff7c7fa7ffe7ffee7ffe7efee7ffe7cfe67ff87dffe7ff87cffe7fff7ffe87fff7ffe07fff7f7e47fff7c7fc7fff7f7e07fff7e7e87fff7c7e07ffe7ffe47fff7f3e27fff7f3e47efffffe27effff7e67efefffe67effff7e47effff7e07ffa7fdff7ff9ffafdf3ffffae5f3ffff2e1fff8ffae6fff8ffae2fffafd2fcfff8fc2fcfffffc0fbfffffc0fdf1ffff8e1ffff7c4fffffb7e4fffffe7ccfffffe7cce7fffa7ecf7ffff7c4fdffff7c4f9fffe7ccfdffff7c0ffffff7c0fbffff7c0e3fffe7c8fffff87f8fffffe7c8fbfff87f8fbffff7c0fdffff7c0f9fefffc4fffefefccfbfefffc4fdfefffc4f9f3ffff8e4fffe7dceafff8bc0fff1ffbf8fff1ffbf8e1fff97fee773ff7feff73fe7feff7ffe7cae27ff8ff8f97ff8ff8e17ff8fe8e97ff97f4e77ffa7d4ff7ff87c4ef7ffefc8e47ff8ff8fc7ff8ff8f87ffa7dcfa7ff87dcf271ff7fcfe7fff7c4e07ffe7cce47ff87fcf87fff7c0e27ffe7c8e67ffe7c8e27ff87f8fa7fff7c0e07ffe7c8e47ff87f8fc7ff87f8e07ff87c0fc7efffc4e27efffc4e071ff3fcff7ff85f3fffff81fffbfff81fbfffffa1e3effff81f3fffff81c3effff81fbfdfff81fbe1fff81f3fdfef89fffffef89f7fffef89c7e3fffa1d3feff785c7fff17f5fffff17f5ffe3fef8df7e27ff81f7e47ff81fbe67ff81fbe07ff81f3e07ef89ffe27ef89c7fe70ff9fffe7ff81c0fffef89c4fff0ff9fcfffef89c4fdff795cafff27fdfefffe78dcee7f8fbddeec7ef89c4e070ff9fce07ef89c0e2727fdfee77ffffdfffbffffffe7bffffffe3bffffffe5bffffffe1bfffff7f5bfffff7e5bffffe7edbfffffbe7bfffffbe3bfffff3f7bfffff3e7bffffe3ebbfffffbe1bfffff3e5bfff7f7e3befcff7efbfffffbe0bfffff3e4bffefebef3ffffffe03fffff7e43fffffbe23ffffe3ea3ffefebee3fffffbe03fffff3e43fff7ffe23fff7f7e63fff7c7fe3fff7e7ea3fff7c7e23fff7ffe03fff7f7e43fff7f7e03ffe7efec3fff7f3e63fff7f3e23fff7c5e23ff83c1fd3ef8bc5e23ffffdf7ffffffcf7ffffffc77ffffbfe76ffff9ff767fffffc763fffffdf7dfffffcf7dfffffcf79fffffc77dfff9ff765fffffc761fffffcb7ffffffcb7bfffffc37ffff9ff367fffffc37bfffffc373fffefcb77ffffffb61ffffff365fffffc37dfffffc361fffbfe361fffefcb75ffff7c77ffefcfd779fef8fe363fffffc37cfff9ff360fff9ff567fffffdf7d7ffffcf7d7ff9ff1617ffe7c9797ff9ffa7dfffefca72fffffc07ffffffc07bfffffc07dfff9ff061ffff7c47ffffe7cc73ffff7c47dffff7c479ffff7c461fff87fc7dffff7c07fffff7c07bfffe7c87fffff7c079fff83fe7dfef8bc462fffffdf6fbffffcf67bff9fff67bffffdf6bbffffdf63bffbff76fbffbfe76fbff9ff77fbff9ff767bffbfe763bff9ff763bffffcf65bffbfe76dbffbfe761bff9ff761bff8fff6dbff8fff65bffbfe36fbffffcb61bffbfe36dbffffc365bfff7c761bff9ff360bff8ffb64bff9ff563bff9ff561bff8ffd65bff9ff566bff9bf765bff9fff653ff9ff77d3ff9ff7653ff8fff7d3ffefcb673ff8ffb7f3ff8ffb7d3ff8fff7c3ffefcb663ff8ffb7e3ffefcb603ff8bff603ff9ff060bff9ff0603ffefc8643ff8ff8783fff7c4623fff7c4603ffe7cc603fff7c0623ffe7c8663ff87f87e3ffe7c8623ff87f8623fff7c0603ffe7c8643ff83fa623ff8bf8603ff8effe17ff8effe07ff8efde17ff8affe07ff96fee77ff8ef0fd7ff86fcfa7ff82fee37ff8af8e07ff84f3fcfff80fffbfff80fffdfff80fbfffff80fbfbfff80fbfdfff80fbe1fff80f3fdfff80c3fdfef88ffe3fef88c7fffef88c7e3fff80c1fdfef88c5fffff9ecfffbff9ecfe7bffbed7fbbffbec7f3bff9ef7e3bff9ec7fbbff8ec7e3bff9ecfe1bff8ec7e1bff9ec3e7bff8ec3e3bff8ec3e1bff9ecde7bff9ecde5bff9ecde4bff9acbe7bff9ecfe13ff8ec7e03ff9ecde53ff8ac7e03ff8efae2bff86f0e5bffe6d4ee3ff82f2e53ff8ac0e03ff80f7e5bff90f3f9bff80f7e43ff80fbe23ff80fbe03ef88f7e23ef88c7e23ef88c7fc3ef88f7e030ff8fffc3ef88c5fd3ff9ecf67fff8ecf67fff9ecf657ff9ecf617ffaedf6d7ff8edf6d7ff8ecf7d7ff8ecf657ff9ecf647ff8ecf7c7ff8ecf647ffaed27cfff8ec27cfff8ec07d7ffa6d47e7ffa0f362fef98cd667ef98c462f1ffeff63b3ffefa65b3ffef261b3ffef865b1ffef861b1ffafa60bffa6d46b31ffaf8603ffa0d36abef8cc6603ef88c06230ff8f86231dffc7fff3df7ceff73de7ceff73df7ccff71df7c4fe71df3c6fe72df9fce47ffffffef9ffffffe79ffffe7ef9ffffffe59fffff7e59ffffe7ed9fffffbe79fffffbe39fffff3e79ffffe3ef9ffffe3eb9fffff3e59efefefe19efefe7e59efcff7ed9efcfd7f19fffff3e71ffefebef1fffff7e41ffffc7fc1fffff3e61ffefebee1fffff3e41ffffe3ec1ffffe3e01fff7f7e61fff7f7e41fff7f7e01fff7c7e01ffe7efe41ff87fffc1fff7f3e61ff83fffd1ef8bc5e2107fffffd1ff81fbfd9ef89ffff9ff81fbe01ef89c4ff9ffffdf3ffffffcf3ffffffc73ffffffc723fffffdf3dfffffcf3dfffffc739fffffc731fffffcb3ffffffcb3bfffffc33ffffffc33bfffffc333fffffc323fffefcb37fffffcb3dfffffcb39fffffd335fffffc33dfef8fe33bfffffdf3d7ffffcf3d7ffffc33c7ffffc03bfffffc023ffff7c03bfffe7c837fff87f83ffff87f823ffff7c039fffe7c83dfffe7c839fff83fa22f07fffe3dfef89ff227ef89c43ffffbfe733dff9ff73bdff9ff73adff9ff53bdffffdf2f9ffffcf279ffffdf2b9ffffdf239ffbfe7339ff9ff73b9ffffcf259fff7cf239ff9ff73a9ffefcb271ffcfdb2f1ffefcb251ffcfdb2d1ffefcb261ffcfdb2e1ffcfdb281ffffca279ffefc8241ff8ff83c1ffe7c8261ff87f03e1ffe7c8241ff87f8201ff87c03c1efefcc261ff83c03d1ffbf6773fff9f777bfffbf6771fff9f7779fffbf6373fff9f737bfffbf6371fff9f7379fff9f777afff9f757bfff9f7578fff8b7f7ffff8b7f7d7ff8b787ffff8f7f6dbff8f7f65bff8f7f64bff8b7f7fbff8b7f61bff8b787fbff9e7ffffffbe77fffffbe67fffff9e77fffff9e7ffd7ff9e77fd7ff8e7ffd7ff8e7fe17ff8e7bfd7ff8e7ffc7ff8e7fe07ff8e7de17ff8a7fe17ff967ee77ff8e70f47ff807ffbfff8077fffff8073fffff8073fdfef8847fffef8847e3fef8847e1fef8845e2fff8b78639ff8a78e15ffbe7fff9ff9e4fff9ffbe77fb9ffbe57fb9ffbe67f39ffbe47f39ff9e47fb9ffbe7ffd1ffbe67f11ff8073e79ff8077e41ef8847fc10ff87ffc1ef8845e01ff9e4fbffff8e47bffff9e4fb9fff8e47bdfff8e43bffff8e43bdfff9e4fbefff9e4dbdfff9e4dbcfff8a47bffff8a40bffff86443e7ff8644367ef8a463b7ffa07333fef8845397ef88423afef984439fef884023f0ff87823fef884022fff9e4fa79ff8e47a39ff9e4fa19ff8e47a19ff9e4fa69ff9e4fa49ff8a47a39ff8a47a19ff8a40a39ff9e4f27dff8e4723dff9e4f255ff9e4f215ffae5f295ff8e5f215ff8e4f215ff9e4f245ff8e4f205ff8e47205ff9e4d255ff8a47215ff8644375ff8a402151ffe7f2393ffe722793ffe782791ffe782391ffa7a239ffa6542b11ffa78211ffa0532a91cffc7ffd3cf7ceff53ce7ceff53cf7ccff51cf7c4fe51cf3c6ff51cf3c4ff52cf9f8e65fffff7f5effffffe5afffffbe3afffffbe5afffffbe1affffffffcffffffedcfffffff9cfffff7f5cffffdbffcfffffbfbcfffff3f7cfffff3e5cffffe3edcffffc3fdcffffffed4ffffdbff4ffffdaffcffffdae1cffffffff8ffffffef8ffffdfff8ffffffe78ffffefef8ffffffe38ffffcffb8fffff7e78ffffe7ef8ffffc7ff8fffffffd8ffffffed8ffffdffd8ffffffe58ffffffe98ffffffe18fffff7e58ffffe7ed8fffff7e18ffffe7f98ffffe7e98ffffc7f98fffffbff8fffffbef8ffffdbff8fffffbe78fffffbfb8fffffbeb8fffffbe38ffffdbf38ffffebeb8ffffcbfb8fffff3ef8fffff3f78fffff3e78ffffe3ef8ffffc3ff8fffff3f38fffff3e38ffffe3fb8ffffe3eb8ffffc3fb8fffffbed8ffffdbfd8fffffbe58fffffbf98fffffbe98ffffdbf98fffffbf18fffffbe18ffffdbf18ffffebe98ffffcbf98fffff3fd8ffffd3fd8fffff3e58ffffe3ed8fffff3f18fffff3e18ffffe3e98fff7fffb8fff7ffeb8fff7ffe38fff7dff38fff7cffb8fff7f7e78fff7e7ef8fff7c7ff8fff7f7f38fff7e7eb8fff7c7e38fff7ffe58fff7ffe98fff7ffe18fff7dff18fff7f7ed8fff7d7fd8fff7f7e58fff7c7e18fff7d3f58efcfdffb8efcfd7e78efefefe18efefe7e58efcff7ed8efcfd7fd8efcfd7e58efcfd7e18fffffbe08ffffcbf88fffff3e48ffffe3ec8ffffffef0ffffdfff0ffffffed0fffff7ed0ffefefed0ffffdbff0ffffdbfb0ffffe3eb0ffefebef0ffefebe70fffffbed0fffffbf90ffffdbf90ffffd3e10fff7ffe90fff7f3eb0fff7d3f50fff7f3e90ffffffec0fffffff80ffffffe80fffffff00ffffffe00ffffdff00ffffcff80ffffcfe00ff9ffff80ff9fffe003ffffff80fffff7e40ffffe7ec0ffffc7fc0fffff7e00ffffe7e80ffffc7f80ffefffe40ffefefec0ffefcffc0ffffdbfe0fffffbf20fffffbe20ffffdbf20ffffebea0ffffcbfa0ffffcbe20ff9ffbfa0ff9ffbe20fffff3fe0fffff3ee0
  z >>> (36*(i%2048)) &&& 68719476735
def piece7 (i : ℕ) :=
  let x:=blob7 i
  (x &&& 511) ||| ((x >>> 9 &&& 511) <<< 6561) |||
    ((x >>> 18 &&& 511) <<< 13122) ||| ((x >>> 27) <<< 19683)
def forceSlot (f : ℕ → ℕ) (j : ℕ) : ℕ := Nat.casesOn j (f 0) (fun i=> f (i+1))
def p7 := piece7
def p6 (i : ℕ) :=
  let p:=blob6 i
  forceSlot p7 (p &&& 8191) ||| (forceSlot p7 ((p >>> 13) &&& 8191) <<< 9) |||
    (forceSlot p7 (p >>> 26) <<< 18)
def p5 (i : ℕ) :=
  let p:=blob5 i
  forceSlot p6 (p &&& 16383) ||| (forceSlot p6 ((p >>> 14) &&& 16383) <<< 27) |||
    (forceSlot p6 (p >>> 28) <<< 54)
def p4 (i : ℕ) :=
  let p:=blob4 i
  forceSlot p5 (p &&& 16383) ||| (forceSlot p5 ((p >>> 14) &&& 16383) <<< 81) |||
    (forceSlot p5 (p >>> 28) <<< 162)
def p3 (i : ℕ) :=
  let p:=blob3 i
  forceSlot p4 (p &&& 8191) ||| (forceSlot p4 ((p >>> 13) &&& 8191) <<< 243) |||
    (forceSlot p4 (p >>> 26) <<< 486)
def p2 (i : ℕ) :=
  let p:=blob2 i
  forceSlot p3 (p &&& 4095) ||| (forceSlot p3 ((p >>> 12) &&& 4095) <<< 729) |||
    (forceSlot p3 (p >>> 24) <<< 1458)
def p1 (i : ℕ) :=
  let p:=blob1 i
  forceSlot p2 (p &&& 2047) ||| (forceSlot p2 ((p >>> 11) &&& 2047) <<< 2187) |||
    (forceSlot p2 (p >>> 22) <<< 4374)
def packed (i : ℕ) := forceSlot p1 (blob0 i)
end
end KQKLab.Prism

namespace KQKLab.Prism

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate25 : exam packed 25=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate26 : exam packed 26=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate27 : exam packed 27=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate28 : exam packed 28=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate29 : exam packed 29=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate30 : exam packed 30=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate31 : exam packed 31=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate32 : exam packed 32=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate33 : exam packed 33=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate34 : exam packed 34=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate35 : exam packed 35=true := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem gate36 : exam packed 36=true := by decide +kernel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem entryChecks : Exams packed := by
  intro n lo hi
  have value : n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 ∨ n=32 ∨ n=33 ∨ n=34 ∨ n=35 ∨ n=36 := by omega
  rcases value with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gate25
  · exact gate26
  · exact gate27
  · exact gate28
  · exact gate29
  · exact gate30
  · exact gate31
  · exact gate32
  · exact gate33
  · exact gate34
  · exact gate35
  · exact gate36

end KQKLab.Prism

namespace KQKLab.Prism

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed0 : batch packed 0 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed16 : batch packed 16 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed32 : batch packed 32 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed48 : batch packed 48 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed64 : batch packed 64 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed80 : batch packed 80 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed96 : batch packed 96 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed112 : batch packed 112 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed128 : batch packed 128 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed144 : batch packed 144 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed160 : batch packed 160 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed176 : batch packed 176 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed192 : batch packed 192 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed208 : batch packed 208 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed224 : batch packed 224 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed240 : batch packed 240 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed256 : batch packed 256 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed272 : batch packed 272 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed288 : batch packed 288 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed304 : batch packed 304 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed320 : batch packed 320 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed336 : batch packed 336 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed352 : batch packed 352 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed368 : batch packed 368 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed384 : batch packed 384 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed400 : batch packed 400 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed416 : batch packed 416 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed432 : batch packed 432 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed448 : batch packed 448 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed464 : batch packed 464 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed480 : batch packed 480 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed496 : batch packed 496 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed512 : batch packed 512 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed528 : batch packed 528 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed544 : batch packed 544 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed560 : batch packed 560 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed576 : batch packed 576 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed592 : batch packed 592 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed608 : batch packed 608 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed624 : batch packed 624 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed640 : batch packed 640 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed656 : batch packed 656 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed672 : batch packed 672 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed688 : batch packed 688 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed704 : batch packed 704 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed720 : batch packed 720 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed736 : batch packed 736 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed752 : batch packed 752 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed768 : batch packed 768 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed784 : batch packed 784 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed800 : batch packed 800 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed816 : batch packed 816 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed832 : batch packed 832 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed848 : batch packed 848 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed864 : batch packed 864 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed880 : batch packed 880 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed896 : batch packed 896 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed912 : batch packed 912 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed928 : batch packed 928 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed944 : batch packed 944 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed960 : batch packed 960 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed976 : batch packed 976 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed992 : batch packed 992 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1008 : batch packed 1008 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1024 : batch packed 1024 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1040 : batch packed 1040 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1056 : batch packed 1056 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1072 : batch packed 1072 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1088 : batch packed 1088 16=0 := by decide +kernel
set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closed1104 : batch packed 1104 16=0 := by decide +kernel

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 24000 in
theorem closure : Closed packed := by
  intro i hi
  by_cases h0 : i<16
  · exact unpack_batch closed0 (by omega) h0
  by_cases h1 : i<32
  · exact unpack_batch closed16 (by omega) h1
  by_cases h2 : i<48
  · exact unpack_batch closed32 (by omega) h2
  by_cases h3 : i<64
  · exact unpack_batch closed48 (by omega) h3
  by_cases h4 : i<80
  · exact unpack_batch closed64 (by omega) h4
  by_cases h5 : i<96
  · exact unpack_batch closed80 (by omega) h5
  by_cases h6 : i<112
  · exact unpack_batch closed96 (by omega) h6
  by_cases h7 : i<128
  · exact unpack_batch closed112 (by omega) h7
  by_cases h8 : i<144
  · exact unpack_batch closed128 (by omega) h8
  by_cases h9 : i<160
  · exact unpack_batch closed144 (by omega) h9
  by_cases h10 : i<176
  · exact unpack_batch closed160 (by omega) h10
  by_cases h11 : i<192
  · exact unpack_batch closed176 (by omega) h11
  by_cases h12 : i<208
  · exact unpack_batch closed192 (by omega) h12
  by_cases h13 : i<224
  · exact unpack_batch closed208 (by omega) h13
  by_cases h14 : i<240
  · exact unpack_batch closed224 (by omega) h14
  by_cases h15 : i<256
  · exact unpack_batch closed240 (by omega) h15
  by_cases h16 : i<272
  · exact unpack_batch closed256 (by omega) h16
  by_cases h17 : i<288
  · exact unpack_batch closed272 (by omega) h17
  by_cases h18 : i<304
  · exact unpack_batch closed288 (by omega) h18
  by_cases h19 : i<320
  · exact unpack_batch closed304 (by omega) h19
  by_cases h20 : i<336
  · exact unpack_batch closed320 (by omega) h20
  by_cases h21 : i<352
  · exact unpack_batch closed336 (by omega) h21
  by_cases h22 : i<368
  · exact unpack_batch closed352 (by omega) h22
  by_cases h23 : i<384
  · exact unpack_batch closed368 (by omega) h23
  by_cases h24 : i<400
  · exact unpack_batch closed384 (by omega) h24
  by_cases h25 : i<416
  · exact unpack_batch closed400 (by omega) h25
  by_cases h26 : i<432
  · exact unpack_batch closed416 (by omega) h26
  by_cases h27 : i<448
  · exact unpack_batch closed432 (by omega) h27
  by_cases h28 : i<464
  · exact unpack_batch closed448 (by omega) h28
  by_cases h29 : i<480
  · exact unpack_batch closed464 (by omega) h29
  by_cases h30 : i<496
  · exact unpack_batch closed480 (by omega) h30
  by_cases h31 : i<512
  · exact unpack_batch closed496 (by omega) h31
  by_cases h32 : i<528
  · exact unpack_batch closed512 (by omega) h32
  by_cases h33 : i<544
  · exact unpack_batch closed528 (by omega) h33
  by_cases h34 : i<560
  · exact unpack_batch closed544 (by omega) h34
  by_cases h35 : i<576
  · exact unpack_batch closed560 (by omega) h35
  by_cases h36 : i<592
  · exact unpack_batch closed576 (by omega) h36
  by_cases h37 : i<608
  · exact unpack_batch closed592 (by omega) h37
  by_cases h38 : i<624
  · exact unpack_batch closed608 (by omega) h38
  by_cases h39 : i<640
  · exact unpack_batch closed624 (by omega) h39
  by_cases h40 : i<656
  · exact unpack_batch closed640 (by omega) h40
  by_cases h41 : i<672
  · exact unpack_batch closed656 (by omega) h41
  by_cases h42 : i<688
  · exact unpack_batch closed672 (by omega) h42
  by_cases h43 : i<704
  · exact unpack_batch closed688 (by omega) h43
  by_cases h44 : i<720
  · exact unpack_batch closed704 (by omega) h44
  by_cases h45 : i<736
  · exact unpack_batch closed720 (by omega) h45
  by_cases h46 : i<752
  · exact unpack_batch closed736 (by omega) h46
  by_cases h47 : i<768
  · exact unpack_batch closed752 (by omega) h47
  by_cases h48 : i<784
  · exact unpack_batch closed768 (by omega) h48
  by_cases h49 : i<800
  · exact unpack_batch closed784 (by omega) h49
  by_cases h50 : i<816
  · exact unpack_batch closed800 (by omega) h50
  by_cases h51 : i<832
  · exact unpack_batch closed816 (by omega) h51
  by_cases h52 : i<848
  · exact unpack_batch closed832 (by omega) h52
  by_cases h53 : i<864
  · exact unpack_batch closed848 (by omega) h53
  by_cases h54 : i<880
  · exact unpack_batch closed864 (by omega) h54
  by_cases h55 : i<896
  · exact unpack_batch closed880 (by omega) h55
  by_cases h56 : i<912
  · exact unpack_batch closed896 (by omega) h56
  by_cases h57 : i<928
  · exact unpack_batch closed912 (by omega) h57
  by_cases h58 : i<944
  · exact unpack_batch closed928 (by omega) h58
  by_cases h59 : i<960
  · exact unpack_batch closed944 (by omega) h59
  by_cases h60 : i<976
  · exact unpack_batch closed960 (by omega) h60
  by_cases h61 : i<992
  · exact unpack_batch closed976 (by omega) h61
  by_cases h62 : i<1008
  · exact unpack_batch closed992 (by omega) h62
  by_cases h63 : i<1024
  · exact unpack_batch closed1008 (by omega) h63
  by_cases h64 : i<1040
  · exact unpack_batch closed1024 (by omega) h64
  by_cases h65 : i<1056
  · exact unpack_batch closed1040 (by omega) h65
  by_cases h66 : i<1072
  · exact unpack_batch closed1056 (by omega) h66
  by_cases h67 : i<1088
  · exact unpack_batch closed1072 (by omega) h67
  by_cases h68 : i<1104
  · exact unpack_batch closed1088 (by omega) h68
  exact unpack_batch closed1104 (by omega) hi

end KQKLab.Prism

namespace KQKLab.Prism

variable {n : ℕ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem door (big : 25≤ n) : Door n (half n) (target n) :=
  certifiedDoor closure entryChecks big

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem slow (big : 25≤ n) :
    Start n origin (seed (half n)) (center (half n)) ∧
    Win n ((n-2)*Wall.budget n+1) origin (seed (half n)) (center (half n)) ∧
    ¬Win n (target n-1) origin (seed (half n)) (center (half n)) := by
  have size : 4≤ half n := by unfold half;omega
  have room : half n+2≤ n := by unfold half;omega
  refine ⟨Bastion.setup size room,Wall.winnable (by omega) size room,?_⟩
  intro win
  have le:=anchor size room (door big) win
  unfold target at le;omega

end KQKLab.Prism

theorem OMA.bound1 : OMA.R_oeis_a225552_R1.H1 := by
  intro n big
  obtain ⟨st,win,no⟩:=KQKLab.Prism.slow big
  have exactTime:=KQKLab.Prism.intermediate st win no
  unfold KQKLab.Prism.target at exactTime
  rw [Nat.sub_add_cancel (by omega)] at exactTime
  exact exactTime

end Bound1
section Bound2
open Bool renaming false_eq_true → j0,or_eq_true → j1
open False renaming elim → j2
open Int renaming toNat_of_nonneg → ja
open List renaming getElem_mem → jb
open Nat renaming add_mul → jh,and_le_left → ji,and_lt_two_pow → jj,and_two_pow_sub_one_of_lt_two_pow → jk,div_eq_of_lt → jl,div_lt_iff_lt_mul → jm,le_refl → jn,le_trans → jp,lt_of_le_of_lt → ju,lt_of_lt_of_le → jx,lt_pow_two_of_testBit → jy,mod_eq_of_lt → jH,mul_add → jJ,mul_assoc → jT,mul_le_mul_left → k0,mul_one → k1,mul_succ → k2,one_lt_two_pow → k6,one_mul → ka,or_lt_two_pow → kb,pow_le_pow_right → kc,pow_pos → ke,shiftRight_eq_div_pow → kg,testBit_and → kh,testBit_lt_two_pow → ki,testBit_one_eq_true_iff_self_eq_zero → kj,testBit_or → kl,testBit_shiftLeft → km,testBit_two_pow_sub_one → kn,xor_lt_two_pow → ko
open Or renaming inl → kr,inr → ks
open Prod renaming ext → kt,fst → ku,snd → kv
open Nat renaming shiftLeft_eq → jqa, mul_comm → jqc
open Bool renaming and_eq_true → jqb
open List renaming range → jqd
namespace Bn.DE
def AQ {α:Type}(x:Nat)(f:Nat→ α):α:=
 match x with
 | 0=>f 0
 | n+1=>f (n+1)
def Bd {a:Type}(x:Nat)(f:Nat→ a):AQ x f=f x:=by
 cases x <;> rfl
def AN:Nat:=8
def EH:Nat:=7
def bad:Nat:=(1<<< EH)- 1
def Er (guard _low a b:Nat):Nat:=
 AQ a fun a=>AQ b fun b=>
 AQ (((((a+guard)- b) &&& guard) >>> EH)*bad) fun takeB=>
 a ^^^ ((a ^^^ b) &&& takeB)
def shift (a:Bool)(bits x:Nat):Nat:=
 if a then x >>> bits else x<<< bits
def zp4 (b a x:Nat):Nat:=
 AQ (a*bad) fun m=>
 (x &&& m) ||| (b ^^^ m)
def smPick (guard low best reach moved:Nat):Nat:=
 AQ (best+guard-(moved &&& low)) fun d=>
 best-(d &&& (((d>>>7) &&& reach)*127))
def rays (a:Bool)(guard b:Nat):Nat→Nat→Nat→Nat→Nat
 | 0,_,_,val=>val
 | fuel+1,step,reach,val=>
 AQ val fun val=>AQ reach fun reach=>
 rays a guard b fuel (step+step) (reach &&& shift a step reach)
  (smPick guard b val reach (shift a step val))
def MH (c:Bool)(guard d e b a v:Nat):Nat:=
 zp4 d a (shift c b (rays c guard d e b a v))
def grid (guard d steps j g h f i e king:Nat):Nat:=
 AQ guard fun guard=>AQ d fun d=>
 AQ g fun g=>AQ h fun h=>
 AQ f fun f=>AQ i fun i=>
 AQ e fun e=>AQ king fun king=>
 let a:=Er guard d king (MH false guard d steps AN g e)
 let b:=Er guard d a    (MH true  guard d steps AN h e)
 let c:=Er guard d b    (MH false guard d steps j f e)
 Er guard d c (MH true guard d steps j i e)
def A9 (bits a:Nat):Nat:=
 ((1<<<(bits*a))- 1) / ((1<<< bits)- 1)
def DZ (guard a b:Nat):Nat:=
 ((((a+guard)- b) &&& guard) >>> EH)
def FJ (guard _low a b:Nat):Nat:=
 AQ a fun a=>AQ b fun b=>
 AQ (DZ guard a b*bad) fun takeA=>
 b ^^^ ((a ^^^ b) &&& takeA)
def EO (a:Int)(x:Nat):Nat:=
 if a<0 then x >>> (-a).toNat else x<<< a.toNat
def xZ (R rep x:Nat):Nat:=
 AQ x fun x=>
 let vO:=R*AN
 let a:=((1<<< vO)- 1)*rep
 (jqd R).foldl (fun acc (i:Nat)=>
 acc ||| ((((x >>> (i*vO)) &&& a)<<<((R-1-i)*vO)))) 0
def yP (R a x:Nat):Nat:=
 AQ x fun x=>
 let rep:=A9 (R*AN) R
 let b:=((1<<< AN)- 1)*rep*a
 (jqd R).foldl (fun acc (i:Nat)=>
 acc ||| ((((x >>> (i*AN)) &&& b)<<<((R-1-i)*AN)))) 0
private def zmSel (R i:Nat):Int×Nat:=
 let d:Int:=Int.ofNat i-Int.ofNat (R-1)
 let dx:=(-d).toNat
 let dy:=d.toNat
 let a:=((1<<< AN)-1)*A9 ((R+1)*AN) (R-(dx+dy))
 (d*((R-1)*AN:Nat),a<<<((dx*R+dy)*AN))
def z0w (R rep x:Nat):Nat:=
 AQ x fun x=>(jqd (2*R-1)).foldl (fun acc i=>
 let m:=zmSel R i
 acc|||EO m.1 (x&&&(m.2*rep))) 0
set_option maxHeartbeats 0 in
private def zmBank:List (Int×Nat):=eval% (jqd 41).map (zmSel 21)
private def zmOk:zmBank=(jqd 41).map (zmSel 21):=by decide+kernel
private def zm21 (rep x:Nat):Nat:=
 AQ x fun x=>zmBank.foldl (fun a m=>a|||EO m.1 (x&&&(m.2*rep))) 0
private def zmEq (rep x:Nat):zm21 rep x=z0w 21 rep x:=by
 simp only [zm21,z0w,Bd,zmOk,List.foldl_map]
def orient (R rep:Nat)(sw fx fy:Bool)(x:Nat):Nat:=
 let a:=if sw then z0w R rep x else x
 let b:=if fx then xZ R rep a else a
 if fy then yP R rep b else b
end Bn.DE
namespace Bn.Aw
open Bn.DE
private def D7 (d tail:Nat):Nat:=d+256*tail
def orFast (R rep:Nat)(sw fx fy:Bool)(x:Nat):Nat:=
 if R=21 then
 let a:=if sw then zm21 rep x else x
 let b:=if fx then xZ R rep a else a
 if fy then yP R rep b else b
 else orient R rep sw fx fy x
def orEq (R rep:Nat)(sw fx fy:Bool)(x:Nat):orFast R rep sw fx fy x=orient R rep sw fx fy x:=by
 by_cases h:R=21
 ·subst R;simp only [orFast,if_true,if_pos (rfl:(21:Nat)=21),orient,zmEq]
 ·simp only [orFast,if_neg h]
def Bk:List Nat→Nat
 | []=>0
 | x::xs=>D7 x (Bk xs)
private def ones:Nat→Nat
 | 0=>0
 | n+1=>D7 1 (ones n)
private def zp9:Nat→Nat
 | 0=>0
 | n+1=>D7 128 (zp9 n)
private def Jt (d tail:Nat)(h:d<256):
 D7 d tail % 256=d∧D7 d tail / 256=tail:=by
 simp [D7,Nat.add_mul_mod_self_left,jH h,
 Nat.add_mul_div_left _ _ (by decide:0<(256:Nat)),jl h]
private def kJ {x y a b:Nat}(e:x<256)(f:y<256):
 D7 x a &&& D7 y b=D7 (x &&& y) (a &&& b):=by
 have c:=Nat.and_mod_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 have d:=Nat.and_div_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 change (_ &&& _) % 256=_ at c
 change (_ &&& _) / 256=_ at d
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).1,
 (Jt _ _ f).1] at c
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).2,
 (Jt _ _ f).2] at d
 have g:=Nat.div_add_mod (D7 x a &&& D7 y b) 256
 unfold D7 at*
 omega
private def lX {x y a b:Nat}(e:x<256)(f:y<256):
 D7 x a ^^^ D7 y b=D7 (x ^^^ y) (a ^^^ b):=by
 have c:=Nat.xor_mod_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 have d:=Nat.xor_div_two_pow (a:=D7 x a) (b:=D7 y b) (n:=8)
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).1,
 (Jt _ _ f).1] at c
 simp only [show 2^8=(256:Nat) by decide,(Jt _ _ e).2,
 (Jt _ _ f).2] at d
 have g:=Nat.div_add_mod (D7 x a ^^^ D7 y b) 256
 unfold D7 at*
 omega
private def N7:∀ b:List Nat,
  (∀ x ∈ b,x<128)→Bk b≤zp9 b.length
 | [],_=>by decide
 | y::ys,h=>by
  have a:=h y (by simp)
  have c:=N7 ys (fun x hx=>h x (by simp [hx]))
  simp only [Bk,List.length_cons,zp9,D7]
  omega
private def qC (n:Nat):zp9 n % 128=0:=by
 cases n <;> simp [zp9,D7] <;> omega
private def dK (n:Nat):zp9 n=128*ones n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [zp9,ones,D7,ih];omega
private def nW (n:Nat):2^(8*n)=255*ones n+1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
 rw [show 8*(n+1)=8*n+8 by omega,Nat.pow_add,ih]
 simp only [ones,D7,show (2:Nat)^8=256 by decide]
 omega
def Qr (n:Nat):A9 8 n=ones n:=by
 unfold A9
 simp only [jqa,ka,show (2:Nat)^8-1=255 by decide,nW]
 omega
private def XH (n:Nat):A9 8 n*128=zp9 n:=by
 rw [Qr,dK,jqc]
private def flag (x y:Nat):Nat:=if y≤x then 1 else 0
private def lN {x y:Nat}(e:x<128)(f:y<128):
  ((x+128-y) &&& 128) / 128=flag x y:=by
 have h:=Nat.and_div_two_pow (a:=x+128-y) (b:=128) (n:=7)
 rw [show (2:Nat)^7=128 by decide] at h
 rw [h]
 by_cases c:y≤x
 ·have d:(x+128-y)/128=1:=by omega
  simp [flag,c,d]
 ·have d:(x+128-y)/128=0:=by omega
  simp [flag,c,d]
private def e9 {x y a b n:Nat}(d:x<128)(e:y<128)
  (g:b≤zp9 n):
  DZ (zp9 (n+1)) (D7 x a) (D7 y b)=
   D7 (flag x y) (DZ (zp9 n) a b):=by
 have c:D7 x a+D7 128 (zp9 n)- D7 y b=
   D7 (x+128-y) (a+zp9 n-b):=by
  unfold D7
  omega
 unfold DZ
 rw [show zp9 (n+1)=D7 128 (zp9 n) by rfl,c,
  kJ (by omega) (by decide:(128:Nat)<256)]
 simp only [EH,kg,show (2:Nat)^7=128 by decide]
 let z:=(a+zp9 n-b) &&& zp9 n
 have i:z % 128=0:=by
  dsimp [z]
  have h:=Nat.and_mod_two_pow (a:=a+zp9 n-b) (b:=zp9 n) (n:=7)
  simpa only [show (2:Nat)^7=128 by decide,qC,Nat.and_zero] using h
 change D7 ((x+128-y) &&& 128) z /128=D7 (flag x y) (z/128)
 have f:=lN d e
 unfold D7 at*
 omega
private def kO (a b:List Nat)(h:a.length=b.length)
  (f:∀ x ∈ a,x<128)(g:∀ y ∈ b,y<128):
  DZ (zp9 a.length) (Bk a) (Bk b)=
   Bk (List.zipWith flag a b):=by
 induction a generalizing b with
 | nil=>
  cases b with
  | nil=>decide
  | cons y ys=>simp at h
 | cons x xs ih=>
  cases b with
  | nil=>simp at h
  | cons y ys=>
   have c:xs.length=ys.length:=by simpa using h
   have i:=f x (by simp)
   have j:=g y (by simp)
   have e:∀ v ∈ xs,v<128:=fun v hv=>f v (by simp [hv])
   have d:∀ v ∈ ys,v<128:=fun v hv=>g v (by simp [hv])
   simp only [List.length_cons,Bk,List.zipWith_cons_cons]
   have k:Bk ys≤zp9 xs.length:=by
    rw [c]
    exact N7 ys d
   rw [e9 i j k,ih ys c e d]
def ZB (a b:List Nat)(h:a.length=b.length)
 (c:∀ x ∈ a,x<128)(d:∀ y ∈ b,y<128):
 DZ (A9 8 a.length*128) (Bk a) (Bk b)=
  Bk (List.zipWith (fun x y=>if y≤x then 1 else 0) a b):=by
 rw [XH]
 exact kO a b h c d
private def pick (mask a b:Nat):Nat:=a ^^^ ((a ^^^ b) &&& mask)
private def tW (x a c:Nat):
 D7 x a*c=D7 (x*c) (a*c):=by
 simp only [D7,jh,jT]
private def eD {x y m a b tail:Nat}(e:x<128)(f:y<128)
  (hm:m<128):
  pick (D7 m tail) (D7 x a) (D7 y b)=
   D7 (pick m x y) (pick tail a b):=by
 unfold pick
 have c:x ^^^ y<256:=by
  exact ko (by omega:x<2^8) (by omega:y<2^8)
 have d:(x ^^^ y) &&& m<256:=jj _ (by omega:m<2^8)
 rw [lX (x:=x) (y:=y) (by omega) (by omega),
   kJ c (by omega),lX (by omega) d]
private def qM (x y:Nat):pick 0 x y=x:=by simp [pick]
private def eJ {x y:Nat}(c:x<128)(d:y<128):pick 127 x y=y:=by
 have a:x ^^^ y<2^7:=ko c d
 have b:(x ^^^ y) &&& 127=x ^^^ y:=
 jk a
 unfold pick
 rw [b,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
private def X9 (g lo a b:Nat):
 Er g lo a b=pick (DZ g a b*127) a b:=by
 simp only [Er,Bd,DZ,pick]
 rfl
private def X8 (g lo a b:Nat):
 FJ g lo a b=pick (DZ g a b*127) b a:=by
 simp only [FJ,Bd,pick]
 rw [Nat.xor_comm b a]
 rfl
private def p8 (a b:List Nat)(h:a.length=b.length)
  (m:∀ x ∈ a,x<128)(n:∀ y ∈ b,y<128):
  Er (zp9 a.length) 0 (Bk a) (Bk b)=Bk (List.zipWith min a b)∧
  FJ (zp9 a.length) 0 (Bk a) (Bk b)=Bk (List.zipWith max a b):=by
 induction a generalizing b with
 | nil=>
  cases b with
  | nil=>decide
  | cons y ys=>simp at h
 | cons x xs ih=>
  cases b with
  | nil=>simp at h
  | cons y ys=>
   have c:xs.length=ys.length:=by simpa using h
   have d:=m x (by simp)
   have e:=n y (by simp)
   have l:∀ v ∈ xs,v<128:=fun v hv=>m v (by simp [hv])
   have f:∀ v ∈ ys,v<128:=fun v hv=>n v (by simp [hv])
   have p:Bk ys≤zp9 xs.length:=by
    rw [c]
    exact N7 ys f
   obtain ⟨g,i⟩:=ih ys c l f
   have hf:flag x y*127<128:=by unfold flag;split <;> decide
   simp only [List.length_cons,Bk,List.zipWith_cons_cons,X9,X8] at*
   rw [e9 d e p,tW,eD d e hf,eD e d hf,g,i]
   by_cases j:y≤x
   ·simp [flag,j,eJ d e,eJ e d,Nat.min_eq_right,Nat.max_eq_left]
   ·have k:x≤y:=by omega
    simp [flag,j,qM,Nat.min_eq_left k,Nat.max_eq_right k]
def W2 (lo:Nat)(a b:List Nat)(h:a.length=b.length)
 (c:∀ x ∈ a,x<128)(d:∀ y ∈ b,y<128):
 Er (A9 8 a.length*128) lo (Bk a) (Bk b)=
  Bk (List.zipWith min a b)∧
 FJ (A9 8 a.length*128) lo (Bk a) (Bk b)=
  Bk (List.zipWith max a b):=by
 rw [XH]
 have e:=p8 a b h c d
 simpa only [X9,X8] using e
private def geom (base:Nat):Nat→Nat
 | 0=>0
 | k+1=>1+base*geom base k
private def nP (base n:Nat)(a:1<base):
  base^n=(base-1)*geom base n+1:=by
 induction n with
 | zero=>simp [geom]
 | succ n ih=>
  calc
   _=((base-1)*geom base n+1)*base:=by rw [Nat.pow_succ,ih]
   _=(base-1)*(base*geom base n)+base:=by
    simp only [jh,ka]
    ac_rfl
   _=(base-1)*geom base (n+1)+1:=by
    simp only [geom,jJ,k1]
    omega
private def tK (base x y:Nat):
 geom base (x+y)=geom base x+base^x*geom base y:=by
 induction x with
 | zero=>simp [geom]
 | succ x ih=>
 rw [show x+1+y=x+y+1 by omega]
 simp only [geom,ih,Nat.pow_succ,jJ]
 ac_rfl
private def tL (base a copies:Nat):
 geom base (a*copies)=geom base a*geom (base^a) copies:=by
 induction copies with
 | zero=>simp [geom]
 | succ i ih=>
 rw [show a*(i+1)=a+a*i by rw [k2,Nat.add_comm],tK,ih]
 simp only [geom,jJ,k1]
 ac_rfl
private def N9 (width n:Nat)(b:0< width):
  A9 width n=geom (2^width) n:=by
 have a:1<(2:Nat)^width:=by
  cases width with
  | zero=>omega
  | succ w=>
   rw [Nat.pow_succ]
   have:0<(2:Nat)^w:=ke (by decide)
   omega
 simp only [A9,jqa,ka,Nat.pow_mul,nP _ _ a,
  Nat.add_sub_cancel]
 exact Nat.mul_div_cancel_left _ (by omega)
def JR (width a b:Nat)(c:0< width)
 (d:0<a):
 A9 width a*A9 (width*a) b=
  A9 width (a*b):=by
 rw [N9 width a c,
  N9 (width*a) b (Nat.mul_pos c d),
  N9 width (a*b) c,Nat.pow_mul,tL]
def NZ (n:Nat):
 A9 8 n=Bk (List.replicate n 1):=by
 rw [Qr]
 induction n with
 | zero=>rfl
 | succ n ih=>rw [ones,List.replicate_succ,Bk,ih]
end Bn.Aw
namespace Bn.AY
open Bn.DE
structure Square where
 x:Nat
 y:Nat
 deriving BEq,DecidableEq,Repr
def ix (n:Nat)(p:Square):Nat:=n*p.x+p.y
def bit (n:Nat)(p:Square):Nat:=1<<<(AN*ix n p)
def z01 (n:Nat):Nat:=A9 AN (n*n)
def Yt (n:Nat)(p:Square):Bool:=p.x<n && p.y<n
def sep (p q:Square):Bool:=
 max (p.x-q.x) (q.x-p.x) > 1 || max (p.y-q.y) (q.y-p.y) > 1
def zp1 (n:Nat)(p:Square):List Square:=
 let a:List (Int×Int):=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
 a.filterMap fun (dx,dy)=>
 let x:=(p.x:Int)+dx
 let y:=(p.y:Int)+dy
 if 0≤x && 0≤y && x<(n:Int) && y<(n:Int) then
  some ⟨x.toNat,y.toNat⟩ else none
def FQ (n y lo hi:Nat):Nat:=
 (A9 (n*AN) (hi-lo))<<<((n*lo+y)*AN)
def FU (n x lo hi:Nat):Nat:=
 (A9 AN (hi-lo))<<<((n*x+lo)*AN)
def attack (n:Nat)(w b:Square):Nat:=
 let a:=if w.y==b.y && w.x<b.x then w.x+1 else 0
 let c:=if w.y==b.y && b.x< w.x then w.x else n
 let d:=if w.x==b.x && w.y<b.y then w.y+1 else 0
 let e:=if w.x==b.x && b.y< w.y then w.y else n
 FQ n b.y a b.x ||| FQ n b.y (b.x+1) c |||
 FU n b.x d b.y ||| FU n b.x (b.y+1) e
def FZ (n:Nat)(w b:Square):Nat:=
 z01 n ^^^ (bit n w ||| bit n b)
def pI (n:Nat)(w b:Square):Nat:=
 if Yt n w && Yt n b && sep w b then
 FZ n w b &&& (z01 n ^^^ attack n w b)
 else 0
abbrev KJ:=Square→Square→Nat
def DG:Nat:=123
def black (n:Nat)(d:KJ)(w b:Square):Nat:=
 AQ (z01 n) fun all=>
 AQ (all*bad) fun low=>
 AQ (all<<< EH) fun guard=>
 let e:=(zp1 n b).foldl (fun (scores,offered,zAm) u=>
 if sep w u then
  AQ (all ^^^ attack n w u) fun allowed=>
  AQ (d w u &&& (allowed*bad)) fun child=>
  (FJ guard low scores child,offered ||| allowed,zAm ||| bit n u)
 else (scores,offered,zAm)) (0,0,0)
 let (prices,offered,captures):=e
 let a:=(all ^^^ offered) &&& (all ^^^ attack n w b)
 let c:=a ||| captures ||| (bit n w) ||| (bit n b)
 AQ c fun c=>
 (prices &&& (low ^^^ (c*bad))) ||| (c*DG)
def zpb (b:Bool)(a edge mask:Nat):Nat:=
 mask &&& shift b a mask &&& edge
def white (n:Nat)(d:KJ)(w b:Square):Nat:=
 AQ (z01 n) fun all=>
 AQ (all*bad) fun low=>
 AQ (all<<< EH) fun guard=>
 if !(Yt n w && Yt n b && sep w b) then all*DG else
 AQ (black n d w b) fun post=>
 AQ ((zp1 n w).foldl (fun zp8 u=>
 if sep u b then Er guard low zp8 (black n d u b) else zp8) (all*bad)) fun king=>
 AQ (FZ n w b) fun z6=>
 let f:=zpb false AN (all ^^^ FQ n 0 0 n) z6
 let g:=zpb true AN (all ^^^ FQ n (n-1) 0 n) z6
 let e:=zpb false (AN*n) (all ^^^ FU n 0 0 n) z6
 let h:=zpb true (AN*n) (all ^^^ FU n (n-1) 0 n) z6
 AQ (grid guard low (Nat.log2 n+1) (AN*n) f g e h post king) fun q=>
 let a:=DZ guard q (all*118) ||| (all ^^^ pI n w b)
 AQ a fun a=>
 AQ (low ^^^ (a*bad)) fun live=>
 let c:=(q &&& live)+all
 (c &&& live) ||| (a*DG)
def lookup (n:Nat)(a:List (Square×Square×Nat)):KJ:=
 fun w b=>match a.find? (fun (u,v,_)=>w==u && b==v) with
 | none=>z01 n*DG
 | some (_,_,v)=>v
end Bn.AY
namespace Bn.Aw
open Bn.DE
def AH (a i:Nat):Nat:=(a / 2^(8*i)) % 256
def Ao (n a:Nat):Prop:=
 a<2^(8*n)∧∀ i,i<n→AH a i<128
def Aa (n a:Nat):Prop:=
 a<2^(8*n)∧∀ i,i<n→AH a i≤1
def EK (a b i:Nat):AH (a &&& b) i=AH a i &&& AH b i:=by
 simp only [AH,Nat.and_div_two_pow,show (256:Nat)=2^8 by decide,Nat.and_mod_two_pow]
def GC (a b i:Nat):AH (a ||| b) i=AH a i ||| AH b i:=by
 simp only [AH,Nat.or_div_two_pow,show (256:Nat)=2^8 by decide,Nat.or_mod_two_pow]
def IE (a b i:Nat):AH (a ^^^ b) i=AH a i ^^^ AH b i:=by
 simp only [AH,Nat.xor_div_two_pow,show (256:Nat)=2^8 by decide,Nat.xor_mod_two_pow]
def Gd (a s i:Nat):
 AH (a >>> (8*s)) i=AH a (i+s):=by
 rw [AH,AH,kg,Nat.div_div_eq_div_mul,← Nat.pow_add,← jJ,Nat.add_comm s i]
def Kp (a s i:Nat)(h:s≤ i):
 AH (a<<<(8*s)) i=AH a (i-s):=by
 have e:8*i=8*s+8*(i-s):=by omega
 simp only [AH,← kg,e,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
private def zpc:Nat→Nat→List Nat
 | 0,_=> []
 | n+1,p=>p % 256::zpc n (p/256)
private def Ew (n p:Nat):(zpc n p).length=n:=by
 induction n generalizing p with
 | zero=>rfl
 | succ n ih=>simp [zpc,ih]
private def K7 (n p i:Nat)(hi:i<n):
 (zpc n p)[i]'(by simpa [Ew] using hi)=AH p i:=by
 induction n generalizing p i with
 | zero=>omega
 | succ n ih=>
 cases i with
 | zero=>simp [zpc,AH]
 | succ i=>
  rw [show (zpc (n+1) p)[i+1]'(by simpa [Ew] using hi)=
  (zpc n (p/256))[i]'(by simp [Ew];omega) by rfl,
  ih (p/256) i (by omega)]
  simpa [kg] using Gd p 1 i
private def Mj (n p:Nat)(h:p<2^(8*n)):
  Bk (zpc n p)=p:=by
 induction n generalizing p with
 | zero=>
  simp at h
  have:p=0:=by omega
  simp [zpc,Bk,this]
 | succ n ih=>
  have a:p/256<2^(8*n):=by
   apply (jm (by decide:0<(256:Nat))).mpr
   rw [show 256=2^8 by decide,← Nat.pow_add]
   omega
  change p%256+256*Bk (zpc n (p/256))=p
  rw [ih _ a]
  simpa [Nat.add_comm] using Nat.div_add_mod p 256
private def OT (l:List Nat)(h:∀ x ∈ l,x<256):
 Bk l<2^(8*l.length):=by
 induction l with
 | nil=>decide
 | cons x xs ih=>
 have b:=h x (by simp)
 have a:=ih (fun y hy=>h y (by simp [hy]))
 change x+256*Bk xs<2^(8*(xs.length+1))
 rw [show 8*(xs.length+1)=8*xs.length+8 by omega,Nat.pow_add,show (2:Nat)^8=256 by decide]
 omega
private def Qj (l:List Nat)(h:∀ x ∈ l,x<256)(i:Nat)(hi:i<l.length):
  AH (Bk l) i=l[i]:=by
 induction l generalizing i with
 | nil=>simp at hi
 | cons x xs ih=>
  have a:=h x (by simp)
  have b:∀ y ∈ xs,y<256:=fun y hy=>h y (by simp [hy])
  cases i with
  | zero=>
   simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one,List.getElem_cons_zero]
   change (x+256*Bk xs)%256=x
   simp [Nat.add_mul_mod_self_left,jH a]
  | succ i=>
   have c:(x+256*Bk xs)/256=Bk xs:=by
    rw [Nat.add_mul_div_left _ _ (by decide:0<(256:Nat)),jl a,Nat.zero_add]
   rw [← Gd _ 1 i,kg]
   change AH ((x+256*Bk xs)/256) i=xs[i]'(by simpa using hi)
   rw [c]
   exact ih b i (by simpa using hi)
private def K6 {n p cap:Nat}
 (h:∀ i,i<n→AH p i< cap):∀ x ∈ zpc n p,x< cap:=by
 intro x b
 obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp b
 have a:i<n:=by simpa [Ew] using hi
 rw [K7 n p i a] at e
 exact e ▸ h i a
private def Za {xs:List Nat}(h:∀ x ∈ xs,x<128):
 Ao xs.length (Bk xs):=
 ⟨OT xs (fun x hx=>by have:=h x hx;omega),
 fun i hi=>by
  rw [Qj xs (fun x hx=>by have:=h x hx;omega) i hi]
  exact h _ (jb hi)⟩
def DY (n:Nat):Nat:=A9 8 n*127
def Bj (n:Nat):Nat:=A9 8 n*128
private def l8 (xs:List Nat)(k:Nat):
 Bk xs*k=Bk (xs.map (fun x=>x*k)):=by
 induction xs with
 | nil=>simp [Bk]
 | cons x xs ih=>
 change (x+256*Bk xs)*k=x*k+256*Bk (List.map (fun x=>x*k) xs)
 rw [jh,jT,ih]
private def tO (n:Nat):DY n=Bk (List.replicate n 127):=by
 rw [DY,NZ,l8]
 simp
private def qG (n:Nat):DY n<2^(8*n):=by
 rw [tO]
 have a:∀ v ∈ List.replicate n (127:Nat),v<256:=by
  intro v b
  have c:=List.eq_of_mem_replicate b
  omega
 simpa using OT _ a
def Zb {n i:Nat}(hi:i<n):AH (DY n) i=127:=by
 rw [tO,Qj _ (by simp) i (by simpa using hi)]
 simp
def Bc {n a i:Nat}(b:Aa n a)(hi:i<n):
  a.testBit (8*i)=true↔AH a i=1:=by
 have eq:(AH a i).testBit 0=a.testBit (8*i):=by
  simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow]
  simp only [show 0<(8:Nat) by decide,decide_true,Bool.true_and,Nat.testBit_div_two_pow,Nat.zero_add]
 rw [← eq,Nat.testBit_zero,decide_eq_true_eq]
 have h:=b.2 i hi
 omega
private def lO {n g:Nat}(a:Aa n g):
  (g*127<2^(8*n))∧∀ i,i<n→AH (g*127) i=AH g i*127:=by
 have b:g*127=Bk ((zpc n g).map (fun x=>x*127)):=by
  calc
   _=Bk (zpc n g)*127:=congrArg (·*127) (Mj n g a.1).symm
   _=_:=l8 _ _
 have h:∀ x ∈ (zpc n g).map (fun x=>x*127),x<256:=by
  intro x c
  obtain ⟨v,d,rfl⟩:=List.mem_map.mp c
  have e:=K6 (n:=n) (p:=g) (cap:=2)
   (fun i hi=>by have:=a.2 i hi;omega) v d
  omega
 constructor
 ·rw [b]
  simpa [Ew] using OT _ h
 ·intro i hi
  rw [b,Qj _ h i (by simpa [Ew] using hi),
   List.getElem_map,K7 n g i hi]
def Nq {n g a:Nat}(b:Aa n g)
  (c:∀ i,i<n→AH g i=1→AH a i<128):
  Ao n (zp4 (DY n) g a)∧
  ∀ i,i<n→AH (zp4 (DY n) g a) i=
   if AH g i=1 then AH a i else 127:=by
 obtain ⟨hm,e⟩:=lO b
 have f:zp4 (DY n) g a<2^(8*n):=by
  simp only [zp4,Bd,bad,EH,show ((1:Nat)<<<7)- 1=127 by decide]
  exact kb (jj _ hm) (ko (qG n) hm)
 have eq:∀ i,i<n→AH (zp4 (DY n) g a) i=
   if AH g i=1 then AH a i else 127:=by
  intro i hi
  simp only [zp4,Bd,bad,EH,show ((1:Nat)<<<7)- 1=127 by decide]
  rw [GC,EK,IE,Zb hi,e i hi]
  by_cases d:AH g i=1
  ·have h:AH a i &&& 127=AH a i:=
    jk (n:=7) (c i hi d)
   simp [d,h]
  ·have j:AH g i=0:=by have:=b.2 i hi;omega
   simp [j]
 exact ⟨⟨f,fun i hi=>by
  rw [eq i hi]
  split
  ·exact c i hi (by assumption)
  ·decide⟩,eq⟩
def Gh {n a b:Nat}(f:Ao n a)(l:Ao n b):
  Ao n (Er (Bj n) (DY n) a b)∧
  ∀ i,i<n→AH (Er (Bj n) (DY n) a b) i=min (AH a i) (AH b i):=by
 let xs:=zpc n a
 let c:=zpc n b
 let d:=List.zipWith min xs c
 have g:xs.length=n:=Ew _ _
 have m:c.length=n:=Ew _ _
 have j:d.length=n:=by simp [d,g,m]
 have q:Bk xs=a:=Mj n a f.1
 have r:Bk c=b:=Mj n b l.1
 have k:=(W2 (DY n) xs c (g.trans m.symm)
  (K6 f.2) (K6 l.2)).1
 rw [g,q,r] at k
 change Er (Bj n) (DY n) a b=Bk d at k
 have p:∀ z ∈ d,z<128:=by
  intro z s
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp s
  have h:i<n:=by simpa [j] using hi
  rw [← e]
  simp only [d,List.getElem_zipWith,xs,c,K7 n a i h,K7 n b i h]
  exact ju (Nat.min_le_left _ _) (f.2 i h)
 rw [k]
 refine ⟨by simpa [j] using Za p,?_⟩
 intro i hi
 rw [Qj _ (fun x hx=>by have:=p x hx;omega) i (by simpa [j] using hi)]
 simp only [d,List.getElem_zipWith,xs,c,K7 n a i hi,K7 n b i hi]
def Jg {n a b:Nat}(c:Aa n a)(d:Aa n b):
 Aa n (a ^^^ b):=by
 refine ⟨ko c.1 d.1,?_⟩
 intro i hi
 rw [IE]
 have h:AH a i ^^^ AH b i<2^1:=
 ko (by have:=c.2 i hi;omega) (by have:=d.2 i hi;omega)
 omega
def Db {n a b:Nat}(c:Aa n a)(d:Aa n b):
 Aa n (a ||| b):=by
 refine ⟨kb c.1 d.1,?_⟩
 intro i hi
 rw [GC]
 have h:AH a i ||| AH b i<2^1:=
 kb (by have:=c.2 i hi;omega) (by have:=d.2 i hi;omega)
 omega
def DH (R:Nat):Aa (R*R) (Bn.AY.z01 R):=by
 change Aa (R*R) (A9 8 (R*R))
 rw [NZ]
 have h:∀ x ∈ List.replicate (R*R) (1:Nat),x<256:=by
  intro x a
  have:=List.eq_of_mem_replicate a
  omega
 refine ⟨by simpa using OT _ h,?_⟩
 intro i hi
 rw [Qj _ h i (by simpa using hi),List.getElem_replicate] <;> exact jn _
private def nV (j i:Nat):AH (2^(8*j)) i=if j=i then 1 else 0:=by
 unfold AH
 by_cases h:j=i
 ·subst j
  rw [if_pos rfl,Nat.div_self (ke (by decide)),jH (by decide)]
 ·rw [if_neg h]
  by_cases b:j< i
  ·rw [jl (Nat.pow_lt_pow_right (by decide) (by omega)),Nat.zero_mod]
  ·have e:8*j=8*i+8*(j-i):=by omega
   rw [e,Nat.pow_add,Nat.mul_div_cancel_left _ (ke (by decide))]
   have a:8*(j-i)=8+8*(j-i-1):=by omega
   rw [a,Nat.pow_add,show (2:Nat)^8=256 by decide,Nat.mul_mod_right]
def GO (R:Nat)(w:Bn.AY.Square)(b:w.x<R)(c:w.y<R):
  Aa (R*R) (Bn.AY.bit R w):=by
 have a:Bn.AY.ix R w<R*R:=by
  have h:=k0 R (show w.x+1≤R by omega)
  rw [k2] at h
  unfold Bn.AY.ix
  omega
 change Aa (R*R) (1<<<(8*Bn.AY.ix R w))
 rw [jqa,ka]
 refine ⟨Nat.pow_lt_pow_right (by decide) (by omega),?_⟩
 intro i _
 rw [nV]
 split <;> decide
def NC (R:Nat)(w b:Bn.AY.Square)
 (a:w.x<R)(c:w.y<R)(d:b.x<R)(e:b.y<R):
 Aa (R*R) (Bn.AY.FZ R w b):=
 Jg (DH R) (Db (GO R w a c) (GO R b d e))
def Dt {n a b:Nat}(h:Ao n a)(j:Ao n b):
  Aa n (DZ (Bj n) a b)∧
  ∀ i,i<n→AH (DZ (Bj n) a b) i=if AH b i≤AH a i then 1 else 0:=by
 let xs:=zpc n a
 let d:=zpc n b
 let c:=List.zipWith (fun x y=>if y≤x then 1 else 0) xs d
 have f:xs.length=n:=Ew _ _
 have k:d.length=n:=Ew _ _
 have l:c.length=n:=by simp [c,f,k]
 have g:=ZB xs d (f.trans k.symm) (K6 h.2) (K6 j.2)
 rw [show Bk xs=a from Mj n a h.1,show Bk d=b from Mj n b j.1,f] at g
 change DZ (Bj n) a b=Bk c at g
 have m:∀ z ∈ c,z<256:=by
  intro z p
  obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp p
  rw [← e]
  simp only [c,List.getElem_zipWith]
  split <;> decide
 rw [g]
 have eq:∀ i,i<n→AH (Bk c) i=if AH b i≤AH a i then 1 else 0:=by
  intro i hi
  rw [Qj _ m i (by simpa [l] using hi)]
  simp only [c,List.getElem_zipWith,xs,d,K7 n a i hi,K7 n b i hi]
 refine ⟨⟨by simpa [l] using OT _ m,?_⟩,eq⟩
 intro i hi
 rw [eq i hi]
 split <;> decide
end Bn.Aw
namespace Bn.AY
open Bn.DE
structure Frame where
 fx:Bool
 fy:Bool
 sw:Bool
def z0g (n:Nat)(fx fy:Bool)(p:Square):Square:=
 ⟨if fx then n-1-p.x else p.x,if fy then n-1-p.y else p.y⟩
def zp0 (n:Nat)(b:Square):Frame:=
 let fx:=decide (b.x > (n-1)/2)
 let fy:=decide (b.y > (n-1)/2)
 let q:=z0g n fx fy b
 ⟨fx,fy,decide (q.x<q.y)⟩
def AO (n:Nat)(f:Frame)(p:Square):Square:=
 let q:=z0g n f.fx f.fy p
 if f.sw then ⟨q.y,q.x⟩ else q
def B6 (n cap b q:Nat):Nat:=
 let top:=cap+1
 if q==0 then 0 else if q==n-1 then 2*top else
 let delta:=(q:Int)- (b:Int)
 (max (-(cap:Int)) (min cap delta)+top).toNat
def slice (a lo b:Nat):Nat:=
 (a >>> (AN*lo)) &&& ((1<<<(AN*b))-1)
def AG (n c:Nat)(b p:Square):Square:=
 ⟨B6 n c b.x p.x,B6 n c b.y p.y⟩
def BT (c:Nat)(b w:Square):Bool:=
 max (max (b.x-w.x) (w.x-b.x)) (max (b.y-w.y) (w.y-b.y))< c
def G9 (R lo hi:Nat):Nat:=
 A9 AN (R*(hi-lo))<<<(AN*R*lo)
def KV (R lo hi:Nat):Nat:=
 ((A9 AN (hi-lo)<<<(AN*lo))*A9 (AN*R) R)
def WS (R:Nat)(first:Bool)(i:Nat):Nat:=
 if first then G9 R i (i+1) else KV R i (i+1)
def z02 (n c:Nat)(b:Square):Nat:=
 let R:=2*c+3
 let a:=G9 R (B6 n c b.x 1) (B6 n c b.x (n-2)+1)
 let d:=KV R (B6 n c b.y 1) (B6 n c b.y (n-2)+1)
 (a ||| G9 R 0 1 ||| G9 R (R-1) R) &&&
 (d ||| KV R 0 1 ||| KV R (R-1) R)
def spRise (guard best reach incoming:Nat):Nat:=
 AQ (incoming+guard-best) fun d=>
 best+(d &&& (((d>>>7) &&& reach)*127))
def Ip (n c a b rep:Nat)(first:Bool)(child:Nat):Nat:=
 if a=b then child else
 let R:=2*c+3
 let up:=decide (a<b)
 let g:=if first then G9 R else KV R
 let f:=g 0 1 ||| g (R-1) R
 let e:=if up then g 1 2 else g (R-2) (R-1)
 let d:=if up then g 2 (R-1) else g 1 (R-2)
 let vO:=AN*(if first then R else 1)
 AQ child fun child=>
 AQ ((child &&& ((f ||| e)*rep*bad)) |||
 ((shift (!up) vO child) &&& (d*rep*bad))) fun zpe=>
 let h:=if up then decide (a+c+1<n-1) else decide (c+2≤a)
 if h then
 let tail:=WS R first (if up then R-2 else 1)*rep
 let all:=z01 R*rep
 spRise (all<<< EH) zpe tail child
 else zpe
def IG (n c rep:Nat)(b u:Square)(child:Nat):Nat:=
 Ip n c b.x u.x rep true (Ip n c b.y u.y rep false child)
def B3 (n:Nat)(b:Square):Nat:=
 let x:=min b.x (n-1-b.x)
 let y:=min b.y (n-1-b.y)
 8*min x y / 3+max x y
private def append (vO:Nat)(f:Square→Nat):List Square→Nat
 | []=>0
 | w::ws=>AQ (f w) fun a=>
 a ||| (append vO f ws<<< vO)
def BG (c p:Nat):Nat:=p+1-c
def FL (n c p:Nat):Nat:=min n (p+c)
private def J4 (width:Nat):List Nat→List Nat
 | a::b::more=>(a ||| (b<<< width))::J4 width more
 | tail=>tail
private def M9:Nat→Nat→List Nat→Nat
 | _,_,[]=>0
 | _,_,[a]=>a
 | 0,_,_=>0
 | fuel+1,width,a=>M9 fuel (width+width) (J4 width a)
def Fw (width:Nat)(a:List Nat):Nat:=
 M9 a.length width a
def Dv (width:Nat):List Nat→Nat
 | []=>0
 | a::more=>a ||| (Dv width more<<< width)
private def Qg (width:Nat):
 (a:List Nat)→(J4 width a).length≤a.length
 | []=>by simp [J4]
 | [_]=>by simp [J4]
 | x::y::tail=>by
  simp only [J4,List.length_cons]
  have:=Qg width tail
  omega
private def PO (width:Nat):
 (a:List Nat)→Dv (width+width) (J4 width a)=Dv width a
 | []=>by rfl
 | [x]=>by simp [J4,Dv]
 | x::y::tail=>by
  simp only [Dv,J4,PO width tail,
  Nat.shiftLeft_or_distrib,Nat.shiftLeft_add,Nat.or_assoc]
private def W8 (b width:Nat)(a:List Nat)(h:a.length≤b):
 M9 b width a=Dv width a:=by
 induction b generalizing a width with
 | zero=>cases a <;> simp_all [M9,Dv]
 | succ b ih=>
 cases a with
 | nil=>rfl
 | cons x rest=>
  cases rest with
  | nil=>simp [M9,Dv]
  | cons y tail=>
  simp only [M9]
  rw [ih (width+width) (J4 width (x::y::tail)),PO]
  simp only [J4,List.length_cons] at*
  have:=Qg width tail
  omega
def Eo (width:Nat)(a:List Nat):
 Fw width a=Dv width a:=by
 exact W8 a.length width a (jn _)
def BU (width:Nat)(f:Square→Nat)(vN:List Square):Nat:=
 Fw width (vN.map f)
structure vh where
 R:Nat
 all:Nat
 room:Nat
 y8:Nat
 keep:Nat
 yW:List (Int×Nat)
 zj:Nat
 negY:Nat
 zX:Nat
 zW:Nat
def jA (vO a x0 y0 rows all:Nat)(vN:List Square)
 (b:List (Int×Nat)→Nat):
 List (Int×Int)→List (Int×Nat)→Nat
 | [],acc=>b acc
 | (dx,dy)::more,acc=>
 let take:=fun w=>
  let u:=(w.x:Int)+dx
  let v:=(w.y:Int)+dy
  if decide ((x0:Int)≤ u∧u<x0+rows∧(y0:Int)≤v∧v<y0+a)
  then all else 0
 AQ (BU vO take vN) fun inside=>
  jA vO a x0 y0 rows all vN b more
  ((-((a:Int)*dx+dy)*vO,inside)::acc)
def aY (n c vO rows f x0 y0:Nat)(b:Square)
 (vN:List Square)(g rep room:Nat)(i:vh→Nat):Nat:=
 let R:=2*c+3
 let j:=AG n c b b
 let h:=fun w=>FZ R (AG n c b w) j
 let d:=fun w=>if sep w b then g else 0
 let e:List (Int×Int):=[(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
 AQ (g*rep) fun all=>
 AQ (room*rep) fun everyRoom=>
 AQ (BU vO d vN*bad) fun y8=>
 AQ (BU vO (fun w=>
 d w &&& h w &&& (g ^^^ attack R (AG n c b w) j) &&& room) vN) fun keep=>
 let a:=fun (rev:Bool) (bits edge:Nat)=>
 BU vO (fun w=>zpb rev bits (g ^^^ edge) (h w)) vN
 AQ (a false AN (FQ R 0 0 R)) fun zj=>
 AQ (a true AN (FQ R (R-1) 0 R)) fun negY=>
 AQ (a false (AN*R) (FU R 0 0 R)) fun zX=>
 AQ (a true (AN*R) (FU R (R-1) 0 R)) fun zW=>
 jA vO f x0 y0 rows g vN (fun steps=>
 i ⟨R,all,everyRoom,y8,keep,steps,zj,negY,zX,zW⟩) e []
def En (g:vh)(a:Nat):Nat:=
 AQ (g.all*bad) fun low=>
 AQ (g.all<<< EH) fun head=>
 AQ ((a &&& g.y8) ||| (low ^^^ g.y8)) fun a=>
 AQ (g.yW.foldl (fun best (shift,inside)=>
 AQ best fun v=>smPick head low v inside (EO shift a)) low) fun king=>
 AQ (grid head low (Nat.log2 g.R+1) (AN*g.R) g.zj g.negY g.zX g.zW a king) fun q=>
 AQ (DZ head q (g.all*118) ||| (g.all ^^^ g.keep)) fun reject=>
 AQ ((g.all ^^^ reject)*bad) fun live=>
 let b:=(((q &&& live)+g.all) &&& live) ||| (reject*DG)
 FJ head low b (g.room*5) &&& (g.room*bad)
structure vT where
 u:Square
 legal:Nat
 delta:Int
 inputs:List (Option (Square×Square))
 sw:Bool
 fx:Bool
 fy:Bool
structure x7 where
 R:Nat
 vO:Nat
 rep:Nat
 all:Nat
 reject:Nat
 mate:Nat
 x5:Nat
 xB:List vT
def YU (n c vO h room:Nat)(b:Square)(vN:List Square)
 (e:List vT→Nat→Nat→Nat):
 List Square→List vT→Nat→Nat→Nat
 | [],acc,offered,captures=>e acc offered captures
 | u::more,acc,offered,captures=>
 let R:=2*c+3
 let i:=AG n c b u
 let a:=fun w=>
  if BT c b w && sep w u then
  room &&& (h ^^^ attack R (AG n c b w) i)
  else 0
 let d:=fun w=>if BT c b w && sep w u then bit R i else 0
 let f:=zp0 n u
 let v:=AO n f u
 let inputs:=vN.map fun w=>
  if BT c b w && sep w u then some (AO n f w,v) else none
 AQ (BU vO a vN) fun legal=>
 AQ (offered ||| legal) fun offered=>
 AQ (captures ||| BU vO d vN) fun captures=>
 let g:=⟨u,legal,(B3 n u:Int)-B3 n b,inputs,f.sw,f.fx,f.fy⟩
 YU n c vO h room b vN e more (g::acc) offered captures
def aV (n c vO d rep room:Nat)(b:Square)
 (vN:List Square)(e:x7→Nat):Nat:=
 let R:=2*c+3
 let f:=AG n c b b
 let a:=fun w=>
 if BT c b w then bit R (AG n c b w) ||| bit R f ||| (d ^^^ room)
 else d
 AQ (rep*d) fun all=>
 AQ (BU vO a vN) fun initialBad=>
 AQ (BU vO (fun w=>attack R (AG n c b w) f) vN) fun check=>
 YU n c vO d room b vN (fun xB offered captures=>
 AQ (initialBad ||| captures) fun invalid=>
 AQ (all ^^^ offered) fun yD=>
 AQ (invalid ||| (yD &&& (all ^^^ check))) fun reject=>
 AQ (yD &&& check &&& (all ^^^ invalid)) fun mate=>
 e ⟨R,vO,rep,all,reject,mate,max 4 (48-B3 n b),xB⟩)
 (zp1 n b) [] 0 0
def kM (n c:Nat)(b:Square)(g:x7)(f:KJ):Nat:=
 AQ (z01 g.R*DG) fun missing=>
 AQ (g.all*bad) fun low=>
 AQ (g.all<<< EH) fun head=>
 AQ (g.xB.foldl (fun best r=>
 let d:=r.inputs.map fun key=>
  match key with
  | none=>missing
  | some (w,b)=>f w b
 AQ (Fw g.vO d) fun rnK=>
 AQ (orient g.R g.rep r.sw r.fx r.fy rnK) fun incoming=>
 let a:=incoming ||| (DZ head 0 incoming*DG)
 AQ (IG n c g.rep b r.u a &&& (r.legal*bad)) fun next=>
 let e:=if r.delta<0 then next-r.legal*r.delta.natAbs
    else next+r.legal*r.delta.natAbs
 FJ head low best e) 0) fun best=>
 (best &&& (low ^^^ (g.reject*bad))) ||| (g.reject*DG) ||| (g.mate*g.x5)
def aW (n c:Nat)(b:Square)(a:List Square)
 (e:(KJ→Nat)→Nat):Nat:=
 let R:=2*c+3
 let vO:=AN*R*R
 let x0:=BG c b.x
 let y0:=BG c b.y
 let rows:=FL n c b.x-x0
 let d:=FL n c b.y-y0
 let vN:=(jqd rows).flatMap fun i=>
 (jqd d).map fun j=>(⟨x0+i,y0+j⟩:Square)
 AQ (A9 vO vN.length) fun rep=>
 AQ (z01 R) fun x8=>
 AQ (z02 n c b) fun room=>
 aY n c vO rows d x0 y0 b vN x8 rep room fun white=>
 aV n c vO x8 rep room b vN fun black=>
 e fun ranks=>
 AQ (kM n c b black ranks) fun post=>
 AQ (En white post) fun out=>
 BU vO (fun w=>(out >>> (((w.x-x0)*d+(w.y-y0))*vO)) &&& ((1<<< vO)-1)) a
inductive zS where
 | empty
 | node (key value:Nat) (left right:zS)
private def pW (n:Nat)(w b:Square):Nat:=
 (((b.x*n+b.y)*n+w.x)*n+w.y)
def WQ (n:Nat)(s:Square):Prop:=s.x<n∧s.y<n
def W6 (a key:Nat):zS→Nat
 | .empty=>a
 | .node q value left right=>
 if key<q then W6 a key left
 else if q<key then W6 a key right
 else value
def Xj:Nat→List (Nat×Nat)→zS
 | 0,_=> .empty
 | fuel+1,data=>
 let m:=data.length / 2
 match data.drop m with
 | []=> .empty
 | (key,value)::right=> .node key value (Xj fuel (data.take m)) (Xj fuel right)
def X4 (n c:Nat)(d:List (Square×Square×Nat)):KJ:=
 let a:=d.map fun (w,b,value)=>(pW n w b,value)
 let t:=Xj a.length a
 fun w b=>W6 (z01 (2*c+3)*DG) (pW n w b) t
def b9 (n c:Nat)(d:List (Square×Square×Nat))
 (b:Square)(a:List Square):Nat:=
 aW n c b a (fun upd=>upd (X4 n c d))
def F3 (c:Nat)(w b:Square):Nat:=
 let Q:=c+1
 let R:=2*Q+1
 let all:=z01 R
 if !(b.y==0 && decide (b.x≤ w.x∧2≤ w.y)) then all*DG else
 let g:=w.x-b.x
 let h:=w.y-2
 let y:=KV R (Q+1) (Q+2)
 let far:=fun d=>G9 R (Q+d+2) R ||| G9 R (R-1) R
 let f:=48+max 1 (max (g+g%2) (2*h))
 let i:=49+max 1 (max (g+(g+1)%2) (1+2*h))
 let a:=y &&& far (max g h)
 let e:=if g=0 then 0 else y ||| far (max g (h+1))
 let encode:=fun m v=>m*min DG v ||| ((all ^^^ m)*DG)
 Er (all<<< EH) (all*bad) (encode a f) (encode e i)
def z0i (n c:Nat)(g:List (Square×Square×Nat))
 (b:Square)(d:List Square)(a:Nat):Bool:=
 let R:=2*c+3
 let vO:=R*R*AN
 AQ (z01 R*A9 vO d.length) fun lo=>
 AQ (lo<<< EH) fun head=>
 AQ (b9 n c g b d) fun out=>
 AQ (BU vO (fun w=>F3 c w b) d) fun terminals=>
 let h:=out ||| (DZ head 0 out*DG)
 let zp8:=Er head (lo*bad) h terminals
 let e:=DZ head (118*lo) a &&& DZ head a lo
 let f:=DZ head a zp8
 e &&& f==e
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def Bv (p g:Nat)(d:Int):Nat:=
 if d<0 then p-g*d.natAbs else p+g*d.natAbs
private def U6 (x i:Nat):AH x (i+1)=AH (x/256) i:=by
 simpa [kg] using (Gd x 1 i).symm
private def dY {n x:Nat}(h:x<2^(8*(n+1))):x/256<2^(8*n):=by
 rw [show 8*(n+1)=8*n+8 by omega,Nat.pow_add] at h
 exact (jm (by decide:0<(256:Nat))).mpr h
def L6 {n p g:Nat}(d:Int)
  (hp:p<2^(8*n))(a:g<2^(8*n))
  (h:∀ i,i<n→(d<0→AH g i*d.natAbs≤AH p i)∧
   Bv (AH p i) (AH g i) d<128):
  (d<0→ g*d.natAbs≤p)∧Ao n (Bv p g d)∧
  ∀ i,i<n→AH (Bv p g d) i=Bv (AH p i) (AH g i) d:=by
 induction n generalizing p g with
 | zero=>
  simp at hp a
  simp [show p=0 by omega,show g=0 by omega,Bv,Ao]
 | succ n ih=>
  have b:=h 0 (by omega)
  simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at b
  obtain ⟨k,c,e⟩:=ih (dY hp) (dY a)
   (fun i hi=>by simpa only [U6] using h (i+1) (by omega))
  have l:g*d.natAbs=g%256*d.natAbs+256*(g/256*d.natAbs):=by
   rw [← jT,← jh,Nat.mod_add_div]
  have m:=Nat.mod_add_div p 256
  have q:Bv p g d=Bv (p%256) (g%256) d+
    256*Bv (p/256) (g/256) d:=by
   unfold Bv
   split <;> omega
  have f:Bv p g d<2^(8*(n+1)):=by
   rw [show 8*(n+1)=8*n+8 by omega,Nat.pow_add,show (2:Nat)^8=256 by decide]
   have:=c.1
   omega
  have hf:∀ i,i<n+1→AH (Bv p g d) i=
    Bv (AH p i) (AH g i) d:=by
   intro i hi
   cases i with
   | zero=>simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one];omega
   | succ i=>
    have j:Bv p g d / 256=Bv (p/256) (g/256) d:=by omega
    rw [U6,U6,U6,j,e i (by omega)]
  exact ⟨by intro;omega,⟨f,fun i hi=>by rw [hf i hi];exact (h i hi).2⟩,hf⟩
def BW {n g k:Nat}(a:Aa n g)(c:k<128):
  Ao n (g*k)∧∀ i,i<n→AH (g*k) i=AH g i*k:=by
 have h:∀ i,i<n→AH g i*k<128:=by
  intro i hi
  have b:=Nat.mul_le_mul_right k (a.2 i hi)
  rw [ka] at b
  exact ju b c
 have hn:¬ (k:Int)<0:=by omega
 have d:=L6 (p:=0) (k:Int) (ke (by decide)) a.1
  (fun i hi=>by simpa [Bv,AH,hn] using h i hi)
 simpa [Bv,AH,hn] using d
def E4 (x:Nat):Prop:=(5≤x∧x≤118)∨x=123
def SN (n g raw:Nat)(d:Int):Prop:=
 Aa n g∧-4≤d∧d≤4∧(∀ i,i<n→AH g i=1→E4 (AH raw i))∧Ao n raw
def K3 (raw g:Nat)(d:Int):Nat:=Bv (raw &&& (g*bad)) g d
def Qt {n g raw:Nat}{d:Int}(h:SN n g raw d):
  Ao n (K3 raw g d)∧
  ∀ i,i<n→
   (AH g i=0→AH (K3 raw g d) i=0)∧
   (AH g i=1→
    (AH (K3 raw g d) i:Int)=AH raw i+d∧
    0<AH (K3 raw g d) i∧
    (AH raw i=123→118<AH (K3 raw g d) i)):=by
 obtain ⟨b,l,m,hp,_⟩:=h
 obtain ⟨hm,f⟩:=BW b (show bad<128 by decide)
 let p:=raw &&& (g*bad)
 have eq:∀ i,i<n→AH p i=if AH g i=1 then AH raw i else 0:=by
  intro i hi
  rw [show AH p i=_ from EK _ _ _,f i hi]
  by_cases a:AH g i=1
  ·rw [if_pos a,a,ka]
   have:=hp i hi a
   unfold E4 at this
   exact jk (n:=7) (by omega)
  ·simp [show AH g i=0 by have:=b.2 i hi;omega]
 have j:∀ i,i<n→(d<0→AH g i*d.natAbs≤AH p i)∧
   Bv (AH p i) (AH g i) d<128:=by
  intro i hi
  rw [eq i hi]
  by_cases a:AH g i=1
  ·have:=hp i hi a
   unfold E4 at this
   simp only [a,if_true,Bv,ka]
   split <;> omega
  ·simp [show AH g i=0 by have:=b.2 i hi;omega,Bv]
 obtain ⟨_,k,e⟩:=L6 d (jj raw hm.1) b.1 j
 refine ⟨k,?_⟩
 intro i hi
 change (AH g i=0→AH (Bv p g d) i=0)∧_
 unfold K3
 rw [e i hi,eq i hi]
 constructor
 ·intro c
  simp [c,Bv]
 ·intro c
  have:=hp i hi c
  unfold E4 at this
  simp only [c,if_true,Bv,ka]
  split <;> omega
def U9 {n a b:Nat}(c:Ao n a)(d:Ao n b):
  Ao n (FJ (Bj n) (DY n) a b)∧
  ∀ i,i<n→AH (FJ (Bj n) (DY n) a b) i=max (AH a i) (AH b i):=by
 obtain ⟨f,g⟩:=Gh c d
 have eq:FJ (Bj n) (DY n) a b=
   b ^^^ (a ^^^ Er (Bj n) (DY n) a b):=by
  simp only [FJ,Er,Bd,DZ,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
 rw [eq]
 have e:∀ i,i<n→AH (b ^^^ (a ^^^ Er (Bj n) (DY n) a b)) i=
   max (AH a i) (AH b i):=by
  intro i hi
  rw [IE,IE,g i hi]
  rcases Nat.le_total (AH a i) (AH b i) with h|h
  ·simp [Nat.min_eq_left h,Nat.max_eq_right h]
  ·rw [Nat.min_eq_right h,Nat.max_eq_left h,Nat.xor_comm (AH a i) (AH b i),
    ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
 refine ⟨⟨ko d.1 (ko c.1 f.1),?_⟩,e⟩
 intro i hi
 rw [e i hi]
 have:=c.2 i hi
 have:=d.2 i hi
 omega
def Bp (m:Nat):
  Aa m (A9 8 m)∧∀ i,i< m→AH (A9 8 m) i=1:=by
 have a:Ao m 0:=⟨ke (by decide),by simp [AH]⟩
 have h:DZ (Bj m) 0 0=A9 8 m:=by
  simp [DZ,Bj,EH]
  rw [show (128:Nat)=2^7 by decide,←jqa,Nat.shiftLeft_shiftRight]
 simpa [h] using Dt a a
private def smExt {n a b:Nat} (p:a<2^(8*n))(q:b<2^(8*n))
 (h:∀ i,i<n→AH a i=AH b i):a=b:=by
 have e:zpc n a=zpc n b:=by
  apply List.ext_getElem
  ·rw [Ew,Ew]
  intro i hi _
  have t:i<n:=by simpa only [Ew] using hi
  rw [K7 n a i t,K7 n b i t,h i t]
 exact (Mj n a p).symm.trans ((congrArg Bk e).trans (Mj n b q))
private def smShift {n r:Nat} (h:Aa n r)(d:Nat):
 ((d &&& Bj n)>>>7) &&& r=(d>>>7) &&& r:=by
 have e:A9 8 n &&& r=r:=by
  apply smExt (ju Nat.and_le_right h.1) h.1
  intro i hi
  rw [EK,(Bp n).2 i hi]
  have t:=h.2 i hi
  rcases (show AH r i=0∨AH r i=1 by omega) with t'|t' <;> rw [t'] <;> decide
 have g:Bj n=A9 8 n<<<7:=by rw [jqa];rfl
 rw [g,kg,Nat.and_div_two_pow,←kg,←kg,Nat.shiftLeft_shiftRight,Nat.and_assoc,e]
private def smDigits {n x y:Nat} (a:Ao n x)(b:Ao n y):
 y≤x+Bj n∧∀ i,i<n→AH (x+Bj n-y) i=AH x i+128-AH y i:=by
 induction n generalizing x y with
 | zero=>
  have t:=b.1
  simp only [Nat.mul_zero,Nat.pow_zero] at t
  exact ⟨by omega,fun i hi=>by omega⟩
 | succ n ih=>
  have f:=a.2 0 (by omega)
  have g:=b.2 0 (by omega)
  simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at f g
  have ha:Ao n (x/256):=⟨dY a.1,fun i hi=>by
   rw [←U6];exact a.2 _ (by omega)⟩
  have hb:Ao n (y/256):=⟨dY b.1,fun i hi=>by
   rw [←U6];exact b.2 _ (by omega)⟩
  obtain ⟨p,q⟩:=ih ha hb
  have e:Bj (n+1)=128+256*Bj n:=by simp only [Bj,XH,zp9,D7]
  have j:=Nat.mod_add_div x 256
  have k:=Nat.mod_add_div y 256
  have v:x+Bj (n+1)-y=x%256+128-y%256+256*(x/256+Bj n-y/256):=by omega
  refine ⟨by omega,?_⟩
  intro i hi
  cases i with
  | zero=>simp only [AH,Nat.mul_zero,Nat.pow_zero,Nat.div_one];omega
  | succ i=>
   have l:(x+Bj (n+1)-y)/256=x/256+Bj n-y/256:=by omega
   rw [U6,U6,U6,l,q i (by omega)]
private def smLo {x y:Nat} (a:x<128)(b:y≤x):
 (x+128-y) &&& 127=x-y:=by
 have h:((x+128-y) &&& 127)<128:=ju Nat.and_le_right (by decide)
 have e:=Nat.and_mod_two_pow (a:=x+128-y) (b:=127) (n:=7)
 rw [show (2:Nat)^7=128 by decide,jH h,jH (by decide:127<128),
  show (x+128-y)%128=x-y by omega] at e
 exact e.trans (jk (n:=7) (by omega))
def N6 {m g p:Nat}(a:Aa m g)(hp:Ao m p):
  Ao m (p &&& (g*bad))∧
  ∀ i,i< m→AH (p &&& (g*bad)) i=if AH g i=1 then AH p i else 0:=by
 obtain ⟨_,b⟩:=BW a (show bad<128 by decide)
 refine ⟨⟨ju ji hp.1,?_⟩,?_⟩
 ·intro i hi
  rw [EK]
  exact ju ji (hp.2 i hi)
 ·intro i hi
  rw [EK,b i hi]
  by_cases h:AH g i=1
  ·rw [if_pos h,h,ka]
   exact jk (n:=7) (hp.2 i hi)
  ·simp [show AH g i=0 by have:=a.2 i hi;omega]
private def spEq {n x r y:Nat}(a:Ao n x)(m:Aa n r)(b:Ao n y):
 spRise (Bj n) y r x=FJ (Bj n) (DY n) y (x &&& (r*bad)):=by
 let f:=DZ (Bj n) x y &&& r
 let u:=(x+Bj n-y) &&& (f*127)
 let t:=FJ (Bj n) (DY n) y (x &&& (r*bad))
 have l:Aa n f:=by
  refine ⟨ju Nat.and_le_right m.1,?_⟩
  intro i hi
  dsimp only [f]
  rw [EK]
  exact jp Nat.and_le_right (m.2 i hi)
 obtain ⟨o,z⟩:=lO l
 obtain ⟨p,j⟩:=N6 m a
 obtain ⟨q,k⟩:=U9 b p
 have row (i:Nat)(hi:i<n):AH u i=AH t i-AH y i:=by
  dsimp only [u,t]
  rw [EK,(smDigits a b).2 i hi,z i hi,k i hi,j i hi]
  dsimp only [f]
  rw [EK (DZ (Bj n) x y) r i,(Dt a b).2 i hi]
  by_cases d:AH r i=1
  ·rw [if_pos d,d]
   by_cases v:AH y i≤AH x i
   ·rw [if_pos v,Nat.max_eq_right v,show ((1:Nat) &&& 1)*127=127 by decide]
    exact smLo (a.2 i hi) v
   ·simp [v,Nat.max_eq_left (show AH x i≤AH y i by omega)]
  ·simp [show AH r i=0 by have:=m.2 i hi;omega]
 have hu:u<2^(8*n):=ju Nat.and_le_right o
 have add (i:Nat)(hi:i<n):AH y i+AH u i=AH t i:=by
  have le:AH y i≤AH t i:=by
   dsimp only [t]
   rw [k i hi];exact Nat.le_max_left _ _
  rw [row i hi,Nat.add_sub_of_le le]
 have H:Ao n (y+u)∧∀ i,i<n→AH (y+u) i=AH y i+AH u i:=by
  have v:=L6 1 b.1 hu (fun i hi=>by
   have d:AH y i+AH u i<128:=by rw [add i hi];exact q.2 i hi
   simpa [Bv] using d)
  simpa [Bv] using v.2
 have eq:y+u=t:=smExt H.1.1 q.1 (fun i hi=>(H.2 i hi).trans (add i hi))
 simp only [spRise,Bd]
 rw [←smShift m]
 exact eq
private def spDelta {n g x:Nat}{d:Int}(s:SN n g x d):
 Ao n (Bv x g d)∧Bv x g d &&& (g*bad)=K3 x g d:=by
 obtain ⟨a,l,m,f,b⟩:=s
 obtain ⟨_,v,e⟩:=L6 d b.1 a.1 (fun i hi=>by
  by_cases h:AH g i=1
  ·have D:=f i hi h
   unfold E4 at D
   simp only [h,Bv,ka]
   split <;> omega
  ·have D:=b.2 i hi
   simp [show AH g i=0 by have:=a.2 i hi;omega,Bv,D])
 obtain ⟨w,j⟩:=N6 a v
 obtain ⟨q,k⟩:=Qt (show SN n g x d from ⟨a,l,m,f,b⟩)
 refine ⟨v,smExt w.1 q.1 ?_⟩
 intro i hi
 rw [j i hi,e i hi]
 by_cases h:AH g i=1
 ·have D:=((k i hi).2 h).1
  rw [if_pos h,h]
  unfold Bv
  split <;> omega
 ·have H:AH g i=0:=by have:=a.2 i hi;omega
  rw [if_neg h,(k i hi).1 H]
private def spFold {m:Nat}(f:vT→Nat)(rs:List vT)
 (h:∀ r∈rs,SN m r.legal (f r) r.delta)(a:Nat)(ha:Ao m a):
 rs.foldl (fun u r=>spRise (Bj m) u r.legal (Bv (f r) r.legal r.delta)) a=
 rs.foldl (fun u r=>FJ (Bj m) (DY m) u (K3 (f r) r.legal r.delta)) a:=by
 induction rs generalizing a with
 | nil=>rfl
 | cons r rs ih=>
  obtain ⟨p,q⟩:=List.forall_mem_cons.mp h
  obtain ⟨b,j⟩:=spDelta p
  rw [List.foldl_cons,List.foldl_cons,spEq b p.1 ha,j]
  exact ih q _ (U9 ha (Qt p).1).1
def VG {e:Type}{n:Nat}(zp8:e→Nat)(d:List e)
 (g:∀ r ∈ d,Ao n (zp8 r))(b:Nat)(f:Ao n b):
 let c:=d.foldl (fun a r=>FJ (Bj n) (DY n) a (zp8 r)) b
 Ao n c∧∀ i,i<n→ ∀ t,
  (AH c i≤t↔AH b i≤t∧∀ r ∈ d,AH (zp8 r) i≤t):=by
 induction d generalizing b with
 | nil=>simp [f]
 | cons r d ih=>
 obtain ⟨hr,h⟩:=List.forall_mem_cons.mp g
 obtain ⟨j,k⟩:=U9 f hr
 obtain ⟨hf,hm⟩:=ih h _ j
 refine ⟨hf,?_⟩
 intro i hi t
 rw [List.foldl_cons,hm i hi t,k i hi,Nat.max_le,List.forall_mem_cons,and_assoc]
end Bn.Aw
namespace Bn.AY
def YV (n:Nat)(b u:Square)
  (d:b.x≤ u.x+1∧u.x≤b.x+1)(e:b.y≤ u.y+1∧u.y≤b.y+1):
  -4≤(B3 n u:Int)- B3 n b∧(B3 n u:Int)- B3 n b≤4:=by
 have near (a b:Nat) (hab:a≤b+1∧b≤a+1):
   min a (n-1-a)≤ min b (n-1-b)+1∧min b (n-1-b)≤ min a (n-1-a)+1:=by omega
 have c (x y u v:Nat) (h:x≤u+1∧u≤x+1) (h':y≤v+1∧v≤y+1):
   -4≤((8*min u v/3+max u v:Nat):Int)- (8*min x y/3+max x y:Nat)∧
   ((8*min u v/3+max u v:Nat):Int)- (8*min x y/3+max x y:Nat)≤4:=by
  have f:min x y≤ min u v+1∧min u v≤ min x y+1:=by omega
  have g:max x y≤ max u v+1∧max u v≤ max x y+1:=by omega
  omega
 exact c _ _ _ _ (near _ _ d) (near _ _ e)
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def Fn (n c:Nat)(b:Square)(g:x7)(d:vT→Nat):Nat:=
 AQ (g.all*bad) fun low=>
 AQ (g.all<<< EH) fun head=>
 AQ (g.xB.foldl (fun best r=>
 AQ (d r) fun rnK=>
 AQ (orFast g.R g.rep r.sw r.fx r.fy rnK) fun incoming=>
 let a:=incoming ||| (DZ head 0 incoming*DG)
 AQ best fun y=>
 spRise head y r.legal (Bv (IG n c g.rep b r.u a) r.legal r.delta)) 0) fun best=>
 (best &&& (low ^^^ (g.reject*bad))) ||| (g.reject*DG) ||| (g.mate*g.x5)
def J9 (n c:Nat)(b:Square)(g:x7)(d:vT→Nat)(r:vT):Nat:=
 let rnK:=d r
 let a:=orient g.R g.rep r.sw r.fx r.fy rnK
 let fixed:=a ||| (DZ (g.all<<< EH) 0 a*DG)
 IG n c g.rep b r.u fixed
private def Md (m a reject mate x5:Nat):Nat:=
 (a &&& (DY m ^^^ (reject*bad))) ||| (reject*DG) ||| (mate*x5)
private def WT {m a reject mate x5:Nat}
  (b:Ao m a)(hr:Aa m reject)(hm:Aa m mate)(hp:x5<128):
  Ao m (Md m a reject mate x5)∧
  ∀ i,i< m→ ∀ t,t≤118→AH (Md m a reject mate x5) i≤t→
   AH reject i=0∧(AH mate i=1→x5≤t)∧AH a i≤t:=by
 obtain ⟨e,j⟩:=BW hr (show DG<128 by decide)
 obtain ⟨f,k⟩:=BW hm hp
 obtain ⟨_,l⟩:=BW hr (show bad<128 by decide)
 unfold Md
 constructor
 ·refine ⟨kb (kb
   (ju ji b.1) e.1) f.1,?_⟩
  intro i hi
  rw [GC,GC,EK]
  exact kb (n:=7) (kb
   (ju ji (b.2 i hi)) (e.2 i hi)) (f.2 i hi)
 ·intro i hi t p h
  rw [GC,GC,EK,IE,Zb hi,j i hi,k i hi,l i hi] at h
  have c:AH reject i*DG≤t:=
   jp Nat.right_le_or (jp Nat.left_le_or h)
  have d:AH mate i*x5≤t:=jp Nat.right_le_or h
  unfold DG at c
  have g:AH reject i=0:=by omega
  refine ⟨g,fun he=>by simpa [he] using d,?_⟩
  have he:AH a i &&& 127=AH a i:=
   jk (n:=7) (b.2 i hi)
  simp only [g,Nat.zero_mul,Nat.xor_zero,he,Nat.or_zero] at h
  exact jp Nat.left_le_or h
def Ql {m n c:Nat}{b:Square}{g:x7}{d:vT→Nat}
  (hall:g.all=A9 8 m)(hr:Aa m g.reject)
  (hm:Aa m g.mate)(hp:g.x5<128)
  (u:∀ r ∈ g.xB,SN m r.legal (J9 n c b g d r) r.delta):
  Ao m (Fn n c b g d)∧
  ∀ i,i< m→ ∀ t,t≤118→AH (Fn n c b g d) i≤t→
   AH g.reject i=0∧(AH g.mate i=1→ g.x5≤t)∧
   ∀ r ∈ g.xB,AH r.legal i=1→
    let v:=AH (J9 n c b g d r) i
    5≤v∧v≤118∧0<(v:Int)+r.delta∧(v:Int)+r.delta≤t:=by
 let zp8:=fun r:vT=>K3 (J9 n c b g d r) r.legal r.delta
 let e:=g.xB.foldl (fun a r=>FJ (Bj m) (DY m) a (zp8 r)) 0
 have A:g.all<<< EH=Bj m:=by rw [hall,jqa];rfl
 have B:g.all*bad=DY m:=by rw [hall];rfl
 have p:Fn n c b g d=Md m e g.reject g.mate g.x5:=by
  let y:=g.xB.foldl (fun v r=>spRise (Bj m) v r.legal
    (Bv (J9 n c b g d r) r.legal r.delta)) 0
  have eq:y=e:=spFold (J9 n c b g d) g.xB u 0 ⟨ke (by decide),by simp [AH]⟩
  rw [←eq]
  simp only [Fn,orEq,Bd,Md,y,J9,A,B]
 obtain ⟨C,D⟩:=VG (n:=m) zp8 g.xB
  (fun r hrs=>(Qt (u r hrs)).1) 0
  ⟨ke (by decide),by simp [AH]⟩
 rw [p]
 obtain ⟨E,f⟩:=WT C hr hm hp
 refine ⟨E,?_⟩
 intro i hi t F h
 obtain ⟨G,j,k⟩:=f i hi t F h
 refine ⟨G,j,?_⟩
 intro r hrs w
 have q:=((D i hi t).mp k).2 r hrs
 have x:=u r hrs
 have l:=x.2.2.2.1 i hi w
 obtain ⟨y,z,s⟩:=((Qt x).2 i hi).2 w
 dsimp only [zp8] at q
 unfold E4 at l
 dsimp only
 omega
end Bn.Aw
namespace Bn.DE
private def rep (vO:Nat):Nat→Nat
 | 0=>0
 | n+1=>(rep vO n<<< vO) ||| 1
private def lK (vO n:Nat)(a:0<vO):
 rep vO (n+1)=2^vO*rep vO n+1:=by
 rw [rep,jqa,jqc (rep vO n)]
 exact (Nat.two_pow_add_eq_or_of_lt (k6 (by omega)) _).symm
private def v9 (vO n:Nat)(a:0<vO):
 rep vO n*(2^vO-1)+1=(2^vO)^n:=by
 induction n with
 | zero=>simp [rep]
 | succ n ih=>
 rw [lK vO n a,Nat.pow_succ',← ih,jJ,k1]
 simp only [jh,ka,jT]
 rw [Nat.add_assoc,Nat.sub_add_cancel Nat.one_le_two_pow]
private def Pw (vO n:Nat)(a:0<vO):
 A9 vO n=rep vO n:=by
 unfold A9
 simp only [jqa,ka,Nat.pow_mul]
 have b:=v9 vO n a
 have h:(2^vO)^n-1=rep vO n*(2^vO-1):=by omega
 rw [h,Nat.mul_div_cancel]
 exact Nat.sub_pos_of_lt (k6 (by omega))
private def v8 (vO n j:Nat):
  (rep vO n).testBit j=true↔∃ k,k<n∧j=k*vO:=by
 induction n generalizing j with
 | zero=>simp [rep]
 | succ n ih=>
  rw [rep,kl,j1,km,jqb]
  simp only [decide_eq_true_eq,kj,ih]
  constructor
  ·rintro (⟨hj,k,hk,he⟩ | hz)
   ·refine ⟨k+1,by omega,?_⟩
    rw [jh,ka]
    omega
   ·exact ⟨0,by omega,by simpa using hz⟩
  ·rintro ⟨k,hk,he⟩
   cases k with
   | zero=>exact ks (by simpa using he)
   | succ k=>
    rw [Nat.succ_mul] at he
    exact kr ⟨by omega,k,by omega,by omega⟩
def Eb {vO n j:Nat}(a:0<vO):
 (A9 vO n).testBit j=true↔∃ k,k<n∧j=k*vO:=by
 rw [Pw vO n a]
 exact v8 vO n j
def Br {vO n a j:Nat}(b:0<vO):
  ((A9 vO n)<<< a).testBit j=true↔
   ∃ k,k<n∧j=a+k*vO:=by
 rw [km,jqb,decide_eq_true_eq,Eb b]
 constructor
 ·rintro ⟨h,k,hk,he⟩
  exact ⟨k,hk,by omega⟩
 ·rintro ⟨k,hk,he⟩
  exact ⟨by omega,k,hk,by omega⟩
def J6 {vO a word j:Nat}
  (e:0<vO)(g:word<2^vO):
  (word*A9 vO a).testBit j=true↔
   ∃ k,k< a∧∃ t,t<vO∧j=k*vO+t∧word.testBit t=true:=by
 induction a generalizing j with
 | zero=>
  simp [A9]
 | succ k ih=>
  have b:A9 vO (k+1)=2^vO*A9 vO k+1:=by
   rw [Pw _ _ e,lK _ _ e,← Pw _ _ e]
  have c:word*A9 vO (k+1)=
    ((word*A9 vO k)<<< vO) ||| word:=by
   rw [← Nat.shiftLeft_add_eq_or_of_lt g,jqa,b,jJ,k1]
   ac_rfl
  rw [c,kl,j1,km,jqb,decide_eq_true_eq,ih]
  constructor
  ·rintro (⟨hj,r,hr,t,ht,he,hv⟩ | zBC)
   ·refine ⟨r+1,by omega,t,ht,?_,hv⟩
    rw [jh,ka]
    omega
   ·have f:j<vO:=by
     by_cases hj:j<vO
     ·exact hj
     apply j2
     have d:word<2^j:=
      jx g (kc (by decide) (by omega))
     rw [ki d] at zBC
     contradiction
    exact ⟨0,by omega,j,f,by simp,zBC⟩
  ·rintro ⟨r,hr,t,ht,he,hv⟩
   cases r with
   | zero=>
    have hj:j=t:=by simpa using he
    exact ks (by simpa [hj] using hv)
   | succ r=>
    rw [Nat.succ_mul] at he
    exact kr ⟨by omega,r,by omega,t,ht,by omega,hv⟩
end Bn.DE
namespace Bn.Aw
open Bn.DE Bn.AY
def Q6 (m a:Nat):Prop:=
 Ao m a∧∀ i,i< m→E4 (AH a i)
def EI (m a:Nat):Prop:=
 Ao m a∧∀ i,i< m→AH a i=0∨E4 (AH a i)
def Nu {m b:Nat}(c:EI m b):
  let fixed:=b ||| (DZ (Bj m) 0 b*DG)
  Q6 m fixed∧
  ∀ i,i< m→AH fixed i=if AH b i=0 then 123 else AH b i:=by
 obtain ⟨d,e⟩:=Dt (a:=0) ⟨ke (by decide),by simp [AH]⟩ c.1
 obtain ⟨f,hm⟩:=BW d (show DG<128 by decide)
 let fixed:=b ||| (DZ (Bj m) 0 b*DG)
 have eq:∀ i,i< m→AH fixed i=if AH b i=0 then 123 else AH b i:=by
  intro i hi
  rw [show AH fixed i=_ from GC _ _ _,hm i hi,e i hi]
  by_cases h:AH b i=0
  ·simp [h,DG]
  ·simp [show AH 0 i=0 by simp [AH],h]
 have hr:∀ i,i< m→E4 (AH fixed i):=by
  intro i hi
  have:=c.2 i hi
  rw [eq i hi]
  split
  ·exact ks rfl
  ·exact this.resolve_left (by assumption)
 refine ⟨⟨⟨kb c.1.1 f.1,?_⟩,hr⟩,eq⟩
 intro i hi
 change AH fixed i<128
 have:=hr i hi
 unfold E4 at this
 omega
def JK {n x:Nat}
  (h:∀ j,x.testBit j=true→ ∃ i,i<n∧j=8*i):Aa n x:=by
 constructor
 ·apply jy
  intro j a
  cases hx:x.testBit j with
  | false=>rfl
  | true=>obtain ⟨i,hi,e⟩:=h j hx;omega
 ·intro i _
  suffices AH x i<2^1 by omega
  apply jy
  intro j a
  simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,
   Nat.testBit_div_two_pow]
  by_cases b:j<8
  ·cases hx:x.testBit (j+8*i) with
   | false=>simp
   | true=>obtain ⟨k,_,e⟩:=h _ hx;omega
  ·simp [b]
private def ZP {n x j:Nat}(h:Aa n x)
  (b:x.testBit j=true):∃ i,i<n∧j=8*i:=by
 have g:j<8*n:=by
  by_cases c:j<8*n
  ·exact c
  ·have d:=jx h.1 (kc (by decide) (show 8*n≤j by omega))
   rw [ki d] at b
   contradiction
 have hi:j/8<n:=by omega
 have e:(AH x (j/8)).testBit (j%8)=true:=by
  simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
   Nat.mod_add_div,b,Bool.and_true,decide_eq_true_eq]
  omega
 have a:=h.2 _ hi
 refine ⟨_,hi,?_⟩
 by_cases k:j%8=0
 ·omega
 ·have f:AH x (j/8)<2^(j%8):=
   jx (show AH x (j/8)<2^1 by omega)
    (kc (by decide) (by omega))
  rw [ki f] at e
  contradiction
private def PX {R k i m:Nat}(a:k< m)(hi:i<R):R*k+i<R*m:=by
 have h:=k0 R (show k+1≤ m from a)
 rw [k2] at h
 omega
def Jm {n x:Nat}(m:Nat)(hn:0<n)(h:Aa n x):
  let out:=x*A9 (8*n) m
  Aa (n*m) out∧∀ k i,k< m→i<n→AH out (n*k+i)=AH x i:=by
 let out:=x*A9 (8*n) m
 have f:0<8*n:=by omega
 have b:Aa (n*m) out:=by
  apply JK
  intro j g
  obtain ⟨k,hk,t,_,rfl,c⟩:=(J6 f h.1).mp g
  obtain ⟨i,hi,rfl⟩:=ZP h c
  exact ⟨n*k+i,PX hk hi,by rw [jqc k (8*n),jT,jJ]⟩
 refine ⟨b,?_⟩
 intro k i hk hi
 have d:out.testBit (8*(n*k+i))=true↔x.testBit (8*i)=true:=by
  unfold out
  rw [J6 f h.1]
  constructor
  ·rintro ⟨q,hq,t,c,eq,hbit⟩
   rw [jJ,jqc q (8*n),← jT] at eq
   have hm:=congrArg (fun v=>v % (8*n)) eq
   simp only [Nat.mul_add_mod,jH c,jH (show 8*i<8*n by omega)] at hm
   simpa only [hm] using hbit
  ·intro e
   exact ⟨k,hk,8*i,by omega,by rw [jJ,jqc k (8*n),←jT],e⟩
 rw [Bc b (PX hk hi),Bc h hi] at d
 change AH out (n*k+i)=AH x i
 have:=b.2 _ (PX hk hi)
 have:=h.2 _ hi
 by_cases a:AH x i=1
 ·exact (d.mpr a).trans a.symm
 ·have hn:=mt d.mp a
  omega
private def VB (R lo hi:Nat)(c:lo≤hi)(d:hi≤R):
  let x:=A9 8 (hi-lo)<<<(8*lo)
  Aa R x∧∀ i,i<R→(AH x i=1↔lo≤ i∧i<hi):=by
 have a:Aa R (A9 8 (hi-lo)<<<(8*lo)):=by
  apply JK
  intro j b
  obtain ⟨k,hk,e⟩:=(Br (by decide:0<8)).mp b
  exact ⟨lo+k,by omega,by omega⟩
 refine ⟨a,?_⟩
 intro i h
 rw [← Bc a h,Br (by decide:0<8)]
 constructor
 ·rintro ⟨k,hk,e⟩;omega
 ·intro hx;exact ⟨i-lo,by omega,by omega⟩
def site (first:Bool)(R i j:Nat):Nat:=if first then R*i+j else R*j+i
def stripe (first:Bool)(R lo hi:Nat):Nat:=
 if first then G9 R lo hi else KV R lo hi
def JY (first:Bool)(R x:Nat)(P:Nat→Prop):Prop:=
 Aa (R*R) x∧∀ i j,i<R→j<R→(AH x (site first R i j)=1↔P i)
def WG {R i j:Nat}(f:Bool)(hi:i<R)(a:j<R):site f R i j<R*R:=by
 cases f
 ·exact PX a hi
 ·exact PX hi a
def IQ {R lo hi:Nat}(f:Bool)(m:0<R)(k:lo≤hi)(l:hi≤R):
  JY f R (stripe f R lo hi) (fun i=>lo≤ i∧i<hi):=by
 cases f with
 | false=>
  obtain ⟨n,p⟩:=VB R lo hi k l
  obtain ⟨q,e⟩:=Jm R m n
  refine ⟨q,?_⟩
  intro i j hi r
  exact (iff_of_eq (congrArg (·=1) (e j i r hi))).trans (p i hi)
 | true=>
  have hm:=VB (R*R) (R*lo) (R*hi)
   (k0 _ k) (k0 _ l)
  rw [← Nat.mul_sub,← jT] at hm
  refine ⟨hm.1,?_⟩
  intro i j c b
  change AH (A9 8 (R*(hi-lo))<<<(8*R*lo)) (R*i+j)=1↔lo≤ i∧i<hi
  rw [hm.2 _ (PX c b)]
  have d (a:Nat):R*i+j<R*a↔i<a:=by
   constructor
   ·intro h
    by_cases g:i<a
    ·exact g
    ·have:=k0 R (show a≤ i by omega)
     omega
   ·intro h
    exact PX h b
  have:=d lo
  have:=d hi
  omega
def Om {f:Bool}{R x y:Nat}{P Q:Nat→Prop}
 (a:JY f R x P)(b:JY f R y Q):
 JY f R (x ||| y) (fun i=>P i∨Q i):=by
 have e:=Db a.1 b.1
 refine ⟨e,?_⟩
 intro i j hi c
 have d:=WG f hi c
 rw [← Bc e d,kl,j1,Bc a.1 d,
 Bc b.1 d,a.2 i j hi c,b.2 i j hi c]
def pos (f:Bool)(R k i j:Nat):Nat:=R*R*k+site f R i j
def KD {R k i j m:Nat}(f:Bool)(a:k< m)(hi:i<R)(b:j<R):
 pos f R k i j<R*R*m:=PX a (WG f hi b)
def W7 {f:Bool}{R g:Nat}{P:Nat→Prop} [DecidablePred P]
  (m raw:Nat) (hR:0<R) (hg:JY f R g P):
  let a:=raw &&& (g*A9 (8*(R*R)) m*bad)
  Ao (R*R*m) a∧
  ∀ k i j,k< m→i<R→j<R→AH a (pos f R k i j)=
   if P i then AH raw (pos f R k i j) &&& 127 else 0:=by
 obtain ⟨q,r⟩:=Jm m (Nat.mul_pos hR hR) hg.1
 obtain ⟨h,d⟩:=BW q (show bad<128 by decide)
 refine ⟨⟨jj raw h.1,?_⟩,?_⟩
 ·intro i hi
  rw [EK]
  exact jj _ (n:=7) (h.2 i hi)
 ·intro k i j l hi e
  have p:=hg.2 i j hi e
  have b:=WG f hi e
  rw [EK,d _ (KD f l hi e),pos,r k _ l b]
  by_cases c:P i
  ·rw [if_pos c,p.mpr c,ka];rfl
  ·have s:AH g (site f R i j)=0:=by
    have:=mt p.mp c
    have:=hg.1.2 _ b
    omega
   simp [c,s]
def lD {m x y:Nat}(a:Ao m x)(b:Ao m y):
 Ao m (x ||| y):=by
 refine ⟨kb a.1 b.1,?_⟩
 intro i hi
 rw [GC]
 exact kb (n:=7) (a.2 i hi) (b.2 i hi)
def zpa (R:Nat)(up:Bool)(i:Nat):Bool:=
 if up then decide (2≤ i∧i<R-1) else decide (1≤ i∧i<R-2)
def I8 (R:Nat)(up:Bool)(i:Nat):Nat:=
 if zpa R up i then (if up then i-1 else i+1) else i
private def stay (f up:Bool)(R:Nat):Nat:=
 stripe f R 0 1 ||| stripe f R (R-1) R |||
 (if up then stripe f R 1 2 else stripe f R (R-2) (R-1))
private def Zi (f up:Bool)(R:Nat):Nat:=
 if up then stripe f R 2 (R-1) else stripe f R 1 (R-2)
private def l7 (f up:Bool){R:Nat}(h:3≤R):
  JY f R (Zi f up R) (fun i=>zpa R up i=true):=by
 cases up
 ·simpa [Zi,zpa] using IQ (R:=R) (lo:=1) (hi:=R-2) f
   (by omega) (by omega) (by omega)
 ·simpa [Zi,zpa] using IQ (R:=R) (lo:=2) (hi:=R-1) f
   (by omega) (by omega) (by omega)
private def qX (f up:Bool){R:Nat}(h:3≤R):
  JY f R (stay f up R) (fun i=>zpa R up i=false):=by
 have hm:=Om
  (IQ (R:=R) (lo:=0) (hi:=1) f (by omega) (by omega) (by omega))
  (IQ (R:=R) (lo:=R-1) (hi:=R) f (by omega) (by omega) (by omega))
 cases up
 ·obtain ⟨a,b⟩:=Om hm
   (IQ (R:=R) (lo:=R-2) (hi:=R-1) f (by omega) (by omega) (by omega))
  refine ⟨a,?_⟩
  intro i j hi c
  simp only [stay,j0,if_false,b i j hi c,zpa,decide_eq_false_iff_not]
  omega
 ·obtain ⟨a,b⟩:=Om hm
   (IQ (R:=R) (lo:=1) (hi:=2) f (by omega) (by omega) (by omega))
  refine ⟨a,?_⟩
  intro i j hi c
  simp only [stay,if_true,b i j hi c,zpa,decide_eq_false_iff_not]
  omega
private def ZO {R i:Nat}(up:Bool)(h:i<R):I8 R up i<R:=by
 cases up <;> simp [I8,zpa] <;> split <;> omega
private def lC (f:Bool)(R k i j:Nat):
 pos f R k (i+1) j=pos f R k i j+(if f then R else 1):=by
 cases f <;> simp [pos,site,k2] <;> omega
private def qI (f up:Bool)(R k i j raw:Nat)(h:zpa R up i=true):
  AH (shift (!up) (8*(if f then R else 1)) raw) (pos f R k i j)=
   AH raw (pos f R k (I8 R up i) j):=by
 rw [I8,if_pos h]
 cases up with
 | false=>
  exact (Gd _ _ _).trans (congrArg (AH raw) (lC f R k i j).symm)
 | true=>
  have a:1≤ i:=by simp [zpa] at h;omega
  have b:=lC f R k (i-1) j
  rw [Nat.sub_add_cancel a] at b
  change AH (raw<<<(8*(if f then R else 1))) (pos f R k i j)=AH raw (pos f R k (i-1) j)
  rw [Kp _ _ _ (by omega),b,Nat.add_sub_cancel]
private def zpe (f up:Bool)(R m raw:Nat):Nat:=
 let rep:=A9 (8*(R*R)) m
 (raw &&& (stay f up R*rep*bad)) |||
 (shift (!up) (8*(if f then R else 1)) raw &&& (Zi f up R*rep*bad))
private def d7 (f up:Bool){R m raw:Nat}
  (c:3≤R)(e:Ao (R*R*m) raw):
  Ao (R*R*m) (zpe f up R m raw)∧∀ k i j,k< m→i<R→j<R→
   AH (zpe f up R m raw) (pos f R k i j)=AH raw (pos f R k (I8 R up i) j):=by
 obtain ⟨g,l⟩:=W7 m raw (by omega:0<R) (qX f up c)
 obtain ⟨hm,p⟩:=W7 m (shift (!up) (8*(if f then R else 1)) raw) (by omega:0<R)
  (l7 f up c)
 refine ⟨lD g hm,?_⟩
 intro k i j a hi b
 rw [zpe,GC,l k i j a hi b,p k i j a hi b]
 have d:AH raw (pos f R k (I8 R up i) j) &&& 127=AH raw (pos f R k (I8 R up i) j):=
  jk (n:=7) (e.2 _ (KD f a (ZO up hi) b))
 cases h:zpa R up i with
 | false=>simpa [I8,h] using d
 | true=>simp only [qI f up R k i j raw h,d];simp
private def extra (n c a:Nat)(up:Bool):Bool:=
 if up then decide (a+c+1<n-1) else decide (c+2≤a)
private def LJ (R:Nat)(up:Bool):Nat:=if up then R-2 else 1
def KE (n c a b i:Nat)(d:Nat→Nat):Nat:=
 if a=b then d i else
 let R:=2*c+3
 let up:=decide (a<b)
 let v:=d (I8 R up i)
 if extra n c a up then max v (if i=LJ R up then d i else 0) else v
private def q5 (f:Bool){R t:Nat}(a:t<R):
 JY f R (WS R f t) (fun i=>i=t):=by
 obtain ⟨b,c⟩:=IQ (R:=R) (lo:=t) (hi:=t+1) f (by omega) (by omega) a
 have d:WS R f t=stripe f R t (t+1):=rfl
 rw [d]
 refine ⟨b,?_⟩
 intro i j hi e
 rw [c i j hi e]
 omega
def VJ (R m:Nat)(a:0<R):
 z01 R*A9 (8*(R*R)) m=A9 8 (R*R*m):=
 JR 8 (R*R) m (by decide) (Nat.mul_pos a a)
private def vE (n c a b m raw:Nat)(f:Bool)(h:a≠b):
  let R:=2*c+3
  let up:=decide (a<b)
  let rep:=A9 (8*(R*R)) m
  let p:=zpe f up R m raw
  Ip n c a b rep f raw=
   if extra n c a up then spRise (Bj (R*R*m)) p
    (WS R f (LJ R up)*rep) raw else p:=by
 have d:(z01 (2*c+3)*A9 (8*((2*c+3)*(2*c+3))) m)<<< EH=
   Bj ((2*c+3)*(2*c+3)*m):=by
  rw [VJ _ _ (by omega),jqa];rfl
 have e:z01 (2*c+3)*A9 (8*((2*c+3)*(2*c+3))) m*bad=
   DY ((2*c+3)*(2*c+3)*m):=by
  rw [VJ _ _ (by omega)];rfl
 cases f <;> simp only [Ip,if_neg h,Bd,d,e,zpe,stay,Zi,
  stripe,extra,LJ] <;> rfl
def nZ (n c a b m raw:Nat)(f:Bool)
  (p:Ao ((2*c+3)*(2*c+3)*m) raw):
  let R:=2*c+3
  let g:=Ip n c a b (A9 (8*(R*R)) m) f raw
  Ao (R*R*m) g∧∀ k i j,k< m→i<R→j<R→
   AH g (pos f R k i j)=
    KE n c a b i (fun q=>AH raw (pos f R k q j)):=by
 by_cases l:a=b
 ·simpa only [Ip,if_pos l,KE,eq_self_iff_true,implies_true,and_true] using p
 let R:=2*c+3
 let up:=decide (a<b)
 have t:3≤R:=by unfold R;omega
 obtain ⟨r,s⟩:=d7 f up t p
 have u:LJ R up<R:=by unfold LJ;split <;> omega
 obtain ⟨v,w⟩:=W7 m raw (by omega:0<R) (q5 f u)
 obtain ⟨x,y⟩:=U9 r v
 dsimp only
 rw [vE n c a b m raw f l]
 have mt:Aa (R*R*m) (WS R f (LJ R up)*A9 (8*(R*R)) m):=
  (Jm m (Nat.mul_pos (by omega:0<R) (by omega:0<R)) (q5 f u).1).1
 by_cases h:extra n c a up=true
 ·rw [if_pos h,spEq p mt r]
  refine ⟨x,?_⟩
  intro k i j d hi e
  rw [y _ (KD f d hi e),s k i j d hi e,w k i j d hi e]
  have eq:AH raw (pos f R k i j) &&& 127=AH raw (pos f R k i j):=
   jk (n:=7) (p.2 _ (KD f d hi e))
  rw [eq,KE,if_neg l,if_pos h]
 ·rw [if_neg h]
  refine ⟨r,?_⟩
  intro k i j d hi e
  rw [s k i j d hi e,KE,if_neg l,if_neg h]
private def qV {R m i:Nat}(f:Bool)(a:0<R)(hi:i<R*R*m):
 ∃ k x y,k< m∧x<R∧y<R∧i=pos f R k x y:=by
 let t:=i%(R*R)
 have hr:=Nat.mul_pos a a
 have b:i/(R*R)< m:=(jm hr).mpr (by rw [jqc];exact hi)
 have e:t<R*R:=Nat.mod_lt i hr
 have c:=(jm a).mpr e
 have d:=Nat.mod_lt t a
 have eq:i=R*R*(i/(R*R))+(R*(t/R)+t%R):=by rw [Nat.div_add_mod t];exact (Nat.div_add_mod _ _).symm
 cases f
 ·exact ⟨_,_,_,b,d,c,eq⟩
 ·exact ⟨_,_,_,b,c,d,eq⟩
private def Zu {n c a b i:Nat}{d:Nat→Nat}
  (hi:i<2*c+3)(h:∀ q,q<2*c+3→E4 (d q)):
  E4 (KE n c a b i d):=by
 have g:=h i hi
 have e:=h _ (ZO (decide (a<b)) hi)
 unfold KE
 by_cases f:a=b
 ·rw [if_pos f];exact g
 rw [if_neg f]
 dsimp only
 split
 ·split
  ·unfold E4 at*
   omega
  ·simpa using e
 ·exact e
private def uO (n c a b q:Nat)(g:q<n)
  (k:a≤b+1∧b≤a+1)(f:a≠b):
  let up:=decide (a<b)
  let i:=B6 n c a q
  let j:=B6 n c b q
  j=I8 (2*c+3) up i∨
   (extra n c a up=true∧i=LJ (2*c+3) up∧j=i):=by
 by_cases d:q=0
 ·simp [d,B6,I8,zpa]
 by_cases e:q=n-1
 ·have hn:n-1≠0:=by omega
  by_cases h:a<b <;> simp [B6,e,hn,I8,zpa,h] <;> omega
 by_cases h:a<b
 ·simp only [B6,beq_iff_eq,d,e,if_false,if_true,I8,zpa,h,extra,LJ,
   decide_true,decide_eq_true_eq]
  split <;> omega
 ·simp only [B6,beq_iff_eq,d,e,if_false,I8,zpa,h,extra,LJ,
   decide_false,decide_eq_true_eq,j0]
  split <;> omega
private def UR (n c a b q:Nat)(e:q<n)
  (f:a≤b+1∧b≤a+1)(get:Nat→Nat):
  get (B6 n c b q)≤KE n c a b (B6 n c a q) get:=by
 by_cases d:a=b
 ·simp [KE,d]
 rw [KE,if_neg d]
 dsimp only
 obtain hp | ⟨hx,ht,hp⟩:=uO n c a b q e f d
 ·rw [hp]
  split
  ·exact Nat.le_max_left _ _
  ·exact jn _
 ·rw [if_pos hx,if_pos ht,hp]
  exact Nat.le_max_right _ _
private def KZ (n c a q:Nat):B6 n c a q<2*c+3:=by
 simp only [B6,beq_iff_eq]
 split
 ·omega
 ·split <;> omega
def j3 (n c a b m raw:Nat)(f:Bool)
  (p:a≤b+1∧b≤a+1)(e:Q6 ((2*c+3)*(2*c+3)*m) raw):
  let R:=2*c+3
  let d:=Ip n c a b (A9 (8*(R*R)) m) f raw
  Q6 (R*R*m) d∧∀ k q j,k< m→q<n→j<R→
   AH raw (pos f R k (B6 n c b q) j)≤AH d (pos f R k (B6 n c a q) j):=by
 obtain ⟨r,g⟩:=nZ n c a b m raw f e.1
 refine ⟨⟨r,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨k,x,y,hk,h,l,rfl⟩:=qV f (by omega:0<2*c+3) hi
  rw [g k x y hk h l]
  exact Zu h (fun q hq=>e.2 _ (KD f hk hq l))
 ·intro k q j hk hq s
  rw [g _ _ _ hk (KZ _ _ _ _) s]
  exact UR n c a b q hq p (fun z=>AH raw (pos f (2*c+3) k z j))
def Dw (n c k:Nat)(b q:Square):Nat:=
 (2*c+3)*(2*c+3)*k+ix (2*c+3) (AG n c b q)
def MA {m k:Nat}(n c:Nat)(b q:Square)(a:k< m):
 Dw n c k b q<(2*c+3)*(2*c+3)*m:=
 KD true a (KZ n c b.x q.x) (KZ n c b.y q.y)
def qO (n c m raw:Nat)(b u:Square)
  (g:b.x≤u.x+1∧u.x≤b.x+1)(h:b.y≤u.y+1∧u.y≤b.y+1)
  (i:Q6 ((2*c+3)*(2*c+3)*m) raw):
  let R:=2*c+3
  let a:=IG n c (A9 (8*(R*R)) m) b u raw
  Q6 (R*R*m) a∧∀ k (q:Square),k< m→q.x<n→q.y<n→
   AH raw (Dw n c k u q)≤AH a (Dw n c k b q):=by
 obtain ⟨j,l⟩:=j3 n c b.y u.y m raw false h i
 obtain ⟨p,r⟩:=j3 n c b.x u.x m _ true g j
 refine ⟨p,?_⟩
 intro k q f d e
 exact jp (l k q.y _ f e (KZ n c u.x q.x))
  (r k q.x _ f d (KZ n c b.y q.y))
def Ie (g:x7)(a:vT→Nat)(r:vT):Nat:=
 orient g.R g.rep r.sw r.fx r.fy (a r)
def SO (n c m:Nat)(b:Square)(g:x7)(a:vT→Nat)(r:vT):Prop:=
 let width:=(2*c+3)*(2*c+3)*m
 Aa width r.legal∧
 (b.x≤ r.u.x+1∧r.u.x≤b.x+1)∧(b.y≤ r.u.y+1∧r.u.y≤b.y+1)∧
 r.delta=(B3 n r.u:Int)-B3 n b∧
 EI width (Ie g a r)
def PS {n c m:Nat}{b:Square}{g:x7}{a:vT→Nat}
  {r:vT}(hall:g.all=A9 8 ((2*c+3)*(2*c+3)*m))
  (e:g.rep=A9 (8*((2*c+3)*(2*c+3))) m)
  (hr:SO n c m b g a r):
  SN ((2*c+3)*(2*c+3)*m) r.legal (J9 n c b g a r) r.delta∧
  ∀ k (q:Square),k< m→q.x<n→q.y<n→
   let p:=AH (J9 n c b g a r) (Dw n c k b q)
   let v:=AH (Ie g a r) (Dw n c k r.u q)
   p≤118→5≤v∧v≤p:=by
 obtain ⟨B,t,w,C,z⟩:=hr
 obtain ⟨D,E⟩:=Nu z
 obtain ⟨hf,j⟩:=qO n c m _ b r.u t w D
 let R:=2*c+3
 let fixed:=Ie g a r |||
  (DZ (Bj (R*R*m)) 0 (Ie g a r)*DG)
 have F:g.all<<< EH=Bj (R*R*m):=by rw [hall,jqa];rfl
 have eq:J9 n c b g a r=
   IG n c (A9 (8*(R*R)) m) b r.u fixed:=by
  simp only [J9,e,F,fixed,Ie]
  rfl
 have f:=YV n b r.u t w
 rw [eq,C]
 refine ⟨⟨B,f.1,f.2,fun i hi _=>hf.2 i hi,hf.1⟩,?_⟩
 intro k q A l s
 dsimp only
 intro hp
 have d:=MA n c r.u q A
 have h:=j k q A l s
 rw [E _ d] at h
 have G:=z.2 _ d
 unfold E4 at G
 dsimp only [fixed,R] at hp ⊢
 split at h <;> omega
def XI {n c m:Nat}{b:Square}{g:x7}{a:vT→Nat}
 (hall:g.all=A9 8 ((2*c+3)*(2*c+3)*m))
 (e:g.rep=A9 (8*((2*c+3)*(2*c+3))) m)
 (hr:Aa ((2*c+3)*(2*c+3)*m) g.reject)
 (hm:Aa ((2*c+3)*(2*c+3)*m) g.mate)(hp:g.x5<128)
 (z:∀ r ∈ g.xB,SO n c m b g a r):
 Ao ((2*c+3)*(2*c+3)*m) (Fn n c b g a)∧
 ∀ k (q:Square) t,k< m→q.x<n→q.y<n→t≤118→
  let i:=Dw n c k b q
  AH (Fn n c b g a) i≤t→
  AH g.reject i=0∧(AH g.mate i=1→ g.x5≤t)∧
  ∀ r ∈ g.xB,AH r.legal i=1→
  let v:=AH (Ie g a r) (Dw n c k r.u q)
  5≤v∧v≤118∧B3 n r.u+v≤B3 n b+t:=by
 have h:=fun r hrs=>PS hall e (z r hrs)
 obtain ⟨B,C⟩:=Ql hall hr hm hp (fun r hrs=>(h r hrs).1)
 refine ⟨B,?_⟩
 intro k q t A j l D
 dsimp only
 intro p
 obtain ⟨E,s,d⟩:=C _ (MA n c b q A) t D p
 refine ⟨E,s,?_⟩
 intro r hrs F
 obtain ⟨_,f,_,w⟩:=d r hrs F
 obtain ⟨G,H⟩:=(h r hrs).2 k q A j l f
 rw [(z r hrs).2.2.2.1] at w
 omega
private def tD (xs:List Nat)(f:Nat→Nat)(v j:Nat):
 (xs.foldl (fun a i=>a ||| f i) v).testBit j=true↔
  v.testBit j=true∨∃ i ∈ xs,(f i).testBit j=true:=by
 induction xs generalizing v with
 | nil=>simp
 | cons x xs ih=>
 rw [List.foldl_cons,ih,kl,j1,or_assoc]
 simp
def Zp (n j:Nat)(f:Nat→Nat):
 ((jqd n).foldl (fun a i=>a ||| f i) 0).testBit j=true↔
  ∃ i,i<n∧(f i).testBit j=true:=by
 simp [tD]
def XR {w p:Nat}(m j:Nat)(b:0< w)(hp:w≤p):
  (((1<<< w)-1)*A9 p m).testBit j=true↔
   ∃ k,k< m∧∃ t,t< w∧j=k*p+t:=by
 have a:(1<<< w)-1<2^p:=by
  rw [jqa,ka]
  have:=kc (by decide:0<(2:Nat)) hp
  have:=ke (n:=w) (by decide:0<(2:Nat))
  omega
 rw [J6 (by omega) a]
 simp only [jqa,ka,kn,decide_eq_true_eq]
 constructor
 ·rintro ⟨k,hk,t,_,he,h⟩;exact ⟨k,hk,t,h,he⟩
 ·rintro ⟨k,hk,t,h,he⟩;exact ⟨k,hk,t,by omega,he,h⟩
private def X5 {n m k i:Nat}(a:k< m)(hi:i<n):k*n+i<n*m:=by
 have h:=Nat.mul_le_mul_right n (show k+1≤ m from a)
 rw [Nat.succ_mul,jqc m n] at h
 omega
private def kZ {n p q i j:Nat}(hi:i<n)(b:j<n)(h:p*n+i=q*n+j):
 p=q∧i=j:=by
 rw [jqc p n,jqc q n] at h
 have c:=congrArg (fun a=>a/n) h
 have hm:=congrArg (fun a=>a%n) h
 simp only [Nat.mul_add_div (show n>0 by omega),jl hi,jl b,
 Nat.add_zero] at c
 simp only [Nat.mul_add_mod,jH hi,jH b] at hm
 exact ⟨c,hm⟩
def Mc {a b i j:Nat}
 (h:∀ t,t<8→a.testBit (8*i+t)=b.testBit (8*j+t)):AH a i=AH b j:=by
 apply Nat.eq_of_testBit_eq
 intro t
 simp only [AH,show (256:Nat)=2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
 by_cases c:t<8
 ·rw [Nat.add_comm t (8*i),Nat.add_comm t (8*j),h t c]
 ·simp [c]
def zp2 (w R m raw:Nat):Nat:=
 let lo:=((1<<< w)-1)*A9 (w*R) m
 (jqd R).foldl (fun a i=>
 a ||| (((raw >>> (i*w)) &&& lo)<<<((R-1-i)*w))) 0
def zpd (w R k i t:Nat):Nat:=k*(w*R)+(i*w+t)
private def uZ {w R m k i t:Nat}(a:k< m)(hi:i<R)(b:t< w):
 zpd w R k i t< w*R*m:=X5 a (X5 hi b)
private def kF {w R k d i b t t':Nat}
 (hi:i<R)(c:b<R)(f:t< w)(a:t'< w)
 (h:zpd w R k i t=zpd w R d b t'):k=d∧i=b∧t=t':=by
 obtain ⟨e,eq⟩:=kZ (X5 hi f) (X5 c a) h
 exact ⟨e,kZ f a eq⟩
private def YG {w R:Nat}(m raw j:Nat)(a:0< w)(b:0<R):
  (zp2 w R m raw).testBit j=true↔
  ∃ k i t,k< m∧i<R∧t< w∧j=zpd w R k i t∧
   raw.testBit (zpd w R k (R-1-i) t)=true:=by
 have hp:w≤ w*R:=by simpa using k0 w b
 rw [zp2,Zp]
 simp only [km,kh,Nat.testBit_shiftRight,jqb,
  decide_eq_true_eq,XR m _ a hp]
 constructor
 ·rintro ⟨i,hi,hle,hb,k,hk,t,ht,he⟩
  refine ⟨k,R-1-i,t,hk,by omega,ht,by unfold zpd;omega,?_⟩
  rw [show R-1-(R-1-i)=i by omega,zpd]
  rw [show i*w+(j-(R-1-i)*w)=k*(w*R)+(i*w+t) by omega] at hb
  exact hb
 ·rintro ⟨k,i,t,hk,hi,ht,rfl,hb⟩
  refine ⟨R-1-i,by omega,?_⟩
  rw [show R-1-(R-1-i)=i by omega]
  unfold zpd at*
  exact ⟨by omega,by rwa [show (R-1-i)*w+(k*(w*R)+(i*w+t)-i*w)=k*(w*R)+((R-1-i)*w+t) by omega],
   k,hk,t,ht,by omega⟩
private def qH {w R m k i t:Nat}(raw:Nat)
  (b:k< m)(hi:i<R)(a:t< w):
  (zp2 w R m raw).testBit (zpd w R k i t)=raw.testBit (zpd w R k (R-1-i) t):=by
 apply Bool.eq_iff_iff.mpr
 rw [YG _ _ _ (by omega) (by omega)]
 constructor
 ·rintro ⟨x,y,z,_,hy,hz,he,h⟩
  obtain ⟨rfl,rfl,rfl⟩:=kF hi hy a hz he
  exact h
 ·intro h;exact ⟨k,i,t,b,hi,a,rfl,h⟩
private def Yz (u R k i j t:Nat):
 8*zpd u R k i j+t=zpd (8*u) R k i (8*j+t):=by
 simp only [zpd,jJ]
 ac_rfl
def Nr {u R:Nat}(m raw:Nat)(b:0< u)(a:0<R):
  zp2 (8*u) R m raw<2^(8*(u*R*m))∧∀ k i j,k< m→i<R→j< u→
   AH (zp2 (8*u) R m raw) (zpd u R k i j)=
    AH raw (zpd u R k (R-1-i) j):=by
 constructor
 ·rw [← jT,← jT]
  apply jy
  intro j hj
  cases h:(zp2 (8*u) R m raw).testBit j with
  | false=>rfl
  | true=>
   obtain ⟨k,i,t,hk,hi,ht,rfl,_⟩:=(YG _ _ _ (by omega) a).mp h
   exact j2 (Nat.not_le_of_lt (uZ hk hi ht) hj)
 ·intro k i j hk hi hj
  apply Mc
  intro t ht
  rw [Yz,Yz]
  exact qH _ hk hi (by omega)
def kS {R:Nat}(m raw:Nat)(b:0<R):
  let a:=xZ R (A9 (8*(R*R)) m) raw
  a<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH a (pos true R k x y)=AH raw (pos true R k (R-1-x) y):=by
 have c:xZ R (A9 (8*(R*R)) m) raw=zp2 (8*R) R m raw:=by
  simp only [xZ,Bd,zp2,AN,jqc R 8,← jT 8 R R]
 rw [c]
 obtain ⟨d,e⟩:=Nr m raw b b
 refine ⟨d,?_⟩
 intro k x y f g h
 simpa [zpd,pos,site,jqc k (R*R),jqc x R,jqc (R-1-x) R] using
  e k x y f g h
def kT {R:Nat}(m raw:Nat)(b:0<R):
  let a:=yP R (A9 (8*(R*R)) m) raw
  a<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH a (pos true R k x y)=AH raw (pos true R k x (R-1-y)):=by
 have d:yP R (A9 (8*(R*R)) m) raw=zp2 (8*1) R (R*m) raw:=by
  simp only [yP,Bd,zp2,AN,jqc R 8,← jT 8 R R,
   k1,jT ((1<<<8)-1),JR (8*R) R m (by omega) b]
 rw [d]
 obtain ⟨c,f⟩:=Nr (R*m) raw (by decide:0<1) b
 rw [ka,← jT R R m] at c
 refine ⟨c,?_⟩
 intro k x y g h j
 have e (i:Nat):zpd 1 R (k*R+x) i 0=pos true R k x i:=by
  simp only [zpd,pos,site,if_true,ka,jh,k1,Nat.add_zero]
  ac_rfl
 rw [← e,← e]
 exact f _ y 0 (X5 g h) j (by decide)
private def JG (R k x y t:Nat):Nat:=8*pos true R k x y+t
private def dO {R k x y t m:Nat}(a:k< m)(b:x<R)(c:y<R)(d:t<8):
 JG R k x y t<8*(R*R*m):=by
 have:=KD true a b c
 unfold JG
 omega
private def n5 {R k x y t e a y' t':Nat}(h:x<R)(i:y<R)(n:t<8)
 (f:a<R)(g:y'<R)(j:t'<8)
 (l:JG R k x y t=JG R e a y' t'):
 k=e∧x=a∧y=y'∧t=t':=by
 unfold JG at l
 have eq:pos true R k x y=pos true R e a y':=by omega
 have m:t=t':=by omega
 simp only [pos,site,if_true,jqc (R*R) k,jqc (R*R) e,
 jqc R x,jqc R a] at eq
 obtain ⟨b,c,d⟩:=kF h f i g eq
 exact ⟨b,c,d,m⟩
private def Z9 (R k x y t:Nat):
 JG R k x y t=k*(8*(R*R))+JG R 0 x y t:=by
 simp only [JG,pos,Nat.mul_zero,Nat.zero_add,jJ]
 ac_rfl
private def diag_pos (R x y s t:Nat):
 JG R 0 (x+s) (y+s) t=(x*R+y)*8+(s*((R+1)*8)+t):=by
 simp only [JG,pos,site,if_true,Nat.mul_zero,Nat.zero_add,jJ,jh,ka]
 ac_rfl
private def OF (R x y:Nat):Nat:=
 (((1<<<8)-1)*A9 ((R+1)*8) (R-(x+y)))<<<((x*R+y)*8)
private def Ph (R x y j:Nat):
  (OF R x y).testBit j=true↔
   ∃ s t,s<R-(x+y)∧t<8∧j=JG R 0 (x+s) (y+s) t:=by
 rw [OF,km,jqb,decide_eq_true_eq,
  XR _ _ (by decide) (by omega)]
 constructor
 ·rintro ⟨h,s,hs,t,ht,he⟩
  exact ⟨s,t,hs,ht,by rw [diag_pos];omega⟩
 ·rintro ⟨s,t,hs,ht,he⟩
  rw [diag_pos] at he
  exact ⟨by omega,s,hs,t,ht,by omega⟩
private def V5 {R:Nat}(m x y j:Nat)(b:0<R):
  (OF R x y*A9 (8*(R*R)) m).testBit j=true↔
   ∃ k s t,k< m∧s<R-(x+y)∧t<8∧j=JG R k (x+s) (y+s) t:=by
 have a (s t:Nat) (hs:s<R-(x+y)) (ht:t<8):
   JG R 0 (x+s) (y+s) t<8*(R*R):=by
  simpa using dO (R:=R) (x:=x+s) (y:=y+s) (by decide:0<1) (by omega) (by omega) ht
 have c:OF R x y<2^(8*(R*R)):=by
  apply jy
  intro i hi
  cases h:(OF R x y).testBit i with
  | false=>rfl
  | true=>
   obtain ⟨s,t,hs,ht,rfl⟩:=(Ph _ _ _ _).mp h
   exact j2 (Nat.not_le_of_lt (a _ _ hs ht) hi)
 rw [J6 (Nat.mul_pos (by decide) (Nat.mul_pos b b)) c]
 constructor
 ·rintro ⟨k,hk,i,_,e,h⟩
  obtain ⟨s,t,hs,ht,rfl⟩:=(Ph _ _ _ _).mp h
  exact ⟨k,s,t,hk,hs,ht,e.trans (Z9 _ _ _ _ _).symm⟩
 ·rintro ⟨k,s,t,hk,hs,ht,rfl⟩
  exact ⟨k,hk,_,a _ _ hs ht,Z9 _ _ _ _ _,
   (Ph _ _ _ _).mpr ⟨s,t,hs,ht,rfl⟩⟩
def Ny (d:Int)(a j:Nat):
  (EO d a).testBit j=true↔∃ i:Nat,(j:Int)=i+d∧a.testBit i=true:=by
 unfold EO
 split
 ·rw [Nat.testBit_shiftRight]
  exact ⟨fun h=>⟨(-d).toNat+j,by omega,h⟩,by
   rintro ⟨i,he,h⟩
   rw [show (-d).toNat+j=i by omega]
   exact h⟩
 ·rw [km,jqb,decide_eq_true_eq]
  constructor
  ·rintro ⟨hle,h⟩;exact ⟨j-d.toNat,by omega,h⟩
  ·rintro ⟨i,he,h⟩
   rw [show j-d.toNat=i by omega]
   exact ⟨by omega,h⟩
private def R6 {R:Nat}(k x y t:Nat)(a:0<R):
  (JG R k y x t:Int)=JG R k x y t+((y:Int)-x)*((R-1)*8:Nat):=by
 have hm (i:Nat):i*((R-1)*8)+8*i=8*(R*i):=by
  rw [← jT,Nat.mul_sub,k1,jqc i R]
  have b:=Nat.mul_le_mul_right i a
  rw [ka] at b
  omega
 rw [Int.sub_mul,← Int.natCast_mul,← Int.natCast_mul]
 simp only [JG,pos,site,if_true,jJ]
 have:=hm x
 have:=hm y
 omega
private def Tv {R:Nat}(m raw j:Nat)(a:0<R):
  (z0w R (A9 (8*(R*R)) m) raw).testBit j=true↔
  ∃ k x y t,k< m∧x<R∧y<R∧t<8∧j=JG R k x y t∧
   raw.testBit (JG R k y x t)=true:=by
 simp only [z0w,zmSel,Bd]
 rw [Zp]
 constructor
 ·rintro ⟨i,hi,h⟩
  let d:=(i:Int)-((R-1:Nat):Int)
  let dx:=(-d).toNat
  let dy:=d.toNat
  change (EO (d*((R-1)*8:Nat))
   (raw &&& (OF R dx dy*A9 (8*(R*R)) m))).testBit j=true at h
  rw [Ny] at h
  obtain ⟨u,f,c⟩:=h
  rw [kh,jqb,V5 m dx dy u a] at c
  obtain ⟨hval,k,s,t,hk,g,ht,rfl⟩:=c
  refine ⟨k,dy+s,dx+s,t,hk,by omega,by omega,ht,?_,hval⟩
  have b:=R6 k (dx+s) (dy+s) t a
  rw [show ((dy+s:Nat):Int)-(dx+s:Nat)=d by unfold dx dy;omega] at b
  omega
 ·rintro ⟨k,x,y,t,hk,hx,hy,ht,rfl,hval⟩
  let i:=R-1+x-y
  refine ⟨i,by unfold i;omega,?_⟩
  let d:=(i:Int)-((R-1:Nat):Int)
  have e:d=(x:Int)-y:=by unfold d i;omega
  change (EO (d*((R-1)*8:Nat))
   (raw &&& (OF R (-d).toNat d.toNat*A9 (8*(R*R)) m))).testBit _=true
  rw [Ny]
  refine ⟨JG R k y x t,by rw [e];exact R6 k y x t a,?_⟩
  rw [kh,jqb,V5 _ _ _ _ a]
  refine ⟨hval,k,min x y,t,hk,by omega,ht,?_⟩
  rw [show (-d).toNat+min x y=y by omega,show d.toNat+min x y=x by omega]
def Yp {R:Nat}(m raw:Nat)(b:0<R):
  let a:=z0w R (A9 (8*(R*R)) m) raw
  a<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH a (pos true R k x y)=AH raw (pos true R k y x):=by
 constructor
 ·apply jy
  intro i hi
  cases h:(z0w R (A9 (8*(R*R)) m) raw).testBit i with
  | false=>rfl
  | true=>
   obtain ⟨k,x,y,t,hk,hx,hy,ht,rfl,_⟩:=(Tv _ _ _ b).mp h
   exact j2 (Nat.not_le_of_lt (dO hk hx hy ht) hi)
 ·intro k x y hk hx hy
  apply Mc
  intro t ht
  apply Bool.eq_iff_iff.mpr
  rw [Tv _ _ _ b]
  constructor
  ·rintro ⟨k',x',y',t',_,hx',hy',ht',he,h⟩
   obtain ⟨rfl,rfl,rfl,rfl⟩:=n5 hx hy ht hx' hy' ht' he
   exact h
  ·intro h;exact ⟨k,x,y,t,hk,hx,hy,ht,rfl,h⟩
private def Zz {R m word:Nat}(a:0<R)
  (b:word<2^(8*(R*R*m)))
  (d:∀ k x y,k< m→x<R→y<R→
   AH word (pos true R k x y)=0∨E4 (AH word (pos true R k x y))):
  EI (R*R*m) word:=by
 have c:∀ i,i<R*R*m→AH word i=0∨E4 (AH word i):=by
  intro i hi
  let t:=i%(R*R)
  have hr:=Nat.mul_pos a a
  have e:i/(R*R)< m:=(jm hr).mpr (by rw [jqc];exact hi)
  have f:t<R*R:=Nat.mod_lt i hr
  have g:=(jm a).mpr f
  have h:=Nat.mod_lt t a
  have j:pos true R (i/(R*R)) (t/R) (t%R)=i:=by
   change R*R*(i/(R*R))+(R*(t/R)+t%R)=i
   rw [Nat.div_add_mod t];exact Nat.div_add_mod _ _
  simpa only [j] using d _ _ _ e g h
 refine ⟨⟨b,?_⟩,c⟩
 intro i hi
 have:=c i hi
 unfold E4 at this
 omega
private def JQ {R i:Nat}(a:Bool)(hi:i<R):
 (if a then R-1-i else i)<R:=by split <;> omega
def XG {R m raw:Nat}(f:Frame)(b:0<R)
  (c:EI (R*R*m) raw):
  let a:=orient R (A9 (8*(R*R)) m) f.sw f.fx f.fy raw
  EI (R*R*m) a∧∀ k x y,k< m→x<R→y<R→
   let u:=AO R f ⟨x,y⟩
   AH a (pos true R k x y)=AH raw (pos true R k u.x u.y):=by
 let rep:=A9 (8*(R*R)) m
 let p:=if f.sw then z0w R rep raw else raw
 let q:=if f.fx then xZ R rep p else p
 let s:=if f.fy then yP R rep q else q
 have d:p<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH p (pos true R k x y)=
    AH raw (if f.sw then pos true R k y x else pos true R k x y):=by
  by_cases h:f.sw=true
  ·simpa only [p,h,if_true,rep] using Yp m raw b
  ·simp only [p,h,j0,if_false,implies_true,and_true];exact c.1.1
 have e:q<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH q (pos true R k x y)=AH p (pos true R k (if f.fx then R-1-x else x) y):=by
  by_cases h:f.fx=true
  ·simpa only [q,h,if_true,rep] using kS m p b
  ·simp only [q,h,j0,if_false,implies_true,and_true];exact d.1
 have g:s<2^(8*(R*R*m))∧∀ k x y,k< m→x<R→y<R→
   AH s (pos true R k x y)=AH q (pos true R k x (if f.fy then R-1-y else y)):=by
  by_cases h:f.fy=true
  ·simpa only [s,h,if_true,rep] using kT m q b
  ·simp only [s,h,j0,if_false,implies_true,and_true];exact e.1
 have eq (k x y:Nat) (hk:k< m) (hx:x<R) (hy:y<R):
   AH s (pos true R k x y)=
    AH raw (if f.sw then
     pos true R k (if f.fy then R-1-y else y) (if f.fx then R-1-x else x)
     else pos true R k (if f.fx then R-1-x else x) (if f.fy then R-1-y else y)):=by
  rw [g.2 k x y hk hx hy,e.2 _ _ _ hk hx (JQ f.fy hy),
   d.2 _ _ _ hk (JQ f.fx hx) (JQ f.fy hy)]
 change EI (R*R*m) s∧∀ k x y,k< m→x<R→y<R→
   let u:=AO R f ⟨x,y⟩
   AH s (pos true R k x y)=AH raw (pos true R k u.x u.y)
 refine ⟨Zz b g.1 ?_,?_⟩
 ·intro k x y hk hx hy
  rw [eq k x y hk hx hy]
  apply c.2
  split
  ·exact KD true hk (JQ f.fy hy) (JQ f.fx hx)
  ·exact KD true hk (JQ f.fx hx) (JQ f.fy hy)
 ·intro k x y hk hx hy
  by_cases h:f.sw=true <;> simpa [AO,z0g,h] using eq k x y hk hx hy
end Bn.Aw
namespace Bn.DE
def G7 (b:Bool)(a i j:Nat):Prop:=
 if b then j=i+a else a≤ i∧j=i-a
def SZ (c:Bool){a b i j k:Nat}
 (h:G7 c a i j)(g:G7 c b j k):
 G7 c (a+b) i k:=by
 cases c <;> simp [G7] at* <;> omega
def VR (b:Bool)(a g i:Nat):
 (shift b a g).testBit i=true↔
  ∃ j,G7 b a i j∧g.testBit j=true:=by
 cases b <;> simp [shift,G7,km,Nat.testBit_shiftRight,Nat.add_comm] <;> (
 constructor
 ·rintro ⟨h,e⟩
  exact ⟨_,⟨h,rfl⟩,e⟩
 ·rintro ⟨j,⟨h,rfl⟩,e⟩
  exact ⟨h,e⟩)
def Wv (e:Bool)(d edge room i:Nat):
 (Bn.AY.zpb e d edge room).testBit i=true↔
  (room.testBit i=true∧edge.testBit i=true)∧
  ∃ j,G7 e d i j∧room.testBit j=true:=by
 rw [Bn.AY.zpb,kh,kh]
 simp only [jqb,VR]
 exact ⟨fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩=>⟨⟨a,c⟩,b⟩⟩
end Bn.DE
namespace Bn.Aw
open Bn.DE
def DU (n:Nat)(c:Bool)(b a:Nat):Prop:=
 ∀ i,i<n→ a.testBit (8*i)=true→ ∃ j,j<n∧G7 c b i j
def Gi (c:Bool)(b a i j:Nat):Prop:=
 a.testBit (8*i)=true∧G7 c b i j
def Walk (e:Nat→Nat→Prop):Nat→Nat→Nat→Prop
 | 0,i,j=>i=j
 | k+1,i,j=> ∃ u,e i u∧Walk e k u j
private def ZT (a:Bool){s i j k:Nat}
 (h:G7 a s i j)(g:G7 a s i k):j=k:=by
 cases a <;> simp [G7] at* <;> omega
private def lU {e:Nat→Nat→Prop}{m n i j k:Nat}
  (h:Walk e m i j)(a:Walk e n j k):Walk e (m+n) i k:=by
 induction m generalizing i with
 | zero=>
  have d:i=j:=h
  subst i
  simpa using a
 | succ m ih=>
  obtain ⟨u,b,c⟩:=h
  rw [show m+1+n=m+n+1 by omega]
  exact ⟨u,b,ih c⟩
def PL (b:Bool)(s a i j:Nat)(h:G7 b s i j):
  AH (shift b (8*s) a) i=AH a j:=by
 cases b with
 | false=>
  have c:s≤ i∧j=i-s:=h
  rcases c with ⟨hi,rfl⟩
  exact Kp a s i hi
 | true=>
  have c:j=i+s:=h
  subst j
  exact Gd a s i
private def qU (a:Bool){s i j:Nat}(h:G7 a s i j):
 G7 a (8*s) (8*i) (8*j):=by
 cases a <;> simp [G7] at* <;> omega
private def W3 (a:Bool){s i k:Nat}
  (h:G7 a (8*s) (8*i) k):∃ j,k=8*j∧G7 a s i j:=by
 cases a with
 | false=>
  have b:8*s≤8*i∧k=8*i-8*s:=h
  exact ⟨i-s,by omega,by simp [G7];omega⟩
 | true=>
  have b:k=8*i+8*s:=h
  exact ⟨i+s,by omega,by simp [G7]⟩
private def XP (b:Bool){s a i j:Nat}(h:G7 b s i j):
  (shift b (8*s) a).testBit (8*i)=true↔a.testBit (8*j)=true:=by
 rw [VR]
 have c:=qU b h
 constructor
 ·rintro ⟨u,hu,hb⟩
  have d:=ZT b hu c
  simpa [d] using hb
 ·intro hb
  exact ⟨_,c,hb⟩
private def kR {n room j:Nat}(a:room<2^(8*n))
  (h:room.testBit (8*j)=true):j<n:=by
 by_cases b:j<n
 ·exact b
 ·have c:room<2^(8*j):=
   jx a (kc (by decide) (by omega))
  rw [ki c] at h
  contradiction
private def OL {n a b:Nat}(c:Aa n a):
 Aa n (a &&& b):=by
 refine ⟨ju ji c.1,?_⟩
 intro i hi
 rw [EK]
 exact jp ji (c.2 i hi)
def Te {n room edge:Nat}(a:Bool)(s:Nat)
  (b:Aa n room):
  Aa n (Bn.AY.zpb a (8*s) edge room)∧
  DU n a s (Bn.AY.zpb a (8*s) edge room):=by
 constructor
 ·exact OL (OL b)
 ·intro i hi c
  obtain ⟨_,k,d,e⟩:=(Wv a (8*s) edge room (8*i)).mp c
  obtain ⟨j,rfl,f⟩:=W3 a d
  exact ⟨j,kR b.1 e,f⟩
private def Wn {n a s i:Nat}(b:Bool)
 (e:DU n b s a)(hi:i<n)
 (h:(a &&& shift b (8*s) a).testBit (8*i)=true):
 ∃ j k,k<n∧Gi b s a i j∧Gi b s a j k:=by
 rw [kh,jqb] at h
 obtain ⟨j,g,f⟩:=e i hi h.1
 have c:=(XP b f).mp h.2
 obtain ⟨k,l,d⟩:=e j g c
 exact ⟨j,k,l,⟨h.1,f⟩,⟨c,d⟩⟩
private def ZI {n a s:Nat}(b:Bool)
 (e:DU n b s a):
 DU n b (s+s) (a &&& shift b (8*s) a):=by
 intro i hi h
 obtain ⟨j,k,f,c,d⟩:=Wn b e hi h
 exact ⟨k,f,SZ b c.2 d.2⟩
private def jP {n a s k i j:Nat}(b:Bool)
 (f:DU n b s a)(hi:i<n)
 (h:Walk (Gi b (s+s) (a &&& shift b (8*s) a)) k i j):
 Walk (Gi b s a) (2*k) i j:=by
 induction k generalizing i with
 | zero=>exact h
 | succ k ih=>
 obtain ⟨u,e,g⟩:=h
 obtain ⟨m,v,l,c,d⟩:=Wn b f hi e.1
 have p:=ZT b (SZ b c.2 d.2) e.2
 subst v
 rw [show 2*(k+1)=2*k+1+1 by omega]
 exact ⟨m,c,⟨u,d,ih l g⟩⟩
private def Ra {n b s c:Nat}(d:Bool)
  (k:Aa n b)(m:DU n d s b)(q:Ao n c):
  Ao n (zp4 (DY n) b (shift d (8*s) c))∧
  ∀ i p,i<n→p<127→AH (zp4 (DY n) b (shift d (8*s) c)) i≤p→
   ∃ j,j<n∧Gi d s b i j∧AH c j≤p:=by
 obtain ⟨f,g⟩:=Nq k (a:=shift d (8*s) c)
  (fun i hi on=>by
   obtain ⟨j,hj,hop⟩:=m i hi ((Bc k hi).2 on)
   rw [PL d s c i j hop]
   exact q.2 j hj)
 refine ⟨f,?_⟩
 intro i p hi hp h
 rw [g i hi] at h
 by_cases l:AH b i=1
 ·have e:=(Bc k hi).2 l
  obtain ⟨j,hj,hop⟩:=m i hi e
  rw [if_pos l,PL d s c i j hop] at h
  exact ⟨j,hj,⟨e,hop⟩,h⟩
 ·rw [if_neg l] at h
  omega
private def smEq {n x r y:Nat} (a:Ao n x)(m:Aa n r)
 (c:∀ i,i<n→AH r i=1→AH y i<128):
 smPick (Bj n) (DY n) x r y=Er (Bj n) (DY n) x (zp4 (DY n) r y):=by
 let w:=y &&& DY n
 let f:=DZ (Bj n) x w &&& r
 let u:=(x+Bj n-w) &&& (f*127)
 let t:=Er (Bj n) (DY n) x (zp4 (DY n) r y)
 have b:Ao n w:=by
  refine ⟨ju Nat.and_le_right (qG n),?_⟩
  intro i hi
  dsimp only [w]
  rw [EK,Zb hi]
  exact ju Nat.and_le_right (by decide)
 have l:Aa n f:=by
  refine ⟨ju Nat.and_le_right m.1,?_⟩
  intro i hi
  dsimp only [f]
  rw [EK]
  exact jp Nat.and_le_right (m.2 i hi)
 obtain ⟨o,z⟩:=lO l
 obtain ⟨p,j⟩:=Nq m c
 obtain ⟨q,k⟩:=Gh a p
 have row (i:Nat) (hi:i<n):AH u i=AH x i-AH t i:=by
  dsimp only [u,t]
  rw [EK,(smDigits a b).2 i hi,z i hi,k i hi,j i hi]
  dsimp only [f]
  rw [EK (DZ (Bj n) x w) r i,(Dt a b).2 i hi]
  have h:=a.2 i hi
  by_cases d:AH r i=1
  ·have e:AH w i=AH y i:=by
    dsimp only [w]
    rw [EK,Zb hi]
    exact jk (n:=7) (c i hi d)
   rw [if_pos d,d,e]
   by_cases v:AH y i≤AH x i
   ·rw [if_pos v,Nat.min_eq_right v,show ((1:Nat) &&& 1)*127=127 by decide]
    exact smLo h v
   ·simp [v,Nat.min_eq_left (show AH x i≤AH y i by omega)]
  ·have e:AH r i=0:=by have:=m.2 i hi;omega
   simp [e,Nat.min_eq_left (show AH x i≤127 by omega)]
 have hu:u<2^(8*n):=ju Nat.and_le_right o
 have H:Ao n (x-u)∧∀ i,i<n→AH (x-u) i=AH x i-AH u i:=by
  have v:=L6 (-1) a.1 hu (fun i hi=>by
   have := a.2 i hi
   simp [Bv,row i hi] <;> omega)
  simpa [Bv] using v.2
 have eq:x-u=t:=by
  apply smExt H.1.1 q.1
  intro i hi
  rw [H.2 i hi,row i hi]
  have le:AH t i≤AH x i:=by
   dsimp only [t]
   rw [k i hi];exact Nat.min_le_left _ _
  exact Nat.sub_sub_self le
 simp only [smPick,Bd]
 rw [←smShift m]
 exact eq
def OW (n fuel s a d:Nat)(c:Bool)
  (z:Aa n a)(t:DU n c s a)(v:Ao n d):
  Ao n (rays c (Bj n) (DY n) fuel (8*s) a d)∧
  ∀ i p,i<n→p<127→AH (rays c (Bj n) (DY n) fuel (8*s) a d) i≤p→
   ∃ k,k<2^fuel∧∃ j,j<n∧Walk (Gi c s a) k i j∧AH d j≤p:=by
 induction fuel generalizing s a d with
 | zero=>
  refine ⟨v,?_⟩
  intro i p hi _ h
  exact ⟨0,by decide,i,hi,rfl,h⟩
 | succ fuel ih=>
  let e:=a &&& shift c (8*s) a
  let b:=zp4 (DY n) a (shift c (8*s) d)
  let update:=Er (Bj n) (DY n) d b
  obtain ⟨B,f⟩:=Ra c z t v
  obtain ⟨l,m⟩:=Gh v B
  have g:rays c (Bj n) (DY n) (fuel+1) (8*s) a d=
    rays c (Bj n) (DY n) fuel (8*(s+s)) e update:=by
   have c0:=smEq (y:=shift c (8*s) d) v z (fun i hi on=>by
    obtain ⟨j,hj,hop⟩:=t i hi ((Bc z hi).2 on)
    rw [PL c s d i j hop]
    exact v.2 j hj)
   simp only [rays,Bd,jJ,e,update,b,c0]
  rw [g]
  have q:=ih (s+s) e update (OL z) (ZI c t) l
  refine ⟨q.1,?_⟩
  intro i p hi hp h
  obtain ⟨k,F,j,w,r,x⟩:=q.2 i p hi hp h
  have A:=jP c t hi r
  have C:min (AH d j) (AH b j)≤p:=by simpa [update,b,m j w] using x
  have G:2^(fuel+1)=(2:Nat)^fuel+2^fuel:=by rw [Nat.pow_succ];omega
  by_cases D:AH d j≤p
  ·exact ⟨2*k,by omega,j,w,A,D⟩
  ·have y:AH b j≤p:=by omega
   obtain ⟨u,x,E,zK⟩:=f j p w hp y
   exact ⟨2*k+1,by omega,u,x,lU A (show Walk (Gi c s a) 1 j u from
    ⟨u,E,rfl⟩),zK⟩
def GD (n b s a d:Nat)(c:Bool)
 (l:Aa n a)(m:DU n c s a)(q:Ao n d)
 (i p:Nat)(hi:i<n)(hp:p<127)
 (h:AH (MH c (Bj n) (DY n) b (8*s) a d) i≤p):
 ∃ k,0<k∧k≤2^b∧∃ j,j<n∧Walk (Gi c s a) k i j∧AH d j≤p:=by
 obtain ⟨hr,zK⟩:=OW n b s a d c l m q
 obtain ⟨_,e⟩:=Ra c l m hr
 obtain ⟨u,r,t,v⟩:=e i p hi hp h
 obtain ⟨k,x,j,w,f,g⟩:=zK u p r hp v
 exact ⟨k+1,by omega,by omega,j,w,⟨u,t,f⟩,g⟩
def GA (n c s a d:Nat)(b:Bool)
 (e:Aa n a)(f:DU n b s a)(g:Ao n d):
 Ao n (MH b (Bj n) (DY n) c (8*s) a d):=
 (Ra b e f (OW n c s a d b e f g).1).1
def Jp (n s a b i p:Nat)(c:Bool):Prop:=
 ∃ k,0<k∧∃ j,j<n∧Walk (Gi c s a) k i j∧AH b j≤p
def Wz (n g vO a b c d e king i p:Nat)
  (B:Aa n a)(v:DU n false 1 a)
  (C:Aa n b)(w:DU n true 1 b)
  (D:Aa n c)(x:DU n false vO c)
  (E:Aa n d)(y:DU n true vO d)
  (l:Ao n e)(A:Ao n king)
  (hi:i<n)(hp:p<127)
  (h:AH (grid (Bj n) (DY n) g (8*vO) a b c d e king) i≤p):
  AH king i≤p∨
   Jp n 1 a e i p false∨
   Jp n 1 b e i p true∨
   Jp n vO c e i p false∨
   Jp n vO d e i p true:=by
 let f:=fun rev s reach=>MH rev (Bj n) (DY n) g (8*s) reach e
 let z:=Er (Bj n) (DY n)
 obtain ⟨F,G⟩:=Gh A (GA n g 1 a e false B v l)
 obtain ⟨H,J⟩:=Gh F (GA n g 1 b e true C w l)
 obtain ⟨K,L⟩:=Gh H (GA n g vO c e false D x l)
 obtain ⟨_,M⟩:=Gh K (GA n g vO d e true E y l)
 simp only [grid,Bd] at h
 change AH (z (z (z (z king (f false 1 a)) (f true 1 b)) (f false vO c)) (f true vO d)) i≤p at h
 rw [M i hi,L i hi,J i hi,G i hi] at h
 simp only [k1] at h
 have q:AH king i≤p∨AH (f false 1 a) i≤p∨AH (f true 1 b) i≤p∨
   AH (f false vO c) i≤p∨AH (f true vO d) i≤p:=by dsimp [f];omega
 rcases q with h0 | h1 | h2 | h3 | h4
 ·exact kr h0
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g 1 a e false B v l i p hi hp h1
  exact ks (kr ⟨k,r,j,t,u,m⟩)
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g 1 b e true C w l i p hi hp h2
  exact ks (ks (kr ⟨k,r,j,t,u,m⟩))
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g vO c e false D x l i p hi hp h3
  exact ks (ks (ks (kr ⟨k,r,j,t,u,m⟩)))
 ·obtain ⟨k,r,_,j,t,u,m⟩:=GD n g vO d e true E y l i p hi hp h4
  exact ks (ks (ks (ks ⟨k,r,j,t,u,m⟩)))
end Bn.Aw
namespace Bn.Aw
open Bn.DE Bn.AY
def BK {m k count i:Nat}(a:k< count)(hi:i< m):
 m*k+i< m*count:=by
 have b:=k0 m (show k+1≤ count from a)
 rw [k2] at b
 omega
def F6 {m a j:Nat}(b:j< m*a):
  ∃ k i,k< a∧i< m∧j=m*k+i:=by
 have hm:0< m:=by
  by_cases c:m=0
  ·simp [c] at b
  ·omega
 exact ⟨j/m,j%m,(jm hm).mpr (by rw [jqc];exact b),
  Nat.mod_lt _ hm,(Nat.div_add_mod j m).symm⟩
private def Xt (x:Nat){i m:Nat}(hi:i< m):
 AH (x<<<(8*m)) i=0:=by
 have e:8*m=8*i+(8+8*(m-i-1)):=by omega
 rw [AH,jqa,e,Nat.pow_add,jqc (2^(8*i)),←jT,
 Nat.mul_div_cancel _ (ke (by decide)),Nat.add_comm 8,Nat.pow_add,←jT]
 exact Nat.mul_mod_left _ _
private def Y0 {m:Nat}{xs:List Nat}(h:∀ x ∈ xs,x<2^(8*m)):
  Dv (8*m) xs<2^(8*(m*xs.length))∧
  ∀ k i,(hk:k<xs.length)→i< m→AH (Dv (8*m) xs) (m*k+i)=AH xs[k] i:=by
 induction xs with
 | nil=>simp [Dv]
 | cons x xs ih=>
  obtain ⟨b,a⟩:=List.forall_mem_cons.mp h
  obtain ⟨d,e⟩:=ih a
  simp only [Dv,List.length_cons]
  constructor
  ·apply kb
   ·rw [k2,jJ]
    exact jx b (kc (by decide) (by omega))
   ·rw [k2,jJ,Nat.pow_add,jqa]
    exact Nat.mul_lt_mul_of_pos_right d (ke (by decide))
  ·intro k i hk hi
   rw [GC]
   cases k with
   | zero=>simp [Xt _ hi]
   | succ k=>
    have c:m≤ m*(k+1)+i:=by rw [k2];omega
    have f:AH x (m*(k+1)+i)=0:=by
     rw [AH,jl (jx b
      (kc (by decide) (k0 8 c)))]
    rw [f,Nat.zero_or,Kp _ _ _ c,
     show m*(k+1)+i-m=m*k+i by rw [k2];omega]
    exact e k i (by omega) hi
def JN {m:Nat}{xs:List Nat}(h:∀ x ∈ xs,x<2^(8*m)):
 Fw (8*m) xs<2^(8*(m*xs.length))∧
 ∀ k i,(hk:k<xs.length)→i< m→AH (Fw (8*m) xs) (m*k+i)=AH xs[k] i:=by
 rw [Eo]
 exact Y0 h
def DQ {m:Nat}{f:Square→Nat}{vN:List Square}
  (h:∀ w ∈ vN,Aa m (f w)):
  Aa (m*vN.length) (BU (8*m) f vN)∧
  ∀ k i,(hk:k<vN.length)→i< m→
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
 have hf:∀ x ∈ vN.map f,x<2^(8*m):=by
  intro x a
  obtain ⟨w,b,rfl⟩:=List.mem_map.mp a
  exact (h w b).1
 obtain ⟨c,d⟩:=JN hf
 have eq (k i:Nat) (hk:k<vN.length) (hi:i< m):
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
  rw [BU,d k i (by simpa using hk) hi,List.getElem_map]
 refine ⟨⟨by simpa [BU] using c,?_⟩,eq⟩
 intro j e
 obtain ⟨k,i,hk,hi,rfl⟩:=F6 e
 rw [eq k i hk hi]
 exact (h _ (jb hk)).2 i hi
def Ea {m a:Nat}(h:Aa m a)(b:Nat):Aa m (a &&& b):=by
 refine ⟨ju ji h.1,?_⟩
 intro i hi
 rw [EK]
 exact jp ji (h.2 i hi)
def Ak (n c b p:Nat):B6 n c b p<2*c+3:=by
 unfold B6
 dsimp only
 split
 ·omega
 ·split <;> omega
def GW (n c:Nat)(b:Square):Aa ((2*c+3)*(2*c+3)) (z02 n c b):=by
 let R:=2*c+3
 have a (lo hi:Nat) (hl:lo≤R) (hh:hi≤R):Aa (R*R) (G9 R lo hi):=by
  apply JK
  intro j e
  obtain ⟨k,g,f⟩:=(Br (by decide:0<AN)).mp e
  have d:=k0 R (show lo+(hi-lo)≤R by omega)
  rw [jJ] at d
  exact ⟨R*lo+k,by omega,by rw [f,jJ 8 (R*lo) k,jT,jqc k];rfl⟩
 exact Ea (Db (Db
  (a _ _ (Nat.le_of_lt (Ak n c b.x 1)) (Ak n c b.x (n-2)))
  (a 0 1 (by omega) (by omega))) (a (R-1) R (by omega) (by omega))) _
def Yo {m s:Nat}{f:Square→Nat}{vN:List Square}{a:Bool}
 (h:∀ w ∈ vN,Aa m (f w)∧DU m a s (f w)):
 Aa (m*vN.length) (BU (8*m) f vN)∧
 DU (m*vN.length) a s (BU (8*m) f vN):=by
 obtain ⟨d,e⟩:=DQ (fun w hw=>(h w hw).1)
 refine ⟨d,?_⟩
 intro j g b
 obtain ⟨k,i,c,hi,rfl⟩:=F6 g
 obtain ⟨hf,l⟩:=h _ (jb c)
 rw [Bc d (BK c hi),e k i c hi,←Bc hf hi] at b
 obtain ⟨t,n,p⟩:=l i hi b
 exact ⟨m*k+t,BK c n,by cases a <;> simp [G7] at p ⊢ <;> omega⟩
def dH {m s k i j t:Nat}{f:Square→Nat}{vN:List Square}{a:Bool}
 (h:∀ w ∈ vN,Aa m (f w)∧DU m a s (f w))
 (g:k<vN.length)(hi:i< m)
 (e:Walk (Gi a s (BU (8*m) f vN)) t (m*k+i) j):
 ∃ v,v< m∧j=m*k+v∧Walk (Gi a s (f vN[k])) t i v:=by
 obtain ⟨p,q⟩:=DQ (fun w e=>(h w e).1)
 obtain ⟨hf,x⟩:=h _ (jb g)
 induction t generalizing i with
 | zero=>exact ⟨i,hi,(show m*k+i=j from e).symm,rfl⟩
 | succ t ih=>
 obtain ⟨u,⟨b,l⟩,c⟩:=e
 rw [Bc p (BK g hi),q k i g hi,←Bc hf hi] at b
 obtain ⟨r,hr,n⟩:=x i hi b
 have A:u=m*k+r:=by cases a <;> simp [G7] at l n <;> omega
 subst u
 obtain ⟨v,y,z,d⟩:=ih hr c
 exact ⟨v,y,z,r,⟨b,n⟩,d⟩
def R9 (R:Nat)(a:KJ):Prop:=
 ∀ w b,EI (R*R) (a w b)
def jY {R:Nat}(f:Frame){s:Square}(a:s.x<R)(b:s.y<R):
 (AO R f s).x<R∧(AO R f s).y<R:=by
 by_cases h:f.sw=true <;> simp [AO,z0g,h] <;> constructor <;> split <;> omega
private def e4 (n c a q:Nat)(f:Bool)
  (hn:2≤n)(b:a<n)(d:q<n):
  B6 n c (if f then n-1-a else a) (if f then n-1-q else q)=
   if f then 2*c+3-1-B6 n c a q else B6 n c a q:=by
 cases f
 ·rfl
 ·simp only [if_true,B6,beq_iff_eq]
  split
  ·split
   ·omega
   ·split <;> omega
  ·split
   ·split
    ·omega
    ·split <;> omega
   ·split
    ·omega
    ·split <;> omega
def LY (n c:Nat)(f:Frame)(u q:Square)
 (hn:2≤n)(g:u.x<n)(i:u.y<n)(d:q.x<n)(e:q.y<n):
 AO (2*c+3) f (AG n c u q)=
  AG n c (AO n f u) (AO n f q):=by
 have a:=e4 n c u.x q.x f.fx hn g d
 have b:=e4 n c u.y q.y f.fy hn i e
 by_cases h:f.sw=true <;> simp [AO,z0g,AG,h,a,b]
def Yr {m f g a b c d e king:Nat}
 (p:Aa m a)(i:DU m false 1 a)
 (q:Aa m b)(j:DU m true 1 b)
 (r:Aa m c)(k:DU m false f c)
 (s:Aa m d)(l:DU m true f d)
 (h:Ao m e)(n:Ao m king):
 Ao m (grid (Bj m) (DY m) g (8*f) a b c d e king):=by
 have t:=(Gh n (GA m g 1 a e false p i h)).1
 have u:=(Gh t (GA m g 1 b e true q j h)).1
 have v:=(Gh u (GA m g f c e false r k h)).1
 simp only [grid,Bd]
 exact (Gh v (GA m g f d e true s l h)).1
private def kd {m a b:Nat}(c:Ao m a)(d:Ao m b):
 Ao m (a ||| b):=by
 refine ⟨kb c.1 d.1,?_⟩
 intro i hi
 rw [GC]
 exact kb (n:=7) (c.2 i hi) (d.2 i hi)
def Od (m room keep q b:Nat):Nat:=
 let all:=A9 8 m
 let reject:=DZ (Bj m) q (all*118) ||| (all ^^^ keep)
 let a:=(all ^^^ reject)*bad
 let c:=(((q &&& a)+all) &&& a) ||| (reject*DG)
 FJ (Bj m) (DY m) c (room*b) &&& (room*bad)
private def kB {m keep q:Nat}
  (d:Aa m keep)(f:Ao m q):
  let all:=A9 8 m
  let reject:=DZ (Bj m) q (all*118) ||| (all ^^^ keep)
  Aa m reject∧∀ i,i< m→
   AH reject i=if AH keep i=1∧AH q i<118 then 0 else 1:=by
 obtain ⟨e,g⟩:=Bp m
 obtain ⟨h,j⟩:=BW e (show 118<128 by decide)
 obtain ⟨k,l⟩:=Dt f h
 refine ⟨Db k (Jg e d),?_⟩
 intro i hi
 rw [GC,IE,l i hi,j i hi,g i hi,ka]
 by_cases c:AH keep i=1
 ·by_cases a:118≤AH q i
  ·simp [c,a,show ¬ AH q i<118 by omega]
  ·simp [c,a,show AH q i<118 by omega]
 ·have b:AH keep i=0:=by have:=d.2 i hi;omega
  simp [b]
  split <;> decide
def YB {m room keep q a:Nat}
  (hr:Aa m room)(u:Aa m keep)(j:Ao m q)(hf:a<128):
  Ao m (Od m room keep q a)∧
  ∀ i,i< m→AH (Od m room keep q a) i=
   if AH room i=1 then
    max (if AH keep i=1∧AH q i<118 then AH q i+1 else 123) a
   else 0:=by
 let all:=A9 8 m
 let reject:=DZ (Bj m) q (all*118) ||| (all ^^^ keep)
 let live:=all ^^^ reject
 let raw:=q &&& (live*bad)
 obtain ⟨l,d⟩:=Bp m
 obtain ⟨n,p⟩:=kB u j
 have s:Aa m live:=Jg l n
 have e (i:Nat) (hi:i< m):AH live i=
   if AH keep i=1∧AH q i<118 then 1 else 0:=by
  unfold live reject all
  rw [IE,p i hi,d i hi]
  split <;> decide
 obtain ⟨v,t⟩:=N6 s j
 have b (i:Nat) (hi:i< m):AH raw i+AH all i<128:=by
  unfold raw all
  rw [d i hi,t i hi,e i hi]
  split
  ·simp only [if_true];omega
  ·simp
 have c:Ao m (raw+all)∧∀ i,i< m→
   AH (raw+all) i=AH raw i+AH all i:=by
  have f:=L6 1 v.1 l.1 (fun i hi=>by
   simpa [Bv] using b i hi)
  simpa [Bv,raw,all] using f
 obtain ⟨w,x⟩:=N6 s c.1
 obtain ⟨y,z⟩:=BW n (show DG<128 by decide)
 obtain ⟨A,B⟩:=BW hr hf
 obtain ⟨C,D⟩:=U9 (kd w y) A
 obtain ⟨E,F⟩:=N6 hr C
 refine ⟨E,?_⟩
 intro i hi
 rw [show AH (Od m room keep q a) i=_ from F i hi,
  D i hi,GC,x i hi,c.2 i hi,z i hi,B i hi,e i hi,p i hi]
 have g:AH all i=1:=d i hi
 have h:AH raw i=if AH live i=1 then AH q i else 0:=t i hi
 rw [g,h,e i hi]
 by_cases r:AH room i=1
 ·by_cases k:AH keep i=1∧AH q i<118 <;> simp [r,k,DG]
 ·simp [r]
def Dx (g:vh)(c:Nat):Nat:=
 let a:=g.all*bad
 let b:=g.all<<< EH
 let vN:=(c &&& g.y8) ||| (a ^^^ g.y8)
 let king:=g.yW.foldl (fun best (shift,inside)=>
 AQ best fun v=>smPick b a v inside (EO shift vN)) a
 grid b a (Nat.log2 g.R+1) (AN*g.R) g.zj g.negY g.zX g.zW vN king
def Ov {m a:Nat}{g:vh}
  (hall:g.all=A9 8 m)(hr:Aa m g.room)(b:Aa m g.keep)
  (c:Ao m (Dx g a)):
  Ao m (En g a)∧
  ∀ i,i< m→AH (En g a) i=
   if AH g.room i=1 then
    max (if AH g.keep i=1∧AH (Dx g a) i<118 then
     AH (Dx g a) i+1 else 123) 5
   else 0:=by
 have e:En g a=Od m g.room g.keep (Dx g a) 5:=by
  simp only [En,Bd,Od,Dx,hall,jqa]
  rfl
 rw [e]
 exact YB hr b c (by decide)
def O8 {m a:Nat}{g:vh}
  (hall:g.all=A9 8 m)(hr:Aa m g.room)(c:Aa m g.keep)
  (d:Ao m (Dx g a)):
  ∀ i,i< m→
   (AH (En g a) i=0∨E4 (AH (En g a) i))∧
   (∀ t,t≤118→AH g.room i=1→AH (En g a) i≤t→
    AH g.keep i=1∧AH (Dx g a) i+1≤t∧5≤t):=by
 intro i hi
 rw [(Ov hall hr c d).2 i hi]
 unfold E4
 constructor
 ·split <;> try omega
  split <;> omega
 ·intro t e b h
  rw [if_pos b] at h
  split at h <;> omega
def PN {d:Int}{i j:Nat}(p:Nat)
  (h:(8:Int)*j+d=8*i):AH (EO d p) i=AH p j:=by
 unfold EO
 by_cases a:d<0
 ·rw [if_pos a,show (-d).toNat=8*(j-i) by omega,Gd]
  rw [show i+(j-i)=j by omega]
 ·rw [if_neg a,show d.toNat=8*(i-j) by omega,Kp _ _ _ (by omega)]
  rw [show i-(i-j)=j by omega]
def Xg (r:Int×Nat)(i j:Nat):Prop:=
 AH r.2 i=1∧(8:Int)*j+r.1=8*i
def RB (m:Nat)(r:Int×Nat):Prop:=
 Aa m r.2∧∀ i,i< m→AH r.2 i=1→ ∃ j,j< m∧(8:Int)*j+r.1=8*i
def QY (m a:Nat)(steps:List (Int×Nat)):Nat:=
 steps.foldl (fun best r=>
 AQ best fun v=>smPick (Bj m) (DY m) v r.2 (EO r.1 a)) (DY m)
def TJ {m b:Nat}{steps:List (Int×Nat)}
  (k:Ao m b)(l:∀ r ∈ steps,RB m r):
  Ao m (QY m b steps)∧
  ∀ i p,i< m→p<127→AH (QY m b steps) i≤p→
   ∃ j,j< m∧AH b j≤p∧∃ r ∈ steps,Xg r i j:=by
 let c:=fun zp8=>Ao m zp8∧
  ∀ i p,i< m→p<127→AH zp8 i≤p→
   ∃ j,j< m∧AH b j≤p∧∃ r ∈ steps,Xg r i j
 change c (QY m b steps)
 unfold QY
 apply List.foldlRecOn (motive:=c)
 ·refine ⟨(BW (Bp m).1 (show 127<128 by decide)).1,?_⟩
  intro i p hi hp h
  rw [Zb hi] at h
  omega
 ·intro d g r hr
  obtain ⟨n,e⟩:=l r hr
  have ok:∀ i,i< m→AH r.2 i=1→AH (EO r.1 b) i<128:=by
   intro i hi hi'
   obtain ⟨j,hj,hs⟩:=e i hi hi'
   rw [PN b hs]
   exact k.2 j hj
  obtain ⟨f,q⟩:=Nq n ok
  rw [Bd,smEq g.1 n ok]
  obtain ⟨hm,s⟩:=Gh g.1 f
  refine ⟨hm,?_⟩
  intro i p hi hp h
  rw [s i hi,q i hi] at h
  by_cases t:AH d i≤p
  ·exact g.2 _ _ hi hp t
  by_cases hi':AH r.2 i=1
  ·obtain ⟨j,hj,hs⟩:=e i hi hi'
   rw [if_pos hi',PN b hs] at h
   exact ⟨j,hj,by omega,r,hr,hi',hs⟩
  ·rw [if_neg hi'] at h
   omega
structure z9 (m live:Nat)(g:vh):Prop where
 hall:g.all=A9 8 m
 mask:g.y8=live*bad
 alive:Aa m live
 room:Aa m g.room
 keep:Aa m g.keep
 steps:∀ r ∈ g.yW,RB m r
 y0:Aa m g.zj∧DU m false 1 g.zj
 y1:Aa m g.negY∧DU m true 1 g.negY
 x0:Aa m g.zX∧DU m false g.R g.zX
 x1:Aa m g.zW∧DU m true g.R g.zW
private def Ut {m a:Nat}{g:vh}(h:z9 m a g)
 (b:Nat):
 let vN:=zp4 (DY m) a b
 Dx g b=
  grid (Bj m) (DY m) (Nat.log2 g.R+1) (8*g.R)
  g.zj g.negY g.zX g.zW vN (QY m vN g.yW):=by
 simp only [Dx,QY,zp4,Bd,h.hall,h.mask,jqa]
 rfl
def Me {m b a:Nat}{g:vh}
  (h:z9 m b g)(d:Ao m a):
  Ao m (Dx g a):=by
 have c:=(Nq h.alive (fun i hi _=>d.2 i hi)).1
 rw [Ut h a]
 exact Yr h.y0.1 h.y0.2 h.y1.1 h.y1.2 h.x0.1 h.x0.2 h.x1.1 h.x1.2 c
  (TJ c h.steps).1
def LQ (a:Bool)(s zpb i j:Nat):Prop:=
 ∃ k,0<k∧Walk (Gi a s zpb) k i j
inductive xg (g:vh)(i j:Nat):Prop where
 | king (r:Int×Nat):r ∈ g.yW→Xg r i j→xg g i j
 | y0:LQ false 1 g.zj i j→xg g i j
 | y1:LQ true 1 g.negY i j→xg g i j
 | x0:LQ false g.R g.zX i j→xg g i j
 | x1:LQ true g.R g.zW i j→xg g i j
def Ve {m b a i t:Nat}{g:vh}
  (h:z9 m b g)(q:Ao m a)(hi:i< m)
  (v:t≤118)(hr:AH g.room i=1)(w:AH (En g a) i≤t):
  AH g.keep i=1∧5≤t∧
   ∃ j,j< m∧AH b j=1∧AH a j+1≤t∧xg g i j:=by
 have x:=Me h q
 obtain ⟨y,A,hf⟩:=(O8 h.hall h.room h.keep x i hi).2 t v hr w
 refine ⟨y,hf,?_⟩
 let vN:=zp4 (DY m) b a
 obtain ⟨u,z⟩:=Nq h.alive (fun j hj _=>q.2 j hj)
 obtain ⟨e,f⟩:=TJ u h.steps
 have c (j:Nat) (hj:j< m) (hl:AH vN j≤t-1) (hm:xg g i j):
   ∃ j,j< m∧AH b j=1∧AH a j+1≤t∧xg g i j:=by
  unfold vN at hl
  rw [z j hj] at hl
  split at hl
  ·exact ⟨j,hj,by assumption,by omega,hm⟩
  ·omega
 have take (rev:Bool) (s zpb:Nat) (lift:∀ j,LQ rev s zpb i j→xg g i j)
   (ha:Jp m s zpb vN i (t-1) rev):
   ∃ j,j< m∧AH b j=1∧AH a j+1≤t∧xg g i j:=by
  obtain ⟨k,n,j,hj,l,hl⟩:=ha
  exact c j hj hl (lift j ⟨k,n,l⟩)
 have d:AH (Dx g a) i≤t-1:=by omega
 rw [Ut h a] at d
 rcases Wz m _ _ _ _ _ _ _ _ i (t-1) h.y0.1 h.y0.2 h.y1.1 h.y1.2
  h.x0.1 h.x0.2 h.x1.1 h.x1.2 u e hi (by omega) d with h0|h1|h2|h3|h4
 ·obtain ⟨j,hj,hl,r,p,hm⟩:=f i _ hi (by omega:t-1<127) h0
  exact c j hj hl (.king r p hm)
 ·exact take _ _ _ (fun _=> .y0) h1
 ·exact take _ _ _ (fun _=> .y1) h2
 ·exact take _ _ _ (fun _=> .x0) h3
 ·exact take _ _ _ (fun _=> .x1) h4
def D6 (rows a x0 y0:Nat):List Square:=
 (jqd rows).flatMap fun i=>
 (jqd a).map fun j=>(⟨x0+i,y0+j⟩:Square)
private def YS (rows a x0 y0:Nat):
 D6 (rows+1) a x0 y0=D6 rows a x0 y0++
  (jqd a).map (fun j=>(⟨x0+rows,y0+j⟩:Square)):=by
 simp [D6,List.range_succ,List.flatMap_append]
def DS (rows a x0 y0:Nat):
 (D6 rows a x0 y0).length=a*rows:=by
 induction rows with
 | zero=>simp [D6]
 | succ r ih=>simp [YS,ih,k2]
def JX {rows a x y:Nat}(x0 y0:Nat)(c:x< rows)(b:y< a):
 (D6 rows a x0 y0)[a*x+y]'(by rw [DS];exact BK c b)=
  (⟨x0+x,y0+y⟩:Square):=by
 induction rows with
 | zero=>omega
 | succ r ih=>
 simp only [YS]
 by_cases h:x< r
 ·rw [List.getElem_append_left (by rw [DS];exact BK h b)]
  exact ih h
 ·have d:x=r:=by omega
  subst x
  rw [List.getElem_append_right (by rw [DS];omega),List.getElem_map,
  List.getElem_range]
  simp only [DS,Nat.add_sub_cancel_left]
def R4 (m rows a x0 y0:Nat)(d:Int×Int)(w:Square):Nat:=
 let u:=(w.x:Int)+d.1
 let v:=(w.y:Int)+d.2
 if decide ((x0:Int)≤ u∧u<x0+rows∧(y0:Int)≤v∧v<y0+a)
 then A9 8 m else 0
def JT (m rows a x0 y0:Nat)(d:Int×Int):Int×Nat:=
 (-((a:Int)*d.1+d.2)*((8*m:Nat):Int),
 BU (8*m) (R4 m rows a x0 y0 d) (D6 rows a x0 y0))
def M6 (m:Nat):Aa m 0:=⟨ke (by decide),by simp [AH]⟩
private def j8 (m rows a x0 y0:Nat)(d:Int×Int)(w:Square):
 Aa m (R4 m rows a x0 y0 d w):=by
 unfold R4
 dsimp only
 split
 ·exact (Bp m).1
 ·exact M6 _
private def Y7 (m a x y i u v:Nat)(dx dy:Int)
  (c:(u:Int)=x+dx)(d:(v:Int)=y+dy):
  (8:Int)*((m*(a*u+v)+i:Nat):Int)+
   -((a:Int)*dx+dy)*((8*m:Nat):Int)=8*((m*(a*x+y)+i:Nat):Int):=by
 have e:((a*u+v:Nat):Int)=((a*x+y:Nat):Int)+((a:Int)*dx+dy):=by
  simp only [Int.natCast_add,Int.natCast_mul,c,d,Int.mul_add]
  omega
 rw [Int.natCast_add (m*(a*u+v)) i,Int.natCast_mul m (a*u+v),e,
  Int.mul_add (m:Int) _ _,Int.natCast_add (m*(a*x+y)) i,
  Int.natCast_mul m (a*x+y),Int.neg_mul,Int.natCast_mul 8 m]
 have b (z:Int):z*((8:Nat):Int)*m=8*((m:Int)*z):=by
  change z*8*m=8*((m:Int)*z)
  ac_rfl
 rw [←Int.mul_assoc ((a:Int)*dx+dy) ((8:Nat):Int) _,b]
 omega
def Pa {m rows cols x0 y0 k i:Nat}{d:Int×Int}
  (f:k<(D6 rows cols x0 y0).length)(hi:i< m)
  (a:AH (JT m rows cols x0 y0 d).2 (m*k+i)=1):
  ∃ l,∃ hl:l<(D6 rows cols x0 y0).length,
   (8:Int)*((m*l+i:Nat):Int)+(JT m rows cols x0 y0 d).1=8*((m*k+i:Nat):Int)∧
   ((D6 rows cols x0 y0)[l].x:Int)=(D6 rows cols x0 y0)[k].x+d.1∧
   ((D6 rows cols x0 y0)[l].y:Int)=(D6 rows cols x0 y0)[k].y+d.2:=by
 have g:=(DQ (vN:=D6 rows cols x0 y0)
  (fun w _=>j8 m rows cols x0 y0 d w)).2 k i f hi
 change AH (JT m rows cols x0 y0 d).2 _=_ at g
 rw [g] at a
 have b:=f
 rw [DS] at b
 obtain ⟨x,y,j,n,rfl⟩:=F6 b
 rw [JX x0 y0 j n] at a
 unfold R4 at a
 dsimp only at a
 split at a
 ·rename_i h
  have r:=of_decide_eq_true h
  let u:=((x:Int)+d.1).toNat
  let v:=((y:Int)+d.2).toNat
  have p:u< rows:=by dsimp [u];omega
  have q:v< cols:=by dsimp [v];omega
  have c:(u:Int)=x+d.1:=by dsimp [u];omega
  have e:(v:Int)=y+d.2:=by dsimp [v];omega
  refine ⟨cols*u+v,by rw [DS];exact BK p q,
   Y7 _ _ _ _ _ _ _ _ _ c e,?_⟩
  rw [JX x0 y0 p q,JX x0 y0 j n]
  dsimp only
  omega
 ·simp [AH] at a
def Xd (m rows a x0 y0:Nat)(d:Int×Int):
 RB (m*(D6 rows a x0 y0).length) (JT m rows a x0 y0 d):=by
 refine ⟨(DQ (fun w _=>j8 m rows a x0 y0 d w)).1,?_⟩
 intro j c b
 obtain ⟨k,i,e,hi,rfl⟩:=F6 c
 obtain ⟨l,f,g,_⟩:=Pa e hi b
 exact ⟨_,BK f hi,g⟩
def LI (R:Nat)(b w:Square):Nat:=if sep w b then z01 R else 0
def Qv (n c:Nat)(b w:Square):Nat:=
 FZ (2*c+3) (AG n c b w) (AG n c b b)
def Tk (n c:Nat)(b w:Square):Nat:=
 let R:=2*c+3
 LI R b w &&& Qv n c b w &&&
 (z01 R ^^^ attack R (AG n c b w) (AG n c b b)) &&& z02 n c b
def K4 (n c:Nat)(b:Square)(a:Bool)(s edge:Nat)(w:Square):Nat:=
 zpb a (8*s) (z01 (2*c+3) ^^^ edge) (Qv n c b w)
def Mx (n c:Nat)(b:Square)(vN:List Square)
 (steps:List (Int×Nat)):vh:=
 let R:=2*c+3
 let vO:=8*(R*R)
 let rep:=A9 vO vN.length
 let rays:=fun rev s e=>BU vO (K4 n c b rev s e) vN
 ⟨R,z01 R*rep,z02 n c b*rep,BU vO (LI R b) vN*bad,
 BU vO (Tk n c b) vN,steps,
 rays false 1 (FQ R 0 0 R),rays true 1 (FQ R (R-1) 0 R),
 rays false R (FU R 0 0 R),rays true R (FU R (R-1) 0 R)⟩
def Gp:List (Int×Int):=
 [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]
def d9 (n c:Nat)(b w:Square):
 Aa ((2*c+3)*(2*c+3)) (Qv n c b w):=
 NC _ _ _ (Ak n c b.x w.x) (Ak n c b.y w.y)
 (Ak n c b.x b.x) (Ak n c b.y b.y)
def Tj (n c:Nat)(b:Square)(a:Bool)(s e:Nat)(w:Square):
 Aa ((2*c+3)*(2*c+3)) (K4 n c b a s e w)∧
 DU ((2*c+3)*(2*c+3)) a s (K4 n c b a s e w):=
 Te a s (d9 n c b w)
def Oa (R:Nat)(b w:Square):Aa (R*R) (LI R b w):=by
 unfold LI
 split
 ·exact DH _
 ·exact M6 _
def VQ (n c:Nat)(b w:Square):
 Aa ((2*c+3)*(2*c+3)) (Tk n c b w):=
 Ea (Ea (Ea (Oa _ _ _) _) _) _
def Xb (n c:Nat)(b:Square)(vN:List Square)
 (steps:List (Int×Nat))
 (d:∀ r ∈ steps,RB ((2*c+3)*(2*c+3)*vN.length) r):
 let R:=2*c+3
 z9 (R*R*vN.length) (BU (8*(R*R)) (LI R b) vN)
  (Mx n c b vN steps):=by
 let R:=2*c+3
 have hm:0<R*R:=Nat.mul_pos (by omega) (by omega)
 have a (rev:Bool) (s e:Nat):=
 Yo (vN:=vN) (fun w _=>Tj n c b rev s e w)
 exact ⟨JR 8 (R*R) vN.length (by decide) hm,rfl,
 (DQ (fun w _=>Oa R b w)).1,
 (Jm vN.length hm (GW n c b)).1,
 (DQ (fun w _=>VQ n c b w)).1,d,
 a false 1 (FQ R 0 0 R),a true 1 (FQ R (R-1) 0 R),
 a false R (FU R 0 0 R),a true R (FU R (R-1) 0 R)⟩
structure z11 (n c:Nat)(b:Square)(vN:List Square)(g:x7):Prop where
 hR:g.R=2*c+3
 hs:g.vO=8*((2*c+3)*(2*c+3))
 hp:g.rep=A9 (8*((2*c+3)*(2*c+3))) vN.length
 hall:g.all=A9 8 ((2*c+3)*(2*c+3)*vN.length)
 hr:Aa ((2*c+3)*(2*c+3)*vN.length) g.reject
 hm:Aa ((2*c+3)*(2*c+3)*vN.length) g.mate
 zK:g.x5<128
 hreply:∀ r ∈ g.xB,r.inputs.length=vN.length∧
 Aa ((2*c+3)*(2*c+3)*vN.length) r.legal∧
 (b.x≤ r.u.x+1∧r.u.x≤b.x+1)∧(b.y≤ r.u.y+1∧r.u.y≤b.y+1)∧
 r.delta=(B3 n r.u:Int)-B3 n b
def Lc (n c:Nat)(b u w:Square):Nat:=
 let R:=2*c+3
 if BT c b w && sep w u then
 z02 n c b &&& (z01 R ^^^ attack R (AG n c b w) (AG n c b u))
 else 0
def Gz (n c:Nat)(b u w:Square):Nat:=
 if BT c b w && sep w u then bit (2*c+3) (AG n c b u) else 0
def Lg (n c:Nat)(b:Square)(vN:List Square)(u:Square):vT:=
 let f:=zp0 n u
 let inputs:=vN.map fun w=>
 if BT c b w && sep w u then some (AO n f w,AO n f u) else none
 ⟨u,BU (8*((2*c+3)*(2*c+3))) (Lc n c b u) vN,
 (B3 n u:Int)-B3 n b,inputs,f.sw,f.fx,f.fy⟩
def RP (n c:Nat)(b w:Square):Nat:=
 let R:=2*c+3
 if BT c b w then bit R (AG n c b w) ||| bit R (AG n c b b) |||
 (z01 R ^^^ z02 n c b) else z01 R
def OM (n c:Nat)(b w:Square):Nat:=
 attack (2*c+3) (AG n c b w) (AG n c b b)
def Je (f:Square→Nat)(us:List Square):Nat:=
 us.foldl (fun acc u=>acc ||| f u) 0
def DB (n c:Nat)(b:Square)(vN:List Square):x7:=
 let R:=2*c+3
 let vO:=8*(R*R)
 let rep:=A9 vO vN.length
 let all:=rep*z01 R
 let us:=zp1 n b
 let e:=Je (fun u=>(Lg n c b vN u).legal) us
 let d:=Je (fun u=>BU vO (Gz n c b u) vN) us
 let a:=BU vO (RP n c b) vN ||| d
 let f:=all ^^^ e
 let check:=BU vO (OM n c b) vN
 ⟨R,vO,rep,all,a ||| (f &&& (all ^^^ check)),
 f &&& check &&& (all ^^^ a),max 4 (48-B3 n b),
 (us.map (Lg n c b vN)).reverse⟩
def KX (n c:Nat)(b u w:Square):
 Aa ((2*c+3)*(2*c+3)) (Lc n c b u w):=by
 unfold Lc
 dsimp only
 split
 ·exact Ea (GW n c b) _
 ·exact M6 _
private def RI (n c:Nat)(b u:Square):
 Aa ((2*c+3)*(2*c+3)) (bit (2*c+3) (AG n c b u)):=
 GO _ _ (Ak n c b.x u.x) (Ak n c b.y u.y)
def Ld (n c:Nat)(b u w:Square):
 Aa ((2*c+3)*(2*c+3)) (Gz n c b u w):=by
 unfold Gz
 split
 ·exact RI _ _ _ _
 ·exact M6 _
def TA (n c:Nat)(b w:Square):
  Aa ((2*c+3)*(2*c+3)) (RP n c b w):=by
 unfold RP
 dsimp only
 split
 ·exact Db (Db (RI _ _ _ _) (RI _ _ _ _))
   (Jg (DH _) (GW n c b))
 ·exact DH _
def Kk {m:Nat}{f:Square→Nat}{us:List Square}
  (h:∀ u ∈ us,Aa m (f u)):
  Aa m (Je f us)∧
  ∀ i,i< m→(AH (Je f us) i=1↔∃ u ∈ us,AH (f u) i=1):=by
 have c (acc:Nat) (ha:Aa m acc):
   let b:=us.foldl (fun a u=>a ||| f u) acc
   Aa m b∧∀ i,i< m→
    (AH b i=1↔AH acc i=1∨∃ u ∈ us,AH (f u) i=1):=by
  induction us generalizing acc with
  | nil=>simp [ha]
  | cons u us ih=>
   obtain ⟨d,g⟩:=List.forall_mem_cons.mp h
   have e:=Db ha d
   obtain ⟨j,k⟩:=ih g _ e
   refine ⟨j,?_⟩
   intro i hi
   rw [List.foldl_cons,k i hi,←Bc e hi,kl,j1,Bc ha hi,
    Bc d hi]
   simp [or_assoc]
 simpa [Je,show ∀ i,AH 0 i=0 by simp [AH]] using c 0 (M6 m)
private def kL {n:Nat}{b u:Square}(h:u ∈ zp1 n b):
 (b.x≤u.x+1∧u.x≤b.x+1)∧(b.y≤u.y+1∧u.y≤b.y+1):=by
 obtain ⟨x,y⟩:=u
 obtain ⟨⟨dx,dy⟩,a,c⟩:=List.mem_filterMap.mp h
 simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
 Option.some.injEq,Square.mk.injEq] at c
 simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at a
 dsimp only
 simp only [or_false] at a
 rcases a with h|h|h|h|h|h|h|h <;> omega
def ON (n c:Nat)(b:Square)(vN:List Square)(u:Square):
 Aa ((2*c+3)*(2*c+3)*vN.length) (Lg n c b vN u).legal:=
 (DQ (vN:=vN) (fun w _=>KX n c b u w)).1
def Jx {n c:Nat}{b:Square}{vN:List Square}{r:vT}:
 r ∈ (DB n c b vN).xB↔
  ∃ u ∈ zp1 n b,Lg n c b vN u=r:=
 List.mem_reverse.trans List.mem_map
def I9 (n c:Nat)(b:Square)(vN:List Square):
  z11 n c b vN (DB n c b vN):=by
 let R:=2*c+3
 let m:=R*R
 let all:=A9 (8*m) vN.length*z01 R
 have e:all=A9 8 (m*vN.length):=by
  unfold all
  rw [jqc]
  exact JR 8 m vN.length (by decide) (Nat.mul_pos (by omega) (by omega))
 have f:Aa (m*vN.length) all:=by rw [e];exact (Bp _).1
 have a:=(Kk (us:=zp1 n b) (fun u _=>ON n c b vN u)).1
 have cap:=(Kk (us:=zp1 n b) (fun u _=>
  (DQ (vN:=vN) (fun w _=>Ld n c b u w)).1)).1
 have inv:=Db (DQ (vN:=vN) (fun w _=>TA n c b w)).1 cap
 have d:=Jg f a
 refine ⟨rfl,rfl,rfl,e,Db inv (Ea d _),
  Ea (Ea d _) _,?_,?_⟩
 ·change max 4 (48-B3 n b)<128
  omega
 ·intro r hr
  obtain ⟨u,g,rfl⟩:=Jx.mp hr
  obtain ⟨h,i⟩:=kL g
  exact ⟨List.length_map _,ON _ _ _ _ _,h,i,rfl⟩
def KY {n c k:Nat}{b s:Square}{vN:List Square}
  (e:k<vN.length)(f:s.x<2*c+3)(g:s.y<2*c+3)
  (h:AH (DB n c b vN).reject
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=0):
  (z02 n c b).testBit (8*ix (2*c+3) s)=true∧s≠AG n c b vN[k]:=by
 let R:=2*c+3
 let i:=ix R s
 have hi:i<R*R:=BK f g
 have d:AH (BU (8*(R*R)) (RP n c b) vN) (R*R*k+i)≤0:=by
  rw [←h]
  simp only [DB,GC]
  exact jp Nat.left_le_or Nat.left_le_or
 have j:=(DQ (vN:=vN) (fun w _=>TA n c b w)).2 k i e hi
 rw [j] at d
 have a:(RP n c b vN[k]).testBit (8*i)≠true:=by
  rw [ne_eq,Bc (TA n c b vN[k]) hi]
  omega
 have hall:(z01 R).testBit (8*i)=true:=
  (Eb (by decide:0<AN)).mpr ⟨i,hi,jqc _ _⟩
 unfold RP at a
 dsimp only at a
 split at a
 ·rw [kl,kl,Nat.testBit_xor,hall] at a
  constructor
  ·change (z02 n c b).testBit (8*i)=true
   cases hbit:(z02 n c b).testBit (8*i) with
   | false=>simp [hbit] at a
   | true=>rfl
  ·intro eq
   have l:(bit R (AG n c b vN[k])).testBit (8*i)=true:=by
    rw [←eq]
    simp [i,bit,AN,km]
   exact a ((j1 _ _).mpr (.inl ((j1 _ _).mpr (.inl l))))
 ·exact j2 (a hall)
def JE (n c:Nat)(b:Square)(vN:List Square)(d:KJ)
 (a:vT→Nat):Prop:=
 let M:=(2*c+3)*(2*c+3)
 ∀ u ∈ zp1 n b,
 let f:=zp0 n u
 let raw:=a (Lg n c b vN u)
 EI (M*vN.length) raw∧∀ k,(hk:k<vN.length)→ ∀ j,j<M→
  let q:=AH raw (M*k+j)
  let p:=AH (d (AO n f vN[k]) (AO n f u)) j
  5≤q→q≤118→5≤p∧p≤q
def Lx (n c:Nat)(b:Square)(vN:List Square){d:KJ}{a:vT→Nat}
 (e:JE n c b vN d a):
 let g:=DB n c b vN
 ∀ r ∈ g.xB,SO n c vN.length b g a r:=by
 have h:=I9 n c b vN
 dsimp only
 intro r hr
 obtain ⟨m,f,i,j,k⟩:=h.hreply r hr
 refine ⟨f,i,j,k,?_⟩
 obtain ⟨u,l,rfl⟩:=Jx.mp hr
 exact (XG (zp0 n u) (show 0<2*c+3 by omega) (e u l).1).1
def Lh (n c:Nat)(b:Square)(vN:List Square){f:KJ}{a:vT→Nat}
  (j:JE n c b vN f a):
  let R:=2*c+3
  let g:=DB n c b vN
  let e:=Fn n c b g a
  Ao (R*R*vN.length) e∧
  ∀ i,i<R*R*vN.length→ ∀ t,t≤118→AH e i≤t→
   AH g.reject i=0∧(AH g.mate i=1→ g.x5≤t):=by
 have h:=I9 n c b vN
 have d:=Lx n c b vN j
 obtain ⟨k,l⟩:=Ql h.hall h.hr h.hm h.zK
  (fun r hr=>(PS h.hall h.hp (d r hr)).1)
 refine ⟨k,?_⟩
 intro i hi t m hp
 obtain ⟨p,hm,_⟩:=l i hi t m hp
 exact ⟨p,hm⟩
private def bY {n:Nat}{b u:Square}(h:u ∈ zp1 n b):
 u.x<n∧u.y<n:=by
 obtain ⟨x,y⟩:=u
 obtain ⟨⟨dx,dy⟩,_,a⟩:=List.mem_filterMap.mp h
 simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
 Option.some.injEq,Square.mk.injEq] at a
 dsimp only
 omega
def TB {n c k t:Nat}{b q u:Square}{vN:List Square}{C:KJ}{a:vT→Nat}
  (B:JE n c b vN C a)(hn:2≤n)(z:k<vN.length)
  (l:q.x<n)(m:q.y<n)(F:t≤118)
  (e:AH (Fn n c b (DB n c b vN) a)
   (Dw n c k b q)≤t)
  (A:u ∈ zp1 n b)
  (G:(Lc n c b u vN[k]).testBit (8*ix (2*c+3) (AG n c b q))=true):
  let f:=zp0 n u
  let v:=AO n f u
  let p:=AH (C (AO n f vN[k]) v)
   (ix (2*c+3) (AG n c v (AO n f q)))
  5≤p∧p≤118∧B3 n u+p≤B3 n b+t:=by
 let R:=2*c+3
 let g:=DB n c b vN
 let r:=Lg n c b vN u
 let i:=ix R (AG n c b q)
 have hi:i<R*R:=BK (Ak n c b.x q.x) (Ak n c b.y q.y)
 have h:=I9 n c b vN
 have hr:r ∈ g.xB:=Jx.mpr ⟨u,A,rfl⟩
 have H:=(DQ (vN:=vN) (fun w _=>KX n c b u w)).2 k i z hi
 have J:AH r.legal (R*R*k+i)=1:=
  H.trans ((Bc (KX n c b u vN[k]) hi).mp G)
 have j:=Lx n c b vN B
 have K:=(XI h.hall h.hp h.hr h.hm h.zK j).2
  k q t z l m F e
 have d:=K.2.2 r hr J
 obtain ⟨L,M⟩:=bY A
 let s:=AG n c u q
 let f:=zp0 n u
 have D:s.x<R:=Ak n c u.x q.x
 have E:s.y<R:=Ak n c u.y q.y
 have N:=(XG f (show 0<R by unfold R;omega) (B u A).1).2 k s.x s.y z D E
 obtain ⟨O,P⟩:=jY f D E
 have hp:AH (Ie g a r) (Dw n c k r.u q)=
   AH (a r) (R*R*k+ix R (AO R f s)):=N
 dsimp only at d
 rw [hp] at d
 obtain ⟨lo,le⟩:=(B u A).2 k z _ (BK O P) d.1 d.2.1
 dsimp only [s,R] at lo le d
 rw [LY n c f u q hn L M l m] at lo le d
 exact ⟨lo,jp le d.2.1,jp (Nat.add_le_add_left le _) d.2.2⟩
def Gq (n:Nat):Nat:=(1<<< n)-1
def W9 (w r m x:Nat):Nat:=
 AQ x fun x=>
 AQ (Gq w*A9 (w*r) m) fun low=>
 (jqd r).foldl (fun a i=>a ||| (((x >>> (i*w)) &&& low)<<<((r-1-i)*w))) 0
private def szM (w r i:Nat):Int×Nat:=
 let d:Int:=(i:Int)- (↑(r-1:Nat))
 let dx:=(-d).toNat
 let dy:=d.toNat
 let a:=Gq w*A9 ((r+1)*w) (r-(dx+dy))
 (d*((r-1)*w:Nat),a<<<((dx*r+dy)*w))
def MZ (w r x:Nat):Nat:=
 AQ x fun x=>(jqd (2*r-1)).foldl (fun a i=>
 let m:=szM w r i
 a|||EO m.1 (x&&&m.2)) 0
set_option maxHeartbeats 0 in
private def MZb:List (Int×Nat):=eval% (jqd 33).map (szM 3528 17)
set_option maxHeartbeats 0 in
private def MZok:MZb=(jqd 33).map (szM 3528 17):=by decide+kernel
private def MZf (x:Nat):Nat:=
 AQ x fun x=>MZb.foldl (fun a m=>a|||EO m.1 (x&&&m.2)) 0
private def MZe (x:Nat):MZf x=MZ 3528 17 x:=by
 simp only [MZf,MZ,Bd,MZok,List.foldl_map]
def OU (sw fx fy:Bool)(raw:Nat):Nat:=
 let a:=if sw then MZf raw else raw
 let b:=if fx then W9 (3528*17) 17 1 a else a
 if fy then W9 3528 17 17 b else b
def Qk (b u:Square)(x:Nat):Nat:=
 let dx:=(u.x:Int)-b.x
 let dy:=(u.y:Int)-b.y
 let c:=dx*17+dy
 let all:=Gq (3528*289)
 let a:=Gq 3528*A9 (3528*17) 17
 let d:=if dy=0 then all else all ^^^ (if dy<0 then a<<<(3528*16) else a)
 EO (c*3528) x &&& d
def BL (x y j:Nat):=441*(17*x+y)+j
private def Oc (a t:Nat):
  (MZ 3528 17 a).testBit t=true↔
   ∃ x y s,x<17∧y<17∧s<3528∧t=(x*17+y)*3528+s∧
    a.testBit ((y*17+x)*3528+s)=true:=by
 simp only [MZ,szM,Bd,Gq]
 rw [Zp]
 simp only [Ny,kh,km,jqb,decide_eq_true_eq,
  XR _ _ (by decide:0<3528) (by decide:3528≤(17+1)*3528)]
 constructor
 ·rintro ⟨i,hi,u,he,h,hle,k,hk,s,hs,eu⟩
  let d:Int:=(i:Int)-16
  refine ⟨d.toNat+k,(-d).toNat+k,s,by unfold d;omega,by unfold d;omega,hs,
   by unfold d;omega,?_⟩
  rwa [show u=(((-d).toNat+k)*17+(d.toNat+k))*3528+s by unfold d;omega] at h
 ·rintro ⟨x,y,s,hx,hy,hs,rfl,h⟩
  refine ⟨16+x-y,by omega,(y*17+x)*3528+s,by omega,h,by omega,
   min x y,by omega,s,hs,by omega⟩
def Xz {raw:Nat}(f:Frame)(h:raw<2^(3528*289)):
  let v:=OU f.sw f.fx f.fy raw
  v<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   let p:=AO 17 f ⟨x,y⟩
   AH v (BL x y j)=AH raw (BL p.x p.y j):=by
 let a:=if f.sw then MZ 3528 17 raw else raw
 let b:=if f.fx then zp2 (8*(441*17)) 17 1 a else a
 let c:=if f.fy then zp2 (8*441) 17 17 b else b
 have i:a<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   AH a (BL x y j)=AH raw
    (if f.sw then BL y x j else BL x y j):=by
  unfold a;split
  ·constructor
   ·apply jy
    intro t l
    apply Bool.eq_false_iff.mpr
    rw [Ne,Oc]
    rintro ⟨x,y,s,hx,hy,hs,he,_⟩;omega
   ·intro x y j hx hy hj
    apply Mc
    intro t l
    apply Bool.eq_iff_iff.mpr
    rw [Oc]
    unfold BL
    constructor
    ·rintro ⟨u,v,s,hu,hv,hs,he,hb⟩
     rwa [show (v*17+u)*3528+s=8*(441*(17*y+x)+j)+t by omega] at hb
    ·intro m
     exact ⟨x,y,8*j+t,hx,hy,by omega,by omega,by rwa [show (y*17+x)*3528+(8*j+t)=
      8*(441*(17*y+x)+j)+t by omega]⟩
  ·exact ⟨h,fun _ _ _ _ _ _=>rfl⟩
 have hb:b<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   AH b (BL x y j)=AH a
    (BL (if f.fx then 16-x else x) y j):=by
  unfold b;split
  ·obtain ⟨d,g⟩:=Nr 1 a (by decide:0<441*17) (by decide:0<17)
   rw [show 8*(441*17*17*1)=3528*289 by decide] at d
   refine ⟨d,?_⟩
   intro x y j hx hy hj
   have he:=g 0 x (441*y+j) (by decide) hx (by omega)
   have e (p:Nat):zpd (441*17) 17 0 p (441*y+j)=BL p y j:=by
    unfold zpd BL;omega
   rwa [e,e] at he
  ·exact ⟨i.1,fun _ _ _ _ _ _=>rfl⟩
 have k:c<2^(3528*289)∧∀ x y j,x<17→y<17→j<441→
   AH c (BL x y j)=AH b
    (BL x (if f.fy then 16-y else y) j):=by
  unfold c;split
  ·obtain ⟨d,g⟩:=Nr 17 b (by decide:0<441) (by decide:0<17)
   rw [show 8*(441*17*17)=3528*289 by decide] at d
   refine ⟨d,?_⟩
   intro x y j hx hy hj
   have he:=g x y j hx hy hj
   have e (p:Nat):zpd 441 17 x p j=BL x p j:=by
    unfold zpd BL;omega
   rwa [e,e] at he
  ·exact ⟨hb.1,fun _ _ _ _ _ _=>rfl⟩
 have eq:OU f.sw f.fx f.fy raw=c:=by
  simp only [OU,MZe,W9,Gq,Bd,c,b,a,zp2]
 rw [eq]
 refine ⟨k.1,?_⟩
 intro x y j hx hy hj
 rw [k.2 x y j hx hy hj,hb.2 _ _ _ hx (by split <;> omega) hj,
  i.2 _ _ _ (by split <;> omega) (by split <;> omega) hj]
 simp only [AO,z0g]
 split <;> rfl
private def nO (i j:Nat)(hi:i<17):
 ((Gq 3528*A9 (3528*17) 17)<<<(3528*i)).testBit j=true↔
  ∃ x s,x<17∧s<3528∧j=3528*(17*x+i)+s:=by
 rw [km,jqb,decide_eq_true_eq,Gq,
 XR _ _ (by decide) (by decide)]
 constructor
 ·rintro ⟨_,x,hx,s,hs,h⟩;exact ⟨x,s,hx,hs,by omega⟩
 ·rintro ⟨x,s,hx,hs,h⟩;exact ⟨by omega,x,hx,s,hs,by omega⟩
private def V8 {x y j t i:Nat}(a:x<17)(b:y<17)
 (c:j<441)(d:t<8)(hi:i<17):
 ((Gq 3528*A9 (3528*17) 17)<<<(3528*i)).testBit
  (8*BL x y j+t)=decide (y=i):=by
 apply Bool.eq_iff_iff.mpr
 rw [nO _ _ hi,decide_eq_true_eq]
 unfold BL
 constructor
 ·rintro ⟨p,s,hp,hs,e⟩;omega
 ·intro e;exact ⟨x,8*j+t,a,by omega,by omega⟩
def IL (b w:Square):
 BT 9 b w=true↔b.x≤ w.x+8∧w.x≤b.x+8∧b.y≤ w.y+8∧w.y≤b.y+8:=by
 rw [BT,decide_eq_true_eq]
 omega
private def aD {n a i:Nat}(b:a<2^n)(hi:n≤ i):
 a.testBit i≠true:=by
 rw [ki (jx b (kc (by decide) hi))]
 decide
def Ym (b u w:Square){a j:Nat}
  (z:b.y≤u.y+1∧u.y≤b.y+1)(r:BT 9 b w=true)
  (s:a<2^(3528*289))(g:j<441):
  AH (Qk b u a) (BL (w.x+8-b.x) (w.y+8-b.y) j)=
   if BT 9 u w then AH a (BL (w.x+8-u.x) (w.y+8-u.y) j) else 0:=by
 let x:=w.x+8-b.x
 let y:=w.y+8-b.y
 simp only [IL] at r ⊢
 have l:x<17:=by unfold x;omega
 have c:y<17:=by unfold y;omega
 have d (p:Prop) [Decidable p] (i:Nat):
   (if p then AH a i else 0)=AH (if p then a else 0) i:=by split <;> simp [AH]
 rw [d]
 apply Mc
 intro t m
 let k:=8*BL x y j+t
 have hi:k<3528*289:=by unfold k BL;omega
 have n:(Gq (3528*289)).testBit k=true:=by
  simp only [Gq,jqa,ka,kn,
   decide_eq_true_eq,hi]
 have q:=V8 l c g m (by decide:0<17)
 rw [Nat.mul_zero,Nat.shiftLeft_zero] at q
 have v:=V8 l c g m (by decide:16<17)
 rw [Qk,kh]
 have f:(if (u.y:Int)-b.y=0 then Gq (3528*289) else
   Gq (3528*289) ^^^ (if (u.y:Int)-b.y<0 then
    (Gq 3528*A9 (3528*17) 17)<<<(3528*16) else
    Gq 3528*A9 (3528*17) 17)).testBit k=
    decide (u.y≤ w.y+8∧w.y≤u.y+8):=by
  dsimp only [k] at*
  split
  ·rw [n,eq_comm,decide_eq_true_eq];unfold y at*;omega
  rw [Nat.testBit_xor,n]
  split
  ·rw [v];by_cases e:y=16
   ·simp [e,show ¬(u.y≤ w.y+8∧w.y≤u.y+8) by unfold y at*;omega]
   ·simp [e,show u.y≤ w.y+8∧w.y≤u.y+8 by unfold y at*;omega]
  ·rw [q];by_cases e:y=0
   ·simp [e,show ¬(u.y≤ w.y+8∧w.y≤u.y+8) by unfold y at*;omega]
   ·simp [e,show u.y≤ w.y+8∧w.y≤u.y+8 by unfold y at*;omega]
 rw [f]
 apply Bool.eq_iff_iff.mpr
 rw [jqb,decide_eq_true_eq,Ny]
 dsimp only [k,x,y,BL]
 split
 ·constructor
  ·rintro ⟨⟨i,he,hh⟩,_⟩
   rwa [show i=8*(441*(17*(w.x+8-u.x)+(w.y+8-u.y))+j)+t by omega] at hh
  ·intro h;refine ⟨⟨_,?_,h⟩,by omega⟩;omega
 ·simp only [Nat.zero_testBit,j0,iff_false]
  rintro ⟨⟨i,he,hh⟩,c⟩
  exact aD s (by omega) hh
def Lz (n c:Nat)(b w:Square)(i:Nat)(u:Square)(j:Nat):Prop:=
 let R:=2*c+3
 (j=i∧∃ d ∈ Gp,(u.x:Int)=w.x+d.1∧(u.y:Int)=w.y+d.2)∨
 (u=w∧
 (LQ false 1 (K4 n c b false 1 (FQ R 0 0 R) w) i j∨
  LQ true 1 (K4 n c b true 1 (FQ R (R-1) 0 R) w) i j∨
  LQ false R (K4 n c b false R (FU R 0 0 R) w) i j∨
  LQ true R (K4 n c b true R (FU R (R-1) 0 R) w) i j))
def Xc {n c rows a x0 y0 k i t:Nat}{b:Square}
  {steps:List (Int×Nat)}
  (u:∀ r ∈ steps,∃ d ∈ Gp,r=JT ((2*c+3)*(2*c+3)) rows a x0 y0 d)
  (j:k<(D6 rows a x0 y0).length)(hi:i<(2*c+3)*(2*c+3))
  (h:xg (Mx n c b (D6 rows a x0 y0) steps)
   ((2*c+3)*(2*c+3)*k+i) t):
  let vN:=D6 rows a x0 y0
  let m:=(2*c+3)*(2*c+3)
  ∃ l v,∃ hl:l<vN.length,v< m∧t=m*l+v∧Lz n c b vN[k] i vN[l] v:=by
 let vN:=D6 rows a x0 y0
 let R:=2*c+3
 let m:=R*R
 have rook (rev:Bool) (s e:Nat)
   (f:∀ v,LQ rev s (K4 n c b rev s e vN[k]) i v→
    Lz n c b vN[k] i vN[k] v)
   (hw:LQ rev s (BU (8*m) (K4 n c b rev s e) vN) (m*k+i) t):
   ∃ l v,∃ hl:l<vN.length,v< m∧t=m*l+v∧Lz n c b vN[k] i vN[l] v:=by
  obtain ⟨p,hp,g⟩:=hw
  obtain ⟨v,x,y,q⟩:=dH (fun w _=>Tj n c b rev s e w) j hi g
  exact ⟨k,v,j,x,y,f v ⟨p,hp,q⟩⟩
 cases h with
 | king r hr hm=>
  obtain ⟨d,z,rfl⟩:=u r hr
  obtain ⟨l,hl,e,A,B⟩:=Pa j hi hm.1
  have C:t=m*l+i:=by
   have D:=hm.2
   change t=(2*c+3)*(2*c+3)*l+i
   omega
  exact ⟨l,i,hl,hi,C,.inl ⟨rfl,d,z,A,B⟩⟩
 | y0 hw=>exact rook false 1 (FQ R 0 0 R) (fun _ h=> .inr ⟨rfl,.inl h⟩) hw
 | y1 hw=>exact rook true 1 (FQ R (R-1) 0 R) (fun _ h=> .inr ⟨rfl,.inr (.inl h)⟩) hw
 | x0 hw=>exact rook false R (FU R 0 0 R) (fun _ h=> .inr ⟨rfl,.inr (.inr (.inl h))⟩) hw
 | x1 hw=>
  exact rook true R (FU R (R-1) 0 R)
   (fun _ h=> .inr ⟨rfl,.inr (.inr (.inr h))⟩) hw
def O7 (n c:Nat)(b:Square)(vN:List Square)(g:vh):Prop:=
 let m:=(2*c+3)*(2*c+3)
 ∀ post,Ao (m*vN.length) post→
 EI (m*vN.length) (En g post)∧
 ∀ k i t,(hk:k<vN.length)→i< m→t≤118→
  (z02 n c b).testBit (8*i)=true→
  AH (En g post) (m*k+i)≤t→
  ∃ l v,∃ hl:l<vN.length,v< m∧sep vN[l] b=true∧
  AH post (m*l+v)+1≤t∧Lz n c b vN[k] i vN[l] v
end Bn.Aw
namespace OMA.Bq
open OMA.S_oeis_a225552
def Clear (a:ℤ→Prop)(lo hi:ℤ):Prop:=
 lo<hi∧∀ z,lo<z→z<hi→ ¬ a z
private def Wf (c:ℤ→Prop)(a b:ℤ):
  Clear c a b↔∃ k:ℕ,1≤k∧b=a+k∧
   ∀ j:ℕ,1≤j→j<k→ ¬ c (a+j):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨(b-a).toNat,by omega,by omega,?_⟩
  intro j f d
  exact hc _ (by omega) (by omega)
 ·rintro ⟨k,hk,rfl,hc⟩
  refine ⟨by omega,?_⟩
  intro z g i
  have e:z=a+((z-a).toNat:ℤ):=by omega
  rw [e]
  exact hc _ (by omega) (by omega)
private def Wd (c:ℤ→Prop)(a b:ℤ):
  Clear c b a↔∃ k:ℕ,1≤k∧b=a-k∧
   ∀ j:ℕ,1≤j→j<k→ ¬ c (a-j):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨(a-b).toNat,by omega,by omega,?_⟩
  intro j f d
  exact hc _ (by omega) (by omega)
 ·rintro ⟨k,hk,rfl,hc⟩
  refine ⟨by omega,?_⟩
  intro z g i
  have e:z=a-((a-z).toNat:ℤ):=by omega
  rw [e]
  exact hc _ (by omega) (by omega)
def Ek (a:ℤ×ℤ→Prop)(q s:ℤ×ℤ):Prop:=
 (q.2=s.2∧(Clear (fun x=>a (x,q.2)) q.1 s.1∨
 Clear (fun x=>a (x,q.2)) s.1 q.1))∨
 (q.1=s.1∧(Clear (fun y=>a (q.1,y)) q.2 s.2∨
 Clear (fun y=>a (q.1,y)) s.2 q.2))
def Dh (e:ℤ×ℤ→Prop)(q s:ℤ×ℤ):
  Slide e q s↔Ek e q s:=by
 constructor
 ·rintro ⟨d,hd,k,hk,heq,y6⟩
  simp only [dirs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with (rfl | rfl | rfl | rfl)
  ·have h:s.2=q.2:=by simpa using congrArg kv heq
   have hs:s.1=q.1+(k:ℤ):=by simpa using congrArg ku heq
   refine kr ⟨h.symm,kr ((Wf _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa using y6 j b a
  ·have h:s.2=q.2:=by simpa using congrArg kv heq
   have hs:s.1=q.1-(k:ℤ):=by simpa [sub_eq_add_neg] using congrArg ku heq
   refine kr ⟨h.symm,ks ((Wd _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa [sub_eq_add_neg] using y6 j b a
  ·have h:s.1=q.1:=by simpa using congrArg ku heq
   have hs:s.2=q.2+(k:ℤ):=by simpa using congrArg kv heq
   refine ks ⟨h.symm,kr ((Wf _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa using y6 j b a
  ·have h:s.1=q.1:=by simpa using congrArg ku heq
   have hs:s.2=q.2-(k:ℤ):=by simpa [sub_eq_add_neg] using congrArg kv heq
   refine ks ⟨h.symm,ks ((Wd _ _ _).mpr ⟨k,hk,hs,?_⟩)⟩
   intro j b a
   simpa [sub_eq_add_neg] using y6 j b a
 ·intro h
  rcases h with ⟨hy,hp | hn⟩ | ⟨hx,hp | hn⟩
  ·obtain ⟨k,hk,hs,c⟩:=(Wf _ _ _).mp hp
   refine ⟨(1,0),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa using hs) (by simpa using hy.symm)
   ·intro j b a
    simpa using c j b a
  ·obtain ⟨k,hk,hs,c⟩:=(Wd _ _ _).mp hn
   refine ⟨(-1,0),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa [sub_eq_add_neg] using hs) (by simpa using hy.symm)
   ·intro j b a
    simpa [sub_eq_add_neg] using c j b a
  ·obtain ⟨k,hk,hs,c⟩:=(Wf _ _ _).mp hp
   refine ⟨(0,1),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa using hx.symm) (by simpa using hs)
   ·intro j b a
    simpa using c j b a
  ·obtain ⟨k,hk,hs,c⟩:=(Wd _ _ _).mp hn
   refine ⟨(0,-1),by simp [dirs],k,hk,?_,?_⟩
   ·exact kt (by simpa using hx.symm) (by simpa [sub_eq_add_neg] using hs)
   ·intro j b a
    simpa [sub_eq_add_neg] using c j b a
def Ol (a q b:ℤ×ℤ):
 Attacked a q b↔Ek (fun s=>s=a) q b:=
 by
 unfold Attacked Reach
 exact Dh _ _ _
private def QF (w:ℤ×ℤ)(a lo hi:ℤ):
  Clear (fun x=>(x,a)=w) lo hi↔
   lo<hi∧¬ (w.2=a∧lo< w.1∧w.1<hi):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨h,?_⟩
  rintro ⟨he,hl,hh⟩
  exact hc w.1 hl hh (kt rfl he.symm)
 ·rintro ⟨h,hc⟩
  refine ⟨h,fun x hl hh he=>hc ⟨?_,?_,?_⟩⟩
  ·exact (congrArg kv he).symm
  ·simpa only [← congrArg ku he] using hl
  ·simpa only [← congrArg ku he] using hh
private def Sh (w:ℤ×ℤ)(a lo hi:ℤ):
  Clear (fun y=>(a,y)=w) lo hi↔
   lo<hi∧¬ (w.1=a∧lo< w.2∧w.2<hi):=by
 constructor
 ·rintro ⟨h,hc⟩
  refine ⟨h,?_⟩
  rintro ⟨he,hl,hh⟩
  exact hc w.2 hl hh (kt he.symm rfl)
 ·rintro ⟨h,hc⟩
  refine ⟨h,fun y hl hh he=>hc ⟨?_,?_,?_⟩⟩
  ·exact (congrArg ku he).symm
  ·simpa only [← congrArg kv he] using hl
  ·simpa only [← congrArg kv he] using hh
def Rays (n:ℕ)(w b q:ℕ×ℕ):Prop:=
 let a:=if w.2=b.2∧w.1<b.1 then w.1+1 else 0
 let c:=if w.2=b.2∧b.1< w.1 then w.1 else n
 let d:=if w.1=b.1∧w.2<b.2 then w.2+1 else 0
 let e:=if w.1=b.1∧b.2< w.2 then w.2 else n
 (q.2=b.2∧((a≤q.1∧q.1<b.1)∨(b.1<q.1∧q.1<c)))∨
 (q.1=b.1∧((d≤q.2∧q.2<b.2)∨(b.2<q.2∧q.2<e)))
private def Lk (n:ℕ)(b c d:ℕ)(a:Prop) [Decidable a]
  (hr:d<n) (hne:a→d≠b):
  ((if a∧b<c then b+1 else 0)≤d∧d<c)∨
   (c<d∧d<(if a∧c< b then b else n))↔
  (d<c∧¬ (a∧d< b∧b<c))∨
   (c<d∧¬ (a∧c< b∧b<d)):=by
 by_cases e:a
 ·have f:=hne e
  by_cases h:b<c <;> by_cases h':c< b <;>
   simp [e,h,h'] <;> omega
 ·simp [e,hr]
def Xi (n:ℕ)(w b q:ℕ×ℕ)
  (d:q.1<n)(e:q.2<n)(c:q≠w):
  Rays n w b q↔
   Attacked ((w.1:ℤ),(w.2:ℤ)) ((q.1:ℤ),(q.2:ℤ)) ((b.1:ℤ),(b.2:ℤ)):=by
 unfold Rays
 rw [Ol]
 unfold Ek
 simp only [QF,Sh,Int.ofNat_lt,Int.ofNat_inj]
 apply or_congr
 ·constructor
  ·rintro ⟨h,hcases⟩
   refine ⟨h,?_⟩
   have a (hs:w.2=b.2):q.1≠w.1:=
    fun he=>c (kt he (h.trans hs.symm))
   simpa [h] using (Lk n w.1 b.1 q.1 (w.2=b.2) d a).mp hcases
  ·rintro ⟨h,hcases⟩
   refine ⟨h,(Lk n w.1 b.1 q.1 (w.2=b.2) d ?_).mpr ?_⟩
   ·intro hs he
    exact c (kt he (h.trans hs.symm))
   ·simpa [h] using hcases
 ·constructor
  ·rintro ⟨h,hcases⟩
   refine ⟨h,?_⟩
   have a (hs:w.1=b.1):q.2≠w.2:=
    fun he=>c (kt (h.trans hs.symm) he)
   simpa [h] using (Lk n w.2 b.2 q.2 (w.1=b.1) e a).mp hcases
  ·rintro ⟨h,hcases⟩
   refine ⟨h,(Lk n w.2 b.2 q.2 (w.1=b.1) e ?_).mpr ?_⟩
   ·intro hs he
    exact c (kt (h.trans hs.symm) he)
   ·simpa [h] using hcases
def DA (w q b:ℤ×ℤ):
 Attacked w q b↔
 (q.2=b.2∧
  ((q.1<b.1∧¬ (w.2=q.2∧q.1< w.1∧w.1<b.1))∨
  (b.1<q.1∧¬ (w.2=q.2∧b.1< w.1∧w.1<q.1))))∨
 (q.1=b.1∧
  ((q.2<b.2∧¬ (w.1=q.1∧q.2< w.2∧w.2<b.2))∨
  (b.2<q.2∧¬ (w.1=q.1∧b.2< w.2∧w.2<q.2)))):=by
 rw [Ol]
 simp only [Ek,QF,Sh]
abbrev Point:=ℤ×ℤ
structure z06 (n:ℕ) where
 move:Point→Point
 inv:∀ p,move (move p)=p
 board:∀ p,OnBoard n (move p)↔OnBoard n p
 king:∀ a b,KAdj (move a) (move b)↔KAdj a b
 rays:∀ (blk:Point→Prop) (a b:Point),
 Ek blk (move a) (move b)↔Ek (fun p=>blk (move p)) a b
namespace z06
def inj {n:ℕ}(f:z06 n){x y:Point}:
  f.move x=f.move y↔x=y:=by
 constructor
 ·intro h
  have a:=congrArg f.move h
  simpa only [f.inv] using a
 ·exact congrArg f.move
def ne {n:ℕ}(f:z06 n){x y:Point}:
 f.move x≠f.move y↔x≠y:=not_congr f.inj
def rook {n:ℕ}(f:z06 n)(c:Point→Prop)(a b:Point):
 Reach c (f.move a) (f.move b)↔Reach (fun p=>c (f.move p)) a b:=by
 unfold Reach
 rw [Dh,Dh]
 exact f.rays c a b
def check {n:ℕ}(f:z06 n)(w q b:Point):
 Attacked (f.move w) (f.move q) (f.move b)↔Attacked w q b:=by
 unfold Attacked
 rw [f.rook]
 simp only [f.inj]
def white {n:ℕ}(f:z06 n)(w q b a q':Point):
 WMove n (f.move w) (f.move q) (f.move b) (f.move a) (f.move q')↔
  WMove n w q b a q':=by
 unfold WMove
 rw [f.rook]
 simp only [f.inj,f.ne,f.board,f.king]
def black {n:ℕ}(f:z06 n)(w q b b':Point):
 BMove n (f.move w) (f.move q) (f.move b) (f.move b')↔
  BMove n w q b b':=by
 unfold BMove
 simp only [f.inj,f.ne,f.board,f.king,f.check]
private def pZ {n:ℕ}(f:z06 n)(k:ℕ)(w q b:Point):
  Win n k w q b→Win n k (f.move w) (f.move q) (f.move b):=by
 induction k generalizing w q b with
 | zero=>exact j2
 | succ k ih=>
  rintro ⟨w',q',hm,hns,hall⟩
  refine ⟨f.move w',f.move q',(f.white _ _ _ _ _).mpr hm,?_,?_⟩
  ·rcases hns with h | ⟨b',h⟩
   ·exact kr ((f.check _ _ _).mpr h)
   ·exact ks ⟨f.move b',(f.black _ _ _ _).mpr h⟩
  ·intro b' c
   have a:BMove n w' q' b (f.move b'):=
    (f.black _ _ _ _).mp (by simpa only [f.inv] using c)
   obtain ⟨d,e⟩:=hall _ a
   refine ⟨?_,?_⟩
   ·intro h
    exact d (by rw [h,f.inv])
   ·simpa only [f.inv] using ih w' q' (f.move b') e
def win {n:ℕ}(f:z06 n)(k:ℕ)(w q b:Point):
 Win n k (f.move w) (f.move q) (f.move b)↔Win n k w q b:=
 ⟨fun h=>by simpa only [f.inv] using f.pZ k _ _ _ h,f.pZ k _ _ _⟩
end z06
def swap (p:Point):Point:=(p.2,p.1)
def xZ (m:ℤ)(p:Point):Point:=(m-p.1,p.2)
def Nz (n:ℕ):z06 n where
 move:=swap
 inv:=fun _=>rfl
 board:=by intro p;simp [OnBoard,swap];tauto
 king:=by
  rintro ⟨ax,ay⟩ ⟨bx,byy⟩
  simp [KAdj,swap,Prod.mk.injEq]
  tauto
 rays:=by intro blk a b;unfold Ek swap;tauto
private def ZE (c:ℤ→Prop)(m a b:ℤ):
  Clear c (m-b) (m-a)↔Clear (fun z=>c (m-z)) a b:=by
 constructor
 ·rintro ⟨h,hc⟩
  exact ⟨by omega,fun z hl hr=>hc _ (by omega) (by omega)⟩
 ·rintro ⟨h,hc⟩
  refine ⟨by omega,fun z hl hr=> ?_⟩
  have d:=hc (m-z) (by omega) (by omega)
  simpa only [show m-(m-z)=z by omega] using d
private def qA (m:ℤ)(c:Point→Prop)(a b:Point):
 Ek c (xZ m a) (xZ m b)↔
  Ek (fun p=>c (xZ m p)) a b:=by
 have h:m-a.1=m-b.1↔a.1=b.1:=by omega
 unfold Ek xZ
 rw [ZE,ZE,h]
 tauto
def OJ (n:ℕ):z06 n where
 move:=xZ ((n:ℤ)-1)
 inv:=by intro p;apply kt <;> simp [xZ]
 board:=by
  intro p
  unfold OnBoard xZ
  dsimp
  omega
 king:=by
  intro a b
  have h:((n:ℤ)-1-a.1)-((n:ℤ)-1-b.1)=b.1-a.1:=by omega
  have d:((n:ℤ)-1-a.1=(n:ℤ)-1-b.1)↔a.1=b.1:=by omega
  have hn:xZ ((n:ℤ)-1) a≠xZ ((n:ℤ)-1) b↔a≠b:=by
   constructor
   ·intro c e
    exact c (congrArg _ e)
   ·intro c e
    apply c
    exact kt (d.mp (congrArg ku e)) (by simpa [xZ] using congrArg (fun p:Point=>p.2) e)
  unfold KAdj
  rw [hn]
  simp only [xZ,h,abs_sub_comm b.1 a.1]
 rays:=qA _
def qg (n k:ℕ)(w q b:Point):
 Win n k (swap (xZ ((n:ℤ)-1) (swap w)))
  (swap (xZ ((n:ℤ)-1) (swap q))) (swap (xZ ((n:ℤ)-1) (swap b)))↔
  Win n k w q b:=
 ((Nz n).win _ _ _ _).trans
 (((OJ n).win _ _ _ _).trans ((Nz n).win _ _ _ _))
end OMA.Bq
namespace Bn.D9
def clip (c u:Int):Int:=max (-c) (min c u)
def Oz (c u:Int)(a:-c≤ u)(b:u≤ c):
 clip c u=u:=by
 simp [clip,Int.min_eq_right b,Int.max_eq_right a]
def Iv (c u:Int)(b:0≤ c)(a:c≤ u):
 clip c u=c:=by
 simp [clip,Int.min_eq_left a,Int.max_eq_right (by omega:-c≤ c)]
def Ju (c u:Int)(b:0≤ c)(a:u≤ -c):
 clip c u=-c:=by
 simp [clip,Int.min_eq_right (by omega:u≤ c),Int.max_eq_left a]
def qw (c u:Int)(a:0≤ c):
  clip c (-u)=-clip c u:=by
 by_cases h:c≤ u
 ·rw [Iv c u a h,Ju c (-u) a (by omega)]
 ·by_cases b:u≤ -c
  ·rw [Ju c u a b,Iv c (-u) a (by omega)]
   omega
  ·rw [Oz c u (by omega) (by omega),
     Oz c (-u) (by omega) (by omega)]
def encode (c n b p:Int):Int:=
 if p=0 then -(c+1) else if p=n-1 then c+1 else clip c (p-b)
def jV (c n b d p:Int)(h:p=0∨p=n-1):
 encode c n (b+d) p=encode c n b p:=by
 rcases h with rfl | rfl <;> simp [encode]
def ZJ (c n b p:Int)(a:0≤ c)(hn:2≤n):
  encode c n (n-1-b) (n-1-p)=-encode c n b p:=by
 by_cases d:p=0
 ·subst p
  have h:n-1≠0:=by omega
  simp [encode,h]
 ·by_cases e:p=n-1
  ·subst p
   have h:n-1≠0:=by omega
   simp [encode,h]
  ·have f:n-1-p≠0:=by omega
   have g:n-1-p≠n-1:=by omega
   simpa [encode,d,e,f,g,show n-1-p-(n-1-b)=-(p-b) by omega] using
    qw c (p-b) a
def Ho (c u:Int)(a:0≤ c):-c≤ clip c u∧clip c u≤ c:=by
 by_cases h:c≤ u
 ·rw [Iv c u a h];omega
 ·by_cases b:u≤ -c
  ·rw [Ju c u a b];omega
  ·rw [Oz c u (by omega) (by omega)];omega
private def XU (c u v:Int)(lo:-c<v)(hi:v< c):
  (clip c u<v↔u<v)∧(v< clip c u↔v< u):=by
 have a:0≤ c:=by omega
 by_cases h:c≤ u
 ·rw [Iv c u a h];omega
 ·by_cases b:u≤ -c
  ·rw [Ju c u a b];omega
  ·rw [Oz c u (by omega) (by omega)];omega
def F5 (c n b p q:Int)(e:0≤ c)(hn:2≤n)
  (hp:0≤p∧p<n)(g:0≤q∧q<n)
  (a:q=0∨q=n-1∨(-c<q-b∧q-b< c)):
  (encode c n b p<encode c n b q↔p<q)∧
  (encode c n b q<encode c n b p↔q<p):=by
 have i:=Ho c (p-b) e
 have j:=Ho c (q-b) e
 by_cases d:p=0 <;> by_cases hpN:p=n-1 <;>
  by_cases hq0:q=0 <;> by_cases hqN:q=n-1 <;>
  simp only [encode,d,hpN,hq0,hqN,if_true,if_false] <;>
  try omega
 rcases a with h|h|⟨l,u⟩
 ·exact (hq0 h).elim
 ·exact (hqN h).elim
 ·rw [Oz c (q-b) (by omega) (by omega)]
  obtain ⟨f,hr⟩:=XU c (p-b) (q-b) l u
  rw [f,hr]
  omega
def J7 (c n b p q:Int)(d:0≤ c)(hn:2≤n)
  (hp:0≤p∧p<n)(e:0≤q∧q<n)
  (a:q=0∨q=n-1∨(-c<q-b∧q-b< c)):
  encode c n b p=encode c n b q↔p=q:=by
 obtain ⟨f,hr⟩:=F5 c n b p q d hn hp e a
 constructor
 ·intro g
  have h:p<q∨p=q∨q<p:=by omega
  rcases h with h|h|h
  ·have hh:=f.mpr h
   omega
  ·exact h
  ·have hh:=hr.mpr h
   omega
 ·rintro rfl
  rfl
def Ja (c n b d source dest:Int):Prop:=
 if source=-(c+1)∨source=c+1 then dest=source else
 dest=clip c (source-d)∨
 (dest=source∧
  ((source=c∧d=1∧b+c+1<n-1)∨
  (source=-c∧d=-1∧c+2≤b)))
def Vm (c n b d p:Int)(k:1≤ c)(_hn:2≤n)
  (hp:0≤p∧p<n)(l:-1≤d)(m:d≤1):
  Ja c n b d (encode c n b p) (encode c n (b+d) p):=by
 by_cases f:p=0
 ·simp [Ja,encode,f]
 ·by_cases g:p=n-1
  ·subst p
   have a:n-1≠0:=by omega
   simp [Ja,encode,a]
  ·have q:=Ho c (p-b) (by omega)
   have h:¬ (clip c (p-b)=-(c+1)∨clip c (p-b)=c+1):=by omega
   simp only [Ja,encode,f,g,if_false,h,
    show p-(b+d)=p-b-d by omega]
   by_cases i:p-b > c
   ·rw [Iv c (p-b) (by omega) (by omega),
      Iv c (p-b-d) (by omega) (by omega)]
    by_cases e:d=1
    ·exact ks ⟨rfl,kr ⟨rfl,e,by omega⟩⟩
    ·exact kr (Iv c (c-d) (by omega) (by omega)).symm
   ·by_cases j:p-b< -c
    ·rw [Ju c (p-b) (by omega) (by omega),
       Ju c (p-b-d) (by omega) (by omega)]
     by_cases e:d=-1
     ·exact ks ⟨rfl,ks ⟨rfl,e,by omega⟩⟩
     ·exact kr (Ju c (-c-d) (by omega) (by omega)).symm
    ·rw [Oz c (p-b) (by omega) (by omega)]
     exact kr rfl
def Qa (c n b p:Int)(f:1≤ c)(hn:2≤n):
  encode c n b p=-(c+1)↔p=0:=by
 have g:=Ho c (p-b) (by omega)
 by_cases a:p=0
 ·simp [encode,a]
 ·by_cases e:p=n-1
  ·have d:c+1≠-(c+1):=by omega
   rw [encode,if_neg a,if_pos e]
   exact iff_of_false d a
  ·have d:clip c (p-b)≠-(c+1):=by omega
   rw [encode,if_neg a,if_neg e]
   exact iff_of_false d a
def R7 (c n b p:Int)(g:1≤ c)(hn:2≤n):
  encode c n b p=c+1↔p=n-1:=by
 have h:=Ho c (p-b) (by omega)
 by_cases e:p=0
 ·have d:-(c+1)≠c+1:=by omega
  rw [encode,if_pos e]
  exact iff_of_false d (by omega)
 ·by_cases f:p=n-1
  ·have a:n-1≠0:=by omega
   simp [encode,f,a]
  ·have d:clip c (p-b)≠c+1:=by omega
   simp [encode,e,f,d]
private def Rg (c n b p:Int)(a:1≤ c)
  (d:0≤b∧b<n)(hp:0<p∧p<n-1):
  let r:=clip c (p-b)
  (0<b+r∧b+r<n-1)∧clip c r=r:=by
 dsimp only
 by_cases hi:p-b > c
 ·rw [Iv c (p-b) (by omega) (by omega),Iv c c (by omega) (by omega)]
  omega
 ·by_cases lo:p-b< -c
  ·rw [Ju c (p-b) (by omega) (by omega),Ju c (-c) (by omega) (by omega)]
   omega
  ·rw [Oz c (p-b) (by omega) (by omega)]
   exact ⟨by omega,Oz _ _ (by omega) (by omega)⟩
def Kd (c n b d source dest:Int)
  (q:1≤ c)(hn:2≤n)(s:0≤b∧b<n)
  (t:-1≤d)(u:d≤1)
  (v:∃ p:Int,(0≤p∧p<n)∧encode c n b p=source):
  Ja c n b d source dest↔
   ∃ p:Int,(0≤p∧p<n)∧encode c n b p=source∧
    encode c n (b+d) p=dest:=by
 constructor
 ·intro h
  obtain ⟨p,hp,j⟩:=v
  by_cases hm:source=-(c+1)∨source=c+1
  ·have k:dest=source:=by simpa only [Ja,if_pos hm] using h
   have i:p=0∨p=n-1:=by
    rcases hm with h0|h1
    ·exact kr ((Qa c n b p q hn).mp (j.trans h0))
    ·exact ks ((R7 c n b p q hn).mp (j.trans h1))
   exact ⟨p,hp,j,(jV c n b d p i).trans (j.trans k.symm)⟩
  ·have h0:p≠0:=fun h0=>hm (kr (j.symm.trans ((Qa c n b p q hn).mpr h0)))
   have r:p≠n-1:=fun r=>hm (ks (j.symm.trans ((R7 c n b p q hn).mpr r)))
   have e:source=clip c (p-b):=by simpa [encode,h0,r] using j.symm
   have w:dest=clip c (source-d)∨(dest=source∧
     ((source=c∧d=1∧b+c+1<n-1)∨(source=-c∧d=-1∧c+2≤b))):=
    by simpa only [Ja,if_neg hm] using h
   rcases w with hMain | ⟨zAz,hHigh | hLow⟩
   ·have hr:=Rg c n b p q s (by omega)
    rw [← e] at hr
    have f:b+source≠0:=by omega
    have a:b+source≠n-1:=by omega
    refine ⟨b+source,by omega,?_,?_⟩
    ·simpa [encode,f,a,show b+source-b=source by omega] using hr.2
    ·simpa [encode,f,a,show b+source-(b+d)=source-d by omega] using hMain.symm
   ·obtain ⟨g,l,m⟩:=hHigh
    have f:b+c+1≠0:=by omega
    have a:b+c+1≠n-1:=by omega
    refine ⟨b+c+1,by omega,?_,?_⟩
    ·simp [encode,f,a,g,show b+c+1-b=c+1 by omega,
        Iv c (c+1) (by omega) (by omega)]
    ·simp [encode,f,a,l,zAz,g,show b+c+1-(b+1)=c by omega,
        Iv c c (by omega) (by omega)]
   ·obtain ⟨g,l,m⟩:=hLow
    have a:1≠n-1:=by omega
    refine ⟨1,by omega,?_,?_⟩
    ·simp [encode,a,g,Ju c (1-b) (by omega) (by omega)]
    ·rw [zAz,g,l]
     simp only [encode,show (1:Int)≠0 by decide,a,if_false]
     exact Ju c _ (by omega) (by omega)
 ·rintro ⟨p,hp,h₀,h₁⟩
  rw [←h₀,←h₁]
  exact Vm c n b d p q hn hp t u
end Bn.D9
namespace OMA.Bq
open OMA.S_oeis_a225552
open Bn.D9
def Ac (c n:ℤ)(z00 p:Point):Point:=
 (encode c n z00.1 p.1,encode c n z00.2 p.2)
def D8 (c n b q:ℤ):Prop:=
 q=0∨q=n-1∨(-c<q-b∧q-b< c)
def Ur (c n:ℤ)(z00 w q b:Point)
  (J:1≤ c)(hn:2≤n)
  (i:0≤ w.1∧w.1<n)(j:0≤ w.2∧w.2<n)
  (g:0≤q.1∧q.1<n)(h:0≤q.2∧q.2<n)
  (k:0≤b.1∧b.1<n)(l:0≤b.2∧b.2<n)
  (e:D8 c n z00.1 w.1)(f:D8 c n z00.2 w.2)
  (a:D8 c n z00.1 b.1)(d:D8 c n z00.2 b.2):
  Attacked (Ac c n z00 w) (Ac c n z00 q) (Ac c n z00 b)
   ↔Attacked w q b:=by
 rw [DA,DA]
 obtain ⟨m,p⟩:=F5 c n z00.1 q.1 b.1 (by omega) hn g k a
 obtain ⟨r,s⟩:=F5 c n z00.2 q.2 b.2 (by omega) hn h l d
 obtain ⟨t,u⟩:=F5 c n z00.1 q.1 w.1 (by omega) hn g i e
 obtain ⟨v,x⟩:=F5 c n z00.2 q.2 w.2 (by omega) hn h j f
 obtain ⟨y,z⟩:=F5 c n z00.1 w.1 b.1 (by omega) hn i k a
 obtain ⟨A,B⟩:=F5 c n z00.2 w.2 b.2 (by omega) hn j l d
 have E:=J7 c n z00.1 q.1 b.1 (by omega) hn g k a
 have F:=J7 c n z00.2 q.2 b.2 (by omega) hn h l d
 have G:=J7 c n z00.1 q.1 w.1 (by omega) hn g i e
 have H:=J7 c n z00.2 q.2 w.2 (by omega) hn h j f
 have C:encode c n z00.1 w.1=encode c n z00.1 q.1↔w.1=q.1:=by
  exact eq_comm.trans (G.trans eq_comm)
 have D:encode c n z00.2 w.2=encode c n z00.2 q.2↔w.2=q.2:=by
  exact eq_comm.trans (H.trans eq_comm)
 simp only [Ac,m,p,r,s,t,u,v,x,y,z,A,B,
  E,F,C,D]
end OMA.Bq
namespace OMA.Bq
open OMA.S_oeis_a225552 Bn.D9
private def N4 (n p:ℤ):Prop:=0≤p∧p<n
def Sm (c n a p q:ℤ)(g:0≤ c)(hn:2≤n)
 (hp:N4 n p)(e:N4 n q)(f:p≤q):
 encode c n a p≤encode c n a q:=by
 obtain ⟨h,i⟩:=hp
 obtain ⟨j,k⟩:=e
 by_cases b:p=0 <;> by_cases hpN:p=n-1 <;>
 by_cases d:q=0 <;> by_cases hqN:q=n-1 <;>
 simp [encode,b,hpN,d,hqN,clip] <;> omega
def Da (c n a d:ℤ):Prop:=
 d=-(c+1)∨d=c+1∨
 (clip c (1-a)≤d∧d≤ clip c (n-2-a))
def El (c n a d:ℤ)(h:0≤ c)(hn:3≤n):
  Da c n a d↔∃ p,N4 n p∧encode c n a p=d:=by
 constructor
 ·rintro (rfl | rfl | ⟨hlo,hhi⟩)
  ·exact ⟨0,⟨by omega,by omega⟩,by simp [encode]⟩
  ·refine ⟨n-1,⟨by omega,by omega⟩,?_⟩
   simp [encode,show n-1≠0 by omega]
  ·let p:=max 1 (min (n-2) (a+d))
   have b:p≠0:=by dsimp [p];omega
   have e:p≠n-1:=by dsimp [p];omega
   refine ⟨p,⟨by dsimp [p];omega,by dsimp [p];omega⟩,?_⟩
   simp only [encode,b,e,if_false]
   unfold p
   unfold clip at hlo hhi ⊢
   omega
 ·rintro ⟨p,⟨hp0,hpn⟩,rfl⟩
  by_cases f:p=0
  ·left
   simp [encode,f]
  ·by_cases g:p=n-1
   ·right
    left
    simp [encode,g,show n-1≠0 by omega]
   ·right
    right
    simp only [encode,f,g,if_false,clip]
    constructor <;> omega
def LD {c n a p q:ℤ}
  (m:0≤ c)(hn:2≤n)(hp:N4 n p)(r:N4 n q)
  {b d:ℤ→Prop}
  (f:∀ z,b z→D8 c n a z)
  (e:∀ z,b z→ d (encode c n a z))
  (t:Clear d (encode c n a p) (encode c n a q)):
  Clear b p q:=by
 have s:p<q:=by
  by_contra h
  have hm:=Sm c n a q p m hn r hp (by omega)
  have w:=t.1
  omega
 refine ⟨s,?_⟩
 intro z g i j
 have u:N4 n z:=⟨by have:=hp.1;omega,by have:=r.2;omega⟩
 have v:=f z j
 have k:=(F5 c n a p z m hn hp u v).1.mpr g
 have l:=(F5 c n a q z m hn r u v).2.mpr i
 exact t.2 _ k l (e z j)
private def Rz {c n:ℤ}{a w b:Point}{p q y:ℤ}
  (f:0≤ c)(hn:2≤n)(hp:N4 n p)(g:N4 n q)
  (h:D8 c n a.1 w.1)(i:D8 c n a.1 b.1)
  (hr:Clear (fun x=>
   (x,encode c n a.2 y)=Ac c n a w∨
   (x,encode c n a.2 y)=Ac c n a b)
   (encode c n a.1 p) (encode c n a.1 q)):
  Clear (fun x=>(x,y)=w∨(x,y)=b) p q:=by
 apply LD f hn hp g _ _ hr
 ·intro z d
  rcases d with he | he
  ·have e:z=w.1:=congrArg ku he
   simpa only [e] using h
  ·have e:z=b.1:=congrArg ku he
   simpa only [e] using i
 ·intro z d
  rcases d with he | he
  ·exact kr (congrArg (Ac c n a) he)
  ·exact ks (congrArg (Ac c n a) he)
private def Ro {c n:ℤ}{a w b:Point}{p q x:ℤ}
  (f:0≤ c)(hn:2≤n)(hp:N4 n p)(g:N4 n q)
  (h:D8 c n a.2 w.2)(i:D8 c n a.2 b.2)
  (hr:Clear (fun y=>
   (encode c n a.1 x,y)=Ac c n a w∨
   (encode c n a.1 x,y)=Ac c n a b)
   (encode c n a.2 p) (encode c n a.2 q)):
  Clear (fun y=>(x,y)=w∨(x,y)=b) p q:=by
 apply LD f hn hp g _ _ hr
 ·intro z d
  rcases d with he | he
  ·have e:z=w.2:=congrArg kv he
   simpa only [e] using h
  ·have e:z=b.2:=congrArg kv he
   simpa only [e] using i
 ·intro z d
  rcases d with he | he
  ·exact kr (congrArg (Ac c n a) he)
  ·exact ks (congrArg (Ac c n a) he)
def UU (n:ℕ)(c:ℤ)(a w q b s:Point)
  (g:0≤ c)(hn:3≤n)(u:OnBoard n q)
  (i:D8 c n a.1 w.1)(j:D8 c n a.2 w.2)
  (k:D8 c n a.1 b.1)(l:D8 c n a.2 b.2)
  (C:Da c n a.1 s.1)(D:Da c n a.2 s.2)
  (sw:s≠Ac c n a w)(B:s≠Ac c n a b)
  (hr:Ek (fun v=>v=Ac c n a w∨v=Ac c n a b)
   (Ac c n a q) s):
  ∃ t,WMove n w q b w t∧Ac c n a t=s:=by
 have m:3≤(n:ℤ):=by omega
 have z:N4 n q.1:=⟨u.1,u.2.1⟩
 have A:N4 n q.2:=⟨u.2.2.1,u.2.2.2⟩
 rcases hr with ⟨hrow,y6⟩ | ⟨hfile,y6⟩
 ·obtain ⟨x,d,p⟩:=(El c n a.1 s.1 g m).mp C
  let t:Point:=(x,q.2)
  have f:Ac c n a t=s:=kt p hrow
  refine ⟨t,ks ⟨rfl,⟨d.1,d.2,A.1,A.2⟩,?_,?_,?_⟩,f⟩
  ·intro h
   exact sw (f.symm.trans (congrArg (Ac c n a) h))
  ·intro h
   exact B (f.symm.trans (congrArg (Ac c n a) h))
  ·apply (Dh _ _ _).mpr
   refine kr ⟨rfl,?_⟩
   dsimp [Ac] at y6
   rw [← p] at y6
   rcases y6 with h | h
   ·exact kr (Rz g (by omega) z d i k h)
   ·exact ks (Rz g (by omega) d z i k h)
 ·obtain ⟨y,e,r⟩:=(El c n a.2 s.2 g m).mp D
  let t:Point:=(q.1,y)
  have f:Ac c n a t=s:=kt hfile r
  refine ⟨t,ks ⟨rfl,⟨z.1,z.2,e.1,e.2⟩,?_,?_,?_⟩,f⟩
  ·intro h
   exact sw (f.symm.trans (congrArg (Ac c n a) h))
  ·intro h
   exact B (f.symm.trans (congrArg (Ac c n a) h))
  ·apply (Dh _ _ _).mpr
   refine ks ⟨rfl,?_⟩
   dsimp [Ac] at y6
   rw [← r] at y6
   rcases y6 with h | h
   ·exact kr (Ro g (by omega) A e j l h)
   ·exact ks (Ro g (by omega) e A j l h)
end OMA.Bq
namespace Bn.AY
open Bn.DE
open OMA.Bq OMA.S_oeis_a225552
private def YJ {n u a v b:Nat}(hn:0<n)
 (d:a<n)(e:b<n)(h:n*u+a=n*v+b):u=v∧a=b:=by
 have hm:=congrArg (fun t=>t % n) h
 have c:a=b:=by simpa [Nat.add_mod,jH d,jH e] using hm
 have f:n*u=n*v:=by omega
 exact ⟨Nat.eq_of_mul_eq_mul_left hn f,c⟩
private def jB {n y lo hi:Nat}(q:Square)
  (a:y<n)(b:q.y<n):
  (FQ n y lo hi).testBit (AN*ix n q)=true↔
   q.y=y∧lo≤q.x∧q.x<hi:=by
 unfold FQ
 rw [Br (by unfold AN;omega:0<n*AN)]
 have c:0<AN:=by decide
 have hn:0<n:=by omega
 constructor
 ·rintro ⟨k,hk,he⟩
  have d:(n*q.x+q.y)*AN=(n*(lo+k)+y)*AN:=by
   calc
    _=(n*lo+y)*AN+k*(n*AN):=by
     simpa [ix,jqc AN] using he
    _=_:=by
     simp only [jJ,jh]
     ac_rfl
  have h:=Nat.eq_of_mul_eq_mul_right c d
  obtain ⟨h1,h2⟩:=YJ hn b a h
  exact ⟨h2,by omega,by omega⟩
 ·rintro ⟨h1,h2,h3⟩
  refine ⟨q.x-lo,by omega,?_⟩
  have e:q.x=lo+(q.x-lo):=by omega
  calc
   AN*ix n q=(n*q.x+q.y)*AN:=by simp [ix,jqc]
   _=(n*(lo+(q.x-lo))+y)*AN:=by rw [←e,h1]
   _=_:=by
    simp only [jJ,jh]
    ac_rfl
private def jC {n x lo hi:Nat}(q:Square)
  (d:hi≤n)(a:q.y<n):
  (FU n x lo hi).testBit (AN*ix n q)=true↔
   q.x=x∧lo≤q.y∧q.y<hi:=by
 unfold FU
 rw [Br (by decide:0<AN)]
 have b:0<AN:=by decide
 have hn:0<n:=by omega
 constructor
 ·rintro ⟨k,hk,he⟩
  have h:(n*q.x+q.y)*AN=(n*x+(lo+k))*AN:=by
   simpa [ix,jqc AN,jh,Nat.add_assoc] using he
  obtain ⟨h1,h2⟩:=YJ hn a (by omega) (Nat.eq_of_mul_eq_mul_right b h)
  exact ⟨h1,by omega,by omega⟩
 ·rintro ⟨h1,h2,h3⟩
  refine ⟨q.y-lo,by omega,?_⟩
  have c:q.y=lo+(q.y-lo):=by omega
  calc
   AN*ix n q=(n*q.x+q.y)*AN:=by simp [ix,jqc]
   _=(n*x+(lo+(q.y-lo)))*AN:=by rw [←c,h1]
   _=_:=by simp [jh,Nat.add_assoc]
def Z6 {n:Nat}(w b q:Square)
  (g:w.x<n)(i:w.y<n)(c:b.y<n)
  (d:q.x<n)(a:q.y<n)(e:q≠w):
  (attack n w b).testBit (AN*ix n q)=true↔
   OMA.S_oeis_a225552.Attacked
    ((w.x:Int),(w.y:Int)) ((q.x:Int),(q.y:Int)) ((b.x:Int),(b.y:Int)):=by
 have f:(if w.x==b.x && b.y< w.y then w.y else n)≤n:=by split <;> omega
 rw [← Xi n (w.x,w.y) (b.x,b.y) (q.x,q.y) d a]
 ·unfold attack Rays
  dsimp only
  simp only [kl,j1]
  rw [jB q c a,jB q c a,
   jC q (by omega) a,jC q f a]
  simp only [jqb,beq_iff_eq,decide_eq_true_eq]
  tauto
 ·intro h
  apply e
  cases q;cases w
  cases h
  rfl
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.D9 OMA.Bq OMA.S_oeis_a225552
private def D4 (p:Square):ℤ×ℤ:=(p.x,p.y)
def DJ (n c b p:Nat)(hn:2≤n):
  (B6 n c b p:ℤ)=encode c n b p+(c:ℤ)+1:=by
 by_cases d:p=0
 ·subst p
  simp [B6,encode]
 ·by_cases a:p=n-1
  ·simp [B6,encode,a]
   omega
  ·have hp:(p:ℤ)≠(n:ℤ)-1:=by omega
   simp only [B6,encode,beq_iff_eq,d,a,hp,if_false,Nat.cast_eq_zero,clip]
   have e:=Ho (c:ℤ) ((p:ℤ)-(b:ℤ)) (by omega)
   unfold clip at e
   omega
def E0 (n c b p:Nat):B6 n c b p<2*c+3:=by
 by_cases a:p=0
 ·simp [B6,a]
 ·by_cases d:p=n-1
  ·have hh:n-1≠0:=by omega
   simp [B6,d,hh]
   omega
  ·simp only [B6,beq_iff_eq,a,d,if_false]
   have hh:=Ho (c:ℤ) ((p:ℤ)-(b:ℤ)) (by omega)
   unfold clip at hh
   omega
private def Sj (n c:Nat)(b p:Square)(hn:2≤n):
  D4 (AG n c b p)=
   ((Ac c n (D4 b) (D4 p)).1+((c:ℤ)+1),
    (Ac c n (D4 b) (D4 p)).2+((c:ℤ)+1)):=by
 apply kt
 ·change (B6 n c b.x p.x:ℤ)=encode c n b.x p.x+((c:ℤ)+1)
  rw [DJ n c b.x p.x hn]
  omega
 ·change (B6 n c b.y p.y:ℤ)=encode c n b.y p.y+((c:ℤ)+1)
  rw [DJ n c b.y p.y hn]
  omega
private def Vd (w q u:ℤ×ℤ)(t:ℤ):
 Attacked (w.1+t,w.2+t) (q.1+t,q.2+t) (u.1+t,u.2+t)↔Attacked w q u:=by
 rw [DA,DA]
 dsimp only
 omega
def OD {n c:Nat}(z00 w q u:Square)
  (B:1≤ c)(hn:2≤n)
  (h:w.x<n)(i:w.y<n)(j:q.x<n)(k:q.y<n)
  (l:u.x<n)(m:u.y<n)(f:q≠w)
  (a:D8 c n z00.x w.x)(b:D8 c n z00.y w.y)
  (d:D8 c n z00.x u.x)(e:D8 c n z00.y u.y):
  (attack (2*c+3) (AG n c z00 w) (AG n c z00 u)).testBit
   (AN*ix (2*c+3) (AG n c z00 q))=true↔
   Attacked (D4 w) (D4 q) (D4 u):=by
 have p:(AG n c z00 q).x<2*c+3:=E0 n c z00.x q.x
 have r:(AG n c z00 q).y<2*c+3:=E0 n c z00.y q.y
 have t:(AG n c z00 w).x<2*c+3:=E0 n c z00.x w.x
 have v:(AG n c z00 w).y<2*c+3:=E0 n c z00.y w.y
 have uy:(AG n c z00 u).y<2*c+3:=E0 n c z00.y u.y
 have ne:AG n c z00 q≠AG n c z00 w:=by
  intro g
  apply f
  have z:(B6 n c z00.x q.x:ℤ)=B6 n c z00.x w.x:=
   congrArg (fun s:Square=>(s.x:ℤ)) g
  have A:(B6 n c z00.y q.y:ℤ)=B6 n c z00.y w.y:=
   congrArg (fun s:Square=>(s.y:ℤ)) g
  rw [DJ n c z00.x q.x hn,DJ n c z00.x w.x hn] at z
  rw [DJ n c z00.y q.y hn,DJ n c z00.y w.y hn] at A
  have C:=(J7 c n z00.x q.x w.x (by omega) (by omega)
   (by constructor <;> omega) (by constructor <;> omega) a).mp (by omega)
  have D:=(J7 c n z00.y q.y w.y (by omega) (by omega)
   (by constructor <;> omega) (by constructor <;> omega) b).mp (by omega)
  cases q
  cases w
  simp_all
 rw [Z6 _ _ _ t v uy p r ne]
 change Attacked (D4 (AG n c z00 w)) (D4 (AG n c z00 q))
  (D4 (AG n c z00 u))↔Attacked (D4 w) (D4 q) (D4 u)
 rw [Sj n c z00 w hn,Sj n c z00 q hn,
  Sj n c z00 u hn,Vd]
 exact Ur c n (D4 z00) (D4 w) (D4 q) (D4 u)
  (by omega) (by omega)
  (by dsimp [D4];omega) (by dsimp [D4];omega)
  (by dsimp [D4];omega) (by dsimp [D4];omega)
  (by dsimp [D4];omega) (by dsimp [D4];omega)
  a b d e
private def ZF (n c:Nat)(b q:Square):
 (z01 (2*c+3)).testBit (AN*ix (2*c+3) (AG n c b q))=
  true:=by
 let R:=2*c+3
 let p:=AG n c b q
 have a:p.x<R:=E0 n c b.x q.x
 have d:p.y<R:=E0 n c b.y q.y
 change (z01 R).testBit (AN*ix R p)=true
 unfold z01
 apply (Eb (by decide:0<AN)).mpr
 refine ⟨ix R p,?_,jqc _ _⟩
 have h:=k0 R (show p.x+1≤R by omega)
 rw [k2] at h
 unfold ix
 omega
private def jf (c:Nat)(b w:Square)(h:BT c b w=true):
 - (c:ℤ)<(w.x:ℤ)-b.x∧(w.x:ℤ)-b.x< c∧
 - (c:ℤ)<(w.y:ℤ)-b.y∧(w.y:ℤ)-b.y< c:=by
 have a:max (max (b.x-w.x) (w.x-b.x)) (max (b.y-w.y) (w.y-b.y))< c:=
 of_decide_eq_true h
 have d:=lt_of_le_of_lt (le_max_left (max (b.x-w.x) (w.x-b.x)) _) a
 have e:=lt_of_le_of_lt (le_max_right (max (b.x-w.x) (w.x-b.x)) _) a
 have f:=lt_of_le_of_lt (le_max_left (b.x-w.x) _) d
 have g:=lt_of_le_of_lt (le_max_right (b.x-w.x) _) d
 have i:=lt_of_le_of_lt (le_max_left (b.y-w.y) _) e
 have j:=lt_of_le_of_lt (le_max_right (b.y-w.y) _) e
 omega
def Wi {n c:Nat}(b w q u:Square)
  (E:2≤ c)(hn:2≤n)
  (g:w.x<n)(i:w.y<n)(j:q.x<n)(k:q.y<n)
  (l:u.x<n)(m:u.y<n)(p:q≠w)
  (C:BT c b w=true)(a:KAdj (D4 b) (D4 u))
  (d:D4 u≠D4 w)(e:¬ KAdj (D4 u) (D4 w)):
  ((z01 (2*c+3)) ^^^ attack (2*c+3) (AG n c b w) (AG n c b u)).testBit
   (AN*ix (2*c+3) (AG n c b q))=true↔
   BMove n (D4 w) (D4 q) (D4 b) (D4 u):=by
 obtain ⟨r,s,t,v⟩:=jf c b w C
 have dx:=abs_le.mp a.2.1
 have dy:=abs_le.mp a.2.2
 dsimp [D4] at dx dy
 have z:D8 c n b.x u.x:=ks (ks ⟨by omega,by omega⟩)
 have A:D8 c n b.y u.y:=ks (ks ⟨by omega,by omega⟩)
 have B:=OD b w q u (by omega) hn g i j k l m p
  (ks (ks ⟨r,s⟩)) (ks (ks ⟨t,v⟩)) z A
 rw [Nat.testBit_xor,ZF]
 have D:
   (attack (2*c+3) (AG n c b w) (AG n c b u)).testBit
    (AN*ix (2*c+3) (AG n c b q))=false↔
    ¬ Attacked (D4 w) (D4 q) (D4 u):=by
  cases h:(attack (2*c+3) (AG n c b w) (AG n c b u)).testBit
   (AN*ix (2*c+3) (AG n c b q)) <;>
   simp [h] at B ⊢ <;> tauto
 have f:∀ x:Bool,(true ^^ x)=true↔x=false:=by decide
 rw [f,D]
 constructor
 ·intro h
  exact ⟨by dsimp [OnBoard,D4];omega,a,d,e,ks h⟩
 ·rintro ⟨_,_,_,_,h | h⟩
  ·rw [h,DA]
   simp
  ·exact h
private def j6 (w u:Square):
 sep w u=true↔D4 u≠D4 w∧¬ KAdj (D4 u) (D4 w):=by
 cases w
 cases u
 simp [sep,D4,KAdj,abs_le]
 omega
def Wg {n c:Nat}(b w q u:Square)
  (m:2≤ c)(hn:2≤n)
  (e:w.x<n)(f:w.y<n)(g:q.x<n)(h:q.y<n)
  (i:u.x<n)(j:u.y<n)(k:q≠w)
  (l:BT c b w=true)(a:KAdj (D4 b) (D4 u))
  (p:(z02 n c b).testBit (AN*ix (2*c+3) (AG n c b q))=true):
  ((if BT c b w && sep w u then
    z02 n c b &&& ((z01 (2*c+3)) ^^^ attack (2*c+3) (AG n c b w)
     (AG n c b u))
   else 0).testBit (AN*ix (2*c+3) (AG n c b q)))=true↔
   BMove n (D4 w) (D4 q) (D4 b) (D4 u):=by
 cases hs:sep w u
 ·constructor
  ·simp [l]
  ·intro hr
   have d:=(j6 w u).mpr ⟨hr.2.2.1,hr.2.2.2.1⟩
   simp [hs] at d
 ·have ⟨hd,ha⟩:=(j6 w u).mp hs
  simp only [l,Bool.and_self,if_true,kh,p,Bool.true_and]
  exact Wi b w q u m hn e f g h i j k l a hd ha
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.D9 OMA.Bq
private def kN (lo span j:Nat):
  ((A9 AN span)<<<(AN*lo)).testBit (AN*j)=true↔
   lo≤j∧j<lo+span:=by
 rw [Br (by decide:0<AN)]
 unfold AN
 constructor
 ·rintro ⟨t,h,eq⟩
  omega
 ·intro h
  exact ⟨j-lo,by omega,by omega⟩
private def ZL (R x y:Nat)(a:y<R):
 (R*x+y)/R=x:=by
 rw [Nat.mul_add_div (by omega),jl a,Nat.add_zero]
def Rh (R lo hi x y:Nat)(b:lo≤hi)(c:y<R):
 (G9 R lo hi).testBit (AN*ix R ⟨x,y⟩)=true↔lo≤x∧x<hi:=by
 unfold G9 ix
 rw [jT AN R lo,kN]
 dsimp only
 have a:0<R:=by omega
 have d:R*lo+R*(hi-lo)=R*hi:=by rw [← jJ,Nat.add_sub_cancel' b]
 rw [d,jqc R lo,jqc R hi,← Nat.le_div_iff_mul_le a,
 ← jm a,ZL R x y c]
private def XL (vO a:Nat):
 A9 vO a<2^(vO*a):=by
 simp only [A9,jqa,ka]
 have hp:0<(2:Nat)^(vO*a):=ke (by decide)
 exact ju (Nat.div_le_self _ _) (by omega)
private def Vr (R lo hi:Nat)(a:lo≤hi)(b:hi≤R):
 (A9 AN (hi-lo)<<<(AN*lo))<2^(AN*R):=by
 rw [jqa]
 calc
 _<2^(AN*(hi-lo))*2^(AN*lo):=
  Nat.mul_lt_mul_of_pos_right (XL _ _) (ke (by decide))
 _=2^(AN*hi):=by rw [← Nat.pow_add,← jJ,Nat.sub_add_cancel a]
 _≤ _:=kc (by decide) (k0 _ b)
def RJ (R lo hi x y:Nat)(j:lo≤hi)(k:hi≤R)(l:x<R)(m:y<R):
  (KV R lo hi).testBit (AN*ix R ⟨x,y⟩)=true↔lo≤y∧y<hi:=by
 let width:=AN*R
 let a:=A9 AN (hi-lo)<<<(AN*lo)
 have d:0< width:=by unfold width AN;omega
 have hp:a<2^width:=Vr R lo hi j k
 have c:AN*y< width:=
  Nat.mul_lt_mul_of_pos_left m (by decide)
 have e:AN*ix R ⟨x,y⟩=width*x+AN*y:=by
  simp [ix,width,jJ,jT]
 have n:(AN*ix R ⟨x,y⟩)/width=x:=by
  rw [e,Nat.mul_add_div d,jl c,Nat.add_zero]
 have b:a.testBit (AN*y)=true↔lo≤y∧y<hi:=by
  dsimp [a]
  rw [kN,Nat.add_sub_cancel' j]
 change (a*A9 width R).testBit _=true↔_
 rw [J6 d hp,← b]
 constructor
 ·rintro ⟨r,hr,t,ht,he',hbit⟩
  have f:(AN*ix R ⟨x,y⟩)/width=r:=by
   rw [he',jqc r width,Nat.mul_add_div d,jl ht,Nat.add_zero]
  have g:r=x:=f.symm.trans n
  have i:t=AN*y:=by rw [g,jqc x width,e] at he';omega
  simpa only [i] using hbit
 ·intro h
  exact ⟨x,l,AN*y,c,by rw [e,jqc x width],h⟩
private def MU (n c a p:Nat)(hn:2≤n)(hp:0<p)(b:p<n-1):
 (B6 n c a p:ℤ)=clip c ((p:ℤ)-a)+(c:ℤ)+1:=by
 rw [DJ n c a p hn]
 simp [encode,show p≠0 by omega,show (p:ℤ)≠(n:ℤ)-1 by omega]
private def QK (n c a:Nat)(hn:3≤n):
 B6 n c a 1≤B6 n c a (n-2):=by
 have b:=MU n c a 1 (by omega) (by omega) (by omega)
 have d:=MU n c a (n-2) (by omega) (by omega) (by omega)
 unfold clip at b d
 omega
private def QD (n c a i:Nat)(hn:3≤n):
 (i=0∨i=2*c+2∨(B6 n c a 1≤ i∧i≤B6 n c a (n-2)))↔
  Da c n a ((i:ℤ)-((c:ℤ)+1)):=by
 have b:=MU n c a 1 (by omega) (by omega) (by omega)
 have d:=MU n c a (n-2) (by omega) (by omega) (by omega)
 simp only [Nat.cast_one] at b
 rw [show ((n-2:Nat):ℤ)=(n:ℤ)-2 by omega] at d
 unfold Da
 omega
def DM (c:Nat)(p:Square):OMA.Bq.Point:=
 ((p.x:ℤ)-((c:ℤ)+1),(p.y:ℤ)-((c:ℤ)+1))
def KW (n c:Nat)(a s:Square)(hn:3≤n)
 (d:s.x<2*c+3)(b:s.y<2*c+3):
 (z02 n c a).testBit (AN*ix (2*c+3) s)=true↔
  Da c n a.x (DM c s).1∧
  Da c n a.y (DM c s).2:=by
 obtain ⟨x,y⟩:=s
 let R:=2*c+3
 have f:B6 n c a.x 1≤B6 n c a.x (n-2):=QK n c a.x hn
 have g:B6 n c a.y 1≤B6 n c a.y (n-2):=QK n c a.y hn
 have e:B6 n c a.y (n-2)+1≤R:=E0 n c a.y (n-2)
 simp only [z02,kh,kl,jqb,j1]
 rw [Rh _ _ _ _ _ (by omega:B6 n c a.x 1≤B6 n c a.x (n-2)+1) b,
 Rh _ _ _ _ _ (by decide:0≤1) b,
 Rh _ _ _ _ _ (by omega:R-1≤R) b,
 RJ _ _ _ _ _ (by omega:B6 n c a.y 1≤B6 n c a.y (n-2)+1) e d b,
 RJ _ _ _ _ _ (by decide:0≤1) (by omega:1≤R) d b,
 RJ _ _ _ _ _ (by omega:R-1≤R) (jn R) d b]
 change
 (((B6 n c a.x 1≤x∧x<B6 n c a.x (n-2)+1)∨(0≤x∧x<1))∨
  (R-1≤x∧x<R))∧
 (((B6 n c a.y 1≤y∧y<B6 n c a.y (n-2)+1)∨(0≤y∧y<1))∨
  (R-1≤y∧y<R))↔
  Da c n a.x ((x:ℤ)-((c:ℤ)+1))∧
  Da c n a.y ((y:ℤ)-((c:ℤ)+1))
 rw [← QD n c a.x x hn,← QD n c a.y y hn]
 dsimp [R] at*
 omega
def P8 (n c:Nat)(a q:Square)(hn:3≤n)
  (b:q.x<n)(d:q.y<n):
  (z02 n c a).testBit (AN*ix (2*c+3) (AG n c a q))=true:=by
 apply (KW n c a _ hn (E0 n c a.x q.x) (E0 n c a.y q.y)).mpr
 change Da c n a.x ((B6 n c a.x q.x:ℤ)-((c:ℤ)+1))∧
  Da c n a.y ((B6 n c a.y q.y:ℤ)-((c:ℤ)+1))
 constructor
 ·apply (El c n a.x _ (by omega) (by omega)).mpr
  refine ⟨q.x,⟨by omega,by omega⟩,?_⟩
  have h:=DJ n c a.x q.x (by omega)
  omega
 ·apply (El c n a.y _ (by omega) (by omega)).mpr
  refine ⟨q.y,⟨by omega,by omega⟩,?_⟩
  have h:=DJ n c a.y q.y (by omega)
  omega
def Nw (n c:Nat)(a s:Square)(w q b:Point)
  (hn:3≤n)(j:OMA.S_oeis_a225552.OnBoard n q)
  (k:s.x<2*c+3)(l:s.y<2*c+3)
  (hf:(z02 n c a).testBit (AN*ix (2*c+3) s)=true)
  (d:D8 c n a.x w.1)(e:D8 c n a.y w.2)
  (f:D8 c n a.x b.1)(g:D8 c n a.y b.2)
  (sw:DM c s≠Ac c n (a.x,a.y) w)
  (m:DM c s≠Ac c n (a.x,a.y) b)
  (hr:Ek (fun v=>v=Ac c n (a.x,a.y) w∨v=Ac c n (a.x,a.y) b)
   (Ac c n (a.x,a.y) q) (DM c s)):
  ∃ t,OMA.S_oeis_a225552.WMove n w q b w t∧
   Ac c n (a.x,a.y) t=DM c s:=by
 obtain ⟨h,i⟩:=(KW n c a s hn k l).mp hf
 exact UU n c (a.x,a.y) w q b (DM c s) (by omega) hn j
  d e f g h i sw m hr
def RK {n c:Nat}(b w q u:Square)
 (k:2≤ c)(hn:3≤n)
 (f:w.x<n)(g:w.y<n)(d:q.x<n)(e:q.y<n)
 (h:u.x<n)(i:u.y<n)(j:q≠w)
 (l:BT c b w=true)
 (a:OMA.S_oeis_a225552.KAdj ((b.x:ℤ),b.y) ((u.x:ℤ),u.y)):
 ((if BT c b w && sep w u then
  z02 n c b &&& ((z01 (2*c+3)) ^^^ attack (2*c+3) (AG n c b w)
   (AG n c b u))
  else 0).testBit (AN*ix (2*c+3) (AG n c b q)))=true↔
  OMA.S_oeis_a225552.BMove n ((w.x:ℤ),w.y) ((q.x:ℤ),q.y) ((b.x:ℤ),b.y) ((u.x:ℤ),u.y):=
 Wg b w q u k (by omega) f g d e h i j l a
 (P8 n c b q hn d e)
private def Bz (p:Square):Point:=(p.x,p.y)
private def EZ (d:ℤ)(p:Point):Point:=(p.1+d,p.2+d)
private def Kw (n c:Nat)(a p:Square)(hn:2≤n):
  Bz (AG n c a p)=
   EZ ((c:ℤ)+1) (Ac c n (Bz a) (Bz p)):=by
 apply kt
 ·change (B6 n c a.x p.x:ℤ)=encode c n a.x p.x+((c:ℤ)+1)
  rw [DJ n c a.x p.x hn]
  omega
 ·change (B6 n c a.y p.y:ℤ)=encode c n a.y p.y+((c:ℤ)+1)
  rw [DJ n c a.y p.y hn]
  omega
private def Zk (c:Nat)(p:Square):
 Bz p=EZ ((c:ℤ)+1) (DM c p):=by
 apply kt <;> dsimp [Bz,EZ,DM] <;> omega
private def MS {f g:ℤ→Prop}{d p q:ℤ}
 (map:∀ x,f x→ g (x+d))(h:Clear g (p+d) (q+d)):Clear f p q:=
 ⟨by have:=h.1;omega,fun x hl hu hf=>h.2 _ (by omega) (by omega) (map x hf)⟩
private def jI (d:ℤ)(w q b s:Point)
  (h:Ek (fun v=>v=EZ d w∨v=EZ d b)
   (EZ d q) (EZ d s)):
  Ek (fun v=>v=w∨v=b) q s:=by
 obtain h | h:=h
 ·have hr:q.2=s.2:=by
   have h₁:=h.1
   dsimp [EZ] at h₁
   omega
  refine kr ⟨hr,?_⟩
  have map (x:ℤ) (hx:(x,q.2)=w∨(x,q.2)=b):
    (x+d,q.2+d)=EZ d w∨(x+d,q.2+d)=EZ d b:=by
   rcases hx with he | he
   ·exact kr (congrArg (EZ d) he)
   ·exact ks (congrArg (EZ d) he)
  exact h.2.elim (fun hh=>kr (MS map hh))
   (fun hh=>ks (MS map hh))
 ·have hr:q.1=s.1:=by
   have h₁:=h.1
   dsimp [EZ] at h₁
   omega
  refine ks ⟨hr,?_⟩
  have map (y:ℤ) (hy:(q.1,y)=w∨(q.1,y)=b):
    (q.1+d,y+d)=EZ d w∨(q.1+d,y+d)=EZ d b:=by
   rcases hy with he | he
   ·exact kr (congrArg (EZ d) he)
   ·exact ks (congrArg (EZ d) he)
  exact h.2.elim (fun hh=>kr (MS map hh))
   (fun hh=>ks (MS map hh))
private def Qe {p q:Square}(h:Bz p=Bz q):p=q:=by
 cases p
 cases q
 simpa [Bz] using h
def Nv (n c:Nat)(a w q b s:Square)
  (hn:3≤n)(p:q.x<n)(r:q.y<n)
  (u:s.x<2*c+3)(z:s.y<2*c+3)
  (hf:(z02 n c a).testBit (AN*ix (2*c+3) s)=true)
  (h:D8 c n a.x w.x)(i:D8 c n a.y w.y)
  (j:D8 c n a.x b.x)(k:D8 c n a.y b.y)
  (sw:s≠AG n c a w)(A:s≠AG n c a b)
  (hr:Ek (fun v=>v=Bz (AG n c a w)∨v=Bz (AG n c a b))
   (Bz (AG n c a q)) (Bz s)):
  ∃ t,OMA.S_oeis_a225552.WMove n (Bz w) (Bz q) (Bz b) (Bz w) t∧
   Ac c n (Bz a) t=DM c s:=by
 have d:2≤n:=by omega
 have f:=Kw n c a w d
 have l:=Kw n c a q d
 have g:=Kw n c a b d
 have e:=Zk c s
 rw [f,l,g,e] at hr
 have B:DM c s≠Ac c n (Bz a) (Bz w):=by
  intro m
  exact sw (Qe (e.trans ((congrArg (EZ ((c:ℤ)+1)) m).trans f.symm)))
 have C:DM c s≠Ac c n (Bz a) (Bz b):=by
  intro m
  exact A (Qe (e.trans ((congrArg (EZ ((c:ℤ)+1)) m).trans g.symm)))
 exact Nw n c a s (Bz w) (Bz q) (Bz b)
  hn (by dsimp [Bz,OMA.S_oeis_a225552.OnBoard];omega) u z hf
  h i j k B C (jI _ _ _ _ _ hr)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def O6 (R:Nat)(a:Bool):Nat:=if a then R else 1
def Y1 (R:Nat)(a b:Bool):Nat:=
 let v:=if b then R-1 else 0
 if a then FU R v 0 R else FQ R v 0 R
def jq (R:Nat)(w b:Square)(a c:Bool):Nat:=
 zpb c (8*O6 R a) (z01 R ^^^ Y1 R a c) (FZ R w b)
def A8 (p:Square):Int×Int:=(p.x,p.y)
private def ME (a b:Bool):Int×Int:=
 let d:Int:=if b then 1 else -1
 if a then (d,0) else (0,d)
private def Qm (q d:Int×Int)(k:Nat):Int×Int:=
 (q.1+k*d.1,q.2+k*d.2)
private def lJ {R:Nat}{q:Square}(a:q.x<R)(b:q.y<R):
 ix R q<R*R:=by
 have h:=k0 R (show q.x+1≤R by omega)
 rw [k2] at h
 unfold ix
 omega
private def XK {R m:Nat}{q:Square}(a:q.x<R)(b:q.y<R)
 (h:(z01 R ^^^ m).testBit (8*ix R q)=true):
 m.testBit (8*ix R q)≠true:=by
 have c:(z01 R).testBit (8*ix R q)=true:=
 (Eb (by decide:0<AN)).mpr
  ⟨ix R q,lJ a b,jqc AN _⟩
 intro hm
 rw [Nat.testBit_xor,c,hm] at h
 contradiction
private def u6 {R:Nat}{w b q:Square}(c:q.x<R)(d:q.y<R)
  (h:(FZ R w b).testBit (8*ix R q)=true):
  ¬ (A8 q=A8 w∨A8 q=A8 b):=by
 have a (p:Square) (hp:A8 q=A8 p):
   (bit R p).testBit (8*ix R q)=true:=by
  have f:q=p:=by cases q;cases p;simpa [A8,Int.ofNat_inj] using hp
  subst p
  simp [bit,AN,km]
 intro e
 apply XK c d h
 rw [kl,j1]
 exact e.imp (a w) (a b)
private def Zq {R:Nat}{q:Square}(a b:Bool)
  (c:q.x<R)(d:q.y<R)
  (h:(z01 R ^^^ Y1 R a b).testBit (8*ix R q)=true):
  (if a then q.x else q.y)≠(if b then R-1 else 0):=by
 intro e
 apply XK c d h
 unfold Y1
 rw [←e]
 cases a
 ·change (FQ R q.y 0 R).testBit (AN*ix R q)=true
  unfold FQ
  rw [Br (by unfold AN;omega:0<R*AN)]
  refine ⟨q.x,by omega,?_⟩
  simp only [ix,Nat.mul_zero,Nat.zero_add,jh,jqc AN]
  ac_rfl
 ·change (FU R q.x 0 R).testBit (AN*ix R q)=true
  unfold FU
  rw [Br (by decide:0<AN)]
  exact ⟨q.y,by omega,by simp [ix,jh,jqc AN]⟩
private def tw {R j:Nat}{q:Square}(a b:Bool)
  (d:q.x<R)(e:q.y<R)
  (f:(if a then q.x else q.y)≠(if b then R-1 else 0))
  (g:G7 b (O6 R a) (ix R q) j):
  ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
   A8 s=Qm (A8 q) (ME a b) 1:=by
 cases a <;> cases b <;> simp [G7,O6,ix] at f g
 ·refine ⟨⟨q.x,q.y-1⟩,d,by dsimp;omega,?_,?_⟩
  ·dsimp [ix];omega
  ·simp [A8,Qm,ME];omega
 ·refine ⟨⟨q.x,q.y+1⟩,d,by dsimp;omega,?_,?_⟩
  ·dsimp [ix];omega
  ·simp [A8,Qm,ME]
 ·have c:=k0 R (show 1≤q.x by omega)
  rw [k1] at c
  refine ⟨⟨q.x-1,q.y⟩,by dsimp;omega,e,?_,?_⟩
  ·dsimp [ix];rw [Nat.mul_sub,k1];omega
  ·simp [A8,Qm,ME];omega
 ·refine ⟨⟨q.x+1,q.y⟩,by dsimp;omega,e,?_,?_⟩
  ·dsimp [ix];rw [k2];omega
  ·simp [A8,Qm,ME]
private def u7 {R j:Nat}{w b q:Square}(a c:Bool)
  (d:q.x<R)(e:q.y<R)
  (h:Gi c (O6 R a) (jq R w b a c) (ix R q) j):
  ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
   A8 s=Qm (A8 q) (ME a c) 1∧
   ¬ (A8 s=A8 w∨A8 s=A8 b):=by
 obtain ⟨⟨_,l⟩,t,m,f⟩:=(Wv _ _ _ _ _).mp h.1
 have n:t=8*j:=by
  have p:=h.2
  cases c <;> simp [G7] at p m <;> omega
 obtain ⟨s,g,i,k,r⟩:=tw a c d e (Zq a c d e l) h.2
 rw [n,←k] at f
 exact ⟨s,g,i,k,r,u6 g i f⟩
private def u9 {R k j:Nat}{w b q:Square}(a c:Bool)
  (d:q.x<R)(f:q.y<R)
  (h:Walk (Gi c (O6 R a) (jq R w b a c)) k (ix R q) j):
  ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
   A8 s=Qm (A8 q) (ME a c) k∧
   ∀ i,1≤ i→i≤k→
    ¬ (Qm (A8 q) (ME a c) i=A8 w∨
      Qm (A8 q) (ME a c) i=A8 b):=by
 induction k generalizing q with
 | zero=>
  exact ⟨q,d,f,h,by simp [Qm],fun i _ _=>by omega⟩
 | succ k ih=>
  obtain ⟨m,e,t⟩:=h
  obtain ⟨u,ux,uy,rfl,g,l⟩:=u7 a c d f e
  obtain ⟨s,n,p,r,v,z⟩:=ih ux uy t
  have eq (i:Nat):Qm (A8 q) (ME a c) (i+1)=
    Qm (A8 u) (ME a c) i:=by
   rw [g]
   simp [Qm,add_mul,add_assoc,add_comm]
  refine ⟨s,n,p,r,v.trans (eq k).symm,?_⟩
  rintro (_|i) hi hk
  ·omega
  cases i with
  | zero=>simpa only [g] using l
  | succ i=>
   rw [eq]
   exact z _ (by omega) (by omega)
def Km {R k j:Nat}{w b q:Square}(a c:Bool)
 (l:q.x<R)(m:q.y<R)(e:0<k)
 (h:Walk (Gi c (O6 R a) (jq R w b a c)) k (ix R q) j):
 ∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧s≠w∧s≠b∧
  Ek (fun v=>v=A8 w∨v=A8 b) (A8 q) (A8 s):=by
 obtain ⟨s,n,p,r,f,g⟩:=u9 a c l m h
 have d:=g k e (jn _)
 rw [←f] at d
 refine ⟨s,n,p,r,fun h'=>d (.inl (congrArg A8 h')),
 fun h'=>d (.inr (congrArg A8 h')),?_⟩
 apply (Dh _ _ _).mp
 refine ⟨ME a c,?_,k,e,f,fun i hi hi'=>g i hi (Nat.le_of_lt hi')⟩
 cases a <;> cases c <;> simp [ME,dirs]
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
private def Qb (x y:Int):
 (x,y) ∈ [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]↔
  (x≠0∨y≠0)∧ |x|≤1∧ |y|≤1:=by
 simp [abs_le]
 omega
def Jq (n:Nat)(w u:Square):
  u ∈ zp1 n w↔OnBoard n (A8 u)∧KAdj (A8 w) (A8 u):=by
 obtain ⟨x,y⟩:=u
 unfold zp1
 rw [List.mem_filterMap]
 constructor
 ·rintro ⟨⟨dx,dy⟩,hd,hu⟩
  rw [Qb] at hd
  simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
   Option.some.injEq,Square.mk.injEq] at hu
  simp only [A8,OnBoard,KAdj,ne_eq,Prod.mk.injEq,abs_le] at*
  omega
 ·intro h
  refine ⟨((x:Int)-w.x,(y:Int)-w.y),?_,?_⟩
  ·rw [Qb]
   simp only [A8,OnBoard,KAdj,ne_eq,Prod.mk.injEq,abs_le] at*
   omega
  ·simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
    Option.some.injEq,Square.mk.injEq]
   simp only [A8,OnBoard] at h
   omega
def XO (u b:Square):
 sep u b=true↔A8 u≠A8 b∧¬ KAdj (A8 u) (A8 b):=by
 simp only [sep,j1,decide_eq_true_eq,A8,KAdj,ne_eq,Prod.mk.injEq,abs_le]
 omega
def Z4 {n:Nat}{b:Square}{v:Point}
  (a:OnBoard n v)(d:KAdj (A8 b) v):
  ∃ u ∈ zp1 n b,A8 u=v:=by
 let u:Square:=⟨v.1.toNat,v.2.toNat⟩
 have c:A8 u=v:=by
  exact kt (ja a.1) (ja a.2.2.1)
 exact ⟨u,(Jq n b u).mpr (c.symm ▸ And.intro a d),c⟩
def ZV {n c:Nat}{w q b u:Square}(a:u ∈ zp1 n w)
 (d:sep u b=true)(e:AG n c b q≠AG n c b u):
 WMove n (A8 w) (A8 q) (A8 b) (A8 u) (A8 q):=by
 obtain ⟨f,g⟩:=(Jq n w u).mp a
 obtain ⟨h,hn⟩:=(XO u b).mp d
 refine .inl ⟨rfl,f,g,?_,h,hn⟩
 intro i
 have eq:u=q:=by cases u;cases q;simpa [A8] using i
 exact e (congrArg (AG n c b) eq.symm)
def EU (n c:Nat)(b q:Square)(hn:2≤n):
 Ac c n (A8 b) (A8 q)=DM c (AG n c b q):=by
 simp only [A8,AG,Ac,DM,Prod.mk.injEq,
 DJ n c b.x q.x hn,DJ n c b.y q.y hn]
 omega
def B8 (n c:Nat)(b:Square):List Square:=
 D6 (FL n c b.x-BG c b.x) (FL n c b.y-BG c b.y)
 (BG c b.x) (BG c b.y)
def F9 {n c:Nat}{b w:Square}(h:w ∈ B8 n c b):
  w.x<n∧w.y<n∧BT c b w=true:=by
 obtain ⟨x,f,d⟩:=List.mem_flatMap.mp h
 obtain ⟨y,g,rfl⟩:=List.mem_map.mp d
 have a (p i:Nat) (hi:i ∈ jqd (FL n c p-BG c p)):
   BG c p+i<n∧BG c p+i<p+c:=by
  rw [List.mem_range] at hi
  have e:BG c p+i<FL n c p:=by omega
  exact ⟨jx e (Nat.min_le_left _ _),jx e (Nat.min_le_right _ _)⟩
 obtain ⟨x1,j⟩:=a b.x x f
 obtain ⟨y1,k⟩:=a b.y y g
 refine ⟨x1,y1,?_⟩
 unfold BT
 apply decide_eq_true
 simp only [max_lt_iff,BG] at*
 omega
private def Zw {n:Nat}{w u:Square}{d:Int×Int}
 (a:d ∈ Gp)(b:(u.x:Int)=w.x+d.1)(c:(u.y:Int)=w.y+d.2)
 (ux:u.x<n)(uy:u.y<n):u ∈ zp1 n w:=by
 apply List.mem_filterMap.mpr
 refine ⟨d,a,?_⟩
 simp only [Option.ite_none_right_eq_some,jqb,decide_eq_true_eq,
 ←b,←c,Int.toNat_natCast]
 exact ⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,trivial⟩
def aR {n c j:Nat}{b w q u:Square}
  (hn:3≤n)(m:q.x<n)(p:q.y<n)(r:BT c b w=true)
  (ux:u.x<n)(uy:u.y<n)(A:sep u b=true)
  (l:∀ s:Square,s.x<2*c+3→s.y<2*c+3→ix (2*c+3) s=j→
   (z02 n c b).testBit (8*j)=true∧s≠AG n c b u)
  (g:Lz n c b w (ix (2*c+3) (AG n c b q)) u j):
  ∃ s:Square,s.x<2*c+3∧s.y<2*c+3∧ix (2*c+3) s=j∧
   ∃ t,WMove n (A8 w) (A8 q) (A8 b) (A8 u) t∧
    Ac c n (A8 b) t=DM c s:=by
 let R:=2*c+3
 let v:=AG n c b q
 have a:v.x<R:=Ak n c b.x q.x
 have f:v.y<R:=Ak n c b.y q.y
 rcases g with ⟨eq,d,hd,hx,hy⟩|⟨rfl,h⟩
 ·exact ⟨v,a,f,eq.symm,A8 q,ZV (Zw hd hx hy ux uy) A
   (l v a f eq.symm).2,EU n c b q (by omega)⟩
 ·suffices haxis:∃ s:Square,s.x<R∧s.y<R∧ix R s=j∧
    s≠AG n c b u∧s≠AG n c b b∧
    Ek (fun z=>z=A8 (AG n c b u)∨z=A8 (AG n c b b))
     (A8 v) (A8 s) by
   obtain ⟨s,i,k,rfl,sw,B,hr⟩:=haxis
   simp only [BT,decide_eq_true_eq,max_lt_iff] at r
   exact ⟨s,i,k,rfl,Nv n c b u q b s hn m p i k
    (l s i k rfl).1
    (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩))
    (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩)) sw B hr⟩
  rcases h with ⟨_,hk,e⟩|⟨_,hk,e⟩|⟨_,hk,e⟩|⟨_,hk,e⟩
  ·exact Km false false a f hk e
  ·exact Km false true a f hk e
  ·exact Km true false a f hk e
  ·exact Km true true a f hk e
def aZ (n c:Nat)(b:Square)(a:Nat):Prop:=
 let R:=2*c+3
 let vN:=B8 n c b
 ∀ l,(hl:l<vN.length)→sep vN[l] b=true→ ∀ s:Square,s.x<R→s.y<R→
 AH a (R*R*l+ix R s)<118→
 (z02 n c b).testBit (8*ix R s)=true∧s≠AG n c b vN[l]
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def PW (a lo b:Nat):slice a lo b<2^(8*b):=by
 unfold slice
 apply ju Nat.and_le_right
 rw [jqa,ka,AN]
 exact Nat.sub_lt (by exact ke (by decide)) (by decide)
def Ku {b j:Nat}(a lo:Nat)(c:j< b):
 AH (slice a lo b) j=AH a (lo+j):=by
 apply Mc
 intro t d
 simp only [slice,AN,kh,Nat.testBit_shiftRight,
 jqa,ka,kn]
 rw [show 8*lo+(8*j+t)=8*(lo+j)+t by omega,decide_eq_true (show 8*j+t<8*b by omega),
 Bool.and_true]
def jO (rows c a b raw:Nat):Nat:=
 AQ raw fun x=>
 if c=17 then slice x (BL a b 0) (441*(c*rows))
 else Fw (8*(441*c)) ((jqd rows).map (fun i=>
 slice x (BL (a+i) b 0) (441*c)))
private def Wj (rows c a b raw:Nat):
  let d:=jO rows c a b raw
  d<2^(8*(441*(c*rows)))∧∀ x y j,x< rows→y< c→j<441→
   AH d (441*(c*x+y)+j)=AH raw (BL (a+x) (b+y) j):=by
 simp only [jO,Bd]
 split
 ·subst c
  refine ⟨PW _ _ _,?_⟩
  intro x y j g e f
  rw [Ku _ _ (BK (BK g e) f)]
  have he:BL a b 0+(441*(17*x+y)+j)=BL (a+x) (b+y) j:=by
   unfold BL;omega
  rw [he]
 ·let l:=(jqd rows).map (fun i=>slice raw (BL (a+i) b 0) (441*c))
  have k:∀ p ∈ l,p<2^(8*(441*c)):=by
   intro p hp;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
   exact PW _ _ _
  obtain ⟨h,m⟩:=JN k
  have n:l.length=rows:=by simp [l]
  rw [n,jT 441 c rows] at h
  refine ⟨h,?_⟩
  intro x y j g e f
  have he:=m x (441*y+j) (by omega) (BK e f)
  simp only [l,List.getElem_map,List.getElem_range,Ku _ _ (BK e f)] at he
  rw [jJ,← jT 441 c x,Nat.add_assoc,he]
  congr 1
  unfold BL
  omega
def Fv (n:Nat)(b:Square)(raw:Nat):Nat:=
 let x0:=BG 9 b.x
 let y0:=BG 9 b.y
 jO (FL n 9 b.x-x0) (FL n 9 b.y-y0) (x0+8-b.x) (y0+8-b.y) raw
def Nj (n:Nat)(b:Square)(raw:Nat):
 let a:=Fv n b raw
 let vN:=B8 n 9 b
 a<2^(8*(441*vN.length))∧∀ k,(hk:k<vN.length)→ ∀ j,j<441→
  AH a (441*k+j)=AH raw (BL (vN[k].x+8-b.x) (vN[k].y+8-b.y) j):=by
 simp only [Fv,B8]
 refine ⟨by rw [DS];exact (Wj _ _ _ _ _).1,?_⟩
 intro k hk j f
 have c:=hk
 rw [DS] at c
 obtain ⟨x,y,d,e,rfl⟩:=F6 c
 rw [(Wj _ _ _ _ _).2 _ _ _ d e f,JX _ _ d e]
 congr 2 <;> dsimp only [BG] <;> omega
def WO (a:KJ)(v:Square)(raw:Nat):Prop:=
 raw<2^(3528*289)∧∀ z j,j<441→AH (a z v) j=
 if BT 9 v z then AH raw (BL (z.x+8-v.x) (z.y+8-v.y) j) else 0
private def Zl {w u n:Nat}(f:Bool)(a:w<n)(b:u<n)
 (h:w≤u+8∧u≤ w+8):(if f then 16-(w+8-u) else w+8-u)=
  (if f then n-1-w else w)+8-(if f then n-1-u else u):=by split <;> omega
private def nT {n:Nat}{u w:Square}(f:Frame)
 (a:w.x<n∧w.y<n)(b:u.x<n∧u.y<n)(h:BT 9 u w=true):
 let z:=AO n f w
 let v:=AO n f u
 AO 17 f ⟨w.x+8-u.x,w.y+8-u.y⟩=⟨z.x+8-v.x,z.y+8-v.y⟩:=by
 rw [IL] at h
 have c:=Zl f.fx a.1 b.1 (by omega)
 have d:=Zl f.fy a.2 b.2 (by omega)
 simp only [AO,z0g,show 17-1=16 by decide,c,d]
 split <;> rfl
private def nS {n:Nat}{u w:Square}(f:Frame)
 (a:w.x<n∧w.y<n)(b:u.x<n∧u.y<n):
 BT 9 (AO n f u) (AO n f w)=true↔BT 9 u w=true:=by
 simp only [IL,AO,z0g]
 split <;> simp only <;> split <;> split <;> omega
def Y6 (n:Nat)(b:Square)(pages:Square→Nat)(r:vT):Nat:=
 Fv n b (Qk b r.u (OU r.sw r.fx r.fy (pages r.u)))
def jv {n:Nat}{b:Square}{a:KJ}{pages:Square→Nat}
  (l:R9 21 a)
  (hp:∀ u ∈ zp1 n b,WO a (AO n (zp0 n u) u) (pages u)):
  JE n 9 b (B8 n 9 b) a (Y6 n b pages):=by
 intro u m
 have hr:=hp u m
 let vN:=B8 n 9 b
 let f:=zp0 n u
 let v:=AO n f u
 let raw:=OU f.sw f.fx f.fy (pages u)
 let c:=Fv n b (Qk b u raw)
 obtain ⟨hn,_,_,s⟩:=(Jq _ _ _).mp m
 simp only [OMA.S_oeis_a225552.OnBoard,A8,abs_le] at hn s
 have d:u.x<n∧u.y<n:=by omega
 obtain ⟨t,w⟩:=Nj n b (Qk b u raw)
 have g (k:Nat) (hk:k<vN.length) (j:Nat) (hj:j<441):
   AH c (441*k+j)=AH (a (AO n f vN[k]) v) j:=by
  obtain ⟨p,q,z⟩:=F9 (jb hk)
  have r:=Xz (raw:=pages u) f hr.1
  rw [w _ hk _ hj,Ym b u vN[k] (by omega) z r.1 hj,hr.2 _ _ hj,
   Bool.eq_iff_iff.mpr (nS f ⟨p,q⟩ d)]
  split
  ·next h=>
   have eq:=nT f ⟨p,q⟩ d h
   rw [IL] at h
   have e:=r.2 (vN[k].x+8-u.x) (vN[k].y+8-u.y) j (by omega) (by omega) hj
   simpa only [eq] using e
  ·rfl
 refine ⟨?_,?_⟩
 case refine_2=>
  intro k hk j hj
  dsimp only
  intro lo _
  have h:=g k hk j hj
  exact ⟨jp lo h.le,h.symm.le⟩
 change EI (441*vN.length) c
 refine ⟨⟨t,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨k,j,hk,hj,rfl⟩:=F6 hi
  rw [g _ hk _ hj]
  exact (l _ _).1.2 j hj
 ·intro i hi
  obtain ⟨k,j,hk,hj,rfl⟩:=F6 hi
  rw [g _ hk _ hj]
  exact (l _ _).2 j hj
private def e7 {R y lo hi:Nat}(a:y<R)(c:hi≤R):
 Aa (R*R) (FQ R y lo hi):=by
 apply JK
 intro j b
 obtain ⟨k,d,e⟩:=(Br (by unfold AN;omega:0<R*AN)).mp b
 refine ⟨R*(lo+k)+y,BK (show lo+k<R by omega) a,?_⟩
 rw [e]
 change (R*lo+y)*8+k*(R*8)=8*(R*(lo+k)+y)
 rw [jJ R lo k,jh,jJ 8 _ y,jJ 8 (R*lo) (R*k)]
 ac_rfl
private def eO {R x lo hi:Nat}(a:x<R)(c:hi≤R):
 Aa (R*R) (FU R x lo hi):=by
 apply JK
 intro j b
 obtain ⟨k,d,e⟩:=(Br (by decide:0<AN)).mp b
 refine ⟨R*x+(lo+k),BK a (show lo+k<R by omega),?_⟩
 rw [e]
 change (R*x+lo)*8+k*8=8*(R*x+(lo+k))
 rw [←jh,Nat.add_assoc,jqc]
def V9 (n c:Nat)(b w:Square):
  Aa ((2*c+3)*(2*c+3)) (OM n c b w):=by
 let R:=2*c+3
 let p:=AG n c b w
 let u:=AG n c b b
 have ux:u.x<R:=Ak n c b.x b.x
 have uy:u.y<R:=Ak n c b.y b.y
 have a:p.x<R:=Ak n c b.x w.x
 have d:p.y<R:=Ak n c b.y w.y
 change Aa (R*R) (attack R p u)
 unfold attack
 dsimp only
 exact Db (Db (Db (e7 uy (by omega))
   (e7 uy (by split <;> omega))) (eO ux (by omega)))
  (eO ux (by split <;> omega))
def Pt {n c k:Nat}{b s:Square}{vN:List Square}
  (d:k<vN.length)(g:s.x<2*c+3)(j:s.y<2*c+3)
  (h:AH (DB n c b vN).reject
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=0):
  ∀ u ∈ zp1 n b,(Gz n c b u vN[k]).testBit (8*ix (2*c+3) s)=false:=by
 let R:=2*c+3
 let i:=ix R s
 let cap:=fun u=>BU (8*(R*R)) (Gz n c b u) vN
 have hi:i<R*R:=BK g j
 have e:AH (Je cap (zp1 n b)) (R*R*k+i)≤0:=by
  rw [←h]
  simp only [DB,GC]
  exact jp Nat.right_le_or Nat.left_le_or
 intro u l
 by_cases a:(Gz n c b u vN[k]).testBit (8*i)=true
 ·rw [Bc (Ld n c b u vN[k]) hi] at a
  have eq:=(DQ (vN:=vN) (fun w _=>Ld n c b u w)).2 k i d hi
  have m:=(Kk (us:=zp1 n b) (f:=cap) (fun v _=>
   (DQ (vN:=vN) (fun w _=>Ld n c b v w)).1)).2
    _ (BK d hi)
  exact j2 ((by omega:AH (Je cap (zp1 n b)) (R*R*k+i)≠1)
   (m.mpr ⟨u,l,eq.trans a⟩))
 ·exact Bool.eq_false_iff.mpr a
def RQ {n c k:Nat}{b s:Square}{vN:List Square}
  (l:k<vN.length)(A:s.x<2*c+3)(B:s.y<2*c+3)
  (h:AH (DB n c b vN).reject
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=0)
  (none:∀ u ∈ zp1 n b,(Lc n c b u vN[k]).testBit (8*ix (2*c+3) s)=false):
  (OM n c b vN[k]).testBit (8*ix (2*c+3) s)=true∧
  AH (DB n c b vN).mate ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)=1:=by
 let R:=2*c+3
 let i:=ix R s
 let j:=R*R*k+i
 let m:=R*R*vN.length
 let all:=A9 (8*(R*R)) vN.length*z01 R
 let a:=Je (fun u=>(Lg n c b vN u).legal) (zp1 n b)
 let check:=BU (8*(R*R)) (OM n c b) vN
 let d:=BU (8*(R*R)) (RP n c b) vN |||
  Je (fun u=>BU (8*(R*R)) (Gz n c b u) vN) (zp1 n b)
 have hi:i<R*R:=BK A B
 have f:j< m:=BK l hi
 have r:AH all j=1:=by
  have e:all=A9 8 m:=(I9 n c b vN).hall
  rw [e]
  exact (Bp m).2 j f
 have t:AH a j=0:=by
  obtain ⟨C,D⟩:=Kk (us:=zp1 n b) (fun u _=>ON n c b vN u)
  have p:AH a j≤1:=C.2 j f
  by_cases E:AH a j=1
  ·obtain ⟨u,F,G⟩:=(D j f).mp E
   have eq:=(DQ (vN:=vN) (fun w _=>KX n c b u w)).2 k i l hi
   have q:=(Bc (KX n c b u vN[k]) hi).mpr (eq.symm.trans G)
   rw [none u F] at q
   contradiction
  ·omega
 have v:=DQ (vN:=vN) (fun w _=>V9 n c b w)
 have H:AH check j≤1:=v.1.2 j f
 change AH (d ||| ((all ^^^ a) &&& (all ^^^ check))) j=0 at h
 rw [GC,EK,IE,IE,r,t] at h
 have z:AH d j=0:=Nat.eq_zero_of_le_zero (jp Nat.left_le_or (Nat.le_of_eq h))
 have g:AH check j=1:=by
  by_cases g:AH check j=0
  ·rw [g,z] at h
   contradiction
  ·omega
 constructor
 ·exact (Bc (V9 n c b vN[k]) hi).mpr ((v.2 k i l hi).symm.trans g)
 ·change AH ((all ^^^ a) &&& check &&& (all ^^^ d)) j=1
  rw [EK,EK,IE,IE,r,t,z,g]
  rfl
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
def z0c (n c:Nat)(a:KJ)(w q b:Square):Nat:=
 let f:=zp0 n b
 let v:=AO n f b
 AH (a (AO n f w) v)
 (ix (2*c+3) (AG n c v (AO n f q)))
private def Qn {a b:Square}(h:A8 a=A8 b):a=b:=by
 cases a
 cases b
 simpa [A8] using h
private def jS {n c:Nat}{b w q u:Square}
 (hn:3≤n)(d:2≤ c)(e:w.x<n)(f:w.y<n)
 (g:q.x<n)(h:q.y<n)(a:q≠w)(i:BT c b w=true)
 (j:u ∈ zp1 n b):
 (Lc n c b u w).testBit (8*ix (2*c+3) (AG n c b q))=true↔
  BMove n (A8 w) (A8 q) (A8 b) (A8 u):=by
 obtain ⟨k,l⟩:=(Jq n b u).mp j
 simp only [OnBoard,A8] at k
 exact RK b w q u d hn e f g h (by omega) (by omega) a i l
private def ZG {n c:Nat}{b w q u:Square}
  (d:BT c b w=true)(hm:BMove n (A8 w) (A8 q) (A8 b) (A8 u))
  (h:(Gz n c b u w).testBit (8*ix (2*c+3) (AG n c b q))=false):
  A8 u≠A8 q:=by
 intro e
 have f:=(XO u w).mpr ⟨hm.2.2.1,hm.2.2.2.1⟩
 have a:sep w u=true:=by
  simpa only [sep,Nat.max_comm] using f
 have g:=Qn e
 rw [Gz,d,a,Bool.and_self,if_pos rfl,g] at h
 simp [bit,AN,km] at h
def Oj {n:Nat}{w q b u:Point}
  (e:OnBoard n w)(f:OnBoard n q)(a:q≠w)
  (h:BMove n w q b u)(c:u≠q):Start n w q u:=by
 have g:¬ KAdj w u:=by
  intro d
  apply h.2.2.2.1
  exact ⟨h.2.2.1,by rw [abs_sub_comm];exact d.2.1,by rw [abs_sub_comm];exact d.2.2⟩
 exact ⟨e,f,h.1,Ne.symm a,Ne.symm c,Ne.symm h.2.2.1,g,h.2.2.2.2.resolve_left c⟩
def WV {n c k t:Nat}{b q:Square}{vN:List Square}{H:KJ}{d:vT→Nat}
  (hn:3≤n)(P:2≤ c)(J:JE n c b vN H d)
  (l:k<vN.length)(K:vN[k].x<n)(L:vN[k].y<n)
  (m:BT c b vN[k]=true)
  (Q:b.x<n)(r:b.y<n)(v:q.x<n)(A:q.y<n)
  (M:t≤118)
  (f:AH (Fn n c b (DB n c b vN) d)
   (Dw n c k b q)≤t):
  let w:=vN[k]
  let reply:=BMove n (A8 w) (A8 q) (A8 b)
  ((Attacked (A8 w) (A8 q) (A8 b)∧48≤B3 n b+t)∨∃ z,reply z)∧
  ∀ z,reply z→z≠A8 q∧Start n (A8 w) (A8 q) z∧
   ∃ u ∈ zp1 n b,A8 u=z∧
    let p:=z0c n c H w q u
    5≤p∧p≤118∧B3 n u+p≤B3 n b+t:=by
 let w:=vN[k]
 let s:=AG n c b q
 have B:s.x<2*c+3:=E0 n c b.x q.x
 have C:s.y<2*c+3:=E0 n c b.y q.y
 obtain ⟨D,E⟩:=(Lh n c b vN J).2
  _ (MA n c b q l) t M f
 have R:=(KY l B C D).2
 have j:q≠w:=fun he=>R (congrArg (AG n c b) he)
 have N (u:Square) (hu:u ∈ zp1 n b):=
  jS (b:=b) hn P K L v A j m hu
 let reply:=BMove n (A8 w) (A8 q) (A8 b)
 constructor
 ·by_cases O:∃ z,reply z
  ·exact ks O
  have a (u:Square) (hu:u ∈ zp1 n b):
    (Lc n c b u w).testBit (8*ix (2*c+3) s)=false:=
   Bool.eq_false_iff.mpr (fun h=>O ⟨_,(N u hu).mp h⟩)
  obtain ⟨g,hm⟩:=RQ l B C D a
  have zK:max 4 (48-B3 n b)≤t:=E hm
  have F:=m
  simp only [BT,decide_eq_true_eq,max_lt_iff] at F
  refine kr ⟨?_,by omega⟩
  exact (OD b vN[k] q b (by omega:1≤ c) (by omega:2≤n)
   K L v A Q r j
   (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩))
   (.inr (.inr ⟨by omega,by omega⟩)) (.inr (.inr ⟨by omega,by omega⟩))).mp g
 ·intro z hm
  obtain ⟨u,hu,rfl⟩:=Z4 hm.1 hm.2.1
  have i:=ZG m hm (Pt l B C D u hu)
  have G:=Oj (w:=A8 vN[k]) (by simp only [OnBoard,A8];omega)
   (by simp only [OnBoard,A8];omega) (fun e=>j (Qn e)) hm i
  exact ⟨i,G,u,hu,rfl,TB J (by omega) l v A M f hu
   ((N u hu).mpr hm)⟩
end Bn.AY
namespace OMA.BH
open OMA.S_oeis_a225552 OMA.Bq
abbrev Point:=ℤ×ℤ
def Far (d:ℤ)(p q:Point):Prop:=
 d≤p.1-q.1∨d≤q.1-p.1∨d≤p.2-q.2∨d≤q.2-p.2
private def SY {p q:Point}(h:KAdj p q):
 -1≤p.1-q.1∧p.1-q.1≤1∧-1≤p.2-q.2∧p.2-q.2≤1:=by
 obtain ⟨_,c,f⟩:=h
 obtain ⟨a,b⟩:=abs_le.mp c
 obtain ⟨d,e⟩:=abs_le.mp f
 exact ⟨a,b,d,e⟩
private def P7 {d:ℤ}{a b:Point}(h:Far d a b):Far d b a:=by
 unfold Far at*
 omega
private def Et {d:ℤ}{a b u:Point}(h:Far d a b)
 (c:KAdj b u):Far (d-1) a u:=by
 have e:=SY c
 unfold Far at*
 omega
private def tA {d:ℤ}{a b:Point}(c:0<d)(h:Far d a b):a≠b:=by
 intro e
 subst b
 unfold Far at h
 omega
private def J8 {d:ℤ}{a b:Point}(c:2≤d)(h:Far d a b):
 ¬ KAdj a b:=by
 intro e
 have:=SY e
 unfold Far at h
 omega
private def Jh (n:ℕ)(x:ℤ)(hn:2≤n)
 (a:0≤x∧x<n):
 ∃ y:ℤ,(0≤y∧y<n)∧y≠x∧ |x-y|≤1:=by
 by_cases h:x+1<n
 ·exact ⟨x+1,⟨by omega,h⟩,by omega,abs_le.mpr ⟨by omega,by omega⟩⟩
 ·exact ⟨x-1,⟨by omega,by omega⟩,by omega,abs_le.mpr ⟨by omega,by omega⟩⟩
private def ND (n:ℕ)(x rook:ℤ)(hn:2≤n)
  (a:0≤x∧x<n):
  ∃ y:ℤ,(0≤y∧y<n)∧y≠rook∧ |x-y|≤1:=by
 by_cases h:x=rook
 ·subst rook
  exact Jh n x hn a
 ·exact ⟨x,a,h,by simp⟩
def MG (n:ℕ)(w q b:Point)(hn:2≤n)
  (d:OnBoard n b)(v:Far 3 w b)(z:Far 2 q b):
  ∃ u,BMove n w q b u∧u≠q:=by
 have i:∃ u:Point,OnBoard n u∧KAdj b u∧u.1≠q.1∧u.2≠q.2:=by
  by_cases B:2≤q.1-b.1∨2≤b.1-q.1
  ·obtain ⟨x,hx,f,a⟩:=Jh n b.1 hn ⟨d.1,d.2.1⟩
   obtain ⟨y,hy,g,c⟩:=ND n b.2 q.2 hn ⟨d.2.2.1,d.2.2.2⟩
   have j:x≠q.1:=by
    obtain ⟨l,r⟩:=abs_le.mp a
    omega
   refine ⟨(x,y),⟨hx.1,hx.2,hy.1,hy.2⟩,⟨?_,a,c⟩,j,g⟩
   intro k
   exact f (congrArg (fun p:Point=>p.1) k).symm
  ·obtain ⟨x,hx,f,a⟩:=ND n b.1 q.1 hn ⟨d.1,d.2.1⟩
   obtain ⟨y,hy,g,c⟩:=Jh n b.2 hn ⟨d.2.2.1,d.2.2.2⟩
   have m:y≠q.2:=by
    obtain ⟨l,r⟩:=abs_le.mp c
    unfold Far at z
    omega
   refine ⟨(x,y),⟨hx.1,hx.2,hy.1,hy.2⟩,⟨?_,a,c⟩,f,m⟩
   intro k
   exact g (congrArg (fun p:Point=>p.2) k).symm
 obtain ⟨u,A,t,hx,hy⟩:=i
 have h:Far 2 u w:=P7 (Et v t)
 have s:u≠q:=by intro e;exact hx (congrArg ku e)
 refine ⟨u,⟨A,t,tA (by decide) h,J8 (by decide) h,ks ?_⟩,s⟩
 rw [DA]
 simp [Ne.symm hx,Ne.symm hy]
def Xm {n:ℕ}{w q b:Point}(h:Start n w q b):
  (q.1≠w.1∧q.1≠b.1)∨(q.2≠w.2∧q.2≠b.2):=by
 obtain ⟨_,_,_,d,c,_,_,g⟩:=h
 by_cases i:q.1=w.1
 ·have j:q.2≠w.2:=fun h=>d (kt i h).symm
  refine ks ⟨j,?_⟩
  intro e
  have k:q.1≠b.1:=fun h=>c (kt h e)
  apply g
  rw [DA]
  exact kr ⟨e,by omega⟩
 ·by_cases a:q.1=b.1
  ·have f:q.2≠b.2:=fun h=>c (kt a h)
   refine ks ⟨?_,f⟩
   intro j
   apply g
   rw [DA]
   exact ks ⟨a,by omega⟩
  ·exact kr ⟨i,a⟩
def OI (n:ℕ)(b:ℤ):ℤ:=
 if 2*b≤(n:ℤ)-1 then (n:ℤ)-1 else 0
def OnEdge (n:ℕ)(q:Point):Prop:=
 q.1=0∨q.1=(n:ℤ)-1∨q.2=0∨q.2=(n:ℤ)-1
private def Nl {n:ℕ}{b:ℤ}
 (hn:2≤n)(_hb:0≤b∧b<n):
 (0≤OI n b∧OI n b<n)∧
 (OI n b=0∨OI n b=(n:ℤ)-1)∧
 (((n/2:ℕ):ℤ)≤OI n b-b∨((n/2:ℕ):ℤ)≤b-OI n b):=by
 unfold OI
 split <;> omega
private def Tf {n:ℕ}{w q b:Point}{y:ℤ}
  (d:OnBoard n q)(e:0≤y∧y<n)(hm:q.2≠y)
  (f:q.1≠w.1)(g:q.1≠b.1):
  WMove n w q b w (q.1,y):=by
 refine ks ⟨rfl,⟨d.1,d.2.1,e.1,e.2⟩,?_,?_,?_⟩
 ·intro c
  exact f (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
 ·intro c
  exact g (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
 ·apply (Dh _ _ _).mpr
  refine ks ⟨rfl,?_⟩
  have a:∀ t:ℤ,¬ ((q.1,t)=w∨(q.1,t)=b):=by
   rintro t (c | c)
   ·exact f (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
   ·exact g (by have hh:=congrArg (fun p:Point=>p.1) c;exact hh)
  by_cases h:q.2<y
  ·exact kr ⟨h,fun t _ _=>a t⟩
  ·exact ks ⟨by omega,fun t _ _=>a t⟩
private def OZ {n:ℕ}{w q b:Point}{x:ℤ}
  (d:OnBoard n q)(e:0≤x∧x<n)(hm:q.1≠x)
  (f:q.2≠w.2)(g:q.2≠b.2):
  WMove n w q b w (x,q.2):=by
 refine ks ⟨rfl,⟨e.1,e.2,d.2.2.1,d.2.2.2⟩,?_,?_,?_⟩
 ·intro c
  exact f (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
 ·intro c
  exact g (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
 ·apply (Dh _ _ _).mpr
  refine kr ⟨rfl,?_⟩
  have a:∀ t:ℤ,¬ ((t,q.2)=w∨(t,q.2)=b):=by
   rintro t (c | c)
   ·exact f (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
   ·exact g (by have hh:=congrArg (fun p:Point=>p.2) c;exact hh)
  by_cases h:q.1<x
  ·exact kr ⟨h,fun t _ _=>a t⟩
  ·exact ks ⟨by omega,fun t _ _=>a t⟩
def Zv (n:ℕ)(w q b:Point)(hn:4≤n)
  (h:Start n w q b)(l:Far 3 w b)
  (m:q.1≠OI n b.1)(p:q.2≠OI n b.2):
  ∃ r,WMove n w q b w r∧OnEdge n r∧Far (n/2:ℕ) r b∧
   (∃ u,BMove n w r b u)∧
   (∀ u,BMove n w r b u→u≠r∧Start n w r u∧Far (((n/2:ℕ):ℤ)-1) r u):=by
 have axis:=Xm h
 obtain ⟨s,f,g,_,_,_,_,_⟩:=h
 obtain ⟨r,mv,ho,hedge,zAE⟩:
   ∃ r,WMove n w q b w r∧OnBoard n r∧OnEdge n r∧Far (n/2:ℕ) r b:=by
  rcases axis with ⟨hw',hb'⟩ | ⟨hw',hb'⟩
  ·obtain ⟨a,c,d⟩:=Nl (by omega:2≤n) ⟨g.2.2.1,g.2.2.2⟩
   refine ⟨(q.1,OI n b.2),Tf f a p hw' hb',
    ⟨f.1,f.2.1,a.1,a.2⟩,?_,?_⟩
   ·exact ks (ks c)
   ·exact ks (ks d)
  ·obtain ⟨a,c,d⟩:=Nl (by omega:2≤n) ⟨g.1,g.2.1⟩
   refine ⟨(OI n b.1,q.2),OZ f a m hw' hb',
    ⟨a.1,a.2,f.2.2.1,f.2.2.2⟩,?_,?_⟩
   ·rcases c with hl | hr
    ·exact kr hl
    ·exact ks (kr hr)
   ·rcases d with hl | hr
    ·exact kr hl
    ·exact ks (kr hr)
 have hf:Far 2 r b:=by unfold Far at*;omega
 obtain ⟨u,v,_⟩:=MG n w r b (by omega) g l hf
 refine ⟨r,mv,hedge,zAE,⟨u,v⟩,?_⟩
 intro t i
 have st:=i.2.1
 have j:t≠r:=by
  intro e
  subst t
  exact J8 (by decide:(2:ℤ)≤2) (P7 hf) st
 have k:Far 2 w t:=Et l st
 have x:w≠r:=by
  rcases mv with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,ne,_,_⟩
  ·exact j2 (adj.1 rfl)
  ·exact Ne.symm ne
 refine ⟨j,⟨s,ho,i.1,x,Ne.symm j,Ne.symm i.2.2.1,J8 (by decide) k,?_⟩,
  Et zAE st⟩
 exact i.2.2.2.2.resolve_left j
def safe_park (n:ℕ)(w q b:Point)(hn:4≤n)
 (h:Start n w q b)(c:Far 3 w b)(d:KAdj b q):
 ∃ r,WMove n w q b w r∧OnEdge n r∧Far (n/2:ℕ) r b∧
  (∃ u,BMove n w r b u)∧
  (∀ u,BMove n w r b u→u≠r∧Start n w r u∧Far (((n/2:ℕ):ℤ)-1) r u):=by
 have near:=SY d
 have a:=h.2.2.1
 have e:=(Nl (by omega:2≤n) ⟨a.1,a.2.1⟩).2.2
 have f:=(Nl (by omega:2≤n) ⟨a.2.2.1,a.2.2.2⟩).2.2
 exact Zv n w q b hn h c (by omega) (by omega)
def z0j (n:ℕ)(w q b u:Point)(hn:2≤n)
  (start:Start n w q b)(a:KAdj w u)(j:OnBoard n u)
  (d:u≠q)(l:Far 4 w b)(k:Far 2 q b):
  WMove n w q b u q∧(∃ t,BMove n u q b t)∧
   ∀ t,BMove n u q b t→t≠q∧Start n u q t:=by
 obtain ⟨_,f,g,_,_,_,_,_⟩:=start
 have i:Far 3 u b:=P7 (Et (P7 l) a)
 obtain ⟨t,m,_⟩:=MG n u q b hn g i k
 refine ⟨kr ⟨rfl,j,a,d,tA (by decide) i,J8 (by decide) i⟩,
  ⟨t,m⟩,?_⟩
 intro v h
 have c:v≠q:=by
  intro e
  subst v
  exact J8 (by decide:(2:ℤ)≤2) (P7 k) h.2.1
 have hf:Far 2 u v:=Et i h.2.1
 exact ⟨c,j,f,h.1,d,Ne.symm c,Ne.symm h.2.2.1,
  J8 (by decide) hf,h.2.2.2.2.resolve_left c⟩
def z0d (w u b t:Point)(h:Far 7 w b)
  (a:u=w∨KAdj w u)(c:KAdj b t):Far 5 u t:=by
 rcases a with rfl | a
 ·have hf:=Et h c
  unfold Far at*
  omega
 ·exact Et (P7 (Et (P7 h) a)) c
def Ud {n:ℕ}{w q b:Point}
  (h:Start n w q b)(d:KAdj b q):
  q.1≠b.1∧q.2≠b.2:=by
 have hf:=SY d
 have c:=h.2.2.2.2.2.2.2
 have hn:=h.2.2.2.2.1
 rw [DA] at c
 constructor
 ·intro a
  have hy:q.2≠b.2:=fun hy=>hn (kt a hy)
  apply c
  refine ks ⟨a,?_⟩
  by_cases eq:q.2<b.2
  ·exact kr ⟨eq,by omega⟩
  ·exact ks ⟨by omega,by omega⟩
 ·intro hy
  have a:q.1≠b.1:=fun a=>hn (kt a hy)
  apply c
  refine kr ⟨hy,?_⟩
  by_cases eq:q.1<b.1
  ·exact kr ⟨eq,by omega⟩
  ·exact ks ⟨by omega,by omega⟩
def z0h (n:ℕ)(k:ℤ)(w q b:Point)
  (L:12≤k)(hn:2*k+1≤n∧(n:ℤ)≤2*k+2)(z:w.1≤k∧w.2≤k)
  (h:Start n w q b)(A:Far 3 w b)(B:KAdj b q):
  ∃ r,WMove n w q b w r∧
   (r.1=(n:ℤ)-1∨r.2=(n:ℤ)-1∨
    (r.1=0∧k+7≤ r.2)∨(r.2=0∧k+7≤ r.1))∧
   Far ((n:ℤ)-1-k-7) r b∧
   (∃ t,BMove n w r b t)∧
   ∀ t,BMove n w r b t→t≠r∧Start n w r t∧
    Far ((n:ℤ)-1-k-8) r t:=by
 have m:=Ud h B
 have N:=SY B
 obtain ⟨g,a,i,p,_,_,_,_⟩:=h
 have E:=z.1
 have F:=z.2
 let M:ℤ:=(n:ℤ)-1
 have hm:0≤M∧M<n:=by dsimp [M];omega
 have C:(2:ℤ)≤M-k-7:=by dsimp [M];omega
 obtain ⟨r,zQ,hrOn,zBM,zAE⟩:
   ∃ r,WMove n w q b w r∧OnBoard n r∧
    (r.1=M∨r.2=M∨(r.1=0∧k+7≤ r.2)∨(r.2=0∧k+7≤ r.1))∧
    Far (M-k-7) r b:=by
  by_cases hx:q.2≠w.2∧b.1≤k+7
  ·have c:q.1≠M:=by dsimp [M];omega
   refine ⟨(M,q.2),OZ a hm c hx.1 m.2,
    ⟨hm.1,hm.2,a.2.2.1,a.2.2.2⟩,kr rfl,?_⟩
   exact kr (by dsimp;omega)
  ·by_cases D:q.1≠w.1∧b.2≤k+7
   ·have c:q.2≠M:=by dsimp [M];omega
    refine ⟨(q.1,M),Tf a hm c D.1 m.1,
     ⟨a.1,a.2.1,hm.1,hm.2⟩,ks (kr rfl),?_⟩
    exact ks (ks (kr (by dsimp;omega)))
   ·have s:q.1≠w.1:=by
     intro e
     have l:b.1≤k+7:=by omega
     have d:q.2≠w.2:=fun ez=>p (kt e ez).symm
     exact hx ⟨d,l⟩
    have u:q.2≠w.2:=by
     intro e
     have l:b.2≤k+7:=by omega
     exact D ⟨s,l⟩
    have G:k+8≤b.1:=by omega
    have H:k+8≤b.2:=by omega
    have hf:k+7≤q.2:=by omega
    have v:q.1≠0:=by omega
    refine ⟨(0,q.2),OZ a ⟨by omega,by omega⟩ v u m.2,
     ⟨by omega,by omega,a.2.2.1,a.2.2.2⟩,
     ks (ks (kr ⟨rfl,hf⟩)),?_⟩
    refine ks (kr ?_)
    dsimp [M]
    omega
 have hf:Far 2 r b:=by unfold Far at*;omega
 obtain ⟨t,J,_⟩:=MG n w r b (by omega) i A hf
 refine ⟨r,zQ,zBM,zAE,⟨t,J⟩,?_⟩
 intro x hx
 have f:x≠r:=by
  intro e
  subst x
  exact J8 (by decide:(2:ℤ)≤2) (P7 hf) hx.2.1
 have y:w≠r:=by
  rcases zQ with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,ne,_,_⟩
  ·exact j2 (adj.1 rfl)
  ·exact Ne.symm ne
 have K:=Et A hx.2.1
 have j:=Et zAE hx.2.1
 rw [show M-k-7-1=(n:ℤ)-1-k-8 by dsimp [M];omega] at j
 exact ⟨f,⟨g,hrOn,hx.1,y,Ne.symm f,Ne.symm hx.2.2.1,
  J8 (by decide) K,hx.2.2.2.2.resolve_left f⟩,j⟩
end OMA.BH
namespace OMA.Bq
open OMA.S_oeis_a225552
def z06.start {n:ℕ}(f:z06 n)(w q b:Point):
 Start n (f.move w) (f.move q) (f.move b)↔Start n w q b:=by
 unfold Start
 simp only [f.board,f.ne,f.king,f.check]
def yP (m:ℤ)(p:Point):Point:=(p.1,m-p.2)
def start_flipY (n:ℕ)(w q b:Point):
  Start n (yP ((n:ℤ)-1) w) (yP ((n:ℤ)-1) q)
   (yP ((n:ℤ)-1) b)↔Start n w q b:=by
 exact ((Nz n).start _ _ _).trans
  (((OJ n).start _ _ _).trans ((Nz n).start _ _ _))
def z0m (n k:ℕ)(w q b:Point):
 Win n k (yP ((n:ℤ)-1) w) (yP ((n:ℤ)-1) q)
  (yP ((n:ℤ)-1) b)↔Win n k w q b:=
 qg n k w q b
def z0o (n T:ℕ)(w q b:Point)
  (start:Start n w q b)(f:∃ k,Win n k w q b)
  (d:∀ a r z:Point,Start n a r z→
   a.1≤a.2→a.2≤((n:ℤ)-1)/2→
   (∃ k,Win n k a r z)→Win n T a r z):
  Win n T w q b:=by
 let m:=(n:ℤ)-1
 have c (a r z:Point) (hz:Start n a r z)
   (ax:a.1≤ m/2) (ay:a.2≤ m/2) (hk:∃ k,Win n k a r z):
   Win n T a r z:=by
  by_cases h:a.1≤a.2
  ·exact d a r z hz h ay hk
  ·apply ((Nz n).win T a r z).mp
   apply d _ _ _ (((Nz n).start a r z).mpr hz)
   ·change a.2≤a.1
    omega
   ·exact ax
   ·obtain ⟨k,hk⟩:=hk
    exact ⟨k,((Nz n).win k a r z).mpr hk⟩
 have e (a r z:Point) (hz:Start n a r z)
   (ax:a.1≤ m/2) (hk:∃ k,Win n k a r z):
   Win n T a r z:=by
  by_cases h:a.2≤ m/2
  ·exact c a r z hz ax h hk
  ·apply (z0m n T a r z).mp
   apply c _ _ _ ((start_flipY n a r z).mpr hz) ax
   ·change m-a.2≤ m/2
    omega
   ·obtain ⟨k,hk⟩:=hk
    exact ⟨k,(z0m n k a r z).mpr hk⟩
 by_cases h:w.1≤ m/2
 ·exact e w q b start h f
 ·apply ((OJ n).win T w q b).mp
  apply e _ _ _ (((OJ n).start w q b).mpr start)
  ·change m-w.1≤ m/2
   omega
  ·obtain ⟨k,hk⟩:=f
   exact ⟨k,((OJ n).win k w q b).mpr hk⟩
end OMA.Bq
namespace Bn.AY
open Bn.Aw OMA.Bq OMA.S_oeis_a225552
private def spin (n:Nat)(f:Frame)(p:Point):Point:=
 let a:=if f.fx then xZ ((n:Int)-1) p else p
 let d:=if f.fy then yP ((n:Int)-1) a else a
 if f.sw then swap d else d
private def lR (n:Nat)(f:Frame)(P:Point→Point→Point→Prop)
 (a:∀ w q b,P (swap w) (swap q) (swap b)↔P w q b)
 (c:∀ w q b,P (xZ ((n:Int)-1) w) (xZ ((n:Int)-1) q)
  (xZ ((n:Int)-1) b)↔P w q b)
 (d:∀ w q b,P (yP ((n:Int)-1) w) (yP ((n:Int)-1) q)
  (yP ((n:Int)-1) b)↔P w q b)
 (w q b:Point):P (spin n f w) (spin n f q) (spin n f b)↔P w q b:=by
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;> simp [spin,a,c,d]
private def Zr (n:Nat)(f:Frame)(p:Square)(h:OnBoard n (A8 p)):
 A8 (AO n f p)=spin n f (A8 p):=by
 simp only [OnBoard,A8] at h
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;>
 simp [spin,AO,z0g,A8,swap,xZ,yP] <;> omega
def Rr {n:Nat}(f:Frame){w q b:Square}
 (a:OnBoard n (A8 w))(c:OnBoard n (A8 q))(d:OnBoard n (A8 b)):
 let u:=fun p=>A8 (AO n f p)
 (Start n (u w) (u q) (u b)↔Start n (A8 w) (A8 q) (A8 b))∧
 ∀ t,Win n t (u w) (u q) (u b)↔Win n t (A8 w) (A8 q) (A8 b):=by
 simp only [Zr n f w a,Zr n f q c,Zr n f b d]
 exact ⟨lR n f (Start n) (Nz n).start (OJ n).start (start_flipY n) _ _ _,
 fun t=>lR n f (Win n t) ((Nz n).win t) ((OJ n).win t)
  (z0m n t) _ _ _⟩
def FI (n:Nat)(b:Square):Prop:=b.y≤b.x∧b.x≤(n-1)/2
def I7 (n:Nat)(b:Square):FI n (AO n (zp0 n b) b):=by
 have hm (a:Nat):(if decide (a>(n-1)/2) then n-1-a else a)≤(n-1)/2:=by
  simp only [decide_eq_true_eq];split <;> omega
 let f:=zp0 n b
 let q:=z0g n f.fx f.fy b
 have c:q.x≤(n-1)/2:=hm b.x
 have d:q.y≤(n-1)/2:=hm b.y
 change FI n (if decide (q.x<q.y) then ⟨q.y,q.x⟩ else q)
 simp only [decide_eq_true_eq]
 split <;> simp only [FI] <;> omega
def M5 (n:Nat)(f:Frame)(b:Square)(c:OnBoard n (A8 b)):
  B3 n (AO n f b)=B3 n b:=by
 have a (v:Bool) (i:Nat) (hi:i<n):
   min (if v then n-1-i else i) (n-1-(if v then n-1-i else i))=min i (n-1-i):=by
  split <;> omega
 simp only [OnBoard,A8] at c
 have d:=a f.fx b.x (by omega)
 have e:=a f.fy b.y (by omega)
 by_cases h:f.sw=true <;> simp [B3,AO,z0g,h,d,e,Nat.min_comm,Nat.max_comm]
def Fe {n:Nat}{b:Square}(hn:1≤n)(h:FI n b):
 B3 n b=8*b.y/3+b.x:=by
 unfold FI at h
 unfold B3
 dsimp only
 rw [Nat.min_eq_left (show b.x≤n-1-b.x by omega),Nat.min_eq_left (show b.y≤n-1-b.y by omega),
 Nat.min_eq_right h.1,Nat.max_eq_left h.1]
def Yc {n:Nat}{b:Square}(hn:1≤n)(h:FI n b)(p:Nat):
 let e:=(b.y:Int)
 let d:=(b.x:Int)-e
 (8*e+3*(e+d))/3+((p:Int)-48)=(B3 n b:Int)+p-48:=by
 rw [Fe hn h]
 dsimp only
 omega
def z0e (n c:Nat)(a:KJ)(w q b:Square):Nat:=
 AH (a w b) (ix (2*c+3) (AG n c b q))
def WX (n c:Nat)(a:KJ)(w q b:Square):
 let f:=zp0 n b
 z0c n c a w q b=z0e n c a
  (AO n f w) (AO n f q) (AO n f b):=rfl
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
def NV (n c:Nat)(b:Square){g:KJ}{a:vT→Nat}
  (h:JE n c b (B8 n c b) g a):
  let vN:=B8 n c b
  let post:=Fn n c b (DB n c b vN) a
  Ao ((2*c+3)*(2*c+3)*vN.length) post∧aZ n c b post:=by
 obtain ⟨i,j⟩:=Lh n c b (B8 n c b) h
 refine ⟨i,?_⟩
 intro l d _ s e f hp
 exact KY d e f
  (j _ (BK d (BK e f)) 117 (by decide) (Nat.le_of_lt_succ hp)).1
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def YO (R lo:Nat):Nat:=G9 R lo R ||| G9 R (R-1) R
private def j9 {R:Nat}(a:0<R)(lo:Nat):
  JY true R (G9 R lo R) (fun x=>lo≤x):=by
 by_cases h:lo≤R
 ·obtain ⟨b,c⟩:=IQ true a h (jn R)
  exact ⟨b,fun x y hx hy=>(c x y hx hy).trans (and_iff_left hx)⟩
 ·have d:G9 R lo R=0:=by simp [G9,show R-lo=0 by omega,A9]
  rw [d]
  refine ⟨M6 _,?_⟩
  intro i j hi _
  simp [AH,show ¬ lo≤ i by omega]
def q8 {R:Nat}(a:0<R)(lo:Nat):
 JY true R (YO R lo) (fun x=>lo≤x∨x=R-1):=by
 obtain ⟨b,c⟩:=Om (j9 a lo) (j9 a (R-1))
 refine ⟨b,?_⟩
 intro x y d e
 exact (c x y d e).trans (by omega)
def Lr (m mask a:Nat):Nat:=
 mask*min DG a ||| ((A9 8 m ^^^ mask)*DG)
private def S5 {m mask:Nat}(b:Aa m mask)(a:Nat):
  Ao m (Lr m mask a)∧
  ∀ i t,i< m→t≤118→AH (Lr m mask a) i≤t→
   AH mask i=1∧a≤t:=by
 obtain ⟨f,g⟩:=Bp m
 obtain ⟨j,k⟩:=BW b (show min DG a<128 by unfold DG;omega)
 obtain ⟨hr,l⟩:=BW (Jg f b) (show DG<128 by decide)
 refine ⟨lD j hr,?_⟩
 intro i t hi n c
 rw [Lr,GC,k i hi,l i hi,IE,g i hi] at c
 by_cases h:AH mask i=1
 ·have d:=jp Nat.left_le_or c
  rw [h,ka,DG] at d
  omega
 ·have e:=jp Nat.right_le_or c
  simp [show AH mask i=0 by have:=b.2 i hi;omega,DG] at e
  omega
def O4 (c:Nat)(w b s:Square)(p:Nat):Prop:=
 let g:=w.x-b.x
 let h:=w.y-2
 let far:=fun d=>c+1+d+2≤ s.x∨s.x=2*c+2
 b.y=0∧b.x≤ w.x∧2≤ w.y∧
 (((s.y=c+2∧far (max g h))∧48+max 1 (max (g+g%2) (2*h))≤p)∨
  ((0<g∧(s.y=c+2∨far (max g (h+1))))∧49+max 1 (max (g+(g+1)%2) (1+2*h))≤p))
def OH (c:Nat)(w b:Square):
  let R:=2*c+3
  Ao (R*R) (F3 c w b)∧
  ∀ (s:Square) p,s.x<R→s.y<R→p≤118→
   AH (F3 c w b) (ix R s)≤p→O4 c w b s p:=by
 let R:=2*c+3
 let Q:=c+1
 let g:=w.x-b.x
 let h:=w.y-2
 let y:=KV R (Q+1) (Q+2)
 let far:=fun d=>YO R (Q+d+2)
 let m0:=y &&& far (max g h)
 let m1:=if g=0 then 0 else y ||| far (max g (h+1))
 let t:=48+max 1 (max (g+g%2) (2*h))
 let z:=49+max 1 (max (g+(g+1)%2) (1+2*h))
 have hr:0<R:=by omega
 have l:JY false R y (fun i=>Q+1≤ i∧i<Q+2):=
  IQ false hr (by omega:Q+1≤Q+2) (by omega:Q+2≤R)
 have hf (d:Nat):JY true R (far d) (fun x=>Q+d+2≤x∨x=R-1):=
  q8 hr _
 have u:Aa (R*R) m0:=Ea l.1 _
 have v:Aa (R*R) m1:=by
  unfold m1
  split
  ·exact M6 _
  ·exact Db l.1 (hf _).1
 obtain ⟨A,B⟩:=S5 u t
 obtain ⟨C,D⟩:=S5 v z
 have E:2*(c+1)+1=R:=by omega
 unfold F3
 simp only [E,jqa]
 split
 ·obtain ⟨n,q⟩:=BW (DH R) (show DG<128 by decide)
  refine ⟨n,?_⟩
  intro s p a e hp m
  have hi:ix R s<R*R:=BK a e
  have r:AH (z01 R) (ix R s)=1:=(Bp (R*R)).2 _ hi
  have hh:AH (z01 R*DG) (ix R s)=123:=
   (q (ix R s) hi).trans (by rw [r] <;> rfl)
  change AH (z01 R*DG) (ix R s)≤p at m
  rw [hh] at m
  omega
 ·rename_i valid
  simp only [Bool.not_eq_true',jqb,beq_iff_eq,decide_eq_true_eq,
   Bool.not_eq_false] at valid
  obtain ⟨n,q⟩:=Gh A C
  refine ⟨n,?_⟩
  intro s p a e hp m
  let i:=ix R s
  have hi:i<R*R:=BK a e
  have hh:=jp (Nat.le_of_eq (q i hi).symm) m
  have f:y.testBit (8*i)=true↔s.y=Q+1:=by
   rw [Bc l.1 hi]
   exact (l.2 s.y s.x e a).trans (by omega)
  have j (d:Nat):(far d).testBit (8*i)=true↔Q+d+2≤ s.x∨s.x=R-1:=by
   rw [Bc (hf d).1 hi]
   exact (hf d).2 s.x s.y a e
  refine ⟨valid.1,valid.2.1,valid.2.2,?_⟩
  by_cases k:AH (Lr (R*R) m0 t) i≤p
  ·obtain ⟨on,lo⟩:=B _ _ hi hp k
   rw [←Bc u hi,show m0=y &&& far (max g h) from rfl,
    kh,jqb,f,j] at on
   exact .inl ⟨on,lo⟩
  ·obtain ⟨on,lo⟩:=D i p hi hp (by omega)
   have F:0<g:=by
    by_cases G:g=0
    ·simp [m1,G,AH] at on
    ·omega
   rw [←Bc v hi,show m1=y ||| far (max g (h+1)) from if_neg (by omega),
    kl,j1,f,j] at on
   exact .inr ⟨⟨F,on⟩,lo⟩
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw
def jr {m:Nat}{f:Square→Nat}{vN:List Square}
  (h:∀ w ∈ vN,Ao m (f w)):
  Ao (m*vN.length) (BU (8*m) f vN)∧
  ∀ k i,(hk:k<vN.length)→i< m→
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
 have hf:∀ x ∈ vN.map f,x<2^(8*m):=by
  intro x a
  obtain ⟨w,b,rfl⟩:=List.mem_map.mp a
  exact (h w b).1
 obtain ⟨c,d⟩:=JN hf
 have eq (k i:Nat) (hk:k<vN.length) (hi:i< m):
   AH (BU (8*m) f vN) (m*k+i)=AH (f vN[k]) i:=by
  rw [BU,d k i (by simpa using hk) hi,List.getElem_map]
 refine ⟨⟨by simpa [BU] using c,?_⟩,eq⟩
 intro j e
 obtain ⟨k,i,hk,hi,rfl⟩:=F6 e
 rw [eq k i hk hi]
 exact (h _ (jb hk)).2 i hi
def UC (m a f d:Nat):Bool:=
 let lo:=A9 8 m
 let c:=Bj m
 let g:=f ||| (DZ c 0 f*DG)
 let zp8:=Er c (DY m) g d
 let b:=DZ c (lo*118) a &&& DZ c a lo
 let e:=DZ c a zp8
 b &&& e==b
def Zy {m a c b j:Nat}(g:Ao m a)
  (n:EI m c)(p:Ao m b)
  (h:UC m a c b=true)
  (d:j< m)(q:1≤AH a j)(r:AH a j≤118):
  (0<AH c j∧AH c j≤AH a j)∨AH b j≤AH a j:=by
 obtain ⟨hr,s⟩:=Nu n
 obtain ⟨t,u⟩:=Gh hr.1 p
 obtain ⟨k,l⟩:=Bp m
 have w:Ao m (A9 8 m):=⟨k.1,fun i hi=>by rw [l i hi];decide⟩
 obtain ⟨x,y⟩:=BW k (show 118<128 by decide)
 have le:=(Dt x g).2 j d
 have z:=(Dt g w).2 j d
 have A:=(Dt g t).2 j d
 unfold UC at h
 have e:=congrArg (fun v=>AH v j) (beq_iff_eq.mp h)
 simp only [EK,le,z,A,l j d,y j d,ka,q,r,if_true] at e
 rw [u j d,s j d] at e
 by_cases f:min (if AH c j=0 then 123 else AH c j) (AH b j)≤AH a j
 ·split at f <;> omega
 ·rw [if_neg f] at e
  exact j2 ((by decide:¬ ((1 &&& 1 &&& 0:Nat)=1 &&& 1)) e)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
def lY (n c:Nat)(a:List (Square×Square×Nat))(w q b:Square)(p:Nat):Prop:=
 ∃ (origins:List Square) (assigned k:Nat),∃ hk:k<origins.length,
 origins[k]=w∧w ∈ B8 n c b∧
 Ao ((2*c+3)*(2*c+3)*origins.length) assigned∧
 AH assigned (Dw n c k b q)=p∧
 z0i n c a b origins assigned=true
end Bn.AY
namespace OMA.zO
open OMA.S_oeis_a225552
structure Position where
 whiteKing:ℤ×ℤ
 rook:ℤ×ℤ
 blackKing:ℤ×ℤ
def wins (n:ℕ)(p:Position)(a:ℕ):Prop:=
 Win n a p.whiteKing p.rook p.blackKing
def qo {n:ℕ}{p:Position}{u v:ℕ}
 (c:u≤v):wins n p u→wins n p v:=by
 rcases p with ⟨w,q,b⟩
 change Win n u w q b→Win n v w q b
 induction u generalizing v w q b with
 | zero=>exact j2
 | succ u ih=>
 cases v with
 | zero=>omega
 | succ v=>
  intro ⟨w',q',hm,hns,hrep⟩
  refine ⟨w',q',hm,hns,fun b' hb=> ?_⟩
  obtain ⟨a,d⟩:=hrep b' hb
  exact ⟨a,ih (by omega) w' q' b' d⟩
end OMA.zO
namespace OMA.zAO
open OMA.S_oeis_a225552 OMA.Bq
private def vF (x y z:ℤ)(h:y<z)(a:ℤ×ℤ→Prop)
 (b:∀ j,y<j→j<z→ ¬ a (x,j)):Reach a (x,y) (x,z):=
 (Dh _ _ _).mpr (ks ⟨rfl,kr ⟨h,b⟩⟩)
private def j4 (x y z:ℤ)(h:z<y)(a:ℤ×ℤ→Prop)
 (b:∀ j,z<j→j<y→ ¬ a (x,j)):Reach a (x,y) (x,z):=
 (Dh _ _ _).mpr (ks ⟨rfl,ks ⟨h,b⟩⟩)
private def UA (x z y:ℤ)(h:x≠z)(a:ℤ×ℤ→Prop)
 (b:∀ j,¬ a (j,y)):Reach a (x,y) (z,y):=by
 apply (Dh _ _ _).mpr
 refine kr ⟨rfl,?_⟩
 by_cases c:x<z
 ·exact kr ⟨c,fun j _ _=>b j⟩
 ·exact ks ⟨by omega,fun j _ _=>b j⟩
private def jo {n:ℕ}{w H r b:ℤ}{s:ℤ×ℤ}
  (z:2≤H)(hr:b+2≤ r)
  (h:BMove n (w,H) (r,1) (b,0) s):
  s.2=0∧(s.1=b-1∨s.1=b+1)∧0≤ s.1:=by
 obtain ⟨⟨f,_,A,_⟩,⟨hn,a,c⟩,_,_,g⟩:=h
 change |b-s.1|≤1 at a
 change |0-s.2|≤1 at c
 obtain ⟨i,k⟩:=abs_le.mp a
 obtain ⟨l,m⟩:=abs_le.mp c
 have p:s.1-b≤1:=by omega
 have q:b-s.1≤1:=by omega
 have B:s.2≤1:=by omega
 have d:s.1≠r:=by omega
 have e:s.2=0:=by
  by_contra he
  have t:s.2=1:=by omega
  obtain ⟨x,y⟩:=s
  change y=1 at t
  subst y
  rcases g with hcap | hsafe
  ·exact d (congrArg ku hcap)
  ·apply hsafe
   apply UA r x 1 (Ne.symm d)
   intro j u
   have C:(1:ℤ)=H:=congrArg kv u
   omega
 have v:s.1≠b:=by
  intro he
  apply hn
  exact kt he.symm e.symm
 exact ⟨e,by omega,f⟩
private def XJ {n:ℕ}{w H r b:ℤ}
  (i:2≤H)(j:0≤b)(hr:b+2≤ r)(d:r<n)
  (hn:1≤n):∃ s,BMove n (w,H) (r,1) (b,0) s:=by
 let x:=if b=0 then b+1 else b-1
 have a:x=b+1∨x=b-1:=by dsimp [x];split <;> simp
 have f:0≤x:=by dsimp [x];split <;> omega
 have c:x<n:=by rcases a with h | h <;> omega
 have g:x≠r:=by rcases a with h | h <;> omega
 refine ⟨(x,0),⟨f,c,by omega,by omega⟩,?_,?_,?_,ks ?_⟩
 ·refine ⟨?_,?_,by simp⟩
  ·intro e
   have k:b=x:=congrArg ku e
   rcases a with h | h <;> omega
  ·rcases a with h | h <;> simp [h,abs_of_nonneg,abs_of_nonpos]
 ·intro e
  have:(0:ℤ)=H:=congrArg kv e
  omega
 ·rintro ⟨_,_,he⟩
  change |0-H|≤1 at he
  rw [abs_of_nonpos (by omega)] at he
  omega
 ·rw [DA]
  simp [Ne.symm g]
private def OO {n:ℕ}{w H c a r b:ℤ}
  (d:0≤ c∧c<n)(e:2≤a∧a<n)
  (f:KAdj (w,H) (c,a)):WMove n (w,H) (r,1) (b,0) (c,a) (r,1):=by
 refine kr ⟨rfl,⟨d.1,d.2,by omega,e.2⟩,f,?_,?_,?_⟩
 ·intro h;have:a=1:=congrArg kv h;omega
 ·intro h;have:a=0:=congrArg kv h;omega
 ·rintro ⟨_,_,h⟩
  change |a-0|≤1 at h
  rw [abs_of_nonneg (by omega)] at h
  omega
private def j5 {n:ℕ}{w H r a b:ℤ}
  (hr:a≠r)(c:0≤ a∧a<n)(e:2≤H)(hn:1<n):
  WMove n (w,H) (r,1) (b,0) (w,H) (a,1):=by
 refine ks ⟨rfl,⟨c.1,c.2,by omega,by omega⟩,?_,?_,?_⟩
 ·intro h;have:(1:ℤ)=H:=congrArg kv h;omega
 ·intro h;have:(1:ℤ)=0:=congrArg kv h;omega
 ·apply UA r a 1 (Ne.symm hr)
  intro j d
  rcases d with h | h
  ·have:(1:ℤ)=H:=congrArg kv h;omega
  ·have:(1:ℤ)=0:=congrArg kv h;omega
private def jD {n k:ℕ}{w r:ℤ}
  (z:0≤ w)(hr:w+2≤ r)(c:r<n):
  Win n (k+1) (w,2) (r,1) (w,0):=by
 refine ⟨(w,2),(r,0),ks ⟨rfl,⟨by omega,c,by omega,by omega⟩,?_,?_,?_⟩,
  kr ?_,?_⟩
 ·intro e
  have:(0:ℤ)=2:=congrArg kv e
  omega
 ·intro e
  have:r=w:=congrArg ku e
  omega
 ·exact j4 r 1 0 (by omega) _ (by intro j h1 h2;omega)
 ·apply UA r w 0 (by omega)
  intro j e
  have:(0:ℤ)=2:=congrArg kv e
  omega
 ·intro s i
  exfalso
  obtain ⟨⟨_,_,A,_⟩,⟨ne,f,g⟩,_,l,m⟩:=i
  change |w-s.1|≤1 at f
  change |0-s.2|≤1 at g
  obtain ⟨p,q⟩:=abs_le.mp f
  obtain ⟨t,u⟩:=abs_le.mp g
  have b:w-s.1≤1:=by omega
  have a:s.1-w≤1:=by omega
  have d:s.2=0∨s.2=1:=by omega
  obtain ⟨x,y⟩:=s
  rcases d with h | h
  ·change y=0 at h
   subst y
   rcases m with e | e
   ·have B:x=r:=congrArg ku e
    change x-w≤1 at a
    omega
   ·apply e
    apply UA r x 0
    ·change x-w≤1 at a
     omega
    ·intro j v
     have:(0:ℤ)=2:=congrArg kv v
     omega
  ·change y=1 at h
   subst y
   apply l
   refine ⟨by simp,?_,by simp⟩
   change |x-w|≤1
   change w-x≤1 at b
   change x-w≤1 at a
   exact abs_le.mpr ⟨by omega,by omega⟩
private def Yy {x y:ℤ}(a:x-1≤y)(b:y≤x+1): |x-y|≤1:=
 abs_le.mpr ⟨by omega,by omega⟩
private def UF {n k:ℕ}{w H b h g a:ℤ}{q:ℤ×ℤ}
  (hm:WMove n (w,H) q (b,0) (h,g) (a,1))
  (i:0≤b)(c:2≤g)(d:b+2≤ a)(f:a<n)
  (next:∀ u:ℤ,0≤ u→(u=b-1∨u=b+1)→Win n k (h,g) (a,1) (u,0)):
  Win n (k+1) (w,H) q (b,0):=by
 refine ⟨(h,g),(a,1),hm,ks (XJ c i d f (by omega)),?_⟩
 intro s j
 obtain ⟨l,dx,m⟩:=jo c d j
 refine ⟨?_,?_⟩
 ·intro e
  have:s.2=1:=congrArg kv e
  omega
 ·have p:s=(s.1,0):=kt rfl l
  exact p ▸ next s.1 m dx
private def z0k (w b:ℤ):ℤ:=
 if w=b then w+1 else if w=b+1 then w else w-1
private def z0u {w b h M K u:ℤ}(_hb:0≤b)(d:b≤w)
 (e:0≤h)(f:w≤M)(g:b+h≤M)(hp:w+(w-b)%2≤K+1)(i:b+2*h≤K+1)
 (j:¬(h=0∧w=b))(c:u=b-1∨u=b+1):
 let v:=z0k w b
 let a:=max 0 (h-1)
 u≤v∧u+a≤M∧v+(v-u)%2≤K∧u+2*a≤K:=by
 dsimp [z0k]
 split <;> (try split) <;> rcases c with c|c <;> omega
private def OV (n k:ℕ)(M:ℤ):
  ∀ w b h r:ℤ,0≤b→b≤ w→0≤h→w≤M→b+h≤M→
   M+2≤ r→ r<n→M+3<n→h+2<n→
   0<k→w+(w-b)%2≤k→b+2*h≤k→
   Win n k (w,h+2) (r,1) (b,0):=by
 induction k with
 | zero=>intros;omega
 | succ k ih=>
  intro w b h r hb hw hh hM hMb hr hrn hMn hn _ hp hq
  by_cases done:h=0∧w=b
  ·obtain ⟨rfl,rfl⟩:=done
   exact jD hb (by omega) hrn
  let v:=z0k w b
  let a:=max 0 (h-1)
  have vw:0≤v∧v≤M∧w-1≤v∧v≤w+1:=by
   dsimp [v,z0k];split <;> (try split) <;> omega
  have ay:0≤a∧a+2<n∧h-1≤a∧a≤h:=by dsimp [a];omega
  have kk:0<k:=by omega
  have go {t:ℤ}(ht:M+2≤t)(htn:t<n)
    (mv:WMove n (w,h+2) (r,1) (b,0) (v,a+2) (t,1)):
    Win n (k+1) (w,h+2) (r,1) (b,0):=by
   apply UF mv hb (by omega) (by omega) htn
   intro u hu du
   obtain ⟨f,g,p,q⟩:=z0u (K:=(k:Int)) hb hw hh hM hMb hp hq done du
   exact ih v u a t hu f ay.1 vw.2.1 g ht htn hMn ay.2.1 kk p q
  by_cases wait:h=0∧w=b+1
  ·let t:=if r=M+2 then M+3 else M+2
   have rt:M+2≤t∧t<n∧t≠r:=by dsimp [t];split <;> omega
   apply go rt.1 rt.2.1
   have ev:v=w:=by
    have e:w≠b:=by have:=wait.2;omega
    simp only [v,z0k,if_neg e,if_pos wait.2]
   have ea:a=0:=by simp [a,wait.1]
   rw [ev,ea,wait.1]
   exact j5 rt.2.2 ⟨by omega,rt.2.1⟩ (by decide) (by omega)
  ·apply go hr hrn
   refine OO ⟨vw.1,lt_of_le_of_lt vw.2.1 (by omega)⟩ ⟨by omega,ay.2.1⟩
    ⟨?_,Yy vw.2.2.1 vw.2.2.2,Yy (by omega) (by omega)⟩
   intro e
   have x:w=v:=congrArg ku e
   have y:h+2=a+2:=congrArg kv e
   have h0:h=0:=by dsimp [a] at y;omega
   apply wait ⟨h0,?_⟩
   by_contra h1
   have h2:w≠b:=fun eq=>done ⟨h0,eq⟩
   simp only [v,z0k,if_neg h2,if_neg h1] at x
   omega
def jg (n:ℕ)(b g h r:ℤ)
  (f:0≤b)(j:0≤g)(i:0≤h)(hn:h+2<n)
  (hr:b+max g h+2≤ r)(e:r<n)(d:b+max g h+3<n):
  Win n (b+max 1 (max (g+g%2) (2*h))).toNat (b+g,h+2) (r,1) (b,0):=by
 have a:g≤ max g h:=le_max_left _ _
 have c:h≤ max g h:=le_max_right _ _
 have v:1≤ max 1 (max (g+g%2) (2*h)):=le_max_left _ _
 have p:g+g%2≤ max 1 (max (g+g%2) (2*h)):=
  le_trans (le_max_left _ _) (le_max_right _ _)
 have q:2*h≤ max 1 (max (g+g%2) (2*h)):=
  le_trans (le_max_right _ _) (le_max_right _ _)
 apply OV n _ (b+max g h) (b+g) b h r f (by omega) i
  (by omega) (by omega) hr e d hn
 ·omega
 ·omega
 ·omega
private def qQ {n:ℕ}{w H b a d:ℤ}
  (f:2≤H)(hn:1<n)(hr:0≤ a∧a<n)(g:w< a)(i:b< a)
  (k:d≠1):WMove n (w,H) (a,d) (b,0) (w,H) (a,1):=by
 refine ks ⟨rfl,⟨hr.1,hr.2,by omega,by omega⟩,?_,?_,?_⟩
 ·intro e;have:(1:ℤ)=H:=congrArg kv e;omega
 ·intro e;have:(1:ℤ)=0:=congrArg kv e;omega
 ·have c (j:ℤ):¬ ((a,j)=(w,H)∨(a,j)=(b,0)):=by
   rintro (e | e)
   ·have:a=w:=congrArg ku e;omega
   ·have:a=b:=congrArg ku e;omega
  by_cases h:d<1
  ·exact vF a d 1 h _ (fun j _ _=>c j)
  ·exact j4 a d 1 (by omega) _ (fun j _ _=>c j)
def jt (n:ℕ)(b g h:ℤ)(q:ℤ×ℤ)
  (k:0≤b)(x:0<g)(l:0≤h)(m:h+2<n)(i:OnBoard n q)
  (d:b+max g (h+1)+3<n)
  (e:q.2=1∨b+max g (h+1)+2≤q.1):
  Win n (1+b+max 1 (max (g+(g+1)%2) (1+2*h))).toNat
   (b+g,h+2) q (b,0):=by
 let w:=b+g
 let M:=b+max g (h+1)
 let t:=max 1 (max (g+(g+1)%2) (1+2*h))
 have p:w≤M:=by dsimp [M,w];exact Int.add_le_add_left (le_max_left _ _) _
 have y:b+h+1≤M:=by
  have a:h+1≤ max g (h+1):=le_max_right _ _
  dsimp [M];omega
 have z:1≤t:=le_max_left _ _
 have A:g+(g+1)%2≤t:=le_trans (le_max_left _ _) (le_max_right _ _)
 have B:1+2*h≤t:=le_trans (le_max_right _ _) (le_max_right _ _)
 obtain ⟨rx,f⟩:=q
 change f=1∨M+2≤ rx at e
 change Win n (1+b+t).toNat (w,h+2) (rx,f) (b,0)
 have c:(1+b+t).toNat=(b+t).toNat+1:=by omega
 rw [c]
 obtain ⟨r,hr,hrn,hm⟩:∃ r:ℤ,M+2≤ r∧r<n∧
   WMove n (w,h+2) (rx,f) (b,0) (w,h+2) (r,1):=by
  by_cases j:f=1
  ·subst f
   let r:=if rx=M+2 then M+3 else M+2
   have hr:M+2≤ r∧r<n:=by dsimp [r];split <;> omega
   have s:r≠rx:=by dsimp [r];split <;> omega
   exact ⟨r,hr.1,hr.2,j5 s ⟨by omega,hr.2⟩ (by omega) (by omega)⟩
  ·have hr:M+2≤ rx:=e.resolve_left j
   exact ⟨rx,hr,i.2.1,qQ (by omega) (by omega) ⟨i.1,i.2.1⟩
    (by omega) (by omega) j⟩
 apply UF hm k (by omega) (by omega) hrn
 intro u v C
 exact OV n _ M w u h r v (by omega) l p (by omega) hr hrn d m
  (by omega) (by omega) (by omega)
end OMA.zAO
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552 OMA.zAO
def UG {n a b:Nat}{w q z:Int×Int}(h:a≤b)
 (c:Win n a w q z):Win n b w q z:=
 OMA.zO.qo (p:=⟨w,q,z⟩) h c
private def z0s {n c y:Nat}(a:2≤ c)
 (h:B6 n c 0 y=c+2):y=1:=by
 simp only [B6,beq_iff_eq] at h
 split at h
 ·omega
 split at h <;> omega
private def ZH {n c x r d:Nat}(hr:x+d+3<n)
 (h:c+1+d+2≤B6 n c x r∨B6 n c x r=2*c+2):x+d+2≤ r:=by
 simp only [B6,beq_iff_eq] at h
 split at h
 ·omega
 split at h <;> omega
private theorem btAxes {n c x i j:Nat}(r:c≤9)(s:x≤ i)(m:2≤ j)
 (u:i-x< c)(v:j-0< c)(hn:25≤ n):
 let g:=i-x
 let h:=j-2
 g≤8∧h≤6∧(x:Int)+g=i∧(h:Int)+2=j∧(h:Int)+2< n:=by
 dsimp only
 omega
private theorem btRoom {n x g h:Nat} (hn:25≤ n)(l:x≤(n-1)/2)(a:g≤8)(b:h≤8):
 x+max g h+3< n∧(x:Int)+max (g:Int) (h:Int)+3< n:=by omega
private theorem btFar {x g h u:Nat} (a:x+max g h+2≤ u):
 (x:Int)+max (g:Int) (h:Int)+2≤ u:=by omega
private theorem btPay0 {g h p:Nat} (x:Nat)(a:48+max 1 (max (g+g%2) (2*h))≤ p):
 ((x:Int)+max 1 (max ((g:Int)+(g:Int)%2) (2*(h:Int)))).toNat≤ x+p-48:=by omega
private theorem btPay1 {g h p:Nat} (x:Nat)(a:49+max 1 (max (g+(g+1)%2) (1+2*h))≤ p):
 (1+(x:Int)+max 1 (max ((g:Int)+((g:Int)+1)%2) (1+2*(h:Int)))).toNat≤ x+p-48:=by omega
def bT {n c p:Nat}{w q b:Square}(hn:25≤ n)(e:2≤ c)(r:c≤9)
  (hf:FI n b)(k:BT c b w=true)(f:OnBoard n (A8 q))
  (a:O4 c w b (AG n c b q) p):
  Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
 obtain ⟨d,s,t,a⟩:=a
 rw [Fe (jp (by decide) hn) hf,d,Nat.mul_zero,Nat.zero_div,Nat.zero_add]
 have l:=hf.2
 simp only [BT,decide_eq_true_eq,max_lt_iff,d] at k
 simp only [AG,d] at a
 let g:=w.x-b.x
 let h:=w.y-2
 obtain ⟨u,v,X,Y,N⟩:=btAxes r s t k.1.2 k.2.2 hn
 have i:((b.x:Int)+g,(h:Int)+2)=A8 w:=kt X Y
 have j:((b.x:Int),0)=A8 b:=kt rfl (by simp [A8,d])
 have m:(q.x:Int)<n:=f.2.1
 rcases a with ⟨⟨ey,ex⟩,hp⟩ | ⟨⟨pos,hp⟩,zp8⟩
 ·obtain ⟨c0,room⟩:=btRoom (g:=g) (h:=h) hn l u (jp v (by decide))
  have far:=btFar (ZH c0 ex)
  have eq:((q.x:Int),1)=A8 q:=kt rfl (by simp [A8,z0s e ey])
  have res:=jg n b.x g h q.x (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
   (Int.ofNat_nonneg _) N far m room
  rw [i,j,eq] at res
  exact UG (btPay0 _ hp) res
 ·obtain ⟨c1,room⟩:=btRoom (g:=g) (h:=h+1) hn l u (jp (Nat.succ_le_succ v) (by decide))
  rw [Nat.cast_add,Nat.cast_one] at room
  have yQ:(A8 q).2=1∨(b.x:Int)+max (g:Int) ((h:Int)+1)+2≤(A8 q).1:=by
   rcases hp with ey | ex
   ·exact .inl (by simp [A8,z0s e ey])
   ·have far:=btFar (ZH c1 ex)
    exact ks (by simpa only [A8,Nat.cast_add,Nat.cast_one] using far)
  have res:=jt n b.x g h (A8 q) (Int.ofNat_nonneg _) (by exact_mod_cast pos)
   (Int.ofNat_nonneg _) N f room yQ
  rw [i,j] at res
  exact UG (btPay1 _ zp8) res
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
end Bn.AY
namespace OMA.B7
def depth (e:Int):=if e<12 then e else 12+e % 3
def zp5 (b g:Int):=min b (max 14 (20-g))
def margin (b g:Int):=min g (max 7 (20-b))
def clock (n:Int):=2*n-3+(n+1) / 2-n / 6
def z03 (e b g r s:Int):=
 clock (2*(e+b+g)+r+1)- s-(8*e+3*(e+b)) / 3
structure Cut (e b g E B J:Int):Prop where
 de:0≤E∧E≤e∧E % 3=e % 3∧(E=e∨12≤E)
 db:0≤B∧B≤b∧(B=b∨14≤B)
 dg:0≤J∧J≤g∧(J=g∨7≤J)
 small:E≤14
 tail:B+J≤21
 long:B=b∧J=g∨20≤B+J
 zR:12≤E+B+J∧E+B+J≤35
def trim {e b g:Int}(a:0≤e)(c:0≤b)(d:0≤g)
 (f:12≤e+b+g):
 Cut e b g (depth e) (zp5 b g) (margin (zp5 b g) g):=by
 unfold depth zp5 margin
 split <;> constructor <;> omega
variable {e b g E B J r:Int}
def Cut.key (h:Cut e b g E B J){a c m:Int}
 (ha:a≤10)(hc:c≤12)(hm:m≤7):
 min E c=min e c∧min (E+B) c=min (e+b) c∧
 min (B+J) m=min (b+g) m∧min J m=min g m∧min B a=min b a∧
 E % 3=e % 3:=by
 obtain ⟨h₁,h₂,h₃,-,-,-,-⟩:=h
 omega
def Cut.pay (h:Cut e b g E B J)(r s S:Int)
 (dt:s-S≤(e-E)+2*((b-B)+(g-J))):
 z03 E B J r S≤ z03 e b g r s:=by
 obtain ⟨h₁,h₂,h₃,-,-,-,-⟩:=h
 unfold z03 clock
 omega
structure zBP (L δ p d t skip:Int):Prop where
 off:-1≤ δ∧δ≤2
 king:-d≤p∧p≤d
 DX0:-t≤L+δ-p∧L+δ-p≤t
 ahead:p=d→t≤L+δ-p+skip
 behind:p=-d→t≤p-(L+δ)+skip
structure Chase (e b g r d t st ch j δ η p q:Int):Prop where
 side:0≤ r∧r≤1
 contact:5≤d∧d≤6
 zE:0≤ st∧st≤2∧0≤ ch∧ch≤2
 detour:0≤j∧j≤1∧(st=0∨j=0)
 centers:δ≤ r+1∧η≤ r+1
 turns:1≤t∧t+d≤b+g+r+4
 delay:0<j→0< ch→7≤t
 second:2≤ st+ch→e+r-2≤t+st
 third:3≤ st+ch→2*e+b+g+2*r-3≤t+st
 fourth:4≤ st+ch→3*e+2*(b+g)+3*r-4≤t+st
 nearAxis:zBP (b+g) δ p d t (ch+j)
 farAxis:zBP g η q d t (ch+j)
 critical:p=d∨p=-d∨q=d∨q=-d
variable {d t st ch j δ η p q:Int}
def Chase.cut (w:Chase e b g r d t st ch j δ η p q)
  (h:Cut e b g E B J):
  Chase E B J r d (t-((b-B)+(g-J))) st ch j δ η p q:=by
 obtain ⟨⟨hE,leE,-,-⟩,⟨hB,leB,zAX⟩,⟨hJ,leJ,zAY⟩,h₁,-,h₂,-⟩:=h
 obtain ⟨hr,C,hp,y,D,H,i,k,l,hf,m,z,A⟩:=w
 refine ⟨hr,C,hp,y,D,?_,?_,?_,?_,?_,?_,?_,A⟩
 all_goals
  obtain ⟨hjn,hj1,-⟩:=y
  clear A
  have K:=m.DX0
  have s:=m.off
  have u:=m.king
  have v:b+g-7≤t:=by omega
  have n:B+J=b+g∨13≤t-((b-B)+(g-J)):=by omega
  clear h₂
 ·clear i k l hf zAX zAY;omega
 ·intro a c;specialize i a c;clear k l hf zAX zAY;omega
 ·intro a;specialize k a;clear i l hf zAX zAY;omega
 ·intro a;specialize l a;clear i k hf zAX zAY;omega
 ·intro a;specialize hf a;clear i k l zAX zAY;omega
 ·clear i k l hf zAX zAY
  obtain ⟨-,-,-,ha,hz⟩:=m
  refine ⟨s,u,?_,?_,?_⟩
  ·omega
  ·intro a;specialize ha a;omega
  ·intro a;specialize hz a;omega
 ·clear i k l hf
  obtain ⟨x,F,z,ha,hz⟩:=z
  refine ⟨x,F,?_,?_,?_⟩
  ·by_cases f:B=b
   ·omega
   ·have G:q<d:=by
     apply Int.lt_of_not_ge;intro ng
     specialize ha (by omega)
     omega
    omega
  ·intro a;specialize ha a;omega
  ·intro a;specialize hz a;omega
def Dl (r L p:Int):=min p (2*L+r-p)
def vP (e b g r p q:Int):=
 min (e+Dl r (b+g) p) (e+b+Dl r g q)
def vV (e b g r p q:Int):=
 max (e+Dl r (b+g) p) (e+b+Dl r g q)
def T8 {L l p r:Int}(hr:0≤ r)(hp:-6≤p∧p≤6)
 (a:0≤l)(b:l≤L)(h:l=L∨7≤l):
 -6≤Dl r L p∧Dl r L p≤6∧
 Dl r l p=Dl r L p:=by
 unfold Dl
 omega
def Cut.stage (h:Cut e b g E B J)(hr:0≤ r)
  (hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6):
  vP E B J r p q=vP e b g r p q-(e-E)∧
  vV E B J r p q=vV e b g r p q-(e-E)- (b-B)∧
  (vV e b g r p q=vP e b g r p q+1→B=b):=by
 obtain ⟨-,⟨b₀,b₁,b₂⟩,⟨g₀,g₁,g₂⟩,-,-,_,-⟩:=h
 obtain ⟨d,f,a⟩:=T8 (l:=B+J) (L:=b+g) hr hp
  (by omega) (by omega) (by omega)
 obtain ⟨i,j,c⟩:=T8 hr hq g₀ g₁ g₂
 unfold vP vV
 rw [a,c]
 omega
end OMA.B7
namespace OMA.B7
def q6 {n:Nat}(hn:24<n):
 clock n=((2*n-3+(n+1)/2-n/6:Nat):Int):=by
 unfold clock
 omega
def Xy {n:Nat}(hn:24<n):
 12≤((n-1)/2:Nat)∧((n-1)%2:Nat)≤1∧
 (n:Int)=2*(((n-1)/2:Nat):Int)+(((n-1)%2:Nat):Int)+1:=by
 omega
end OMA.B7
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552 OMA.B7
def B4 (p:Int×Int):Square:=⟨p.1.toNat,p.2.toNat⟩
def Dj {n:Nat}{p:Int×Int}(hp:OnBoard n p):
 A8 (B4 p)=p:=kt (by simp [A8,B4,ja hp.1])
  (by simp [A8,B4,ja hp.2.2.1])
def z07 (n s:Nat)(b:Square):Int:=
 let u:=AO n (zp0 n b) b
 z03 u.y ((u.x:Int)-u.y) ((((n-1)/2:Nat):Int)-u.x) ((n-1)%2:Nat) s
def z0v {n s p:Nat}{b:Square}(hn:25≤n)
 (a:OnBoard n (A8 b))(hp:(p:Int)-48≤ z07 n s b):
 B3 n b+p-48≤2*n-3+(n+1)/2-n/6-s:=by
 let u:=AO n (zp0 n b) b
 have hf:=I7 n b
 have e:=Yc (by omega) hf p
 dsimp only at e
 unfold z07 z03 at hp
 dsimp only at hp
 rw [show 2*((u.y:Int)+((u.x:Int)-u.y)+((((n-1)/2:Nat):Int)-u.x))+
  ((n-1)%2:Nat)+1=(n:Int) by omega,q6 hn] at hp
 rw [← M5 n (zp0 n b) b a]
 omega
end Bn.AY
namespace Bn.D9
open OMA.Bq
def BZ (c n b:ℤ):ℤ×ℤ:=
 (min (c+2) b,min (c+2) (n-1-b))
def Fd {c n b n' b':ℤ}(a:BZ c n b=BZ c n' b')
  (source:ℤ):
  Da c n b source↔Da c n' b' source:=by
 have d:=congrArg ku a
 have hr:=congrArg kv a
 dsimp [BZ] at d hr
 have e:clip c (1-b)=clip c (1-b'):=by
  unfold clip
  omega
 have f:clip c (n-2-b)=clip c (n'-2-b'):=by
  unfold clip
  omega
 simp only [Da,e,f]
def Uv {c n b n' b':ℤ}(d:BZ c n b=BZ c n' b')
 (a source dest:ℤ):
 Ja c n b a source dest↔Ja c n' b' a source dest:=by
 have e:=congrArg ku d
 have hr:=congrArg kv d
 dsimp [BZ] at e hr
 have f:(c+2≤b)↔(c+2≤b'):=by omega
 have g:(b+c+1<n-1)↔(b'+c+1<n'-1):=by omega
 simp only [Ja,f,g]
def NG {c n b n' b':ℤ}(k:BZ c n b=BZ c n' b')
  (g:1≤ c)(hn:3≤n)(l:3≤n')
  (m:0≤b∧b<n)(f:0≤b'∧b'<n')
  (d source dest:ℤ)(i:-1≤ d)(j:d≤1):
  (∃ p:ℤ,(0≤p∧p<n)∧encode c n b p=source∧
    encode c n (b+d) p=dest)↔
  (∃ p:ℤ,(0≤p∧p<n')∧encode c n' b' p=source∧
    encode c n' (b'+d) p=dest):=by
 have z02:(∃ p:ℤ,(0≤p∧p<n)∧encode c n b p=source)↔
   (∃ p:ℤ,(0≤p∧p<n')∧encode c n' b' p=source):=
  (El c n b source (by omega) hn).symm.trans
   ((Fd k source).trans (El c n' b' source (by omega) l))
 constructor
 ·intro h
  have hh:=h
  obtain ⟨p,hp,e,_⟩:=hh
  have a:∃ p:ℤ,(0≤p∧p<n)∧encode c n b p=source:=
   ⟨p,hp,e⟩
  have zAM:=(Kd c n b d source dest g (by omega) m i j a).mpr h
  exact (Kd c n' b' d source dest g (by omega) f i j
   (z02.mp a)).mp ((Uv k d source dest).mp zAM)
 ·intro h
  have hh:=h
  obtain ⟨p,hp,e,_⟩:=hh
  have a:∃ p:ℤ,(0≤p∧p<n')∧encode c n' b' p=source:=
   ⟨p,hp,e⟩
  have zAM:=(Kd c n' b' d source dest g (by omega) f i j a).mpr h
  exact (Kd c n b d source dest g (by omega) m i j
   (z02.mpr a)).mp ((Uv k d source dest).mpr zAM)
def Ih {c n b n' b' e:ℤ}(f:BZ c n b=BZ c n' b')
 (a:-(c+2)<e)(d:e< c+2):
 ((0≤b+e∧b+e<n)↔(0≤b'+e∧b'+e<n'))∧
  encode c n b (b+e)=encode c n' b' (b'+e):=by
 have g:=congrArg ku f
 have hr:=congrArg kv f
 dsimp [BZ] at g hr
 have h:(b+e=0)↔(b'+e=0):=by omega
 have i:(b+e=n-1)↔(b'+e=n'-1):=by omega
 refine ⟨by omega,?_⟩
 simp only [encode,h,i,show b+e-b=e by omega,show b'+e-b'=e by omega]
def GZ {c n b n' b':ℤ}
 (hf:c+2≤n-1-b)(a:c+2≤n'-1-b')
 (d:min (c+2) b=min (c+2) b'):
 BZ c n b=BZ c n' b':=by
 unfold BZ
 rw [d,min_eq_left hf,min_eq_left a]
open OMA.S_oeis_a225552 in
def Pd (c:ℤ)(n:ℕ)(z00 shift source dest:Point):Prop:=
 ∃ p:Point,OnBoard n p∧Ac c n z00 p=source∧
 Ac c n (z00.1+shift.1,z00.2+shift.2) p=dest
private def Sz (c:ℤ)(n:ℕ)(a d u v:Point):
  Pd c n a d u v↔
   (∃ p:ℤ,(0≤p∧p<n)∧encode c n a.1 p=u.1∧
    encode c n (a.1+d.1) p=v.1)∧
   (∃ p:ℤ,(0≤p∧p<n)∧encode c n a.2 p=u.2∧
    encode c n (a.2+d.2) p=v.2):=by
 constructor
 ·rintro ⟨p,h,h₀,h₁⟩
  exact ⟨⟨p.1,⟨h.1,h.2.1⟩,congrArg ku h₀,congrArg ku h₁⟩,
   ⟨p.2,⟨h.2.2.1,h.2.2.2⟩,congrArg kv h₀,congrArg kv h₁⟩⟩
 ·rintro ⟨⟨x,hx,hxu,hxv⟩,⟨y,hy,hyu,hyv⟩⟩
  exact ⟨(x,y),⟨hx.1,hx.2,hy.1,hy.2⟩,kt hxu hyu,kt hxv hyv⟩
open OMA.S_oeis_a225552 in
def PV {c:ℤ}{n n':ℕ}{a g:Point}
  (j:BZ c n a.1=BZ c n' g.1)
  (k:BZ c n a.2=BZ c n' g.2)
  (i:1≤ c)(hn:3≤n)(l:3≤n')
  (h:OnBoard n a)(b:OnBoard n' g)
  (d u v:Point)(e:-1≤d.1∧d.1≤1)(f:-1≤d.2∧d.2≤1):
  Pd c n a d u v↔Pd c n' g d u v:=by
 rw [Sz,Sz]
 exact and_congr
  (NG j i (by omega) (by omega) ⟨h.1,h.2.1⟩ ⟨b.1,b.2.1⟩
   d.1 u.1 v.1 e.1 e.2)
  (NG k i (by omega) (by omega) ⟨h.2.2.1,h.2.2.2⟩ ⟨b.2.2.1,b.2.2.2⟩
   d.2 u.2 v.2 f.1 f.2)
end Bn.D9
namespace OMA.Bq
open OMA.S_oeis_a225552 Bn.D9
def AS (a d:Point):Point:=(a.1+d.1,a.2+d.2)
def Bl (c:ℤ)(d:Point):Prop:=
 -c<d.1∧d.1< c∧-c<d.2∧d.2< c
private def Rd (c:ℤ)(n:ℕ)(a d:Point)
 (h:Bl c d):
 D8 c n a.1 (AS a d).1∧
  D8 c n a.2 (AS a d).2:=by
 unfold Bl at h
 unfold D8 AS
 exact ⟨ks (ks ⟨by omega,by omega⟩),
 ks (ks ⟨by omega,by omega⟩)⟩
def Ej {c:ℤ}{n n':ℕ}{a b d:Point}
  (i:BZ c n a.1=BZ c n' b.1)
  (j:BZ c n a.2=BZ c n' b.2)(h:Bl c d):
  (OnBoard n (AS a d)↔OnBoard n' (AS b d))∧
  Ac c n a (AS a d)=Ac c n' b (AS b d):=by
 unfold Bl at h
 obtain ⟨f,l⟩:=Ih (e:=d.1) i (by omega) (by omega)
 obtain ⟨g,m⟩:=Ih (e:=d.2) j (by omega) (by omega)
 refine ⟨?_,kt l m⟩
 constructor <;> intro k
 ·have x:=f.mp ⟨k.1,k.2.1⟩
  have y:=g.mp ⟨k.2.2.1,k.2.2.2⟩
  exact ⟨x.1,x.2,y.1,y.2⟩
 ·have x:=f.mpr ⟨k.1,k.2.1⟩
  have y:=g.mpr ⟨k.2.2.1,k.2.2.2⟩
  exact ⟨x.1,x.2,y.1,y.2⟩
def Mv {c:ℤ}{n:ℕ}{a d q:Point}
  (l:1≤ c)(hn:2≤n)(f:Bl c d)
  (b:OnBoard n q)(e:OnBoard n (AS a d)):
  Ac c n a q=Ac c n a (AS a d)↔q=AS a d:=by
 obtain ⟨g,i⟩:=Rd c n a d f
 have j:=J7 c n a.1 q.1 (AS a d).1 (by omega) (by omega)
  ⟨b.1,b.2.1⟩ ⟨e.1,e.2.1⟩ g
 have k:=J7 c n a.2 q.2 (AS a d).2 (by omega) (by omega)
  ⟨b.2.2.1,b.2.2.2⟩ ⟨e.2.2.1,e.2.2.2⟩ i
 exact ⟨fun h=>kt (j.mp (congrArg ku h)) (k.mp (congrArg kv h)),
  congrArg (Ac c n a)⟩
def Mt {c:ℤ}{n:ℕ}{a w z q:Point}
  (f:1≤ c)(hn:2≤n)(g:Bl c w)(h:Bl c z)
  (b:OnBoard n (AS a w))(d:OnBoard n q)
  (e:OnBoard n (AS a z)):
  Attacked (Ac c n a (AS a w)) (Ac c n a q)
   (Ac c n a (AS a z))↔
  Attacked (AS a w) q (AS a z):=by
 obtain ⟨i,j⟩:=Rd c n a w g
 obtain ⟨k,l⟩:=Rd c n a z h
 exact Ur c n a _ _ _ f (by omega)
  ⟨b.1,b.2.1⟩ ⟨b.2.2.1,b.2.2.2⟩ ⟨d.1,d.2.1⟩ ⟨d.2.2.1,d.2.2.2⟩
  ⟨e.1,e.2.1⟩ ⟨e.2.2.1,e.2.2.2⟩ i j k l
private def RD (a u v:Point):AS a u=AS a v↔u=v:=by
 constructor
 ·intro h
  have b:=congrArg ku h
  have c:=congrArg kv h
  dsimp [AS] at b c
  exact kt (by omega) (by omega)
 ·exact congrArg (AS a)
private def Nd (a u v:Point):KAdj (AS a u) (AS a v)↔KAdj u v:=by
 unfold KAdj Ne
 rw [not_congr (RD a u v)]
 have b:(AS a u).1-(AS a v).1=u.1-v.1:=by unfold AS;dsimp;omega
 have c:(AS a u).2-(AS a v).2=u.2-v.2:=by unfold AS;dsimp;omega
 rw [b,c]
def JH {c:ℤ}{n n':ℕ}{a b w t q j:Point}
  (y:1≤ c)(hn:2≤n)(k:2≤n')
  (B:BZ c n a.1=BZ c n' b.1)
  (C:BZ c n a.2=BZ c n' b.2)
  (D:OnBoard n q)(l:OnBoard n' j)
  (f:Ac c n a q=Ac c n' b j)
  (z:Bl c w)(m:Bl c t)(p:OnBoard n (AS a w)):
  BMove n (AS a w) q a (AS a t)↔
   BMove n' (AS b w) j b (AS b t):=by
 obtain ⟨d,i⟩:=Ej B C z
 obtain ⟨r,s⟩:=Ej B C m
 have A (x:Point):AS x (0,0)=x:=
  kt (by simp [AS]) (by simp [AS])
 have H:KAdj a (AS a t)↔KAdj b (AS b t):=by
  have E:=Nd a (0,0) t
  have u:=Nd b (0,0) t
  rw [A] at E u
  exact E.trans u.symm
 have F:OnBoard n (AS a t)→OnBoard n' (AS b t)→
   ((AS a t=q↔AS b t=j)∧
   (Attacked (AS a w) q (AS a t)↔
    Attacked (AS b w) j (AS b t))):=by
  intro v g
  have e:=(Mv y hn m D v).symm.trans
   ((show Ac c n a q=Ac c n a (AS a t)↔
    Ac c n' b j=Ac c n' b (AS b t) by rw [f,s]).trans
    (Mv y k m l g))
  have G:=Mt y hn z m p D v
  have J:=Mt y k z m (d.mp p) l g
  rw [i,f,s] at G
  exact ⟨eq_comm.trans (e.trans eq_comm),G.symm.trans J⟩
 unfold BMove Ne
 rw [H,not_congr (RD a t w),not_congr (RD b t w),
  not_congr (Nd a t w),not_congr (Nd b t w)]
 constructor
 ·rintro ⟨h,adj,ne,nadj,out⟩
  have h':=r.mp h
  obtain ⟨eq,ch⟩:=F h h'
  exact ⟨h',adj,ne,nadj,out.imp eq.mp (not_congr ch).mp⟩
 ·rintro ⟨h,adj,ne,nadj,out⟩
  have h':=r.mpr h
  obtain ⟨eq,ch⟩:=F h' h
  exact ⟨h',adj,ne,nadj,out.imp eq.mpr (not_congr ch).mpr⟩
def Nh {c:ℤ}{n n':ℕ}{a b w t source dest:Point}
  (e:1≤ c)(hn:3≤n)(f:3≤n')
  (g:BZ c n a.1=BZ c n' b.1)
  (h:BZ c n a.2=BZ c n' b.2)
  (l:OnBoard n a)(i:OnBoard n' b)
  (j:Bl c w)(k:Bl c t)(d:OnBoard n (AS a w))
  (m:-1≤t.1∧t.1≤1)(p:-1≤t.2∧t.2≤1):
  (∃ q,OnBoard n q∧Ac c n a q=source∧
   Ac c n (AS a t) q=dest∧BMove n (AS a w) q a (AS a t))↔
  (∃ q,OnBoard n' q∧Ac c n' b q=source∧
   Ac c n' (AS b t) q=dest∧BMove n' (AS b w) q b (AS b t)):=by
 have hf:=PV g h e hn f l i t source dest m p
 constructor
 ·rintro ⟨q,hqo,hqs,hqd,move⟩
  obtain ⟨q',ho,hs,hd⟩:=hf.mp ⟨q,hqo,hqs,hqd⟩
  have mov:=JH e (by omega) (by omega) g h hqo ho
   (hqs.trans hs.symm) j k d
  exact ⟨q',ho,hs,hd,mov.mp move⟩
 ·rintro ⟨q',ho,hs,hd,move⟩
  obtain ⟨q,hqo,hqs,hqd⟩:=hf.mpr ⟨q',ho,hs,hd⟩
  have mov:=JH e (by omega) (by omega) g h hqo ho
   (hqs.trans hs.symm) j k d
  exact ⟨q,hqo,hqs,hqd,mov.mpr move⟩
end OMA.Bq
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def Ga {n:Nat}{w:Square}(h:OnBoard n (A8 w)):
 w.x<n∧w.y<n:=by
 simp only [OnBoard,A8] at h
 omega
def WE {c:Nat}{s z:Square}(h:DM c s=DM c z):s=z:=by
 cases s;cases z
 simp only [DM,Prod.mk.injEq,Square.mk.injEq] at*
 omega
def VF {n m c:Nat}{a A:Point}{q:Square}
  (hn:3≤n)(hm:3≤ m)(j:1≤ c)
  (b:BZ c n a.1=BZ c m A.1)
  (d:BZ c n a.2=BZ c m A.2)
  (e:OnBoard n a)(f:OnBoard m A)(g:OnBoard n (A8 q)):
  ∃ Q:Square,OnBoard m (A8 Q)∧
   Ac c n a (A8 q)=Ac c m A (A8 Q):=by
 let s:=Ac c n a (A8 q)
 have h:=PV b d (by omega) hn hm e f (0,0) s s
  ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
 obtain ⟨r,hr,i,_⟩:=h.mp ⟨A8 q,g,rfl,by simp [s]⟩
 exact ⟨B4 r,by rwa [Dj hr],by rw [Dj hr];exact i.symm⟩
private def pN {c:Nat}{a v:Point}(b:2≤ c)(h:KAdj a v):
 ∃ i,v=AS a i∧Bl c i∧
  (-1≤ i.1∧i.1≤1)∧(-1≤ i.2∧i.2≤1):=by
 have d:=abs_le.mp h.2.1
 have e:=abs_le.mp h.2.2
 refine ⟨(v.1-a.1,v.2-a.2),kt ?_ ?_,?_⟩ <;>
 simp only [AS,Bl] <;> omega
private def jE {n m c:Nat}{a A d q Q:Point}
 (hn:3≤n)(hm:3≤ m)(w:2≤ c)
 (i:BZ c n a.1=BZ c m A.1)
 (j:BZ c n a.2=BZ c m A.2)
 (x:OnBoard n a)(y:OnBoard m A)(f:Bl c d)
 (k:OnBoard n (AS a d))(l:OnBoard n q)(p:OnBoard m Q)
 (eq:Ac c n a q=Ac c m A Q):
 Attacked (AS a d) q a↔Attacked (AS A d) Q A:=by
 have g:Bl c (0,0):=by simp only [Bl];omega
 have b (t:Point):AS t (0,0)=t:=by simp [AS]
 obtain ⟨r,s⟩:=Ej i j f
 have u:=(Ej i j g).2
 have h:=Mt (z:=(0,0)) (by omega) (by omega) f g k l (by rwa [b])
 have v:=Mt (z:=(0,0)) (by omega) (by omega) f g (r.mp k) p (by rwa [b])
 rw [s,eq,u] at h
 have e:=h.symm.trans v
 rwa [b,b] at e
def WA {n m c k t:Nat}{b B u r s:Square}{d:Point}
  {vN:List Square}{Q:KJ}{a:vT→Nat}
  (hn:3≤n)(hm:3≤ m)(A:2≤ c)
  (g:BZ c n (A8 b).1=BZ c m (A8 B).1)
  (j:BZ c n (A8 b).2=BZ c m (A8 B).2)
  (K:OnBoard n (A8 b))(D:OnBoard m (A8 B))
  (S:OnBoard n (A8 u))(hr:OnBoard n (A8 r))(ne:A8 r≠A8 u)
  (T:k<vN.length)(U:BT c B vN[k]=true)
  (E:A8 u=AS (A8 b) d)(F:A8 vN[k]=AS (A8 B) d)
  (G:Bl c d)(L:Ac c n (A8 b) (A8 r)=DM c s)
  (V:JE m c B vN Q a)(W:t≤118)
  (paid:AH (Fn m c B (DB m c B vN) a)
   ((2*c+3)*(2*c+3)*k+ix (2*c+3) s)≤t):
  ((Attacked (A8 u) (A8 r) (A8 b)∧48≤B3 m B+t)∨
   ∃ v,BMove n (A8 u) (A8 r) (A8 b) v)∧
  ∀ v,BMove n (A8 u) (A8 r) (A8 b) v→
   v≠A8 r∧Start n (A8 u) (A8 r) v∧
   ∃ (i:Point) (C R:Square),
    (-1≤ i.1∧i.1≤1)∧(-1≤ i.2∧i.2≤1)∧
    v=AS (A8 b) i∧A8 C=AS (A8 B) i∧
    Start m (A8 vN[k]) (A8 R) (A8 C)∧
    Ac c n v (A8 r)=Ac c m (A8 C) (A8 R)∧
    let p:=z0c m c Q vN[k] R C
    5≤p∧p≤118∧B3 m C+p≤B3 m B+t:=by
 have H:OnBoard n (AS (A8 b) d):=E ▸ S
 have X:OnBoard m (A8 vN[k]):=by rw [F];exact (Ej g j G).1.mp H
 obtain ⟨ux,uy⟩:=Ga X
 obtain ⟨Y,M⟩:=Ga D
 have f:=fun (R:Square) (hR:OnBoard m (A8 R))
  (eq:Ac c n (A8 b) (A8 r)=Ac c m (A8 B) (A8 R))=>
  WV hm A V T ux uy U Y M (Ga hR).1 (Ga hR).2 W
   (by
    rw [EU m c B R (by omega),L] at eq
    unfold Dw
    rw [← WE eq]
    exact paid)
 constructor
 ·obtain ⟨R,hR,eq⟩:=VF hn hm (by omega) g j K D hr
  rcases (f R hR eq).1 with ⟨hit,clock⟩ | ⟨v,hv'⟩
  ·rw [F] at hit
   rw [E]
   exact .inl ⟨(jE hn hm A g j K D G H hr hR eq).mpr hit,clock⟩
  ·obtain ⟨i,rfl,hi,_⟩:=pN A hv'.2.1
   rw [F] at hv'
   rw [E]
   exact .inr ⟨_,(JH (by omega) (by omega) (by omega)
    g j hr hR eq G hi H).mpr hv'⟩
 intro v move
 obtain ⟨i,rfl,hi,l,q⟩:=pN A move.2.1
 have h:=Nh (source:=DM c s)
  (dest:=Ac c n (AS (A8 b) i) (A8 r))
  (by omega) hn hm g j K D G hi H l q
 obtain ⟨x,N,Z,e,O⟩:=h.mp ⟨_,hr,L,rfl,by rwa [← E]⟩
 let R:=B4 x
 have J:A8 R=x:=Dj N
 have hR:OnBoard m (A8 R):=by rwa [J]
 have eq:Ac c n (A8 b) (A8 r)=Ac c m (A8 B) (A8 R):=by
  rw [J,Z,L]
 rw [← J,← F] at O
 obtain ⟨w,start,C,_,P,pay⟩:=(f R hR eq).2 _ O
 have y:AS (A8 b) i≠A8 r:=by
  intro z
  have et:=(Ej g j hi).2
  apply w
  symm
  exact (Mv (by omega) (by omega) hi hR O.1).mp (by rw [← eq,← z,et])
 refine ⟨y,Oj S hr ne move y,i,C,R,l,q,rfl,P,?_,?_,pay⟩
 ·rwa [P]
 ·rw [P,J,e]
end Bn.AY
namespace Bn.DX
structure Same (k x e K X E:Int):Prop where
 zAG:min 13 x=min 13 X
 zAF:min 13 e=min 13 E
 zBU:min 8 (k-x)=min 8 (K-X)
 zBT:min 8 (k-e)=min 8 (K-E)
 axis:min 12 (x-e)=min 12 (X-E)
 residue:e % 3=E % 3
def key (c g t k p x e:Int):=
 (p,min (c+2) x,min (c+2) e,min g (k-x),min g (k-e),min t (x-e),e%3)
def zp8 (x e:Int):=8*e/3+x
private def QG {x y u v a b:Int}
 (h:min a x=min a y)(c:u-x=v-y)(d:b≤a+(u-x)):min b u=min b v:=by
 omega
private def kq {c g t k p x e K X E i j:Int}
 (a:c≤10)(b:g≤7)(d:t≤10)(s:Same k x e K X E)
 (hi:-1≤ i∧i≤1)(f:-1≤j∧j≤1):
 key c g t k p (x+i) (e+j)=key c g t K p (X+i) (E+j):=by
 simp only [key,Prod.mk.injEq]
 refine ⟨trivial,?_,?_,?_,?_,?_,?_⟩
 ·exact QG s.zAG (by omega) (by omega)
 ·exact QG s.zAF (by omega) (by omega)
 ·exact QG s.zBU (by omega) (by omega)
 ·exact QG s.zBT (by omega) (by omega)
 ·exact QG s.axis (by omega) (by omega)
 ·rw [Int.add_emod,Int.add_emod E,s.residue]
def uj {c g t k p x e K X E:Int}
 (a:c≤10)(b:g≤7)(d:t≤10)(s:Same k x e K X E):
 key c g t k p x e=key c g t K p X E:=by
 simpa only [Int.add_zero] using
 kq (p:=p) (i:=0) (j:=0) a b d s ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
def fold (k p x i:Int):=if x+i > k then 2*k+p-(x+i) else x+i
private def tB {k p x K X i:Int}(m:min 8 (k-x)=min 8 (K-X))
 (l:x≤k)(r:X≤K)(hi:-1≤ i∧i≤1)(hp:0≤p∧p≤1):
 (x+i > k↔X+i > K)∧fold k p x i-x=fold K p X i-X∧
 -1≤fold k p x i-x∧fold k p x i-x≤1:=by
 unfold fold
 split <;> split <;> omega
private def vH {x e X E a b A B:Int}(m:min 12 (x-e)=min 12 (X-E))
 (l:e≤x)(r:E≤X)(u:a-x=A-X)(v:b-e=B-E)
 (c:-1≤a-x∧a-x≤1)(d:-1≤b-e∧b-e≤1):
 (a<b↔A<B)∧max a b-x=max A B-X∧min a b-e=min A B-E∧
  (-1≤ max a b-x∧max a b-x≤1)∧(-1≤ min a b-e∧min a b-e≤1):=by
 omega
def edge (c g t k p x e i j:Int):=
 let u:=fold k p x i
 let v:=fold k p e j
 let z:=max u v
 let y:=min u v
 if 0≤x+i∧0≤e+j then
 some (decide (x+i > k),decide (e+j > k),decide (u<v),
  zp8 z y-zp8 x e,key c g t k p z y)
 else none
def qz {c g t k p x e K X E i j:Int}
  (u:c≤10)(v:g≤7)(w:t≤10)(s:Same k x e K X E)
  (d:e≤x)(n:x≤k)(f:E≤X)(r:X≤K)
  (hi:-1≤ i∧i≤1)(A:-1≤j∧j≤1)(hp:0≤p∧p≤1):
  edge c g t k p x e i j=edge c g t K p X E i j:=by
 have B:(0≤x+i∧0≤e+j)↔(0≤X+i∧0≤E+j):=by
  have h:=s.zAG
  have C:=s.zAF
  omega
 obtain ⟨fx,D,F⟩:=tB s.zBU n r hi hp
 obtain ⟨fy,G,H⟩:=tB s.zBT (Int.le_trans d n) (Int.le_trans f r) A hp
 obtain ⟨sw,dx,de,J,L⟩:=vH s.axis d f D G F H
 let z:=max (fold k p x i) (fold k p e j)
 let y:=min (fold k p x i) (fold k p e j)
 let Z:=max (fold K p X i) (fold K p E j)
 let Y:=min (fold K p X i) (fold K p E j)
 change z-x=Z-X at dx
 change y-e=Y-E at de
 have l:key c g t k p z y=key c g t K p Z Y:=by
  have h:=kq (p:=p) u v w s J L
  rw [show x+(z-x)=z by omega,show e+(y-e)=y by omega,
    show X+(z-x)=Z by omega,show E+(y-e)=Y by omega] at h
  exact h
 have m:zp8 z y-zp8 x e=zp8 Z Y-zp8 X E:=by
  have h:=s.residue
  have q:∀ a b:Int,a-b=e-E→8*a/3=8*b/3+8*(e/3-E/3):=by
   intro a b C
   rw [show 8*a=8*b+8*(e/3-E/3)*3 by omega,Int.add_mul_ediv_right _ _ (by decide)]
  unfold zp8
  rw [q y Y (by omega),q e E rfl]
  omega
 unfold z y Z Y at m l
 simp only [edge,B,fx,fy,sw,m,l]
end Bn.DX
namespace Bn.AY
open Bn.D9 Bn.DX OMA.Bq OMA.S_oeis_a225552
abbrev GI:=Int×Int×Int×Int×Int×Int×Int
def Dp (n:Nat)(b:Square):GI:=
 key 9 7 10 ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y
def L9 (n:Nat)(b:Square)(i:Point):=
 edge 9 7 10 ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y i.1 i.2
def rnK (n:Nat)(b:Square):=AO n (zp0 n b) b
private def dV {n:Nat}{b:Square}(hn:1≤n)(hf:FI n b):
 zp8 b.x b.y=(B3 n b:Int):=by
 rw [Fe hn hf]
 unfold zp8
 omega
private def dW {n x y:Nat}{d:Int}(b:y<n)(a:(y:Int)=x+d):
 decide ((x:Int)+d > ((n-1)/2:Nat))=decide (y > (n-1)/2)∧
  fold ((n-1)/2:Nat) ((n-1)%2:Nat) x d=
  ((if decide (y > (n-1)/2) then n-1-y else y:Nat):Int):=by
 rw [← a]
 unfold fold
 simp only [decide_eq_true_eq,decide_eq_decide]
 constructor
 ·omega
 ·split <;> split <;> omega
def WU {n:Nat}{b v:Square}{i:Point}(hn:1≤n)(hf:FI n b)
  (c:OnBoard n (A8 v))(d:A8 v=AS (A8 b) i):
  let f:=zp0 n v
  L9 n b i=some (f.fx,f.fy,f.sw,(B3 n v:Int)-B3 n b,
   Dp n (rnK n v)):=by
 have e:(v.x:Int)=b.x+i.1:=congrArg ku d
 have g:(v.y:Int)=b.y+i.2:=congrArg kv d
 obtain ⟨h,j⟩:=Ga c
 obtain ⟨fx,dx⟩:=dW h e
 obtain ⟨fy,dy⟩:=dW j g
 have a:=dV hn (I7 n v)
 rw [M5 n _ v c] at a
 let z:=z0g n (zp0 n v).fx (zp0 n v).fy v
 have k:max (z.x:Int) z.y=(rnK n v).x:=by
  change _=((if decide (z.x<z.y) then (⟨z.y,z.x⟩:Square) else z).x:Int)
  simp only [decide_eq_true_eq]
  split <;> (try dsimp) <;> omega
 have l:min (z.x:Int) z.y=(rnK n v).y:=by
  change _=((if decide (z.x<z.y) then (⟨z.y,z.x⟩:Square) else z).y:Int)
  simp only [decide_eq_true_eq]
  split <;> (try dsimp) <;> omega
 have sw:decide ((z.x:Int)<z.y)=(zp0 n v).sw:=by
  change _=decide (z.x<z.y)
  simp
 change zp8 (rnK n v).x (rnK n v).y=_ at a
 dsimp only [L9,edge]
 rw [if_pos (by omega),fx,fy,dx,dy,dV hn hf]
 change some ((zp0 n v).fx,(zp0 n v).fy,decide ((z.x:Int)<z.y),
  zp8 (max (z.x:Int) z.y) (min (z.x:Int) z.y)- (B3 n b:Int),
  key 9 7 10 ((n-1)/2:Nat) ((n-1)%2:Nat) (max (z.x:Int) z.y) (min (z.x:Int) z.y))=_
 rw [k,l,sw,a]
 rfl
structure Shadow (n m:Nat)(b B:Square):Prop where
 hn:25≤n
 hm:25≤ m
 hf:FI n b
 hF:FI m B
 clock:B3 m B≤B3 n b
 here:Dp n b=Dp m B
 next:∀ i:Point,-1≤ i.1∧i.1≤1→ -1≤ i.2∧i.2≤1→
 L9 n b i=L9 m B i
variable {n m l:Nat} {b B a:Square}
def Shadow.axes (h:Shadow n m b B):
 BZ 9 n (A8 b).1=BZ 9 m (A8 B).1∧
 BZ 9 n (A8 b).2=BZ 9 m (A8 B).2:=by
 have a:=h.here
 simp only [Dp,key,Prod.mk.injEq] at a
 obtain ⟨hn,hm,⟨_,_⟩,⟨_,_⟩,_⟩:=h
 simp only [A8]
 exact ⟨GZ (by omega) (by omega) a.2.1,
 GZ (by omega) (by omega) a.2.2.1⟩
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
abbrev Plane:=GI→Point→Nat
def DX0 (w b:Square):Point:=((w.x:Int)-b.x,(w.y:Int)-b.y)
def PX0 (A:Plane)(n:Nat):KJ:=
 fun w b=>if BT 9 b w then A (Dp n b) (DX0 w b) else 0
def kC (A:Plane)(m:Nat)(B:Square):Prop:=
 ∃ table:List (Square×Square×Nat),
 (∀ row ∈ table,EI (21*21) row.2.2)∧
 (∀ W Q,OnBoard m (A8 W)→OnBoard m (A8 Q)→BT 9 B W=true→
  let p:=z0e m 9 (PX0 A m) W Q B
  5≤p→p≤118→lY m 9 table W Q B p)∧
 (∀ U R V,Start m (A8 U) (A8 R) (A8 V)→
  let p:=z0c m 9 (X4 m 9 table) U R V
  5≤p→p≤118→ z0c m 9 (PX0 A m) U R V=p)
def U5 (A:Plane)(m:Nat)(B:Square):Prop:=
 let s:=B8 m 9 B
 let a:=PX0 A m
 ∃ g fetch,O7 m 9 B s g∧JE m 9 B s a fetch∧
 ∀ W Q,OnBoard m (A8 W)→OnBoard m (A8 Q)→BT 9 B W=true→
  let p:=z0e m 9 a W Q B
  let b:=En g (Fn m 9 B (DB m 9 B s) fetch)
  5≤p→p≤118→ ∃ k,∃ hk:k< s.length,s[k]=W∧
  ((0<AH b (Dw m 9 k B Q)∧AH b (Dw m 9 k B Q)≤p)∨
  O4 9 W B (AG m 9 B Q) p)
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
structure zp3 (s:List Square)(a:Nat)(f:Square→Nat):Prop where
 lim:∀ w ∈ s,f w<2^3528
 eq:a=BU 3528 f s
namespace zp3
variable {s:List Square} {a b:Nat} {f g:Square→Nat}
private def cons (w:Square)(s:List Square)(f:Square→Nat):
 BU 3528 f (w::s)=f w ||| BU 3528 f s<<<3528:=by
 simp [BU,Eo,Dv]
private def cons' (w:Square)(s:List Square)(h:f w<2^3528):
 BU 3528 f (w::s)=2^3528*BU 3528 f s+f w:=by
 rw [cons,Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt h,jqa,jqc]
def rep (s:List Square){x:Nat}(h:x<2^3528):
  zp3 s (x*A9 3528 s.length) (fun _=>x):=by
 refine ⟨fun _ _=>h,?_⟩
 induction s with
 | nil=>simp [BU,Eo,Dv,A9]
 | cons w s ih=>
  have e:A9 3528 (s.length+1)=2^3528*A9 3528 s.length+1:=by
   rw [Nat.two_pow_add_eq_or_of_lt (by exact k6 (by decide):1<2^3528)]
   apply Nat.eq_of_testBit_eq
   intro i
   apply Bool.eq_iff_iff.mpr
   rw [jqc,←jqa,kl,j1,Eb (by decide),
    Br (by decide),kj]
   constructor
   ·rintro ⟨k,hk,rfl⟩
    cases k with
    | zero=>exact ks (by simp)
    | succ k=>exact kr ⟨k,by omega,by omega⟩
   ·rintro (⟨k,hk,he⟩|rfl)
    ·exact ⟨k+1,by omega,by omega⟩
    ·exact ⟨0,by omega,by simp⟩
  rw [List.length_cons,e,jJ,k1,Nat.mul_left_comm x,ih,cons' w s (f:=fun _=>x) h]
def add (p:zp3 s a f)(q:zp3 s b g)(h:∀ w ∈ s,f w+g w<2^3528):
 zp3 s (a+b) (fun w=>f w+g w):=by
 refine ⟨h,?_⟩
 rw [p.eq,q.eq]
 clear p q
 induction s with
 | nil=>simp [BU,Eo,Dv]
 | cons w s ih=>
 obtain ⟨c,d⟩:=List.forall_mem_cons.mp h
 rw [cons' w s (f:=f) (by omega),cons' w s (f:=g) (by omega),
  cons' w s (f:=fun w=>f w+g w) c,←ih d,jJ]
 rw [Nat.add_add_add_comm]
def scale (p:zp3 s a f)(k:Nat)(h:∀ w ∈ s,f w*k<2^3528):
 zp3 s (a*k) (fun w=>f w*k):=by
 refine ⟨h,?_⟩
 obtain ⟨hp,rfl⟩:=p
 induction s with
 | nil=>simp [BU,Eo,Dv]
 | cons w s ih=>
 obtain ⟨b,c⟩:=List.forall_mem_cons.mp h
 obtain ⟨d,hr⟩:=List.forall_mem_cons.mp hp
 rw [cons' w s d,cons' w s (f:=fun w=>f w*k) b,jh,jT,ih c hr]
def Q8 (p:zp3 s a f)(k t:Nat)(e:t<3528):
 a.testBit (3528*k+t)=if h:k< s.length then (f s[k]).testBit t else false:=by
 obtain ⟨hp,rfl⟩:=p
 induction s generalizing k with
 | nil=>simp [BU,Eo,Dv]
 | cons w s ih=>
 rw [cons,kl,km]
 cases k with
 | zero=>simp [show ¬t≥3528 by omega]
 | succ k=>
  obtain ⟨b,c⟩:=List.forall_mem_cons.mp hp
  have d:=jx b (kc (by decide) (show 3528≤3528*(k+1)+t by omega))
  rw [ki d,show 3528*(k+1)+t-3528=3528*k+t by omega,ih k c]
  simp [show 3528*(k+1)+t ≥ 3528 by omega]
def Zj (hp:∀ w ∈ s,f w<2^3528)
 (b:∀ k t,t<3528→a.testBit (3528*k+t)=
  if h:k< s.length then (f s[k]).testBit t else false):zp3 s a f:=by
 refine ⟨hp,?_⟩
 apply Nat.eq_of_testBit_eq
 intro i
 have p:zp3 s (BU 3528 f s) f:=⟨hp,rfl⟩
 rw [←Nat.div_add_mod i 3528,b _ _ (by omega),p.Q8 _ _ (by omega)]
def zR (p:zp3 s a f)(q:zp3 s b g):
 zp3 s (a &&& b) (fun w=>f w &&& g w):=by
 apply Zj (fun w hw=>jj _ (q.lim w hw))
 intro k t c
 rw [kh,p.Q8 _ _ c,q.Q8 _ _ c]
 split <;> simp
def bor (p:zp3 s a f)(q:zp3 s b g):
 zp3 s (a ||| b) (fun w=>f w ||| g w):=by
 apply Zj (fun w hw=>kb (p.lim w hw) (q.lim w hw))
 intro k t c
 rw [kl,p.Q8 _ _ c,q.Q8 _ _ c]
 split <;> simp
def bxor (p:zp3 s a f)(q:zp3 s b g):
 zp3 s (a ^^^ b) (fun w=>f w ^^^ g w):=by
 apply Zj (fun w hw=>ko (p.lim w hw) (q.lim w hw))
 intro k t c
 rw [Nat.testBit_xor,p.Q8 _ _ c,q.Q8 _ _ c]
 split <;> simp
def guard (p:zp3 s a f):zp3 s ((a >>> 3527) &&& A9 3528 s.length)
  (fun w=>(f w >>> 3527) &&& 1):=by
 have b:1<2^3528:=k6 (by decide)
 have q:zp3 s (A9 3528 s.length) (fun _=>1):=by simpa using rep s b
 apply Zj (fun _ _=>jj _ b)
 intro k t c
 rw [kh,q.Q8 _ _ c]
 by_cases d:t=0
 ·subst t
  rw [Nat.testBit_shiftRight,show 3527+(3528*k+0)=3528*k+3527 by omega,p.Q8 _ _ (by decide)]
  split <;> simp
 ·have e:(1:Nat).testBit t=false:=Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp d)
  split <;> simp only [kh,e,Bool.and_false]
end zp3
end Bn.Aw
namespace Bn.Aw
open Bn.DE Bn.AY
def Np (a rep b lo hi:Nat):Nat:=
 AQ (b+((a &&& lo)<<<1)) fun r=>
 AQ ((r >>> 3527) &&& rep) fun bitset=>
 ((r ^^^ ((bitset<<<3527)-bitset)) &&& lo) ||| ((b+(a &&& hi)) &&& hi)
def LR (a rep b:Nat)(u:Square):Nat:=
 Np a rep b (FQ 21 u.y 0 u.x*rep) (FQ 21 u.y (u.x+1) 21*rep) |||
 Np a rep b (FU 21 u.x 0 u.y*rep) (FU 21 u.x (u.y+1) 21*rep)
private def p9 (t x:Nat):
  2^t &&& x=(if x.testBit t then 2^t else 0):=by
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases h:t=i
 ·subst i
  cases he:x.testBit t <;> simp [he]
 ·cases he:x.testBit t <;> simp [h]
private def RW {t:Nat}(b:t≤3527):
  let p:=2^3527-1+2^t
  (p >>> 3527) &&& 1=1∧∀ i,i<3527→(p.testBit i=true↔i<t):=by
 have a:2^t-1<2^3527:=jx (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  (kc (by decide) b)
 have c:2^3527-1+2^t=2^3527*1 ||| (2^t-1):=by
  rw [← Nat.two_pow_add_eq_or_of_lt a,k1]
  have:=Nat.two_pow_pos t
  omega
 dsimp only
 rw [c,k1]
 constructor
 ·rw [Nat.shiftRight_or_distrib,kg,Nat.div_self (Nat.two_pow_pos _),
   kg,jl a,Nat.or_zero,Nat.and_self]
 ·intro i hi
  simp [kn,show 3527≠i by omega]
private def kW {t i:Nat}(c:t+1≤3527)(hi:i<3527)(a b:Nat):
 (Np (2^t) 1 (2^3527-1) a b).testBit i=true↔
  (a.testBit i=true∧(a.testBit t=true→t< i))∨
  (b.testBit i=true∧(b.testBit t=true→i<t)):=by
 simp only [Np,Bd,p9,kl,j1,kh,
 jqb]
 apply or_congr
 ·cases h:a.testBit t with
 | false=>
  have d:2^3527-1<2^3527:=Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  simp [kg,jl d,kn,hi]
 | true=>
  simp only [if_true,jqa (2^t),←Nat.pow_add,(RW c).1,
  Nat.testBit_xor,jqa 1,ka,kn,hi,
  decide_true,Bool.xor_true,Bool.not_eq_true',←Bool.not_eq_true,
  (RW c).2 i hi]
  by_cases e:a.testBit i=true <;> simp [e] <;> omega
 ·cases h:b.testBit t with
 | false=>simp [kn,hi]
 | true=>
  simp [(RW (show t≤3527 by omega)).2 i hi,and_comm]
def WL (y lo hi i:Nat):(FQ 21 y lo hi).testBit i=true↔
 ∃ k,lo≤k∧k<hi∧i=168*k+8*y:=by
 rw [FQ,Br (by decide:0<21*AN)]
 unfold AN
 constructor
 ·rintro ⟨k,h,e⟩;exact ⟨lo+k,by omega,by omega,by omega⟩
 ·rintro ⟨k,h,g,e⟩;exact ⟨k-lo,by omega,by omega⟩
def WM (x lo hi i:Nat):(FU 21 x lo hi).testBit i=true↔
 ∃ k,lo≤k∧k<hi∧i=168*x+8*k:=by
 rw [FU,Br (by decide:0<AN)]
 unfold AN
 constructor
 ·rintro ⟨k,h,e⟩;exact ⟨lo+k,by omega,by omega,by omega⟩
 ·rintro ⟨k,h,g,e⟩;exact ⟨k-lo,by omega,by omega⟩
def U4 {y:Nat}(a:y<21)(lo hi i:Nat):
 (FQ 21 y lo hi).testBit i=true↔
 i%8=0∧i/8%21=y∧lo≤ i/168∧i/168<hi:=by
 rw [WL]
 constructor
 ·rintro ⟨k,h,g,e⟩;omega
 ·intro h;exact ⟨i/168,by omega,by omega,by omega⟩
def Mz {hi:Nat}(a:hi≤21)(x lo i:Nat):
 (FU 21 x lo hi).testBit i=true↔
 i%8=0∧i/168=x∧lo≤ i/8%21∧i/8%21<hi:=by
 rw [WM]
 constructor
 ·rintro ⟨k,h,g,e⟩;omega
 ·intro h;exact ⟨i/8%21,by omega,by omega,by omega⟩
private def VA {t:Nat}(c:t+1≤3527)(i a b:Nat)
 (d:a.testBit i=true→i<3527)(e:b.testBit i=true→i<3527):
 (Np (2^t) 1 (2^3527-1) a b).testBit i=true↔
  (a.testBit i=true∧(a.testBit t=true→t< i))∨
  (b.testBit i=true∧(b.testBit t=true→i<t)):=by
 by_cases hi:i<3527
 ·exact kW c hi _ _
 ·simp [Np,Bd,Bool.eq_false_iff.mpr (mt d hi),Bool.eq_false_iff.mpr (mt e hi)]
set_option maxHeartbeats 1200000 in
def kG {w b:Square}(p:w.x<21)(q:w.y<21)(m:b.x<21)(a:b.y<21):
  LR (bit 21 w) 1 (2^3527-1) b=attack 21 w b:=by
 let t:=168*w.x+8*w.y
 have n:bit 21 w=2^t:=by
  rw [bit,jqa,ka,show AN*ix 21 w=t by
   dsimp [AN,ix,t];omega]
 have f:t+1≤3527:=by unfold t;omega
 apply Nat.eq_of_testBit_eq
 intro i
 have c (lo hi:Nat) (hh:hi≤21):
   (FQ 21 b.y lo hi).testBit i=true→i<3527:=by
  rw [WL];rintro ⟨k,h,h',e⟩;omega
 have d (lo hi:Nat) (hh:hi≤21):
   (FU 21 b.x lo hi).testBit i=true→i<3527:=by
  rw [WM];rintro ⟨k,h,h',e⟩;omega
 have g:t/168=w.x:=by unfold t;omega
 have j:t/8%21=w.y:=by unfold t;omega
 have l:t%8=0:=by unfold t;omega
 apply Bool.eq_iff_iff.mpr
 simp only [LR,n,k1,attack,kl,j1,
  VA f i _ _ (c _ _ (Nat.le_of_lt m)) (c _ _ (jn 21)),
  VA f i _ _ (d _ _ (Nat.le_of_lt a)) (d _ _ (jn 21))]
 conv=>rhs;rw [or_assoc]
 apply or_congr
 ·simp only [U4 a,g,j,l,jqb,beq_iff_eq,decide_eq_true_eq]
  dsimp [t]
  split <;> split <;> simp only [true_and,imp_iff_not_or] <;> omega
 ·have hh:(if w.x=b.x∧b.y< w.y then w.y else 21)≤21:=by split <;> omega
  simp only [Mz hh,Mz (Nat.le_of_lt a),Mz (jn 21),g,j,l,
   jqb,beq_iff_eq,decide_eq_true_eq]
  dsimp [t]
  split <;> split <;> simp only [true_and,imp_iff_not_or] <;> omega
def O1 {y h:Nat}(a:y<21)(b:h≤21)(l:Nat):
 FQ 21 y l h<2^3528:=by
 apply jy
 intro i hi
 apply Bool.eq_false_iff.mpr
 rw [Ne,WL]
 rintro ⟨k,_,hk,e⟩
 omega
def O2 {x h:Nat}(a:x<21)(b:h≤21)(l:Nat):
 FU 21 x l h<2^3528:=by
 apply jy
 intro i hi
 apply Bool.eq_false_iff.mpr
 rw [Ne,WM]
 rintro ⟨k,_,hk,e⟩
 omega
namespace zp3
variable {s:List Square} {a:Nat} {f g:Square→Nat}
def congr (p:zp3 s a f)(b:∀ w ∈ s,f w=g w):zp3 s a g:=by
 refine ⟨fun w h=>b w h ▸ p.lim w h,?_⟩
 rw [p.eq,BU,BU,List.map_congr_left b]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def half (p:zp3 s a f)(hf:∀ w ∈ s,f w≤2^3526)
  {lo hi:Nat}(d:lo<2^3528)(g:hi<2^3528):
  let r:=A9 3528 s.length
  zp3 s (Np a r ((r<<<3527)-r) (lo*r) (hi*r))
   (fun w=>Np (f w) 1 (2^3527-1) lo hi):=by
 have t:=Nat.two_pow_pos 3526
 have u:2^3527=2^3526*2:=Nat.pow_succ 2 3526
 have v:2^3528=2^3527*2:=Nat.pow_succ 2 3527
 have i:=rep s (show 2^3527-1<2^3528 by omega)
 have left:=p.zR (rep s d)
 have right:=p.zR (rep s g)
 have b (w:Square) (hw:w ∈ s):f w &&& lo≤2^3526:=
  jp ji (hf w hw)
 have c (w:Square) (hw:w ∈ s):f w &&& hi≤2^3526:=
  jp ji (hf w hw)
 have k:=left.scale 2 (fun w hw=>by have:=b w hw;omega)
 have j:=i.add k (fun w hw=>by have:=b w hw;omega)
 have l:=i.add right (fun w hw=>by have:=c w hw;omega)
 have m:=j.guard
 have n:=m.scale (2^3527-1) (by
  intro w _
  have h:((2^3527-1+(f w &&& lo)*2) >>> 3527) &&& 1≤1:=Nat.and_le_right
  exact ju (Nat.mul_le_mul_right _ h) (by rw [ka];omega))
 have e:=((j.bxor n).zR (rep s d)).bor (l.zR (rep s g))
 have q (x:Nat):(x<<<3527)-x=x*(2^3527-1):=by
  rw [jqa,Nat.mul_sub,k1]
 simp only [Np,Bd,q,jqa _ 1,Nat.pow_one,
  jqc (A9 3528 s.length) (2^3527-1)]
 exact e
def n3 {c:Square→Square}{b:Square}
  (p:zp3 s a (fun w=>bit 21 (c w)))
  (f:∀ w ∈ s,(c w).x<21∧(c w).y<21)
  (e:b.x<21)(d:b.y<21):
  let r:=A9 3528 s.length
  zp3 s (LR a r ((r<<<3527)-r) b) (fun w=>attack 21 (c w) b):=by
 have h (w:Square) (hw:w ∈ s):bit 21 (c w)≤2^3526:=by
  obtain ⟨hx,hy⟩:=f w hw
  rw [bit,jqa,ka]
  apply kc (by decide)
  dsimp [AN,ix]
  omega
 have g:=p.half h (O1 d (Nat.le_of_lt e) 0) (O1 d (jn 21) (b.x+1))
 have i:=p.half h (O2 e (Nat.le_of_lt d) 0) (O2 e (jn 21) (b.y+1))
 apply (g.bor i).congr
 intro w hw
 obtain ⟨hx,hy⟩:=f w hw
 simpa only [LR,k1] using kG hx hy e d
end zp3
end Bn.Aw
namespace Bn.Aw
open Bn.DE Bn.AY
def pieces (b a c bits:Nat):Nat:=
 if b≤8 then
 1 ||| (A9 (c+bits) (a-1)<<<(c+(11-b)*bits))
 else A9 (c+bits) a<<<(2*bits)
def NA {step c:Nat}(f:0< step)(d:c<2^step)(a b i:Nat):
  ((A9 step b<<< a)*c).testBit i=true↔
   ∃ k,k< b∧∃ t,c.testBit t=true∧i=a+k*step+t:=by
 have e:(A9 step b<<< a)*c=((c*A9 step b)<<< a):=by
  rw [jqa,jqa];ac_rfl
 rw [e,km,jqb,decide_eq_true_eq,J6 f d]
 constructor
 ·rintro ⟨h,k,hk,t,_,he,ht⟩
  exact ⟨k,hk,t,ht,by omega⟩
 ·rintro ⟨k,hk,t,ht,he⟩
  have g:t< step:=by
   by_cases h:t< step
   ·exact h
   rw [ki (jx d (kc (by decide)
    (show step≤t by omega)))] at ht
   contradiction
  exact ⟨by omega,k,hk,t,g,by omega,ht⟩
def Dr (n b:Nat):Nat:=FL n 9 b-BG 9 b
def Zn {n b c bits d:Nat}(p:b+10≤n)(q:0< c)
  (l:d<2^c)(i:Nat):
  (pieces b (Dr n b) c bits*d).testBit i=true↔
   ∃ k,k<Dr n b∧∃ t,d.testBit t=true∧
    i=k*c+B6 n 9 b (BG 9 b+k)*bits+t:=by
 have hm:d<2^(c+bits):=
  jx l (kc (by decide) (by omega))
 have r:Dr n b=b+9-BG 9 b:=by unfold Dr FL;omega
 unfold pieces
 split
 ·rename_i h
  have g:BG 9 b=0:=by unfold BG;omega
  have f (k:Nat) (hk:k<Dr n b-1):
    B6 n 9 b (BG 9 b+(k+1))=k+(11-b):=by
   simp only [B6,g,beq_iff_eq];split
   ·omega
   ·split <;> omega
  have m:1<2^(c+(11-b)*bits):=k6 (by omega)
  have j:d<2^(c+(11-b)*bits):=
   jx l (kc (by decide) (by omega))
  have e (a:Nat):(1 ||| a<<<(c+(11-b)*bits))*d=
    d ||| ((a<<<(c+(11-b)*bits))*d):=by
   rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt m,jh,ka,
    Nat.or_comm d,show (a<<<(c+(11-b)*bits))*d=(a*d)<<<(c+(11-b)*bits)
     by rw [jqa,jqa];ac_rfl,Nat.shiftLeft_add_eq_or_of_lt j]
  rw [e,kl,j1,NA (by omega) hm]
  constructor
  ·rintro (hit|⟨k,hk,t,hit,rfl⟩)
   ·exact ⟨0,by omega,i,hit,by simp [B6,g]⟩
   ·refine ⟨k+1,by omega,t,hit,?_⟩
    rw [f k hk,jJ,jh,jh,ka]
    ac_rfl
  ·rintro ⟨k,hk,t,hit,rfl⟩
   cases k with
   | zero=>exact kr (by simpa [B6,g] using hit)
   | succ k=>
    refine ks ⟨k,by omega,t,hit,?_⟩
    rw [f k (by omega),jJ,Nat.succ_mul,jh]
    ac_rfl
 ·rename_i h
  have f (k:Nat) (hk:k<Dr n b):
    B6 n 9 b (BG 9 b+k)=k+2:=by
   unfold BG at*
   simp only [B6,beq_iff_eq];split
   ·omega
   ·split <;> omega
  rw [NA (by omega) hm]
  apply exists_congr
  intro k
  by_cases hk:k<Dr n b
  ·simp only [f k hk,jh,jJ]
   rw [Nat.add_comm (2*bits),Nat.add_assoc]
  ·simp [hk]
def je {n b:Nat}(a:b+10≤n)(i:Nat):
 (pieces b (Dr n b) 3528 8).testBit i=true↔
  ∃ k,k<Dr n b∧i=k*3528+B6 n 9 b (BG 9 b+k)*8:=by
 simpa [kj] using
 Zn (bits:=8) a (show 0<3528 by decide)
  (show 1<2^3528 from k6 (by decide)) i
def H7 (n:Nat)(b:Square):Nat:=
 pieces b.x (Dr n b.x) (3528*Dr n b.y) 168*pieces b.y (Dr n b.y) 3528 8
def ZU {n:Nat}{b:Square}(g:b.x+10≤n)(a:b.y+10≤n)(i:Nat):
  (H7 n b).testBit i=true↔
   ∃ k,k<(B8 n 9 b).length∧∃ hk:k<(B8 n 9 b).length,
   i=3528*k+8*ix 21 (AG n 9 b (B8 n 9 b)[k]):=by
 let c:=Dr n b.y
 let r:=Dr n b.x
 let s:=B8 n 9 b
 have l:0< c:=by unfold c Dr FL BG;omega
 have h:pieces b.y c 3528 8<2^(3528*c):=by
  apply jy
  intro j m
  apply Bool.eq_false_iff.mpr
  rw [Ne,je a]
  rintro ⟨k,hk,he⟩
  have p:B6 n 9 b.y (BG 9 b.y+k)<21:=Ak n 9 _ _
  change k< c at hk
  omega
 have f:s.length=c*r:=DS _ _ _ _
 unfold H7
 rw [Zn g (by omega) h]
 constructor
 ·rintro ⟨x,hx,t,hit,rfl⟩
  obtain ⟨y,d,rfl⟩:=(je a t).mp hit
  have hp:c*x+y< s.length:=f.symm ▸ BK hx d
  refine ⟨_,hp,hp,?_⟩
  have e:(B8 n 9 b)[c*x+y]'hp=⟨BG 9 b.x+x,BG 9 b.y+y⟩:=
   JX (BG 9 b.x) (BG 9 b.y) hx d
  rw [e]
  simp only [ix,AG]
  rw [show x*(3528*c)=3528*(c*x) by ac_rfl]
  omega
 ·rintro ⟨k,hk,_,rfl⟩
  change k< s.length at hk
  rw [f] at hk
  obtain ⟨x,y,hx,d,rfl⟩:=F6 hk
  refine ⟨x,hx,y*3528+B6 n 9 b.y (BG 9 b.y+y)*8,(je a _).mpr ⟨y,d,rfl⟩,?_⟩
  have hp:c*x+y< s.length:=f.symm ▸ BK hx d
  have e:(B8 n 9 b)[c*x+y]'hp=⟨BG 9 b.x+x,BG 9 b.y+y⟩:=
   JX (BG 9 b.x) (BG 9 b.y) hx d
  rw [e]
  simp only [ix,AG]
  rw [show x*(3528*c)=3528*(c*x) by ac_rfl]
  omega
def pQ {n:Nat}(b w:Square):
 8*ix 21 (AG n 9 b w)<3528:=by
 have a:B6 n 9 b.x w.x<21:=Ak n 9 _ _
 have c:B6 n 9 b.y w.y<21:=Ak n 9 _ _
 dsimp [ix,AG]
 omega
def N8 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
  zp3 (B8 n 9 b) (H7 n b) (fun w=>bit 21 (AG n 9 b w)):=by
 apply zp3.Zj
 ·intro w _
  exact (GO 21 _ (Ak n 9 b.x w.x) (Ak n 9 b.y w.y)).1
 intro k t d
 apply Bool.eq_iff_iff.mpr
 rw [ZU c a]
 split
 ·rename_i hk
  rw [bit,jqa,ka,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  ·rintro ⟨j,hj,_,he⟩
   have:=pQ (n:=n) b (B8 n 9 b)[j]
   have e:j=k:=by omega
   subst j
   unfold AN
   omega
  ·intro h
   exact ⟨k,hk,hk,by rw [←h];rfl⟩
 ·rename_i hk
  constructor
  ·rintro ⟨j,hj,_,he⟩
   have:=pQ (n:=n) b (B8 n 9 b)[j]
   omega
  ·simp
def Q5 (a:Bool)(d e:Nat):Prop:=
 e<2^3528∧∀ t,t<3528→e.testBit t=true→if a then t+d<3528 else d≤t
def zp3.route {s:List Square}{a d e:Nat}{rev:Bool}{f:Square→Nat}
  (p:zp3 s a f)(h:Q5 rev d e):
  zp3 s (zpb rev d (e*A9 3528 s.length) a) (fun w=>zpb rev d e (f w)):=by
 apply zp3.Zj (fun _ _=>jj _ h.1)
 intro k t b
 have q:=zp3.rep s h.1
 simp only [zpb,kh,p.Q8 _ _ b,q.Q8 _ _ b]
 split
 ·by_cases c:e.testBit t=true
  ·have g:=h.2 t b c
   cases rev with
   | false=>
    change d≤t at g
    simp only [shift,j0,if_false,km]
    rw [show 3528*k+t-d=3528*k+(t-d) by omega,p.Q8 _ _ (by omega)]
    simp [show 3528*k+t≥d by omega, *]
   | true=>
    change t+d<3528 at g
    simp only [shift,if_true,Nat.testBit_shiftRight]
    rw [show d+(3528*k+t)=3528*k+(d+t) by omega,p.Q8 _ _ (by omega)]
    simp [*]
  ·simp [Bool.eq_false_iff.mpr c]
 ·simp
private def jU (t:Nat)(a:t<3528):
 (z01 21).testBit t=true↔t%8=0:=by
 unfold z01 AN
 rw [Eb (by decide)]
 constructor
 ·rintro ⟨k,h,h'⟩;omega
 ·intro h;exact ⟨t/8,by omega,by omega⟩
private def Wq {e t:Nat}(a:t<3528)
 (b:e.testBit t=true→t%8=0)
 (h:(z01 21 ^^^ e).testBit t=true):t%8=0∧e.testBit t≠true:=by
 rw [Nat.testBit_xor] at h
 have c:=jU t a
 cases hh:e.testBit t <;> cases hl:(z01 21).testBit t <;> simp_all
def nF:Q5 false 8 (z01 21 ^^^ FQ 21 0 0 21):=by
 refine ⟨ko (DH 21).1 (O1 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=U4 (show 0<21 by decide) 0 21 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change 8≤t
 by_contra h;exact b (e.mpr (by omega))
def nC:Q5 true 8 (z01 21 ^^^ FQ 21 20 0 21):=by
 refine ⟨ko (DH 21).1 (O1 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=U4 (show 20<21 by decide) 0 21 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change t+8<3528
 by_contra h;exact b (e.mpr (by omega))
def nD:Q5 false 168 (z01 21 ^^^ FU 21 0 0 21):=by
 refine ⟨ko (DH 21).1 (O2 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=Mz (jn 21) 0 0 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change 168≤t
 by_contra h;exact b (e.mpr (by omega))
def n9:Q5 true 168 (z01 21 ^^^ FU 21 20 0 21):=by
 refine ⟨ko (DH 21).1 (O2 (by decide) (by decide) _),?_⟩
 intro t a h
 have e:=Mz (jn 21) 20 0 t
 obtain ⟨hm,b⟩:=Wq a (fun hh=>(e.mp hh).1) h
 change t+168<3528
 by_contra h;exact b (e.mpr (by omega))
def TN (n:Nat)(b:Square):Nat:=
 let r:=A9 3528 (B8 n 9 b).length
 z01 21*r ^^^ (H7 n b ||| (bit 21 (AG n 9 b b)*r))
def TP {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 zp3 (B8 n 9 b) (TN n b) (Qv n 9 b):=
 (zp3.rep _ (DH 21).1).bxor ((N8 c a).bor
 (zp3.rep _ (GO 21 (AG n 9 b b) (Ak n 9 b.x b.x)
  (Ak n 9 b.y b.y)).1))
def MY {n d e:Nat}{b:Square}{a:Bool}
 (f:b.x+10≤n)(c:b.y+10≤n)(h:Q5 a (8*d) (z01 21 ^^^ e)):
 zpb a (8*d) ((z01 21 ^^^ e)*A9 3528 (B8 n 9 b).length) (TN n b)=
  BU 3528 (K4 n 9 b a d e) (B8 n 9 b):=
 ((TP f c).route h).eq
def Gt (a x y rows width:Nat):Nat:=
 (A9 (3528*a) rows*A9 3528 width)<<<(3528*(a*x+y))
def zp7 (a x0 y0 rep:Nat)(u:Square):Nat:=
 rep ^^^ Gt a (u.x-1-x0) (u.y-1-y0) (u.x+2-(u.x-1)) (u.y+2-(u.y-1))
def jw {a width:Nat}(d:0< a)(f:width≤ a)
  (x y rows i:Nat):(Gt a x y rows width).testBit i=true↔
  ∃ u,u< rows∧∃ v,v< width∧i=3528*(a*(x+u)+(y+v)):=by
 have b:A9 3528 width<2^(3528*a):=by
  apply jy
  intro j g
  apply Bool.eq_false_iff.mpr
  rw [Ne,Eb (by decide)]
  rintro ⟨k,hk,e⟩
  omega
 have c:Gt a x y rows width=
   (A9 (3528*a) rows<<<(3528*(a*x+y)))*A9 3528 width:=by
  rw [Gt,jqa,jqa]
  ac_rfl
 rw [c,NA (by omega) b]
 constructor
 ·rintro ⟨u,hu,t,ht,e⟩
  obtain ⟨v,hv,rfl⟩:=(Eb (by decide)).mp ht
  refine ⟨u,hu,v,hv,?_⟩
  rw [jJ a x u,show u*(3528*a)=3528*(a*u) by ac_rfl] at*
  omega
 ·rintro ⟨u,hu,v,hv,e⟩
  refine ⟨u,hu,v*3528,(Eb (by decide)).mpr ⟨v,hv,rfl⟩,?_⟩
  rw [jJ a x u] at e
  rw [show u*(3528*a)=3528*(a*u) by ac_rfl]
  omega
def Qo (x y rows width:Nat)(w:Square):Nat:=
 if x≤ w.x∧w.x<x+rows∧y≤ w.y∧w.y<y+width then 1 else 0
def WB {x y R C rows width:Nat}(b:0<C)(g:x+rows≤R)
  (l:y+width≤C)(x0 y0:Nat):
  zp3 (D6 R C x0 y0) (Gt C x y rows width)
   (Qo (x0+x) (y0+y) rows width):=by
 apply zp3.Zj
 ·intro w _
  unfold Qo
  split
  ·exact k6 (by decide)
  ·exact Nat.two_pow_pos _
 intro k t m
 apply Bool.eq_iff_iff.mpr
 rw [jw b (by omega)]
 split
 ·rename_i hk
  have c:=hk
  rw [DS] at c
  obtain ⟨i,j,hi,d,rfl⟩:=F6 c
  rw [JX _ _ hi d]
  simp only [Qo]
  have a (u v:Nat) (hu:u< rows) (hv:v< width)
    (he:3528*(C*i+j)+t=3528*(C*(x+u)+(y+v))):
    t=0∧i=x+u∧j=y+v:=by
   have h:C*i+j=C*(x+u)+(y+v):=by omega
   have e:=congrArg (fun z=>z%C) h
   simp only [Nat.mul_add_mod,jH d,jH (show y+v<C by omega)] at e
   have f:C*i=C*(x+u):=by omega
   exact ⟨by omega,Nat.eq_of_mul_eq_mul_left b f,e⟩
  split
  ·rw [kj]
   constructor
   ·rintro ⟨u,hu,v,hv,he⟩;exact (a u v hu hv he).1
   ·intro he
    exact ⟨i-x,by omega,j-y,by omega,by rw [show x+(i-x)=i by omega,show y+(j-y)=j by omega];omega⟩
  ·constructor
   ·rintro ⟨u,hu,v,hv,he⟩
    obtain ⟨_,rfl,rfl⟩:=a u v hu hv he
    omega
   ·simp
 ·rename_i hk
  rw [DS] at hk
  constructor
  ·rintro ⟨u,hu,v,hv,he⟩
   have:=BK (show x+u<R by omega) (show y+v<C by omega)
   omega
  ·simp
def qP (s:List Square):
 zp3 s (A9 3528 s.length) (fun _=>1):=by
 simpa using zp3.rep s (show 1<2^3528 from k6 (by decide))
def V6 {n:Nat}{b:Square}(e:b.x+10≤n)(a:b.y+10≤n)
  {u:Square}(c:b.x≤ u.x+1∧u.x≤b.x+1)(d:b.y≤ u.y+1∧u.y≤b.y+1):
  let s:=B8 n 9 b
  zp3 s (zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y)
   (A9 3528 s.length) u) (fun w=>if sep w u then 1 else 0):=by
 have h (b u:Nat) (hb:b+10≤n) (hu:b≤ u+1∧u≤b+1):
   0<Dr n b∧BG 9 b≤ u-1∧u-1-BG 9 b+(u+2-(u-1))≤Dr n b:=by
  unfold Dr FL BG
  omega
 obtain ⟨_,g,c⟩:=h b.x u.x e c
 obtain ⟨f,i,d⟩:=h b.y u.y a d
 have p:=WB f c d (BG 9 b.x) (BG 9 b.y)
 apply ((qP _).bxor p).congr
 intro w _
 simp only [Qo,sep,j1,decide_eq_true_eq]
 split <;> split <;> first | rfl | omega
def zp3.mask {s:List Square}{x:Nat}{p:Square→Prop} [DecidablePred p]
 (h:zp3 s x (fun w=>if p w then 1 else 0)) {v:Nat} (hv:v<2^3528):
 zp3 s (x*v) (fun w=>if p w then v else 0):=by
 apply (h.scale v (by intro w _;split <;> simp [hv,Nat.two_pow_pos])).congr
 intro w _
 split <;> simp
def RU (rows a:Nat)(b:List (Int×Nat)→Nat):
 List (Int×Int)→List (Int×Nat)→Nat
 | [],acc=>b acc
 | (dx,dy)::more,acc=>
 AQ (Gt a (-dx).toNat (-dy).toNat
  (rows-dx.natAbs) (a-dy.natAbs)*z01 21) fun inside=>
 RU rows a b more ((-((a:Int)*dx+dy)*3528,inside)::acc)
private def uq {r c:Nat}(hr:0< r)(d:0< c)(x0 y0:Nat)
  {dx dy:Int}(b:(dx,dy) ∈ Gp):
  Gt c (-dx).toNat (-dy).toNat (r-dx.natAbs) (c-dy.natAbs)*z01 21=
   BU 3528 (R4 441 r c x0 y0 (dx,dy)) (D6 r c x0 y0):=by
 have h:-1≤dx∧dx≤1∧-1≤dy∧dy≤1:=by
  simp only [Gp,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at b
  rcases b with h|h|h|h|h|h|h|h <;> omega
 have e:(-dx).toNat+(r-dx.natAbs)≤ r:=by omega
 have f:(-dy).toNat+(c-dy.natAbs)≤ c:=by omega
 have a:=WB d e f x0 y0
 have g:=a.scale (z01 21) (by
  intro w _
  unfold Qo
  split
  ·rw [ka]
   exact (DH 21).1
  ·rw [Nat.zero_mul];exact Nat.two_pow_pos _)
 apply (g.congr _).eq
 intro w k
 obtain ⟨i,hi,h⟩:=List.mem_flatMap.mp k
 obtain ⟨j,l,rfl⟩:=List.mem_map.mp h
 rw [List.mem_range] at hi l
 simp only [Qo,R4,decide_eq_true_eq]
 split <;> split
 ·rw [ka];rfl
 ·omega
 ·omega
 ·rw [Nat.zero_mul]
def ZQ {r c:Nat}(hr:0< r)(f:0< c)(x0 y0:Nat)
 (e:List (Int×Nat)→Nat)(a:List (Int×Int))
 (g:∀ d ∈ a,d ∈ Gp)(b:List (Int×Nat)):
 RU r c e a b=
  e ((a.map (JT 441 r c x0 y0)).reverse++b):=by
 induction a generalizing b with
 | nil=>rfl
 | cons d tail ih=>
 obtain ⟨dx,dy⟩:=d
 obtain ⟨h,i⟩:=List.forall_mem_cons.mp g
 simp only [RU,Bd,uq hr f x0 y0 h,ih i,List.map_cons,
  List.reverse_cons,List.append_assoc,List.singleton_append]
 rfl
def RV (n:Nat)(b:Square):Nat:=
 zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y)
 (A9 3528 (B8 n 9 b).length) b*z01 21
def QW {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 zp3 (B8 n 9 b) (RV n b) (LI 21 b):=
 (V6 c a (u:=b) (by omega) (by omega)).mask (DH 21).1
def M8 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n)(u:Square):
 let r:=A9 3528 (B8 n 9 b).length
 zp3 (B8 n 9 b) (LR (H7 n b) r ((r<<<3527)-r) (AG n 9 b u))
  (fun w=>attack 21 (AG n 9 b w) (AG n 9 b u)):=
 (N8 c a).n3 (b:=AG n 9 b u)
  (fun w _=>⟨Ak n 9 b.x w.x,Ak n 9 b.y w.y⟩)
  (Ak n 9 b.x u.x) (Ak n 9 b.y u.y)
def X0 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 let r:=A9 3528 (B8 n 9 b).length
 let check:=LR (H7 n b) r ((r<<<3527)-r) (AG n 9 b b)
 RV n b &&& TN n b &&& (z01 21*r ^^^ check) &&& (z02 n 9 b*r)=
  BU 3528 (Tk n 9 b) (B8 n 9 b):=
 ((((QW c a).zR (TP c a)).zR
  ((zp3.rep _ (DH 21).1).bxor (M8 c a b))).zR
  (zp3.rep _ (GW n 9 b).1)).eq
def lW (n rows a x0 y0:Nat)(b:Square):
  let vN:=D6 rows a x0 y0
  let steps:=(Gp.map (JT 441 rows a x0 y0)).reverse
  O7 n 9 b vN (Mx n 9 b vN steps):=by
 let c:=9
 let R:=2*c+3
 let m:=R*R
 let vN:=D6 rows a x0 y0
 let steps:=(Gp.map (JT m rows a x0 y0)).reverse
 have p:∀ r ∈ steps,∃ d ∈ Gp,r=JT m rows a x0 y0 d:=by
  intro r hr
  obtain ⟨d,z,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp hr)
  exact ⟨d,z,rfl⟩
 have f:=Xb n c b vN steps (by
  intro r hr
  obtain ⟨d,_,rfl⟩:=p r hr
  exact Xd _ _ _ _ _ d)
 change O7 n c b vN (Mx n c b vN steps)
 intro q hp
 have s:=Me f hp
 refine ⟨⟨(Ov f.hall f.room f.keep s).1,
  fun i hi=>(O8 f.hall f.room f.keep s i hi).1⟩,?_⟩
 intro k i t g hi A hf B
 have hr:AH (Mx n c b vN steps).room (m*k+i)=1:=by
  have hm:0< m:=Nat.mul_pos (by omega) (by omega)
  have u:=GW n c b
  exact ((Jm vN.length hm u).2 k i g hi).trans
   ((Bc u hi).mp hf)
 obtain ⟨_,_,j,_,e,C,D⟩:=Ve f hp (BK g hi) A hr B
 obtain ⟨l,v,x,y,rfl,h⟩:=Xc p g hi D
 refine ⟨l,v,x,y,?_,C,h⟩
 have E:=(DQ (fun w _=>Oa R b w)).2 l v x y
 rw [E,LI] at e
 split at e
 ·assumption
 ·simp [AH] at e
def Nm (n:Nat)(b:Square)(rep a all c:Nat)
 (d:List vT→Nat→Nat→Nat):
 List Square→List vT→Nat→Nat→Nat
 | [],acc,offered,captures=>d acc offered captures
 | u::more,acc,offered,captures=>
 let f:=zp0 n u
 let e:=AG n 9 b u
 let v:=AO n f u
 let inputs:=(B8 n 9 b).map fun w=>
  if BT 9 b w && sep w u then some (AO n f w,v) else none
 AQ (zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y) rep u) fun far=>
 AQ (far*z02 n 9 b &&& (all ^^^ LR c rep a e)) fun legal=>
 AQ (offered ||| legal) fun offered=>
 AQ (captures ||| (far*bit 21 e)) fun captures=>
 let g:=⟨u,legal,(B3 n u:Int)-B3 n b,inputs,f.sw,f.fx,f.fy⟩
 Nm n b rep a all c d more (g::acc) offered captures
private def bU {n:Nat}{b u:Square}(d:b.x+10≤n)(a:b.y+10≤n)
  (g:u ∈ zp1 n b):
  let s:=B8 n 9 b
  let r:=A9 3528 s.length
  let mask:=zp7 (Dr n b.y) (BG 9 b.x) (BG 9 b.y) r u
  let e:=AG n 9 b u
  mask*z02 n 9 b &&& (z01 21*r ^^^ LR (H7 n b) r ((r<<<3527)-r) e)=
   BU 3528 (Lc n 9 b u) s∧
  mask*bit 21 e=BU 3528 (Gz n 9 b u) s:=by
 have i:=((Jq n b u).mp g).2
 simp only [A8,OMA.S_oeis_a225552.KAdj,abs_le] at i
 have f:=V6 d a (u:=u) (by omega) (by omega)
 have h:=(f.mask (GW n 9 b).1).zR
  ((zp3.rep _ (DH 21).1).bxor (M8 d a u))
 have j:=f.mask (GO 21 (AG n 9 b u) (Ak n 9 b.x u.x)
  (Ak n 9 b.y u.y)).1
 constructor
 ·apply (h.congr _).eq
  intro w c
  cases he:sep w u <;> simp [Lc,(F9 c).2.2,he]
 ·apply (j.congr _).eq
  intro w c
  simp [Gz,(F9 c).2.2]
def Xp {n:Nat}{b:Square}(f:b.x+10≤n)(e:b.y+10≤n)
 (d:List vT→Nat→Nat→Nat)(us:List Square)
 (g:∀ u ∈ us,u ∈ zp1 n b)(c:List vT)(off cap:Nat):
 let s:=B8 n 9 b
 let r:=A9 3528 s.length
 Nm n b r ((r<<<3527)-r) (z01 21*r) (H7 n b) d us c off cap=
  d ((us.map (Lg n 9 b s)).reverse++c)
  (us.foldl (fun a u=>a ||| (Lg n 9 b s u).legal) off)
  (us.foldl (fun a u=>a ||| BU 3528 (Gz n 9 b u) s) cap):=by
 induction us generalizing c off cap with
 | nil=>rfl
 | cons u us ih=>
 obtain ⟨h,i⟩:=List.forall_mem_cons.mp g
 obtain ⟨j,k⟩:=bU f e h
 simp only [Nm,Bd,j,k,ih i,List.map_cons,
  List.reverse_cons,List.append_assoc,List.singleton_append,List.foldl_cons]
 rfl
def kV {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
  let s:=B8 n 9 b
  let r:=A9 3528 s.length
  (H7 n b ||| (bit 21 (AG n 9 b b)*r)) ||| (z01 21*r ^^^ z02 n 9 b*r)=
   BU 3528 (RP n 9 b) s:=by
 have h:=((N8 c a).bor
  (zp3.rep _ (GO 21 (AG n 9 b b) (Ak n 9 b.x b.x)
   (Ak n 9 b.y b.y)).1)).bor
  ((zp3.rep _ (DH 21).1).bxor (zp3.rep _ (GW n 9 b).1))
 apply (h.congr _).eq
 intro w d
 simp [RP,(F9 d).2.2]
def Vz (n:Nat)(b:Square)(e:vh→x7→Nat):Nat:=
 let rows:=Dr n b.x
 let d:=Dr n b.y
 let a:=z01 21
 let f:=AG n 9 b b
 AQ (A9 3528 (d*rows)) fun rep=>
 AQ ((rep<<<3527)-rep) fun fence=>
 AQ (a*rep) fun all=>
 AQ (z02 n 9 b*rep) fun room=>
 AQ (H7 n b) fun marks=>
 AQ (LR marks rep fence f) fun check=>
 AQ (marks ||| (bit 21 f*rep)) fun kings=>
 AQ (all ^^^ kings) fun free=>
 AQ (zp7 d (BG 9 b.x) (BG 9 b.y) rep b*a) fun valid=>
 AQ (valid &&& free &&& (all ^^^ check) &&& room) fun keep=>
 let c:=fun rev bits edge=>zpb rev bits ((a ^^^ edge)*rep) free
 AQ (c false 8 (FQ 21 0 0 21)) fun zj=>
 AQ (c true 8 (FQ 21 20 0 21)) fun negY=>
 AQ (c false 168 (FU 21 0 0 21)) fun zX=>
 AQ (c true 168 (FU 21 20 0 21)) fun zW=>
 RU rows d (fun steps=>
 let white:=(⟨21,all,room,valid*bad,keep,steps,zj,negY,zX,zW⟩:vh)
 Nm n b rep fence all marks (fun xB offered captures=>
  AQ ((kings ||| (all ^^^ room)) ||| captures) fun invalid=>
  AQ (all ^^^ offered) fun yD=>
  AQ (invalid ||| (yD &&& (all ^^^ check))) fun reject=>
  AQ (yD &&& check &&& (all ^^^ invalid)) fun mate=>
  e white ⟨21,3528,rep,all,reject,mate,max 4 (48-B3 n b),xB⟩)
  (zp1 n b) [] 0 0) Gp []
set_option maxHeartbeats 1500000 in
def W0 {n:Nat}{b:Square}(c:b.x+10≤n)(a:b.y+10≤n):
 let s:=B8 n 9 b
 ∃ w,O7 n 9 b s w∧∀ use,Vz n b use=use w (DB n 9 b s):=by
 refine ⟨_,lW n (Dr n b.x) (Dr n b.y) (BG 9 b.x) (BG 9 b.y) b,?_⟩
 intro use
 have hr:0<Dr n b.x:=by unfold Dr FL BG;omega
 have m:0<Dr n b.y:=by unfold Dr FL BG;omega
 have p:(B8 n 9 b).length=Dr n b.y*Dr n b.x:=DS _ _ _ _
 have f:=X0 c a
 have g:=(QW c a).eq
 have i:=MY c a (d:=1) nF
 have j:=MY c a (d:=1) nC
 have k:=MY c a (d:=21) nD
 have l:=MY c a (d:=21) n9
 dsimp only [RV,TN] at f g i j k l
 simp only [Vz,Bd,←p]
 rw [ZQ hr m (BG 9 b.x) (BG 9 b.y) _ _ (fun _ h=>h)]
 simp only [f]
 simp only [g,i,j,k,l]
 have e (use:List vT→Nat→Nat→Nat):=
 Xp c a use (zp1 n b) (fun _ h=>h) [] 0 0
 simp only [e,kV c a,(M8 c a b).eq]
 simp only [DB,List.append_nil,Je,
 jqc (A9 3528 (B8 n 9 b).length) (z01 21)]
 rfl
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
def k5 {n c:Nat}{b w:Square}(a:WQ n w)
  (hr:BT c b w=true):w ∈ B8 n c b:=by
 simp only [BT,decide_eq_true_eq,max_lt_iff] at hr
 unfold WQ at a
 refine List.mem_flatMap.mpr ⟨w.x-BG c b.x,List.mem_range.mpr ?_,
  List.mem_map.mpr ⟨w.y-BG c b.y,List.mem_range.mpr ?_,?_⟩⟩
 ·unfold FL BG;omega
 ·unfold FL BG;omega
 ·unfold BG
  rw [Nat.add_sub_of_le (show b.x+1-c≤ w.x by omega),
   Nat.add_sub_of_le (show b.y+1-c≤ w.y by omega)]
def KG (n:Nat)(b:Square):Nat:=
 if b.y=0 then BU 3528 (fun w=>F3 9 w b) (B8 n 9 b) else
 z01 21*DG*A9 3528 (Dr n b.y*Dr n b.x)
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
abbrev Uq:=List (Nat×Nat)
def VO (r bits f a:Nat):Uq:=
 let d:=if a=0 then r-1 else if a=1 then r else 1
 let b:Uq:=
 if a=0 then (jqd (2*r-1)).map fun i=>
  (((i+1-r)*r+min i (r-1)),min (i+1) (2*r-1-i))
 else (jqd r).map fun i=>(if a=1 then i else r*i,r)
 let g:Uq×Uq:=([],b)
 let c:=([16,8,4,2,1]:List Nat).foldl (fun pair k=>
 let mask:=pair.2.foldl (fun x j=>
  x ||| (A9 (bits*d) (j.2-k)<<<(bits*j.1))) 0
 let next:=pair.2.flatMap fun j=>
  let z:=j.2-k
  if z=0 then [j] else
  [(j.1,z),(j.1+d*z,k-z),(j.1+d*k,z)]
 let e:=A9 (bits*r*r) f
 let h:=mask*((1<<< bits)-1)*e
 ((bits*d*k,h)::pair.1,next)) g
 c.1.reverse
def Y5 (s:Uq)(x:Nat):Nat:=
 s.foldl (fun v j=>
 let a:=(v ^^^ (v >>> j.1)) &&& j.2
 v ^^^ a ^^^ (a<<< j.1)) x
def Xo (k:Nat):Uq:=
 VO 17 3528 1 k++VO 21 8 289 k
def bZ (s x y:Uq)(f:vT)(a:Nat):Nat:=
 let z:=if f.sw then Y5 s a else a
 let z:=if f.fx then Y5 x z else z
 if f.fy then Y5 y z else z
structure yT where
 fixed:Nat
 moved:Nat
 tail:Nat
def UE (first up:Bool):yT:=
 let c:=if first then G9 21 else KV 21
 let d:=c 0 1 ||| c 20 21
 let a:=if up then c 1 2 else c 19 20
 let b:=if up then c 2 20 else c 1 19
 let tail:=if up then c 19 20 else c 1 2
 let zp5:=A9 3528 289*bad
 ⟨(d ||| a)*zp5,b*zp5,tail*zp5⟩
structure BulkKit where
 tr:Uq
 fx:Uq
 fy:Uq
 ux:yT
 dx:yT
 uy:yT
 dy:yT
 rim:Nat
def Ou:BulkKit:=
 ⟨Xo 0,Xo 1,Xo 2,
 UE true true,UE true false,UE false true,UE false false,
 Gt 17 1 1 15 15*z01 21⟩
def Vw (n:Nat)(b:Square)(x:Nat):Nat:=
 let rows:=Dr n b.x
 let a:=Dr n b.y
 let raw:=if a=17 then x else Dv (3528*17)
  ((jqd rows).map fun i=>slice x (441*a*i) (441*a))
 raw<<<(3528*(17*(8-b.x)+(8-b.y)))
def Y8 (x:Nat):Nat:=
 x ||| (DZ (Bj (441*289)) 0 x*DG)
def tJ {α:Type}(n:Nat)(b:Square)(l:vh→x7→ α):α:=
 let rows:=Dr n b.x
 let e:=Dr n b.y
 let rep:=A9 3528 (e*rows)
 let k:=(rep<<<3527)-rep
 let c:=z01 21
 let all:=c*rep
 let h:=H7 n b
 let room:=z02 n 9 b
 let m:=AG n 9 b b
 let rays:=LR h rep k
 let far:=zp7 e (BG 9 b.x) (BG 9 b.y) rep
 let check:=rays m
 let i:=all ^^^ (h ||| (bit 21 m*rep))
 let j:=far b*c
 let keep:=j &&& i &&& (all ^^^ check) &&& (room*rep)
 let d:=fun rev bits edge=>zpb rev bits ((c ^^^ edge)*rep) i
 let steps:=Gp.map fun (dx,dy)=>
  (-((e:Int)*dx+dy)*3528,
   Gt e (-dx).toNat (-dy).toNat (rows-dx.natAbs) (e-dy.natAbs)*c)
 let white:vh:=
  ⟨21,all,room*rep,j*bad,keep,steps.reverse,
   d false 8 (FQ 21 0 0 21),d true 8 (FQ 21 20 0 21),
   d false 168 (FU 21 0 0 21),d true 168 (FU 21 20 0 21)⟩
 let (xB,offered,invalid):=(zp1 n b).foldl (fun a u=>
  let f:=zp0 n u
  let p:=AG n 9 b u
  let g:=far u
  let legal:=g*room &&& (all ^^^ rays p)
  let r:vT:=⟨u,legal,(B3 n u:Int)-B3 n b,[],f.sw,f.fx,f.fy⟩
  (r::a.1,a.2.1 ||| legal,a.2.2 ||| (g*bit 21 p)))
  (([],0,all ^^^ (i &&& (room*rep))):List vT×Nat×Nat)
 let q:=all ^^^ offered
 let reject:=invalid ||| (q &&& (all ^^^ check))
 let mate:=q &&& check &&& (all ^^^ invalid)
 l white ⟨21,3528,rep,all,reject,mate,max 4 (48-B3 n b),xB⟩
def Yv (x a:Nat):Nat:=
 x &&& (((x &&& a) >>> 7)*bad)
def j7 (u v:yT)(n a b bits c e:Nat):Nat→Nat:=
 if a=b then id else
 let up:=decide (a<b)
 let z:=if up then u else v
 let tail:=(z.tail &&& e)<<<7
 let d:=if up then decide (a+10<n-1) else decide (11≤a)
 fun raw=>
  let p:=(raw &&& z.fixed) ||| (shift (!up) bits raw &&& z.moved)
  if d then p+Yv (raw+c-p) tail else p
def qW (n:Nat)(b:Square)(e a g:Nat)(r:vT):
 (Square→Nat)→Nat→Nat:=
 let legal:=g &&& r.legal
 let f:=if r.delta<0 then a-legal*r.delta.natAbs else a+legal*r.delta.natAbs
 let tag:=legal<<<7
 let y:=j7 Ou.uy Ou.dy n b.y r.u.y 8 a e
 let x:=j7 Ou.ux Ou.dx n b.x r.u.x 168 a e
 let d:=(((r.u.x:Int)-b.x)*17+((r.u.y:Int)-b.y))*3528
 fun get best=>
 let raw:=get r.u
 let z:=bZ Ou.tr Ou.fx Ou.fy r (if raw=0 then Y8 0 else raw)
 let c:=Fv n b (EO d z)
 best+Yv (x (y c)+f-best) tag
def k7 (c d:Nat)(e:Int)(zpb:Nat)(b a:Nat):Nat:=
 let w:=if e<0 then a >>> (-e).toNat else (a<<< e.toNat) &&& d
 b-Yv (b+c-w) zpb
def Yw (c e:Nat)(g:Int)(b:Nat):Nat→Nat→Nat:=
 let f:=([1,2,4,8,16]:List Nat).foldl (fun s d=>
 let t:=g*d
 ((t,s.2<<<7)::s.1,s.2 &&& EO t s.2)) (([],b):List (Int×Nat)×Nat)
 let steps:=f.1.reverse
 let zpb:=b<<<7
 fun best post=>
 let a:=steps.foldl (fun v r=>k7 c e r.1 r.2 v v) post
 k7 c e g zpb best a
def uW (n:Nat)(b:Square):Nat×(Nat→(Square→Nat)→Nat):=
 tJ n b fun w g=>
 let e:=Fv n b Ou.rim
 let i:=e &&& w.keep
 let a:=w.all
 let c:=a<<<7
 let j:=a*bad
 let t:=e &&& w.y8 &&& (a ^^^ g.reject)
 let y:=(a ^^^ t)*DG
 let mate:=g.mate &&& t
 let xB:=g.xB.map (qW n b a c t)
 let u:=w.yW.map (fun (s,d)=>(s,d<<<7))
 let rays:=[Yw c j 8 w.zj,Yw c j (-8) w.negY,
     Yw c j 168 w.zX,Yw c j (-168) w.zW]
 let x:=KG n b-a
 let k:=a*246
 let l:=Y8 0 ^^^ Vw n b (a*DG)
 (Vw n b i,fun h get=>
  let q:=xB.foldl (fun v f=>f get v) (y ||| (mate*max 4 (48-h)))
  let king:=u.foldl (fun v r=>k7 c j r.1 r.2 v q) x
  let raw:=rays.foldl (fun v f=>f v q) king+a
  let zp8:=raw+Yv (a*(128+max 5 (49-h))- raw) c
  let m:=i &&& ((k-zp8) >>> 7)
  let p:=(zp8 &&& (m*bad)) ||| ((a ^^^ m)*DG)
  l ||| Vw n b p)
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw
def Fo:List (Nat×Square):=
 (jqd 15).flatMap fun e=>(jqd 13).flatMap fun d=>
 let x:=e+d
 let k:=max 12 x
 (jqd (max 12 (x+8)+1-k)).map fun i=>(k+i,⟨x,e⟩)
abbrev KS:=Nat×Square
def z00 (n:Nat)(b:Square):Nat×Square:=
 let a:=b.x==(n-1)/2
 let e:=if b.y<11 then b.y else 11+(b.y-11)%3
 let E:=if a && b.x==b.y && e==11 then 12 else e
 let X:=if b.x<11 then b.x else max (if a then 12 else 11) (E+min 2 (b.x-b.y))
 let K:=if a then X else max 12 (X+1)
 let P:=if a then (n-1)%2 else 0
 (2*K+P+1,⟨X,E⟩)
def Eh (key:GI):Nat:=
 let (p,x,e,g,h,a,r):=key
 (((((p.toNat*12+x.toNat)*12+e.toNat)*8+g.toNat)*8+h.toNat)*4+min 3 a.toNat)*3+r.toNat
def LZ:Array (Nat×Square)×Array Nat×Nat:=Id.run do
 let mut ids:Array Nat:=Array.replicate 221184 0
 let mut jobs:Array (Nat×Square):=#[]
 let mut words:=0
 for n in [25:73] do
  for x in [0:(n-1)/2+1] do
   for e in [0:x+1] do
    let b:Square:=⟨x,e⟩
    let idx:=Eh (Dp n b)
    if ids.getD idx 1==0 then
     words:=words ||| ((jobs.size+1)<<<(10*idx))
     ids:=ids.set! idx (jobs.size+1)
     jobs:=jobs.push (n,b)
 return (jobs,ids,words)
abbrev pJ:=Square×List Nat
abbrev WR:=Nat×Square×List pJ
def pG:Array WR×List Nat:=Id.run do
 let (jobs,ids,_):=LZ
 let zBS:=fun n b=>ids.getD (Eh (Dp n b)) 0-1
 let mut aliases:Array (List KS):=Array.replicate jobs.size []
 for (k,b) in Fo do
  for n in [2*k+1,2*k+2] do
   let i:=zBS n b
   aliases:=aliases.set! i ((n,b)::aliases.getD i [])
 let mut nodes:Array WR:=#[]
 for (n,b) in jobs do
  let i:=nodes.size
  let es:=(zp1 n b).map fun u=>
   (u,((aliases.getD i []).map fun (m,v)=>
    zBS m (rnK m ⟨u.x+v.x-b.x,u.y+v.y-b.y⟩)).eraseDups)
  nodes:=nodes.push (n,b,es)
 let weight:=fun i=>let (n,b):=jobs.getD i (0,⟨0,0⟩);B3 n b
 return (nodes,(jqd jobs.size).mergeSort fun i j=>weight i≤ weight j)
def pD (pages:Array Nat)(c:List pJ)(u:Square):Nat:=
 let b:=c.lookup u |>.getD []
 let a:=A9 8 (441*289)
 match b with
 | []=>0
 | j::js=>js.foldl (fun v i=>FJ (a<<<7) (a*bad) v (pages.getD i 0))
  (pages.getD j 0)
abbrev pL:=Nat×(Array Nat→Nat)
def pH (c:Array WR)(p:Nat):Array pL:=
 let e:=c.toList.filterMap fun (n,b,_)=>if n%2=p then some (z00 n b) else none
 let g:=e.eraseDups.map fun (n,b)=>
  let (s,f):=uW n b
  let t:=if b.y !=0 then 47 else max 5 (49-b.x)
  ((n,b),if p=1 || b.y==(n-1)/2 then Y8 (s*t) else 0,f)
 c.map fun (n,b,es)=>
 if n%2!=p then (0,fun _=>0) else
 let a:=z00 n b
 let d:=(g.lookup a).getD (0,fun _ _=>0)
 let h:=es.map fun (u,js)=>((⟨u.x+a.2.x-b.x,u.y+a.2.y-b.y⟩:Square),js)
 (d.1,fun pages=>d.2 (B3 n b) (pD pages h))
def nJ (k:Nat)(b:Square)(a c:Nat):Nat:=
 let u:=A9 8 (441*289)
 let g:=u<<<7
 if b.y=k then
 a-75*(DZ g a (u*123) &&& DZ g (u*118) c)
 else if k-b.y=7∧k-b.x≤3∧11≤b.x then
 a-3*DZ g (u*118) a
 else a
def p7 (nodes:Array WR)(slots:Array pL)(odd:Array Nat):Array Nat:=Id.run do
 let ids:=LZ.2.1
 let mut vs:=odd
 for i in [0:nodes.size] do
  let (n,b,_):=nodes.getD i (0,⟨0,0⟩,[])
  if n%2=0 then
   let j:=ids.getD (Eh (Dp (n-1) b)) 0-1
   vs:=vs.set! i (nJ ((n-1)/2) b (vs.getD j 0) (slots.getD i (0,fun _=>0)).1)
 return vs
def uY (a:Array WR)(order:List Nat)(p:Nat):=
 order.filter fun i=>(a.getD i (0,⟨0,0⟩,[])).1%2=p
def l9 (w:Nat)(xs:Array Nat):Array (Array Nat):=
 (Array.range ((xs.size+w-1)/w)).map fun b=>
 (Array.range (min w (xs.size-w*b))).map fun j=>xs.getD (w*b+j) 0
def n6 (w:Nat)(pages:Array (Array Nat))(j:Nat):Nat:=
 (pages.getD (j/w) #[]).getD (j%w) 0
def wkSeed (nodes:Array WR)(slots:Array pL):Array Nat:=Id.run do
 let u:=A9 8 (441*289)
 let r:=A9 8 441
 let mut rows:Array Nat:=#[]
 let mut bits:=0x9d2709b2388d2307d01e789d2709b23c8e2348c1f4099e2759c66d8f2398d6317d426799d6719b63d8e6358c5f5099e6759c66d8f6398d6317d5c80a9e6759c66c8f6398d630822047d1cc721906303e789d6719b63c8e6358c608811f5731c86418c0f9e6759c66d8f6398d631822047d5cc721906303e7c9e6759c66d9023d8e6358c608811f5731c86418c119f2799d671912408f6398d609815cd725916343dcc72190631545414c079e2749c23c8e234731c86418c5515053036789d2709b23c8e2348c208811f4731c86418c551505304a799d6719b63d8e6358c5f5731c86418c5515053042449023c82204731c96418c5515053032789d2708f2388d208811cd72591635555454d0f9e2759c66d8f2398d631822047d5cd72591635555454d129f2799d6719b6408f6398d631822047d5cd72591635555454d149e6759c66d8f6398d631826057d5cd72591635555454d129f2799d6719b6449023d8e6358c609815f5735c96458d55551534567c9e6769ca6e912408f63a8da32826057d9ce72992639565494e15a027d9ea769ca6e916418fa3a8da3282a067d9ce72992639565494e169d2709b2388d2307d17c521445010c421040e9e2749c26c8f2388d2307d1f0721b86d17c5e14c5214450110431084105e789d6719b63c8e6358c5f57c1c86e1b45f57853149515414410d42505179e2759c66d912408f2398d631822047d5f0731c86e1b46418c5f5785515053149515414410d42505209e6759c66d8f6398d6317d5f0721b86d17d5e14d5254550511435094145e799d6719b63d8e6358c5f57c5c96e5b55f57953549515414450d42505179f2799d6719b6408f6398d631811f57c1c86e1b46317d5e15053549515414511143509414767c9e6759c66d9023d8e6358c6047d5f1725b96d58c5f5795414d52545505144450d425051d9f2799d6719b6449023d8e6358c608811f57c5cc725b96d5906317d5e5545414d52545505144450d4250522ae2b4ac2acaa2809f6799d6719b668922459063d8ea358c62d8a20c826057d5f17b1d0735ca6e9b56c1946458d5f5795d158555515354a515414f538461154450d42505400d8350d0330c83cbe2f4bc2ecba2e4b82c0af2b8ad6b1ab6a8a92a0a2284a027e9ea769ca6e9a2649824c9224690a3e8ea368ca2e8a2248420d82a067d9f27b5e8751d1739ca6e9b66c5ac661956498e5f97a5d57057158559525394a519424f9384d12047118459124390a419003f0f8380dc360d5344cd320c4300a027098250902308864be2f4bc2ecba2e4b82c0af2b9ad6b1ab6a9a92a0a2284a067e9ea769ca6e9a6649824c9264690a3e8ee368ca2e8a6248420d82a067d9f27b5e8751d1739cb6edb66c5ac661956498e5f97a5d57057159559525394b519424f9394d12047119459124390a419013f0f8380dc364d5344cd324c4300a027098250902308864
 for _ in [0:34] do
  let count:=bits%256
  bits:=bits>>>8
  let mut z:=4*u
  for _ in [0:count] do
   let w:=(bits>>>2)%256
   let j:=18+17*(w/15)+w%15
   z:=z-((r*(1+bits%4))<<<(3528*j))
   bits:=bits>>>10
  rows:=rows.push z
 let mut keys:=0x208207e081f81f80a82082081f81f8157e080a1e07a07e07e07e07e055f82046081f2872a07a081f8207e081f8157e08118207d581f82079f81f85728728a81e82081f82081f82055f82046081f5607e081e7e07e15d57e081e7e07e15ca1ca28581e8207e07e081f55f8207d18207d581f82079f81f85755f82079f81f85746081e7e07e15c918728529f75f81f81151f81f80f7e07e04607e081e7e07e15d57e081e7e07e15d182079f81f85756079f81f85704818728528a4547e07e080f7e07e081181f82079f81f85755f82079f81f85746081e7e07e15d581e7e07e15d569f81f8570831ca14a28639f81f82075181f82079f81f85755f82079f81f85746081e7e07e15d581e7e07e15d569f81f85739b81f8570031c424a1892892d339f75f81d7e07e15d151f81e7e07e15cf7e079f81f85746079f81f85755a7e07e15ce6e07e15ce71981738e81731058d498
 let mut bank:=slots.map ku
 for i in [0:nodes.size] do
  let (n,b,_):=nodes.getD i (0,⟨0,0⟩,[])
  if n%2==1 && b.y !=0 then
   let v:=bank.getD i 0
   let ok:=(u-((v>>>6) &&& u))*bad
   bank:=bank.set! i (v+((rows.getD (keys%64) 0) &&& ok))
   keys:=keys>>>6
 return bank
def YM (p:Nat)(prior:Array Nat):Array Nat:=Id.run do
 let (nodes,order):=pG
 let slots:=pH nodes p
 let ids:=uY nodes order p
 let mut pages:=if p=1 then wkSeed nodes slots else p7 nodes slots prior
 let deadlines:=if p=1 then 0x4215855b0855ad5ee30842ae6b67bd3a15735cd9af70855ce73e935b37286e138b9af7526c5b23bdda327be8c66e9174215a35b1dc5b06d68d6364be46328c2ad7736f8c6d56b65c84616ab9ae9af91746d57360f9af928c6367ba14e6df1b3df08d21c8c6cf84a55a4b928f23493e33956938f39794e33ac79594633b565c94693b5652e4a5394ed2e7252a5ed3e4e54bda73ece52e4a92bda92eee5595eb4e4e5d96a5595e72e663da5ad795399b76b66ce9c8c1dc759d66d3918d794bce9c8debc6d29c839dc75dd66d7918db95b3a55e3ddc7c9f87564e9d392972598de3497256e5aeca578e6438fcb6f2652bc8ca1c8e215972528cdb2b4f8c63b8e9baada4f9183f8fbb5f5a758ce326c8b6136bed2ec23c7d1b27469d8cb90a3a93eca748d25daca92ace749d2126bd8c else 0x39b16ca0d745f2882316b68e7ca8073db47ba74a440e6cdcf9ca948480d682337bdd3956917c640751cfa4eb09826d75292ac273035d1a4ab084670036327c2d090292742567d2807b9f3b4612a440e93e5383e72a4812939d57c27503e0eac1f4ad6407ba8f85275ac40e7025483df49dab2801f57c2b4b401473ab59da00739f58da1003a53846f00566f8caef03df39ddb004e6f03e709cdd0056127d9ef039c0741d4759ed051c0752956c4118028e536007b9805b94d5340f7340d839a07398063180735805b96d5b40e6b00c6a58e039a06396f534096b80e681906394e001cd035c963c0e6b00b829c04b180735805bd6d001cd6810b7000b4a008721a86000b524097212d00129025695a520429c0025204ad4c528005240a62d8002d405b40052c0002c000000000000
 for t in [0:31] do
  let mut m:=deadlines
  for i in ids do
   if t < m % 32 then
    let v:=(slots.getD i (0,fun _=>0)).2 pages
    pages:=pages.set! i v
   m:=m>>>5
 return pages
set_option maxHeartbeats 0 in
def VL:Array Nat:=eval%
 (let u:=LZ.2.2; (Array.range (u.log2/10240+1)).map fun j=>(u>>>(10240*j))&&&Gq 10240)
set_option maxHeartbeats 0 in
def lG:Array Nat:=eval% YM 1 #[]
set_option maxHeartbeats 0 in
def VN:Array (Array Nat):=
 eval% l9 32 (YM 0 lG)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
def Yn (n:Nat)(b:Square):
  KG n b=BU 3528 (fun w=>F3 9 w b) (B8 n 9 b):=by
 unfold KG
 split
 ·rfl
 ·rename_i h
  have a:z01 21*DG<2^3528:=
   (BW (DH 21) (show DG<128 by decide)).1.1
  have e:(B8 n 9 b).length=Dr n b.y*Dr n b.x:=DS _ _ _ _
  rw [← e]
  apply ((zp3.rep _ a).congr _).eq
  intro w _
  rw [F3,show (b.y==0)=false by simp [h]]
  rfl
def jG {n raw:Nat}{b:Square}{c:KJ}
  (hr:R9 21 c)(h:WO c b raw):
  let s:=B8 n 9 b
  let a:=Fv n b raw
  Ao (441*s.length) a∧
   ∀ k,(hk:k< s.length)→ ∀ q,AH a (Dw n 9 k b q)=z0e n 9 c s[k] q b:=by
 let s:=B8 n 9 b
 obtain ⟨e,f⟩:=Nj n b raw
 have d (k j:Nat) (hk:k< s.length) (hj:j<441):
   AH (Fv n b raw) (441*k+j)=AH (c s[k] b) j:=by
  have g:=(F9 (jb hk)).2.2
  rw [f _ hk _ hj,h.2 _ j hj,if_pos g]
 refine ⟨⟨e,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨k,j,hk,hj,rfl⟩:=F6 hi
  rw [d k _ hk hj]
  exact (hr _ _).1.2 _ hj
 ·intro k hk q
  exact d _ _ hk (BK (Ak n 9 b.x q.x) (Ak n 9 b.y q.y))
def lA {n raw c:Nat}{b:Square}{a:KJ}
 (hr:R9 21 a)(h:WO a b raw)
 (m:EI (441*(B8 n 9 b).length) c)
 (i:UC (441*(B8 n 9 b).length) (Fv n b raw) c (KG n b)=true)
 (W Q:Square)(q:OnBoard n (A8 W))(f:BT 9 b W=true):
 let s:=B8 n 9 b
 let p:=z0e n 9 a W Q b
 5≤p→p≤118→ ∃ k,∃ hk:k< s.length,s[k]=W∧
  ((0<AH c (Dw n 9 k b Q)∧AH c (Dw n 9 k b Q)≤p)∨
  O4 9 W b (AG n 9 b Q) p):=by
 have g:WQ n W:=by simp only [OnBoard,A8] at q;unfold WQ;omega
 obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp (k5 g f)
 obtain ⟨r,t⟩:=jG hr h
 obtain ⟨u,v⟩:=jr (vN:=B8 n 9 b) (fun w _=>(OH 9 w b).1)
 have j:=Ak n 9 b.x Q.x
 have l:=Ak n 9 b.y Q.y
 have hi:ix 21 (AG n 9 b Q)<441:=BK j l
 rw [Yn] at i
 have d:=Zy r m u i (BK hk hi)
 rw [show 441*k+ix 21 (AG n 9 b Q)=Dw n 9 k b Q by rfl,t k hk Q] at d
 intro _ p lo e
 refine ⟨k,hk,rfl,?_⟩
 rcases d (by exact jp (by decide) lo) e with hop | term
 ·exact .inl hop
 ·exact .inr ((OH 9 _ b).2 _ _ j l e ((v _ _ hk hi).symm.le.trans term))
end Bn.AY
namespace Bn.Aw
open Bn.DE Bn.AY
def e6 (m a raw:Nat)(z03:Int):Bool:=
 let b:=A9 8 m
 let top:=min 118 (z03+48).toNat
 (a &&& DZ (Bj m) raw (b*5) &&&
 DZ (Bj m) (b*top) raw)==a
def ZK {m a raw i:Nat}{z03:Int}
  (hr:Ao m raw)(g:e6 m a raw z03=true)
  (hi:i< m)(b:AH a i=1):
  5≤AH raw i∧AH raw i≤118∧(AH raw i:Int)-48≤ z03:=by
 let top:=min 118 (z03+48).toNat
 obtain ⟨f,h⟩:=Bp m
 obtain ⟨j,k⟩:=BW f (by decide:5<128)
 obtain ⟨l,n⟩:=BW f (show top<128 by unfold top;omega)
 have lo:=(Dt hr j).2 _ hi
 have up:=(Dt l hr).2 _ hi
 have e:=congrArg (fun v=>AH v i) (beq_iff_eq.mp g)
 change AH (a &&& DZ (Bj m) raw (A9 8 m*5) &&&
  DZ (Bj m) (A9 8 m*top) raw) i=AH a i at e
 rw [EK,EK,b,lo,up,k i hi,n i hi,h i hi,ka,ka] at e
 by_cases c:5≤AH raw i
 ·by_cases d:AH raw i≤top
  ·refine ⟨c,?_,?_⟩ <;> unfold top at d <;> omega
  ·simp [c,d] at e
 ·simp [c] at e
def z09 (m a:Nat):Bool:=
 let u:=A9 8 m
 let g:=Bj m
 let z:=DZ g 0 a
 let f:=DZ g a (u*5) &&& DZ g (u*118) a
 let s:=DZ g a (u*123) &&& DZ g (u*123) a
 (a &&& DY m==a) && (z ||| f ||| s==u)
private def tj (x:Nat)
  (h:((if x≤0 then 1 else 0) |||
   ((if 5≤x then 1 else 0) &&& (if x≤118 then 1 else 0)) |||
   ((if 123≤x then 1 else 0) &&& (if x≤123 then 1 else 0)):Nat)=1):
  x=0∨E4 x:=by
 by_cases a:x=0
 ·exact .inl a
 by_cases b:x=123
 ·exact .inr (.inr b)
 have l:((if 123≤x then 1 else 0) &&& (if x≤123 then 1 else 0):Nat)=0:=by
  split <;> split <;> first | rfl | omega
 rw [l,if_neg (show ¬ x≤0 by omega)] at h
 refine .inr (.inl ?_)
 split at h <;> split at h <;> first | exact ⟨by omega,by omega⟩ | contradiction
def z0a {m word:Nat}(h:z09 m word=true):
  EI m word:=by
 simp only [z09,jqb,beq_iff_eq] at h
 obtain ⟨f,g⟩:=h
 obtain ⟨c,j⟩:=Bp m
 have a:Ao m word:=by
  rw [←f]
  have b:Ao m (DY m):=
   (BW c (show 127<128 by decide)).1
  exact ⟨ju Nat.and_le_right b.1,
   fun i hi=>by rw [EK];exact ju Nat.and_le_right (b.2 i hi)⟩
 refine ⟨a,?_⟩
 intro i hi
 have k:Ao m 0:=⟨ke (by decide),by simp [AH]⟩
 obtain ⟨l,n⟩:=BW c (show 5<128 by decide)
 obtain ⟨p,q⟩:=BW c (show 118<128 by decide)
 obtain ⟨d,r⟩:=BW c (show 123<128 by decide)
 have e:=congrArg (fun x=>AH x i) g
 simp only [GC,EK,(Dt k a).2 i hi,
  (Dt a l).2 i hi,(Dt p a).2 i hi,
  (Dt a d).2 i hi,(Dt d a).2 i hi,
  n i hi,q i hi,r i hi,j i hi,ka,show AH 0 i=0 by simp [AH]] at e
 exact tj _ e
end Bn.Aw
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
abbrev Ds:=GI→Nat
def E3 (x:Nat):=AQ x fun t=>
 if z09 (441*289) t then t else 0
def LH (x:Nat):EI (441*289) (E3 x):=by
 simp only [E3,Bd]
 split
 ·exact z0a (by assumption)
 ·exact ⟨⟨ke (by decide),by simp [AH]⟩,by simp [AH]⟩
def Dd (P:Ds):Plane:=fun key d=>
 if max d.1.natAbs d.2.natAbs<9 then
 slice (E3 (P key)) (BL (d.1+8).toNat (d.2+8).toNat 0) 441
 else 0
def VK (P:Ds)(n:Nat)(v w:Square):
  PX0 (Dd P) n w v=
   if BT 9 v w then
    slice (E3 (P (Dp n v))) (BL (w.x+8-v.x) (w.y+8-v.y) 0) 441
   else 0:=by
 rw [PX0];split
 ·next h=>
  rw [IL] at h
  have a:max (DX0 w v).1.natAbs (DX0 w v).2.natAbs<9:=by
   dsimp only [DX0]
   omega
  simp only [Dd,DX0,
   show ((w.x:Int)-v.x+8).toNat=w.x+8-v.x by omega,
   show ((w.y:Int)-v.y+8).toNat=w.y+8-v.y by omega]
  exact if_pos a
 ·rfl
def J5 (P:Ds)(n:Nat)(v:Square):
 WO (PX0 (Dd P) n) v (E3 (P (Dp n v))):=by
 have h:=(LH (P (Dp n v))).1.1
 rw [show 8*(441*289)=3528*289 by decide] at h
 refine ⟨h,?_⟩
 intro z j a
 rw [VK]
 split
 ·rw [Ku _ _ a];simp [BL]
 ·simp [AH]
def TW (P:Ds)(n:Nat):R9 21 (PX0 (Dd P) n):=by
 intro w v
 have h:=LH (P (Dp n v))
 have e:=(J5 P n v).2 w
 have b:PX0 (Dd P) n w v<2^(8*(21*21)):=by
  rw [VK]
  split
  ·exact PW _ _ _
  ·exact ke (by decide)
 have a (hr:BT 9 v w=true) (j:Nat) (hj:j<441):
   BL (w.x+8-v.x) (w.y+8-v.y) j<441*289:=by
  rw [IL] at hr
  unfold BL
  omega
 refine ⟨⟨b,?_⟩,?_⟩
 ·intro j hj
  rw [e j hj]
  split
  ·exact h.1.2 _ (a (by assumption) j hj)
  ·decide
 ·intro j hj
  rw [e j hj]
  split
  ·exact h.2 _ (a (by assumption) j hj)
  ·exact kr rfl
end Bn.AY
namespace OMA.B7
open OMA.S_oeis_a225552 OMA.Bq
def RH (w q b:Point):Bool:=
 decide (
 (q.2=b.2∧
  ((q.1<b.1∧¬ (w.2=q.2∧q.1< w.1∧w.1<b.1))∨
  (b.1<q.1∧¬ (w.2=q.2∧b.1< w.1∧w.1<q.1))))∨
 (q.1=b.1∧
  ((q.2<b.2∧¬ (w.1=q.1∧q.2< w.2∧w.2<b.2))∨
  (b.2<q.2∧¬ (w.1=q.1∧b.2< w.2∧w.2<q.2)))))
def QJ {w q b:Point}:RH w q b=true↔Attacked w q b:=by
 rw [DA]
 simp only [RH,decide_eq_true_eq]
def JZ (w q b:Point):Bool:=
 decide (q≠w∧q≠b) && !RH w q b
def Py {c:ℤ}{n:ℕ}{a w q:Point}
 (f:1≤ c)(hn:2≤n)(near:Bl c w)
 (start:Start n (AS a w) q a):
 JZ (Ac c n a (AS a w))
  (Ac c n a q) (Ac c n a a)=true:=by
 have eq:AS a (0,0)=a:=kt (by simp [AS]) (by simp [AS])
 have b:Bl c (0,0):=by unfold Bl;dsimp;omega
 obtain ⟨i,g,p,k,l,_,_,check⟩:=start
 have d:OnBoard n (AS a (0,0)):=by rwa [eq]
 have m:=Mv f hn near g i
 have j:=Mv f hn b g d
 have ch:=Mt f hn near b i g d
 rw [eq] at j ch
 unfold JZ
 rw [jqb,decide_eq_true_eq]
 refine ⟨⟨fun e=>k (m.mp e).symm,fun e=>l (j.mp e)⟩,?_⟩
 cases h:RH (Ac c n a (AS a w)) (Ac c n a q)
  (Ac c n a a)
 ·rfl
 ·exact j2 (check (ch.mp (QJ.mp h)))
end OMA.B7
namespace OMA.BH
open OMA.S_oeis_a225552 OMA.Bq
def Xn (n:ℕ)(w q b:Point)
  (j:OnBoard n b)(u:b.1+1<n)(v:b.2+1<n)
  (i:w.1+2≤b.1)(g:w.2+2≤b.2)
  (hr:Far 2 q b):
  ∃ t,BMove n w q b t∧t≠q:=by
 have d (a c:ℤ) (ha:a=0∨a=1) (hc:c=0∨c=1)
   (hnz:a=1∨c=1) (qa:b.1+a≠q.1) (qc:b.2+c≠q.2):
   BMove n w q b (b.1+a,b.2+c)∧(b.1+a,b.2+c)≠q:=by
  have x:0≤a:=by omega
  have y:a≤1:=by omega
  have z:0≤ c:=by omega
  have A:c≤1:=by omega
  have f:OnBoard n (b.1+a,b.2+c):=
   ⟨by have:=j.1;omega,by omega,by have:=j.2.2.1;omega,by omega⟩
  have s:KAdj b (b.1+a,b.2+c):=by
   refine ⟨?_,abs_le.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
    abs_le.mpr ⟨by dsimp;omega,by dsimp;omega⟩⟩
   intro e
   have h1:=congrArg ku e
   have h2:=congrArg kv e
   dsimp at h1 h2
   omega
  have k:(b.1+a,b.2+c).2-w.2 ≥ 2:=by dsimp;omega
  have sep:(b.1+a,b.2+c).1-w.1 ≥ 2:=by dsimp;omega
  have m:(b.1+a,b.2+c)≠w:=by
   intro e
   have h1:=congrArg ku e
   change b.1+a=w.1 at h1
   omega
  have p:¬ KAdj (b.1+a,b.2+c) w:=by
   intro e
   have h2:=(abs_le.mp e.2.2).2
   omega
  have r:(b.1+a,b.2+c)≠q:=by
   intro e
   exact qa (congrArg ku e)
  refine ⟨⟨f,s,m,p,ks ?_⟩,r⟩
  rw [DA]
  rintro (⟨h,_⟩ | ⟨h,_⟩)
  ·exact qc h.symm
  ·exact qa h.symm
 by_cases l:2≤q.1-b.1∨2≤b.1-q.1
 ·have qa:b.1+1≠q.1:=by omega
  by_cases h:b.2=q.2
  ·exact ⟨_,d 1 1 (ks rfl) (ks rfl) (kr rfl) qa (by omega)⟩
  ·exact ⟨_,d 1 0 (ks rfl) (kr rfl) (kr rfl) qa (by simpa using h)⟩
 ·have qc:b.2+1≠q.2:=by unfold Far at hr;omega
  by_cases h:b.1=q.1
  ·exact ⟨_,d 1 1 (ks rfl) (ks rfl) (ks rfl) (by omega) qc⟩
  ·exact ⟨_,d 0 1 (kr rfl) (ks rfl) (ks rfl) (by simpa using h) qc⟩
def UK (n:ℕ)(w q b u:Point)
  (start:Start n w q b)(d:KAdj w u)(p:OnBoard n u)
  (f:u≠q)(hf:Far 2 q b)
  (s:b.1+1<n)(x:b.2+1<n)
  (j:u.1+2≤b.1)(k:u.2+2≤b.2):
  WMove n w q b u q∧(∃ t,BMove n u q b t)∧
   ∀ t,BMove n u q b t→t≠q∧Start n u q t:=by
 obtain ⟨_,y,z,_,_,_,_,_⟩:=start
 obtain ⟨t,A,_⟩:=Xn n u q b z s x j k hf
 have l:u≠b:=by
  intro e
  subst b
  omega
 have m:¬ KAdj u b:=by
  intro B
  have h:=(abs_le.mp B.2.1).1
  omega
 refine ⟨kr ⟨rfl,p,d,f,l,m⟩,⟨t,A⟩,?_⟩
 intro v c
 have a:v≠q:=by
  intro e
  subst v
  have h1:=abs_le.mp c.2.1.2.1
  have h2:=abs_le.mp c.2.1.2.2
  unfold Far at hf
  omega
 have g:¬ KAdj u v:=by
  intro i
  have r:=i.2
  have h1:=abs_sub_comm u.1 v.1
  have h2:=abs_sub_comm u.2 v.2
  exact c.2.2.2.1 ⟨Ne.symm i.1,by rw [← h1];exact r.1,
   by rw [← h2];exact r.2⟩
 exact ⟨a,p,y,c.1,f,Ne.symm a,Ne.symm c.2.2.1,g,
  c.2.2.2.2.resolve_left a⟩
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
private def Ot {u v:Point}(h:u≠v)
 (a:-1≤u.1-v.1∧u.1-v.1≤1)(b:-1≤u.2-v.2∧u.2-v.2≤1):
 KAdj u v:=⟨h,abs_le.mpr a,abs_le.mpr b⟩
def UO (n:ℕ)(k:ℤ)(w q:Point)
  (x:k<n)(A:0≤ w.1∧w.1≤ w.2∧w.2≤k):
  (k-1≤ w.1∧k-1≤ w.2)∨
  ∃ z,OnBoard n z∧(z.1≤k∧z.2≤k)∧z.1≤z.2∧KAdj w z∧z≠q∧
   (min z.1 z.2=w.1+1∨
    (w.1=w.2∧z=(w.1,w.1+1)∧q=(w.1+1,w.1+1))):=by
 by_cases e:k-1≤ w.1
 ·exact kr ⟨e,by omega⟩
 right
 let y:=min k (w.2+1)
 let v:Point:=(w.1+1,y)
 have r:w.1+1≤y:=by dsimp [y];omega
 have B:w.2≤y∧y≤ w.2+1:=by dsimp [y];omega
 have j:y≤k:=min_le_left _ _
 have f:v≠q→OnBoard n v∧(v.1≤k∧v.2≤k)∧v.1≤v.2∧KAdj w v∧v≠q∧
   min v.1 v.2=w.1+1:=by
  intro l
  have t:w≠v:=by
   intro eq
   have h:=congrArg ku eq
   dsimp [v] at h
   omega
  refine ⟨⟨by dsimp [v];omega,by dsimp [v];omega,by dsimp [v];omega,by dsimp [v];omega⟩,
   ⟨by dsimp [v];omega,j⟩,r,Ot t ⟨by dsimp [v];omega,by dsimp [v];omega⟩
    ⟨by dsimp [v];omega,by dsimp [v];omega⟩,l,?_⟩
  exact min_eq_left r
 by_cases a:v=q
 ·by_cases diagonal:w.1=w.2
  ·have g:y=w.1+1:=by dsimp [y];omega
   let z:Point:=(w.1,w.1+1)
   have c:w≠z:=by
    intro eq
    have h:=congrArg kv eq
    dsimp [z] at h
    omega
   have d:z≠q:=by
    intro eq
    have h:=congrArg ku (eq.trans a.symm)
    dsimp [z,v] at h
    omega
   refine ⟨z,⟨by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega⟩,
    ⟨by dsimp [z];omega,by dsimp [z];omega⟩,by dsimp [z];omega,
    Ot c ⟨by dsimp [z];omega,by dsimp [z];omega⟩
     ⟨by dsimp [z];omega,by dsimp [z];omega⟩,
    d,ks ⟨diagonal,rfl,?_⟩⟩
   exact a.symm.trans (kt rfl g)
  ·let zY:=if w.2<k then w.2 else k-1
   let z:Point:=(w.1+1,zY)
   have m:w.2-1≤zY∧zY≤ w.2:=by dsimp [zY];split <;> omega
   have zp5:w.1+1≤zY:=by dsimp [zY];split <;> omega
   have gap:zY<y:=by dsimp [zY,y];split <;> omega
   have c:w≠z:=by
    intro eq
    have h:=congrArg ku eq
    dsimp [z] at h
    omega
   have d:z≠q:=by
    intro eq
    have h:=congrArg kv (eq.trans a.symm)
    change zY=y at h
    omega
   refine ⟨z,⟨by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega⟩,
    ⟨by dsimp [z];omega,by dsimp [z];omega⟩,by dsimp [z];omega,
    Ot c ⟨by dsimp [z];omega,by dsimp [z];omega⟩
     ⟨by dsimp [z];omega,by dsimp [z];omega⟩,
    d,kr (min_eq_left zp5)⟩
 ·obtain ⟨b,h,p,s,u,i⟩:=f a
  exact ⟨v,b,h,p,s,u,kr i⟩
def Xl (n:ℕ)(w q b z:Point)(hn:2≤n)
  (h:Start n w q b)(e:KAdj w z)(f:OnBoard n z)(g:z≠q)
  (hr:Far 2 q b)
  (guard:Far 4 w b∨(w.1+3≤b.1∧w.2+3≤b.2∧b.1+1<n∧b.2+1<n)):
  WMove n w q b z q∧(∃ t,BMove n z q b t)∧
   ∀ t,BMove n z q b t→t≠q∧Start n z q t:=by
 rcases guard with hf | ⟨a,b',c,d⟩
 ·exact z0j n w q b z hn h e f g hf hr
 ·have i:=(abs_le.mp e.2.1).1
  have j:=(abs_le.mp e.2.2).1
  exact UK n w q b z h e f g hr c d (by omega) (by omega)
def V7 {q b:Point}(hn:q≠b):
  Far 2 q b∨KAdj b q:=by
 by_cases hf:Far 2 q b
 ·exact kr hf
 ·right
  unfold Far at hf
  exact ⟨Ne.symm hn,abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
inductive z0b:ℕ→Point→Point→Prop
 | nil (b:Point):z0b 0 b b
 | snoc {s b x y}:z0b s b x→KAdj x y→z0b (s+1) b y
def z0b.far {s:ℕ}{b y:Point}(run:z0b s b y)
 (r:Point)(D:ℤ)(h:Far D r b):Far (D-(s:ℤ)) r y:=by
 induction run with
 | nil b=>simpa using h
 | @snoc s b x y run step ih=>
 have a:=abs_le.mp step.2.1
 have c:=abs_le.mp step.2.2
 specialize ih h
 unfold Far at ih ⊢
 omega
def JO {s:ℕ}{b y r:Point}{D:ℤ}
 (run:z0b s b y)(h:Far D r b)(a:KAdj y r):
 D-1≤(s:ℤ):=by
 have hf:=run.far r D h
 have c:=abs_le.mp a.2.1
 have d:=abs_le.mp a.2.2
 unfold Far at hf
 omega
def Rq (n:ℕ)(k u z:ℤ)(b:k<n)
  (c:0≤u)(a:u+1<k):
  KAdj (u,u+1) (u+1,u+2)∧OnBoard n (u+1,u+2)∧(u+1,u+2)≠(z,z):=by
 have ne:(u,u+1)≠(u+1,u+2):=by
  intro h
  have e:=congrArg ku h
  dsimp at e
  omega
 refine ⟨Ot ne ⟨by dsimp;omega,by dsimp;omega⟩
  ⟨by dsimp;omega,by dsimp;omega⟩,⟨by dsimp;omega,by dsimp;omega,
   by dsimp;omega,by dsimp;omega⟩,?_⟩
 intro h
 have x:=congrArg ku h
 have y:=congrArg kv h
 dsimp at x y
 omega
def BJ (n:ℕ)(b:Point):ℤ:=
 min (min b.1 ((n:ℤ)-1-b.1)) (min b.2 ((n:ℤ)-1-b.2))
def UL {n:ℕ}{k:ℤ}{w b:Point}
 (a:2*k≤(n:ℤ)-1)(c:w.1≤k)(d:w.2≤k)
 (h:¬ Far 7 w b):
 min w.1 w.2≤BJ n b+6:=by
 unfold Far at h
 unfold BJ
 omega
def k9 {n:ℕ}{b q:Point}
 (h:OnEdge n q)(t:KAdj b q):BJ n b≤1:=by
 have a:=abs_le.mp t.2.1
 have c:=abs_le.mp t.2.2
 unfold OnEdge at h
 unfold BJ
 omega
def n8 {n:ℕ}{a b:Point}(t:KAdj a b):
 BJ n b≤BJ n a+1:=by
 have c:=abs_le.mp t.2.1
 have d:=abs_le.mp t.2.2
 unfold BJ
 omega
def z0b.depth {n s:ℕ}{a b:Point}(h:z0b s a b):
 BJ n b≤BJ n a+(s:ℤ):=by
 induction h with
 | nil=>omega
 | snoc run step ih=>
 have:=n8 (n:=n) step
 omega
def JJ {n s:ℕ}{a b q:Point}
 (edge:OnEdge n q)(c:KAdj a q)(run:z0b s a b):
 BJ n b≤1+(s:ℤ):=by
 have:=run.depth (n:=n)
 have:=k9 edge c
 omega
def XV {n T:ℕ}{z8 Exit:ℕ→Point→Point→Point→Prop}
  (a:∀ s w q b,z8 s w q b→Exit s w q b→Win n (T-s) w q b)
  (trans:∀ s w q b,z8 s w q b→ ¬ Exit s w q b→
   s<T∧∃ u r,WMove n w q b u r∧(∃ t,BMove n u r b t)∧
   ∀ t,BMove n u r b t→t≠r∧z8 (s+1) u r t):
  ∀ s w q b,z8 s w q b→Win n (T-s) w q b:=by
 suffices h:∀ k s w q b,k=T-s→z8 s w q b→Win n k w q b by
  exact fun s w q b hs=>h _ _ _ _ _ rfl hs
 intro k
 induction k with
 | zero=>
  intro s w q b e c
  by_cases d:Exit s w q b
  ·exact e ▸ a s w q b c d
  ·have hs:=(trans s w q b c d).1
   omega
 | succ k ih=>
  intro s w q b e c
  by_cases d:Exit s w q b
  ·exact e ▸ a s w q b c d
  ·obtain ⟨hs,u,r,hm,hr,i⟩:=trans s w q b c d
   refine ⟨u,r,hm,ks hr,?_⟩
   intro t j
   obtain ⟨f,g⟩:=i _ j
   exact ⟨f,ih _ _ _ _ (by omega) g⟩
def GR (k:ℤ)(w b:Point):Prop:=
 w.1≤b.1∧w.2≤b.2∧b.1≤k-6∧b.2≤k-6∧
 (Far 4 w b∨(b.1=w.1+3∧b.2=w.2+3))
def WX0 (k:ℤ)(w b:Point):Prop:=
 Far 7 w b∨GR k w b
def PI {n:ℕ}{k:ℤ}{w b:Point}(a:k<n)
  (h:WX0 k w b):
  Far 4 w b∨(w.1+3≤b.1∧w.2+3≤b.2∧b.1+1<n∧b.2+1<n):=by
 rcases h with h | ⟨_,_,hb,hc,h⟩
 ·left
  unfold Far at*
  omega
 ·rcases h with h | ⟨hx,hy⟩
  ·exact kr h
  ·exact ks ⟨by omega,by omega,by omega,by omega⟩
def Ws {k:ℤ}{w b:Point}
 (h:GR k w b):min w.1 w.2≤k-6:=by
 unfold GR at h
 omega
abbrev vP (w:Point):ℤ:=min w.1 w.2
abbrev vV (w:Point):ℤ:=max w.1 w.2
abbrev Jj (n:ℕ)(k:ℤ):ℤ:=(n:ℤ)-1-k
def FK (n a:ℕ):ℤ:=if n % 6=0∧a=0 then 7 else 0
def Ed (n:ℕ)(k:ℤ)(a b:ℕ):ℤ:=
 Jj n k-if b=0 then FK n a else 0
def RA (k:ℤ)(a b extra:ℕ)(w q u:Point):Prop:=
 (extra=0∧vP u=vP w+1∧(a=1→vV u=vP u+1∧u.1=w.1+1∧u.2=w.2+1))∨
 (extra=1∧a=0∧b=0∧w.1=w.2∧w.1+1<k∧q=(w.1+1,w.1+1)∧
 (u=(w.1,w.1+1)∨u=(w.1+1,w.1)))
def GS (n:ℕ)(k:ℤ)(r:Point):Prop:=
 r.1=(n:ℤ)-1∨r.2=(n:ℤ)-1∨
 (r.1=0∧k+7≤ r.2)∨(r.2=0∧k+7≤ r.1)
structure xQ (n:ℕ)(k:ℤ)(l p:ℕ)(r b:Point):Prop where
 edge:OnEdge n r
 far:Far (Ed n k l p) r b
 upper:p=0→n%6=0→GS n k r
inductive SX0 (n:ℕ)(k:ℤ)(w₀:Point):
 ℕ→ ℕ→ ℕ→Point→Point→Point→Prop
 | nil {q b:Point} (h:Start n w₀ q b) (hw:w₀.1≤k∧w₀.2≤k):
  SX0 n k w₀ 0 0 0 w₀ q b
 | king {s l p extra:ℕ} {w q b u t:Point}:
  SX0 n k w₀ s l p w q b→ WX0 k w b→RA k l p extra w q u→
  (u.1≤k∧u.2≤k)→WMove n w q b u q→BMove n u q b t→t≠q→
  SX0 n k w₀ (s+1) (l+extra) p u q t
 | yQ {s l p:ℕ} {w q b r t:Point}:
  SX0 n k w₀ s l p w q b→ WX0 k w b→KAdj b q→
  xQ n k l p r b→WMove n w q b w r→
  BMove n w r b t→t≠r→SX0 n k w₀ (s+1) l (p+1) w r t
def SX0.summary {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b):
  (s:ℤ)+vP w₀=vP w+(l:ℤ)+(p:ℤ)∧l≤1∧l+p≤ s∧
   0≤vP w₀∧vV w≤k∧
   (l=1→vV w=vP w+1)∧(0<p→OnEdge n q):=by
 induction h with
 | nil h hw=>
  have e:=h.1.1
  have f:=h.1.2.2.1
  exact ⟨by simp,by decide,by decide,by unfold vP;omega,
   by unfold vV;omega,by omega,by omega⟩
 | @king s l p extra w q b u t prev go ha hb wm br nc ih=>
  obtain ⟨a,c,d,start,_,_,edge⟩:=ih
  rcases ha with ⟨rfl,adv,shape⟩ | ⟨rfl,rfl,_,diag,_,_,step⟩
  ·exact ⟨by omega,by omega,by omega,start,by unfold vV;omega,by simpa using fun h=>(shape h).1,edge⟩
  ·rcases step with rfl | rfl
   all_goals
    dsimp only [vP,vV] at*
    exact ⟨by omega,by omega,by omega,start,by omega,by omega,edge⟩
 | @yQ s l p w q b r t prev go vW out wm br nc ih=>
  obtain ⟨a,c,d,start,hw,shape,_⟩:=ih
  exact ⟨by omega,c,by omega,start,hw,shape,fun _=>out.edge⟩
def SX0.clock {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b):
  (s:ℤ)≤vP w+(l:ℤ)+(p:ℤ)∧(s:ℤ)+vP w₀≤k+(p:ℤ):=by
 obtain ⟨c,f,_,start,upper,a,_⟩:=h.summary
 have d:vP w≤vV w:=by unfold vP vV;omega
 refine ⟨by omega,?_⟩
 by_cases e:l=1
 ·have g:=a e
  omega
 ·omega
def SX0.xO {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hp:0<p):
  ∃ (i:ℕ) (u r c:Point),i< s∧SX0 n k w₀ i l (p-1) u r c∧
   WX0 k u c∧KAdj c r∧xQ n k l (p-1) q c∧
   z0b (s-i) c b∧(l=1→w.1=u.1+(s-i-1:ℕ)∧w.2=u.2+(s-i-1:ℕ)):=by
 induction h with
 | nil _ _=>omega
 | @king s l p extra w q b u t prev go ha hb wm br nc ih=>
  have g:extra=0:=by rcases ha with ha | ha <;> omega
  subst extra
  obtain ⟨i,v,r,c,hi,a,e,th,far,d,shift⟩:=ih hp
  refine ⟨i,v,r,c,by omega,by simpa using a,e,th,by simpa using far,?_,?_⟩
  ·rw [show s+1-i=s-i+1 by omega]
   exact z0b.snoc d br.2.1
  ·intro j
   have eq:=shift (by omega:l=1)
   rcases ha with h | h
   ·have f:=(h.2.2 (by omega:l=1)).2
    omega
   ·omega
 | @yQ s l p w q b r t prev go th out wm br nc ih=>
  exact ⟨s,w,q,b,by omega,by simpa using prev,go,th,by simpa using out,
   by simpa using z0b.snoc (z0b.nil b) br.2.1,by omega⟩
def SX0.X7 {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hl:l=1)(hp:p=0):
  ∃ z:ℤ,q=(z,z)∧1≤z∧z≤vP w+1∧z<k:=by
 induction h with
 | nil _ _=>omega
 | @king s l p extra w q b u t prev go ha hb wm br nc ih=>
  rcases ha with ⟨rfl,adv,shape⟩ | ⟨rfl,rfl,_,diag,before,rook,step⟩
  ·obtain ⟨z,eq,lo,hi,a⟩:=ih (by omega) hp
   exact ⟨z,eq,lo,by omega,a⟩
  ·obtain ⟨d,_,c,e,_,_,_⟩:=prev.summary
   rcases step with rfl | rfl
   all_goals
    dsimp only [vP] at*
    exact ⟨w.1+1,rook,by omega,by omega,before⟩
 | yQ _ _ _ _ _ _ _ _=>omega
def SX0.tP {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b u:Point}
  (h:SX0 n k w₀ s l p w q b)(hl:l=0)(hk:k<(n:ℤ)-1)
  (diag:w.1=w.2)(before:w.1+1<k)(rook:q=(w.1+1,w.1+1))
  (step:u=(w.1,w.1+1)∨u=(w.1+1,w.1)):
  RA k l p 1 w q u:=by
 obtain ⟨e,_,c,f,_,_,a⟩:=h.summary
 have hp:p=0:=by
  by_contra hn
  have d:=a (by omega:0<p)
  rw [rook] at d
  unfold OnEdge at d
  dsimp only [ku,kv] at d
  have lo:0≤vP w:=by omega
  unfold vP at lo
  omega
 exact ks ⟨rfl,hl,hp,diag,before,rook,step⟩
private def XS (n l:ℕ):FK n l=0∨FK n l=7:=by
 unfold FK
 split <;> simp
def SX0.Jr {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l p w q b)(hsize:25≤n)
 (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2):p≤2:=by
 by_contra hp
 have K:3≤p:=by omega
 obtain ⟨i,u,C,D,hi,f,_,d,_,_,_⟩:=h.xO (by omega)
 obtain ⟨j,v,E,F,L,g,_,e,r,t,_⟩:=f.xO (by omega)
 obtain ⟨m,z,G,H,hm,x,_,_,y,A,_⟩:=g.xO (by omega)
 have c:=JO t r.far d
 have a:=JO A y.far e
 have used:=x.summary.2.2.1
 have B:=h.clock.2
 have J:=h.summary.2.2.2.1
 have pos:p-1-1≠0:=by omega
 unfold Ed at c a
 rw [if_neg pos] at c
 unfold FK at a
 unfold Jj at c a
 split at a <;> (try split at a) <;> omega
def SX0.YW {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l p w q b)(hp:2≤p):
 BJ n b≤(s:ℤ)-Jj n k+FK n l+2:=by
 obtain ⟨i,u,r,c,hi,g,_,a,_,d,_⟩:=h.xO (by omega)
 obtain ⟨j,v,t,x,y,_,_,_,e,f,_⟩:=g.xO (by omega)
 have z:=JJ (g.summary.2.2.2.2.2.2 (by omega)) a d
 have gap:=JO f e.far a
 have m:=XS n l
 unfold Ed at gap
 split at gap <;> omega
def SX0.k4 {n:ℕ}{k:ℤ}{w₀:Point}{s l:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l 1 w q b)(hn:n%6=0):GS n k q:=by
 obtain ⟨_,_,_,_,_,_,_,_,a,_,_⟩:=h.xO (by decide)
 exact a.upper (by decide) hn
def SX0.aF {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
 (h:SX0 n k w₀ s l p w q b)(hsize:25≤n)
 (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
 (hp:2≤p)(hcontact:vP w≤BJ n b+6):
 n=30∧l=0∧p=2∧BJ n b≤vP w+2-Jj n k+9:=by
 have c:=h.clock.1
 have depth:=h.YW hp
 have a:=h.Jr hsize zp0
 have d:=h.summary.2.1
 unfold FK at depth
 unfold Jj at depth ⊢
 split at depth <;> omega
def SX0.l5 {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(nsize:2≤n)
  (hboard:k<(n:ℤ)-1)(ordered:w.1≤ w.2)
  (start:Start n w q b)(cont:WX0 k w b)
  (safe:Far 2 q b):
  (k-1≤ w.1∧k-1≤ w.2)∨
   ∃ u extra,u.1≤ u.2∧WMove n w q b u q∧(∃ t,BMove n u q b t)∧
    ∀ t,BMove n u q b t→t≠q∧Start n u q t∧
     SX0 n k w₀ (s+1) (l+extra) p u q t:=by
 obtain ⟨_,F,_,_,f,g,edge⟩:=h.summary
 by_cases d:k-1≤ w.1
 ·exact kr ⟨d,by omega⟩
 right
 have a (u:Point) (extra:ℕ) (ord:u.1≤ u.2)
   (hu:OnBoard n u) (small:u.1≤k∧u.2≤k)
   (move:KAdj w u) (nq:u≠q) (adv:RA k l p extra w q u):
   ∃ u extra,u.1≤ u.2∧WMove n w q b u q∧(∃ t,BMove n u q b t)∧
    ∀ t,BMove n u q b t→t≠q∧Start n u q t∧
     SX0 n k w₀ (s+1) (l+extra) p u q t:=by
  obtain ⟨j,i,all⟩:=Xl n w q b u nsize start move hu nq safe
   (PI (by omega:k<n) cont)
  refine ⟨u,extra,ord,j,i,?_⟩
  intro t B
  obtain ⟨C,G⟩:=all t B
  exact ⟨C,G,SX0.king h cont adv small j B C⟩
 have c:=start.1.1
 have upper:w.2≤k:=by unfold vV at f;omega
 by_cases D:l=1
 ·have H:=g D
  have m:w.2=w.1+1:=by unfold vP vV at H;omega
  let u:Point:=(w.1+1,w.1+2)
  have r:w.1+1<k:=by omega
  obtain ⟨E,board,_⟩:=Rq n k w.1 0 (by omega) c r
  have x:KAdj w u:=by
   have e:(w.1,w.1+1)=w:=kt rfl m.symm
   rw [e] at E
   exact E
  have nq:u≠q:=by
   by_cases o:p=0
   ·obtain ⟨z,eq,_⟩:=h.X7 D o
    obtain ⟨_,_,e⟩:=Rq n k w.1 z (by omega) c r
    rw [eq]
    exact e
   ·intro e
    have y:=edge (by omega:0<p)
    rw [←e] at y
    unfold OnEdge u at y
    dsimp at y
    omega
  apply a u 0 (by unfold u;dsimp;omega) board
   ⟨by unfold u;dsimp;omega,by unfold u;dsimp;omega⟩ x nq
  left
  exact ⟨rfl,by unfold vP u;dsimp;omega,
   fun _=>⟨by unfold vV vP u;dsimp;omega,rfl,by unfold u;dsimp;omega⟩⟩
 ·have A:l=0:=by omega
  rcases UO n k w q (by omega) ⟨c,ordered,upper⟩ with end' | hh
  ·exact j2 (d end'.1)
  ·obtain ⟨u,hu,small,ord,j,nq,v⟩:=hh
   rcases v with rise | ⟨diag,step,qr⟩
   ·apply a u 0 ord hu small j nq
    left
    exact ⟨rfl,by unfold vP;omega,by omega⟩
   ·exact a u 1 ord hu small j nq
     (h.tP A hboard diag (by omega) qr (kr step))
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552 OMA.Bq
def SX0.ZW {n:ℕ}{k:ℤ}{w₀:Point}{s:ℕ}{w q b:Point}
  (h:SX0 n k w₀ s 1 0 w q b)(vW:KAdj b q)
  (go:WX0 k w b):
  ∃ z:ℤ,q=(z,z)∧1≤z∧z<k∧z≤vP w-5∧b.1≤k∧b.2≤k∧Far 7 w b:=by
 obtain ⟨z,hr,d,f,e⟩:=h.X7 rfl rfl
 obtain ⟨x0,x1⟩:=abs_le.mp vW.2.1
 obtain ⟨y0,y1⟩:=abs_le.mp vW.2.2
 rw [hr] at x0 x1 y0 y1
 dsimp at x0 x1 y0 y1
 obtain ⟨_,_,_,_,upper,a,_⟩:=h.summary
 have c:=a rfl
 have far:Far 7 w b:=by
  rcases go with hf | ⟨hx,hy,_,_,hf⟩
  ·exact hf
  ·unfold Far at hf
   unfold vP at f
   omega
 refine ⟨z,hr,d,e,?_,?_,?_,far⟩
 all_goals
  unfold Far at far
  unfold vP vV at*
  omega
private def qL {n:ℕ}{w q b r:Point}
  (move:WMove n w q b w r):r.1=q.1∨r.2=q.2:=by
 rcases move with h | h
 ·exact j2 (h.2.2.1.1 rfl)
 ·rcases (Dh _ _ _).mp h.2.2.2.2 with ⟨e,_⟩ | ⟨e,_⟩
  ·exact ks e.symm
  ·exact kr e.symm
private def Yq {n:ℕ}{k:ℤ}{r:Point}
 (h:GS n k r):OnEdge n r:=by
 unfold GS at h
 unfold OnEdge
 omega
def SX0.qN {n:ℕ}{k:ℤ}{w₀:Point}{s l p:ℕ}{w q b:Point}
  (tr:SX0 n k w₀ s l p w q b)(hsize:25≤n)
  (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (start:Start n w q b)(go:WX0 k w b)(vW:KAdj b q):
  ∃ r,xQ n k l p r b∧WMove n w q b w r∧
   (∃ t,BMove n w r b t)∧
   ∀ t,BMove n w r b t→
    t≠r∧Start n w r t∧SX0 n k w₀ (s+1) l (p+1) w r t:=by
 obtain ⟨_,x,_,_,g,_,_⟩:=tr.summary
 have y:w.1≤k∧w.2≤k:=by unfold vV at g;omega
 have sep:Far 3 w b:=by
  have geom:=PI (by omega:k<n) go
  unfold Far at*
  omega
 have f:((n/2:ℕ):ℤ)=Jj n k:=by unfold Jj;omega
 by_cases first:p=0∧n%6=0
 ·obtain ⟨r,move,c,h,some,all⟩:=z0h n k w q b
   (by omega) zp0 y start sep vW
  change GS n k r at c
  have far:Far (Ed n k l p) r b:=by
   by_cases v:l=0
   ·simpa [Ed,Jj,FK,first.1,first.2,v] using h
   ·have m:l=1:=by omega
    have i:=first.1
    obtain ⟨z,hr,A,B,_,C,D,_⟩:=
     (i ▸ m ▸ tr).ZW vW go
    have axis:=qL move
    rw [hr] at axis
    dsimp at axis
    have up:r.1=(n:ℤ)-1∨r.2=(n:ℤ)-1:=by
     unfold GS at c
     omega
    simp only [Ed,FK,v]
    unfold Jj Far
    omega
  let d:xQ n k l p r b:=⟨Yq c,far,fun _ _=>c⟩
  refine ⟨r,d,move,some,?_⟩
  intro t a
  obtain ⟨j,e,_⟩:=all t a
  exact ⟨j,e,tr.yQ go vW d move a j⟩
 ·obtain ⟨r,move,edge,u,some,all⟩:=safe_park n w q b (by omega) start sep vW
  have eq:Ed n k l p=Jj n k:=by
   by_cases hp:p=0
   ·have hn:n%6≠0:=fun hz=>first ⟨hp,hz⟩
    simp [Ed,FK,hp,hn]
   ·simp [Ed,hp]
  let d:xQ n k l p r b:=
   ⟨edge,by rw [eq,←f];exact u,fun hp hn=>(first ⟨hp,hn⟩).elim⟩
  refine ⟨r,d,move,some,?_⟩
  intro t a
  obtain ⟨j,e,_⟩:=all t a
  exact ⟨j,e,tr.yQ go vW d move a j⟩
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
def Q7 (k:ℤ)(w b:Point):Prop:=
 (k-1≤ w.1∧k-1≤ w.2)∨¬ WX0 k w b
def z0r {k:ℤ}{w b:Point}(h:Q7 k w b):
  (¬ WX0 k w b∧¬ Far 7 w b)∨
   (k-1≤ w.1∧k-1≤ w.2∧Far 7 w b):=by
 by_cases far:Far 7 w b
 ·right
  rcases h with h | h
  ·exact ⟨h.1,h.2,far⟩
  ·exact j2 (h (kr far))
 ·left
  refine ⟨?_,far⟩
  rcases h with h | h
  ·rintro (g | g)
   ·exact far g
   ·have a:=Ws g
    omega
  ·exact h
def z0y {n T:ℕ}{k:ℤ}{a d b₀:Point}
  (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (C:k+2<T)(A:a.1≤k∧a.2≤k)
  (x:a.1≤ a.2)(c:Start n a d b₀)
  (e:∀ s l p w q b,SX0 n k a s l p w q b→
   Start n w q b→w.1≤ w.2→Q7 k w b→Win n (T-s) w q b):
  Win n T a d b₀:=by
 let z8 (s:ℕ) (w q b:Point):=
  ∃ l p,SX0 n k a s l p w q b∧Start n w q b∧w.1≤ w.2
 have j:∀ s w q b,z8 s w q b→Q7 k w b→Win n (T-s) w q b:=by
  rintro s w q b ⟨l,p,trace,start,ordered⟩ ex
  exact e s l p w q b trace start ordered ex
 have trans:∀ s w q b,z8 s w q b→ ¬ Q7 k w b→
   s<T∧∃ u r,WMove n w q b u r∧(∃ t,BMove n u r b t)∧
    ∀ t,BMove n u r b t→t≠r∧z8 (s+1) u r t:=by
  rintro s w q b ⟨l,p,trace,start,ordered⟩ ne
  have g:WX0 k w b:=by
   by_contra h
   exact ne (ks h)
  have lim:=trace.Jr hn zp0
  have z:=trace.clock.2
  have D:=trace.summary.2.2.2.1
  refine ⟨by omega,?_⟩
  rcases V7 start.2.2.2.2.1 with safe | vW
  ·rcases trace.l5 (by omega) (by omega) ordered start g safe with hh | hh
   ·exact j2 (ne (kr hh))
   ·obtain ⟨u,extra,m,mv,reply,all⟩:=hh
    refine ⟨u,q,mv,reply,?_⟩
    intro t ht
    obtain ⟨nt,B,f⟩:=all t ht
    exact ⟨nt,l+extra,p,f,B,m⟩
  ·obtain ⟨r,_,mv,reply,all⟩:=trace.qN hn zp0 start g vW
   refine ⟨w,r,mv,reply,?_⟩
   intro t ht
   obtain ⟨nt,y,i⟩:=all t ht
   exact ⟨nt,l,p+1,i,y,ordered⟩
 have v:z8 0 a d b₀:=⟨0,0,SX0.nil c A,c,x⟩
 simpa using XV (z8:=z8) (Exit:=fun _ w _ b=>Q7 k w b)
  j trans 0 a d b₀ v
private def z0b.P5 {s:ℕ}{a b:Point}
 (h:z0b s a b):
 |b.1-a.1|≤(s:ℤ)∧ |b.2-a.2|≤(s:ℤ):=by
 induction h with
 | nil=>simp
 | snoc run step ih=>
 obtain ⟨x,y⟩:=ih
 have x0:=abs_le.mp x
 have y0:=abs_le.mp y
 have dx:=abs_le.mp step.2.1
 have dy:=abs_le.mp step.2.2
 exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
private def T7 {n:ℕ}{w q b u:Point}
  (h:WMove n w q b u q):KAdj w u:=by
 rcases h with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,_,_,sl⟩
 ·exact adj
 ·unfold Reach at sl
  rw [OMA.Bq.Dh] at sl
  rcases sl with ⟨_,hc⟩ | ⟨_,hc⟩ <;>
   exact hc.elim (fun a=>j2 (lt_irrefl _ a.1))
    (fun a=>j2 (lt_irrefl _ a.1))
def SX0.dG {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(used:0< s)(small:¬ Far 5 w b):
  b.1≤k-5∧b.2≤k-5:=by
 cases h with
 | nil=>omega
 | @king s l p extra w q b u t prev go ha hb wm br nc=>
  rcases go with wide | cone
  ·exact j2 (small
    (z0d _ _ _ _ wide (ks (T7 wm)) br.2.1))
  ·have dx:=abs_le.mp br.2.1.2.1
   have dy:=abs_le.mp br.2.1.2.2
   unfold GR at cone
   omega
 | @yQ s l p w q b r t prev go vW out wm br nc=>
  rcases go with wide | cone
  ·exact j2 (small (z0d _ _ _ _ wide (kr rfl) br.2.1))
  ·have dx:=abs_le.mp br.2.1.2.1
   have dy:=abs_le.mp br.2.1.2.2
   unfold GR at cone
   omega
def SX0.Xr {n s:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s 1 1 w q b):
  w.1-b.1≥3∧w.2-b.2≥3∧b.1≤k-4∧b.2≤k-4∧Far 6 w b:=by
 obtain ⟨i,u,r,c,A,g,B,y,_,run,shift⟩:=h.xO (by decide)
 obtain ⟨z,C,F,d,_⟩:=g.X7 (by decide) (by decide)
 have a:=g.summary.2.2.2.2.2.1 (by decide)
 have v:=h.summary.2.2.2.2.1
 have j:=h.summary.2.2.2.2.2.1 (by decide)
 have l:=abs_le.mp y.2.1
 have m:=abs_le.mp y.2.2
 rw [C] at l m
 dsimp at l m
 have x:Far 7 u c:=by
  rcases B with h | h
  ·exact h
  ·obtain ⟨G,H,_,_,t⟩:=h
   rcases t with t | t
   ·unfold Far at t
    unfold vP at d
    omega
   ·unfold vP at d
    omega
 have f:7≤ u.1-c.1∨7≤ u.2-c.2:=by
  unfold Far at x
  unfold vP at d
  omega
 have p:z≤vP u-5:=by
  unfold vP vV at a
  unfold vP
  omega
 have ⟨sx,sy⟩:=shift (by decide)
 have D:=abs_le.mp run.P5.1
 have E:=abs_le.mp run.P5.2
 unfold vV at v
 unfold vV vP at j
 unfold vP at p
 have J:(s-i-1:ℕ)+1=s-i:=by omega
 have e:((s-i-1:ℕ):ℤ)+1=((s-i:ℕ):ℤ):=by omega
 refine ⟨by omega,by omega,by omega,by omega,?_⟩
 unfold Far
 omega
def SX0.contact_roles {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hn:25≤n)
  (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)(close:¬ Far 7 w b):
  ((s:ℤ)≤vP w)∨
  ((s:ℤ)≤vP w+1∧OnEdge n q∧(n%6=0→GS n k q)∧
   (Far 5 w b∨(b.1≤k-5∧b.2≤k-5)))∨
  ((s:ℤ)≤vP w+1∧vV w=vP w+1∧
   (∃ z:ℤ,q=(z,z)∧1≤z∧z≤vP w+1∧z<k)∧
   (Far 5 w b∨(b.1≤k-5∧b.2≤k-5)))∨
  ((s:ℤ)≤vP w+2∧vV w=vP w+1∧OnEdge n q∧
   w.1-b.1≥3∧w.2-b.2≥3∧b.1≤k-4∧b.2≤k-4∧Far 6 w b)∨
  ((s:ℤ)≤vP w+2∧n=30∧OnEdge n q∧
   BJ n b≤vP w+2-Jj n k+9∧
   (Far 5 w b∨(b.1≤k-5∧b.2≤k-5))):=by
 obtain ⟨_,m,f,_,_,a,edge⟩:=h.summary
 have i:=h.clock.1
 have g:=h.Jr hn zp0
 have zpb:0< s→Far 5 w b∨(b.1≤k-5∧b.2≤k-5):=by
  intro r
  by_cases e:Far 5 w b
  ·exact kr e
  ·exact ks (h.dG r e)
 by_cases t:p=0
 ·by_cases y:l=0
  ·exact kr (by omega)
  ·have d:l=1:=by omega
   exact ks (ks (kr
    ⟨by omega,a d,h.X7 d t,zpb (by omega)⟩))
 ·by_cases j:p=1
  ·by_cases A:l=0
   ·have u:SX0 n k w₀ s l 1 w q b:=by simpa only [j] using h
    exact ks (kr
     ⟨by omega,edge (by omega),u.k4,zpb (by omega)⟩)
   ·have d:l=1:=by omega
    have v:SX0 n k w₀ s 1 1 w q b:=by simpa only [d,j] using h
    exact ks (ks (ks (kr
     ⟨by omega,a d,edge (by omega),v.Xr⟩)))
  ·have c:=UL
     (show 2*k≤(n:ℤ)-1 by have:=zp0.1;omega)
     (show w.1≤k by have hh:=h.summary.2.2.2.2.1;unfold vV at hh;omega)
     (show w.2≤k by have hh:=h.summary.2.2.2.2.1;unfold vV at hh;omega) close
   obtain ⟨board,x,B,depth⟩:=h.aF hn zp0 (by omega) c
   exact ks (ks (ks (ks
    ⟨by omega,board,edge (by omega),depth,zpb (by omega)⟩)))
end OMA.BH
namespace OMA.BH
def EY (d:ℤ):ℤ:=if 0<d then 1 else if d<0 then -1 else 0
def XF (d δ M:ℤ)(a:-1≤ δ∧δ≤1)
 (hm:1≤M)(h: |d|≤M):
 |d-EY d+δ|≤M:=by
 obtain ⟨lo,hi⟩:=abs_le.mp h
 apply abs_le.mpr
 unfold EY
 split
 ·omega
 ·split <;> omega
inductive xP:ℕ→ ℤ→ ℤ→Prop
 | nil (d:ℤ):xP 0 d d
 | move {p d e f}:xP p d e→
  |f|≤ max 2 |e|→xP p d f
 | yQ {p d e f}:xP p d e→
  |f|≤ |e|+1→xP (p+1) d f
def xP.cap {p:ℕ}{d e:ℤ}(h:xP p d e)
 (hd: |d|≤2): |e|≤2+(p:ℤ):=by
 induction h with
 | nil=>omega
 | move h le ih=>omega
 | yQ h le ih=>omega
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
def B9 (a b:ℤ):ℤ:=a+EY (b-a)
def DK (n:ℕ)(a b:ℤ):ℤ:=
 if a≠b then a else if a+1<n then a+1 else a-1
def Gw (w b:Point):Point:=
 (B9 w.1 b.1,B9 w.2 b.2)
private def Rk {n:ℕ}{a b:ℤ}(c:0≤a∧a<n)(d:0≤b∧b<n):
 (0≤B9 a b∧B9 a b<n)∧
 (-1≤a-B9 a b∧a-B9 a b≤1)∧
 (B9 a b=a↔a=b):=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
private def Rj {n:ℕ}{a b:ℤ}(hn:2≤n)
  (c:0≤a∧a<n):
  (0≤DK n a b∧DK n a b<n)∧
  (-1≤a-DK n a b∧a-DK n a b≤1)∧
  DK n a b≠B9 a b:=by
 unfold DK B9 EY
 split
 ·split
  ·omega
  ·split <;> omega
 ·split <;> split <;> try split
  all_goals omega
def La {n:ℕ}{a b c:ℤ}(h: |b-a|≤1)
 (d:-1≤ c-b∧c-b≤1): |c-DK n a b|≤2:=by
 obtain ⟨lo,hi⟩:=abs_le.mp h
 apply abs_le.mpr
 unfold DK
 split
 ·omega
 ·split <;> omega
def K8 {n:ℕ}{a b:ℤ}(c:0≤a∧a<n)
 (d:0≤b∧b<n)
 (e:B9 a b=0∨B9 a b=(n:ℤ)-1): |b-a|≤1:=by
 apply abs_le.mpr
 unfold B9 EY at e
 split at e
 ·omega
 ·split at e <;> omega
def Oe {n:ℕ}{w b q:Point}
 (a:OnBoard n w)(c:OnBoard n b)
 (d:Gw w b=q)(edge:OnEdge n q):
 |b.1-w.1|≤1∨ |b.2-w.2|≤1:=by
 have e:=congrArg ku d
 have f:=congrArg kv d
 change B9 w.1 b.1=q.1 at e
 change B9 w.2 b.2=q.2 at f
 rcases edge with h | h | h | h
 ·exact kr (K8 ⟨a.1,a.2.1⟩ ⟨c.1,c.2.1⟩ (kr (e.trans h)))
 ·exact kr (K8 ⟨a.1,a.2.1⟩ ⟨c.1,c.2.1⟩ (ks (e.trans h)))
 ·exact ks (K8 ⟨a.2.2.1,a.2.2.2⟩ ⟨c.2.2.1,c.2.2.2⟩ (kr (f.trans h)))
 ·exact ks (K8 ⟨a.2.2.1,a.2.2.2⟩ ⟨c.2.2.1,c.2.2.2⟩ (ks (f.trans h)))
def jK {n:ℕ}{w q b:Point}(hn:2≤n)
  (m:OnBoard n w)(p:OnBoard n b)(hf:Far 7 w b):
  ∃ u,OnBoard n u∧KAdj w u∧u≠q∧
   (u=Gw w b∨(Gw w b=q∧
    ((|b.2-w.2|≤|b.1-w.1|∧u=(B9 w.1 b.1,DK n w.2 b.2))∨
     (|b.1-w.1|≤|b.2-w.2|∧u=(DK n w.1 b.1,B9 w.2 b.2))))):=by
 have B:0≤ w.1∧w.1<n:=⟨m.1,m.2.1⟩
 have C:0≤ w.2∧w.2<n:=⟨m.2.2.1,m.2.2.2⟩
 obtain ⟨x,g,i⟩:=Rk B ⟨p.1,p.2.1⟩
 obtain ⟨y,j,k⟩:=Rk C ⟨p.2.2.1,p.2.2.2⟩
 obtain ⟨D,c,s⟩:=Rj hn B (b:=b.1)
 obtain ⟨E,d,t⟩:=Rj hn C (b:=b.2)
 have sep:w≠b:=by
  intro e
  subst b
  unfold Far at hf
  omega
 have f:w≠Gw w b:=by
  intro e
  have F:w.1=B9 w.1 b.1:=congrArg ku e
  have G:w.2=B9 w.2 b.2:=congrArg kv e
  exact sep (kt (i.mp F.symm) (k.mp G.symm))
 by_cases a:Gw w b=q
 ·by_cases v: |b.2-w.2|≤|b.1-w.1|
  ·have H:w.1≠b.1:=by
    intro h
    have z: |b.1-w.1|=0:=by rw [h,sub_self,abs_zero]
    rw [z] at v
    obtain ⟨l,r⟩:=abs_le.mp v
    exact sep (kt h (by omega))
   let u:=(B9 w.1 b.1,DK n w.2 b.2)
   refine ⟨u,⟨x.1,x.2,E.1,E.2⟩,⟨?_,abs_le.mpr g,abs_le.mpr d⟩,?_,
    ks ⟨a,kr ⟨v,rfl⟩⟩⟩
   ·intro e
    exact H (i.mp (congrArg ku e).symm)
   ·intro e
    exact t (congrArg kv (e.trans a.symm))
  ·have A: |b.1-w.1|≤|b.2-w.2|:=by omega
   have J:w.2≠b.2:=by
    intro h
    have z: |b.2-w.2|=0:=by rw [h,sub_self,abs_zero]
    rw [z] at A
    obtain ⟨l,r⟩:=abs_le.mp A
    exact sep (kt (by omega) h)
   let u:=(DK n w.1 b.1,B9 w.2 b.2)
   refine ⟨u,⟨D.1,D.2,y.1,y.2⟩,⟨?_,abs_le.mpr c,abs_le.mpr j⟩,?_,
    ks ⟨a,ks ⟨A,rfl⟩⟩⟩
   ·intro e
    exact J (k.mp (congrArg kv e).symm)
   ·intro e
    exact s (congrArg ku (e.trans a.symm))
 ·exact ⟨_,⟨x.1,x.2,y.1,y.2⟩,⟨f,abs_le.mpr g,abs_le.mpr j⟩,a,kr rfl⟩
def z5 (n:ℕ)(w q b u:Point):Prop:=
 Gw w b=q∧
 ((|b.2-w.2|≤|b.1-w.1|∧u=(B9 w.1 b.1,DK n w.2 b.2))∨
  (|b.1-w.1|≤|b.2-w.2|∧u=(DK n w.1 b.1,B9 w.2 b.2)))
def y3 (n:ℕ)(w q b u:Point)(extra:ℕ):Prop:=
 (u=Gw w b∧extra=0)∨
 (z5 n w q b u∧
  ((OnEdge n q∧extra=0)∨(¬OnEdge n q∧extra=1)))
inductive CX0 (n:ℕ)(w₀ q₀ b₀:Point):ℕ→ ℕ→ ℕ→Point→Point→Point→Prop
 | nil:Start n w₀ q₀ b₀→ CX0 n w₀ q₀ b₀ 0 0 0 w₀ q₀ b₀
 | king {s p j extra:ℕ} {w q b u t:Point}:
  CX0 n w₀ q₀ b₀ s p j w q b→Far 7 w b→y3 n w q b u extra→
  WMove n w q b u q→BMove n u q b t→t≠q→
  CX0 n w₀ q₀ b₀ (s+1) p (j+extra) u q t
 | yQ {s p j:ℕ} {w q b r t:Point}:
  CX0 n w₀ q₀ b₀ s p j w q b→Far 7 w b→KAdj b q→
  OnEdge n r→Far (n/2:ℕ) r b→WMove n w q b w r→
  BMove n w r b t→t≠r→
  CX0 n w₀ q₀ b₀ (s+1) (p+1) j w r t
def CX0.play {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(hn:4≤n)
  (start:Start n w q b)(active:Far 7 w b):
  ∃ u r p' j',WMove n w q b u r∧(∃ t,BMove n u r b t)∧
   ∀ t,BMove n u r b t→t≠r∧Start n u r t∧
    CX0 n w₀ q₀ b₀ (s+1) p' j' u r t∧Far 5 u t:=by
 have m:Far 4 w b:=by unfold Far at*;omega
 have v:Far 3 w b:=by unfold Far at*;omega
 rcases V7 start.2.2.2.2.1 with safe | vW
 ·obtain ⟨u,on,c,i,d⟩:=jK (q:=q) (by omega) start.1 start.2.2.1 active
  obtain ⟨extra,e⟩:∃ extra,y3 n w q b u extra:=by
   rcases d with k | k
   ·exact ⟨0,kr ⟨k,rfl⟩⟩
   ·by_cases l:OnEdge n q
    ·exact ⟨0,ks ⟨k,kr ⟨l,rfl⟩⟩⟩
    ·exact ⟨1,ks ⟨k,ks ⟨l,rfl⟩⟩⟩
  obtain ⟨mv,reply,all⟩:=z0j n w q b u (by omega) start c on i m safe
  refine ⟨u,q,p,j+extra,mv,reply,?_⟩
  intro t a
  obtain ⟨f,st⟩:=all t a
  exact ⟨f,st,CX0.king h active e mv a f,
   z0d w u b t active (ks c) a.2.1⟩
 ·obtain ⟨r,mv,on,g,reply,all⟩:=safe_park n w q b hn start v vW
  refine ⟨w,r,p+1,j,mv,reply,?_⟩
  intro t a
  obtain ⟨f,st,_⟩:=all t a
  exact ⟨f,st,CX0.yQ h active vW on g mv a f,
   z0d w w b t active (kr rfl) a.2.1⟩
private def nL {n:ℕ}{w q b u:Point}(c:WMove n w q b u q):KAdj w u:=by
 rcases c with ⟨_,_,adj,_,_,_⟩ | ⟨_,_,_,_,sl⟩
 ·exact adj
 ·unfold Reach at sl
  rw [OMA.Bq.Dh] at sl
  rcases sl with ⟨_,hc⟩ | ⟨_,hc⟩ <;>
   exact hc.elim (fun a=>j2 (lt_irrefl _ a.1))
    (fun a=>j2 (lt_irrefl _ a.1))
def CX0.kP {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(used:0< s):Far 5 w b:=by
 cases h with
 | nil=>omega
 | king tr wide choice mv rep nc=>
  exact z0d _ _ _ _ wide (ks (nL mv)) rep.2.1
 | yQ tr wide vW on far mv rep nc=>
  exact z0d _ _ _ _ wide (kr rfl) rep.2.1
private def GK (r w b:ℤ):Prop:=
 (3≤b-w→ r≤B9 w b)∧(3≤ w-b→B9 w b≤ r)
private def SK (r w b:ℤ):Prop:=
 (3≤b-w→ r≤ w)∧(3≤ w-b→w≤ r)
private def lT (a b:ℤ):-1≤B9 a b-a∧B9 a b-a≤1:=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
def KM {a b c M:ℤ}
  (d:-1≤ c-b∧c-b≤1)(m:1≤M)(h: |b-a|≤M):
  |c-B9 a b|≤M:=by
 have eq:c-B9 a b=(b-a)-EY (b-a)+(c-b):=by
  unfold B9
  omega
 rw [eq]
 exact XF (b-a) (c-b) M d m h
private def PY {a b c:ℤ}(d:-1≤ c-b∧c-b≤1):
 (3≤ c-B9 a b→3≤b-a)∧(3≤B9 a b-c→3≤a-b):=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
private def TY {r a b:ℤ}(h:SK r a b):GK r a b:=by
 unfold SK at h
 unfold GK B9 EY
 split
 ·omega
 ·split <;> omega
private def YN {r a b c:ℤ}(h:GK r a b)
 (d:-1≤ c-b∧c-b≤1):SK r (B9 a b) c:=
 ⟨fun f=>h.1 ((PY d).1 f),fun f=>h.2 ((PY d).2 f)⟩
private def V0 {n:ℕ}{a b c:ℤ}(d:-1≤ c-b∧c-b≤1):
  GK (B9 a b) (DK n a b) c:=by
 by_cases h:a=b
 ·have q: |c-DK n a b|≤2:=
   La (by rw [h,sub_self,abs_zero];decide) d
  have bounds:=abs_le.mp q
  unfold GK
  omega
 ·simp only [GK,DK,if_pos h]
  constructor
  ·intro e
   have p:0<b-a:=by omega
   have q:0< c-a:=by omega
   simp only [B9,EY,if_pos p,if_pos q,le_refl]
  ·intro e
   have g:¬0<b-a:=by omega
   have i:b-a<0:=by omega
   have j:¬0< c-a:=by omega
   have f:c-a<0:=by omega
   simp only [B9,EY,if_neg g,if_pos i,if_neg j,if_pos f,le_refl]
private def QX {a b c:ℤ}(h:7≤b-a∨7≤a-b)
 (d:-1≤ c-b∧c-b≤1):
 GK (B9 a b) (B9 a b) c∧
  B9 (B9 a b) c≠B9 a b:=by
 have e:=lT a b
 refine ⟨TY ⟨fun _=>le_rfl,fun _=>le_rfl⟩,?_⟩
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
private def Wr {w b:Point}(h:Far 7 w b):
  7≤|b.1-w.1|∨7≤|b.2-w.2|:=by
 by_cases a:7≤|b.1-w.1|
 ·exact kr a
 ·right
  by_contra hy
  have c:=abs_le.mp (show |b.1-w.1|≤6 by omega)
  have d:=abs_le.mp (show |b.2-w.2|≤6 by omega)
  unfold Far at h
  omega
private def N5 {a b:ℤ}(h:7≤|b-a|):7≤b-a∨7≤a-b:=by
 by_cases pos:0≤b-a
 ·left
  rwa [abs_of_nonneg pos] at h
 ·right
  have c:b-a<0:=by omega
  rw [abs_of_neg c] at h
  omega
private def Rw {r a b:ℤ}(h:SK r a b)(hr:7≤|b-a|):
 B9 a b≠r:=by
 have c:=N5 hr
 unfold SK at h
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
def Yx (n:ℕ)(w b u:Point):Prop:=
 (|b.2-w.2|≤|b.1-w.1|∧u=(B9 w.1 b.1,DK n w.2 b.2))∨
 (|b.1-w.1|≤|b.2-w.2|∧u=(DK n w.1 b.1,B9 w.2 b.2))
def ML (q w b:Point):Prop:=
 GK q.1 w.1 b.1∧GK q.2 w.2 b.2∧
 (Far 7 w b→Gw w b≠q)
def Vh {n:ℕ}{w q b u t:Point}
  (h:Far 7 w b)(eq:Gw w b=q)
  (f:Yx n w b u)(d:KAdj b t):ML q u t:=by
 have dx:=abs_le.mp d.2.1
 have dy:=abs_le.mp d.2.2
 have a:-1≤t.1-b.1∧t.1-b.1≤1:=by omega
 have c:-1≤t.2-b.2∧t.2-b.2≤1:=by omega
 have far:=Wr h
 subst q
 rcases f with ⟨big,rfl⟩ | ⟨big,rfl⟩
 ·have keep:=QX (N5 (show 7≤|b.1-w.1| by omega)) a
  refine ⟨keep.1,V0 c,fun _ e=>keep.2 ?_⟩
  exact congrArg ku e
 ·have keep:=QX (N5 (show 7≤|b.2-w.2| by omega)) c
  refine ⟨V0 a,keep.1,fun _ e=>keep.2 ?_⟩
  exact congrArg kv e
def RG {q w b t:Point}
 (h:ML q w b)(d:KAdj b t):
 ML q (Gw w b) t:=by
 have dx:=abs_le.mp d.2.1
 have dy:=abs_le.mp d.2.2
 have a:-1≤t.1-b.1∧t.1-b.1≤1:=by omega
 have c:-1≤t.2-b.2∧t.2-b.2≤1:=by omega
 have x:=YN h.1 a
 have y:=YN h.2.1 c
 refine ⟨TY x,TY y,?_⟩
 intro f eq
 rcases Wr f with f | f
 ·exact Rw x f (congrArg ku eq)
 ·exact Rw y f (congrArg kv eq)
def CX0.Jv {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b):
  j≤1∧p+j≤ s∧(0<p→OnEdge n q)∧(p=0→0<j→ML q w b):=by
 induction h with
 | nil _=>exact ⟨by decide,by decide,by omega,by omega⟩
 | @king s p j extra w q b u t tr active choice mv rep nc ih=>
  obtain ⟨d,spent,edge,a⟩:=ih
  rcases choice with ⟨rfl,rfl⟩ | ⟨⟨eq,shape⟩,⟨he,rfl⟩ | ⟨he,rfl⟩⟩
  ·exact ⟨by omega,by omega,edge,fun hp hpos=>
    RG (a hp (by omega)) rep.2.1⟩
  ·refine ⟨by omega,by omega,edge,?_⟩
   intro hp hpos
   exact j2 ((a hp (by omega)).2.2 active eq)
  ·have hp:p=0:=by by_contra hz;exact he (edge (by omega))
   have c:j=0:=by by_contra hz;exact (a hp (by omega)).2.2 active eq
   exact ⟨by omega,by omega,edge,fun _ _=>Vh active eq shape rep.2.1⟩
 | yQ tr active vW edge distance mv rep nc ih=>
  exact ⟨ih.1,by have:=ih.2.1;omega,fun _=>edge,by omega⟩
def CX0.X6 {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b):OnBoard n w∧OnBoard n b:=by
 induction h with
 | nil st=>exact ⟨st.1,st.2.2.1⟩
 | king tr active choice mv rep nc ih=>
  refine ⟨?_,rep.1⟩
  rcases mv with h | h
  ·exact h.2.1
  ·simpa only [h.1] using ih.1
 | yQ tr active vW edge distance mv rep nc ih=>
  exact ⟨ih.1,rep.1⟩
private def Xf (edge:Prop)(p j:ℕ)(a b:ℤ):Prop:=
 |b-a|≤2+(p:ℤ)∧(¬edge→j=0→ |b-a|≤1)
private def dL (s p j:ℕ)(c a b:ℤ):Prop:=
 (2≤b-a∧(s:ℤ)-p-j≤a-c)∨(2≤a-b∧(s:ℤ)-p-j≤c-a)
def vQ (edge:Prop)(s p j:ℕ)(c a b:ℤ):Prop:=
 |a-c|≤(s:ℤ)-p∧(Xf edge p j a b∨dL s p j c a b)
private def Z8 (edge:Prop)(a b:ℤ):vQ edge 0 0 0 a a b:=by
 refine ⟨by simp,?_⟩
 by_cases small: |b-a|≤1
 ·exact kr ⟨by omega,fun _ _=>small⟩
 ·right
  unfold dL
  by_cases c:0≤b-a
  ·rw [abs_of_nonneg c] at small
   omega
  ·rw [abs_of_neg (show b-a<0 by omega)] at small
   omega
private def Oo {k l:Prop}{s p j S P J:ℕ}
  {g a b u c δ:ℤ}(h:vQ k s p j g a b)
  (q:δ≤1)(king:-δ≤ u-a∧u-a≤δ)(n:-1≤ c-b∧c-b≤1)
  (r:(S:ℤ)-P=(s:ℤ)-p+δ)
  (near:Xf k p j a b→Xf l P J u c)
  (m:2≤b-a→(S:ℤ)-P-J≤(s:ℤ)-p-j+(u-a))
  (i:2≤a-b→(S:ℤ)-P-J≤(s:ℤ)-p-j+(a-u)):
  vQ l S P J g u c:=by
 have d:=abs_le.mp h.1
 refine ⟨abs_le.mpr ⟨by omega,by omega⟩,?_⟩
 rcases h.2 with small | large
 ·exact kr (near small)
 ·by_cases f: |c-u|≤1
  ·exact kr ⟨by omega,fun _ _=>f⟩
  ·right
   rcases large with ⟨positive,pay⟩ | ⟨negative,pay⟩
   ·have e:0≤ c-u:=by omega
    rw [abs_of_nonneg e] at f
    exact kr ⟨by omega,by have:=m positive;omega⟩
   ·have e:0≤ u-c:=by omega
    have a: |c-u|=u-c:=by simpa [abs_sub_comm] using abs_of_nonneg e
    rw [a] at f
    exact ks ⟨by omega,by have:=i negative;omega⟩
private def L8 {e:Prop}{s p j extra:ℕ}{f a b c:ℤ}
  (h:vQ e s p j f a b)(d:-1≤ c-b∧c-b≤1):
  vQ e (s+1) p (j+extra) f (B9 a b) c:=by
 refine Oo h (δ:=1) (by decide) ?_ d (by omega) ?_ ?_ ?_
 ·unfold B9 EY
  split
  ·omega
  ·split <;> omega
 ·intro hn
  exact ⟨KM d (by omega) hn.1,fun he h0=>
   KM d (by decide) (hn.2 he (by omega))⟩
 ·intro g
  unfold B9 EY
  rw [if_pos (show 0<b-a by omega)]
  omega
 ·intro g
  unfold B9 EY
  rw [if_neg (show ¬0<b-a by omega),if_pos (show b-a<0 by omega)]
  omega
private def P6 (n:ℕ)(a b:ℤ):
 -1≤DK n a b-a∧DK n a b-a≤1:=by
 unfold DK
 split
 ·omega
 ·split <;> omega
private def dM {n s p j:ℕ}{e:Prop}{f a b c:ℤ}
  (h:vQ e s p j f a b)(edge:e)(small: |b-a|≤1)
  (d:-1≤ c-b∧c-b≤1):
  vQ e (s+1) p (j+0) f (DK n a b) c:=by
 have m:=La (n:=n) small d
 have lo:=abs_le.mp small
 exact Oo h (δ:=1) (by decide) (P6 n a b) d (by omega)
  (fun _=>⟨by omega,fun absurd _=>(absurd edge).elim⟩)
  (fun _=>by omega) (fun _=>by omega)
private def Z7 {n s:ℕ}{e:Prop}{f a b c:ℤ}
  (h:vQ e s 0 0 f a b)(edge:¬e)
  (d:-1≤ c-b∧c-b≤1):
  vQ e (s+1) 0 (0+1) f (DK n a b) c:=by
 refine Oo h (δ:=1) (by decide) (P6 n a b) d (by omega) ?_ ?_ ?_
 ·intro small
  have m:=La (n:=n) (small.2 edge rfl) d
  exact ⟨by omega,by omega⟩
 ·intro g
  rw [DK,if_pos (show a≠b by omega)]
  omega
 ·intro g
  rw [DK,if_pos (show a≠b by omega)]
  omega
private def dN {s p j:ℕ}{e f:Prop}{g a b c:ℤ}
  (h:vQ e s p j g a b)(edge:f)
  (d:-1≤ c-b∧c-b≤1):
  vQ f (s+1) (p+1) j g a c:=by
 refine Oo h (δ:=0) (by decide) (by omega) d (by omega) ?_
  (fun _=>by omega) (fun _=>by omega)
 intro small
 have lo:=abs_le.mp small.1
 exact ⟨abs_le.mpr ⟨by omega,by omega⟩,fun absurd _=>(absurd edge).elim⟩
def CX0.axis_accounts {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b):
  vQ (OnEdge n q) s p j w₀.1 w.1 b.1∧
   vQ (OnEdge n q) s p j w₀.2 w.2 b.2:=by
 induction h with
 | nil _=>exact ⟨Z8 _ _ _,Z8 _ _ _⟩
 | @king s p j extra w q b u t tr active choice mv rep nc ih=>
  obtain ⟨l,r⟩:=ih
  have xx:=abs_le.mp rep.2.1.2.1
  have yy:=abs_le.mp rep.2.1.2.2
  have dx:-1≤t.1-b.1∧t.1-b.1≤1:=by omega
  have dy:-1≤t.2-b.2∧t.2-b.2≤1:=by omega
  rcases choice with ⟨rfl,rfl⟩ | ⟨⟨ob,geo⟩,⟨edge,rfl⟩ | ⟨inner,rfl⟩⟩
  ·exact ⟨L8 l dx,L8 r dy⟩
  ·have board:=tr.X6
   have c:=Oe board.1 board.2 ob edge
   rcases geo with ⟨bound,rfl⟩ | ⟨bound,rfl⟩
   ·exact ⟨L8 l dx,dM r edge (by omega) dy⟩
   ·exact ⟨dM l edge (by omega) dx,L8 r dy⟩
  ·obtain ⟨_,_,d,a⟩:=tr.Jv
   have hp:p=0:=by by_contra h;exact inner (d (by omega))
   have e:j=0:=by by_contra h;exact (a hp (by omega)).2.2 active ob
   subst p
   subst j
   rcases geo with ⟨_,rfl⟩ | ⟨_,rfl⟩
   ·exact ⟨L8 l dx,Z7 r inner dy⟩
   ·exact ⟨Z7 l inner dx,L8 r dy⟩
 | @yQ s p j w q b r t tr active vW edge distance mv rep nc ih=>
  have xx:=abs_le.mp rep.2.1.2.1
  have yy:=abs_le.mp rep.2.1.2.2
  exact ⟨dN ih.1 edge (by omega),dN ih.2 edge (by omega)⟩
def vQ.DX0 {e:Prop}{s p j:ℕ}{a₀ a b:ℤ}
 (h:vQ e s p j a₀ a b): |a-a₀|≤(s:ℤ)-p:=h.1
def vQ.critical {e:Prop}{s p j:ℕ}{a₀ a b:ℤ}
  (h:vQ e s p j a₀ a b)(few:p≤2)(critical:5≤|b-a|):
  (0<b-a∧(s:ℤ)-p-j≤a-a₀)∨(0<a-b∧(s:ℤ)-p-j≤a₀-a):=by
 rcases h.2 with small | (⟨pos,pay⟩ | ⟨neg,pay⟩)
 ·have:=small.1
  omega
 ·exact kr ⟨by omega,pay⟩
 ·exact ks ⟨by omega,pay⟩
private def z0l' (a b:ℤ):-1≤B9 a b-a∧B9 a b-a≤1:=by
 unfold B9 EY
 split
 ·omega
 ·split <;> omega
def y3.YP {n extra:ℕ}{w q b u:Point}
  (choice:y3 n w q b u extra):
  (-1≤ u.1-w.1∧u.1-w.1≤1)∧(-1≤ u.2-w.2∧u.2-w.2≤1):=by
 rcases choice with ⟨rfl,_⟩ | ⟨⟨_,choice⟩,_⟩
 ·exact ⟨z0l' _ _,z0l' _ _⟩
 ·rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩
  ·exact ⟨z0l' _ _,P6 _ _ _⟩
  ·exact ⟨P6 _ _ _,z0l' _ _⟩
private def Jk {e:Prop}{s p j:ℕ}{d a b u c:ℤ}
  (h:vQ e s p j d a b)(g:p≤2)(spent:p+j≤ s)
  (f:7≤b-a∨7≤a-b)(l:-1≤ u-a∧u-a≤1)
  (i:-1≤ c-b∧c-b≤1)(k:-5≤ c-u∧c-u≤5):
  (c-u=5∧d+1≤ u)∨(u-c=5∧u+1≤d):=by
 have critical:5≤|b-a|:=by
  rcases f with h | h
  ·rw [abs_of_nonneg (show 0≤b-a by omega)]
   omega
  ·rw [abs_of_neg (show b-a<0 by omega)]
   omega
 rcases h.critical g critical with ⟨pos,pay⟩ | ⟨neg,pay⟩
 ·exact kr ⟨by omega,by omega⟩
 ·exact ks ⟨by omega,by omega⟩
def CX0.contact_five_progress {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(used:0< s)(few:p≤2)(close:¬ Far 6 w b):
  ((b.1-w.1=5∧w₀.1+1≤ w.1)∨(w.1-b.1=5∧w.1+1≤ w₀.1))∨
   ((b.2-w.2=5∧w₀.2+1≤ w.2)∨(w.2-b.2=5∧w.2+1≤ w₀.2)):=by
 cases h with
 | nil=>omega
 | @king s p j extra w q b u t tr wide choice mv rep nc=>
  obtain ⟨c,d⟩:=tr.axis_accounts
  obtain ⟨dx,dy⟩:=choice.YP
  have bx:=abs_le.mp rep.2.1.2.1
  have byy:=abs_le.mp rep.2.1.2.2
  have spent:=tr.Jv.2.1
  unfold Far at close
  rcases wide with a | a | a | a
  ·exact kr (Jk c few spent (ks a) dx (by omega) (by omega))
  ·exact kr (Jk c few spent (kr a) dx (by omega) (by omega))
  ·exact ks (Jk d few spent (ks a) dy (by omega) (by omega))
  ·exact ks (Jk d few spent (kr a) dy (by omega) (by omega))
 | yQ tr wide vW edge far mv rep nc=>
  have bx:=abs_le.mp rep.2.1.2.1
  have byy:=abs_le.mp rep.2.1.2.2
  unfold Far at wide close
  omega
def CX0.Kj {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(hp:0<p):OnEdge n q:=by
 induction h with
 | nil=>omega
 | king trace ok move wm br nc ih=>exact ih hp
 | yQ trace ok thr on far wm br nc ih=>exact on
def CX0.xO {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(hp:0<p):
  ∃ (i j₀:ℕ) (u r c:Point),i< s∧
   CX0 n w₀ q₀ b₀ i (p-1) j₀ u r c∧KAdj c r∧
   Far (n/2:ℕ) q c∧z0b (s-i) c b:=by
 induction h with
 | nil=>omega
 | @king s p j extra w q b u t trace ok choice wm br nc ih=>
  obtain ⟨i,j₀,v,r,c,d,a,vW,far,run⟩:=ih hp
  refine ⟨i,j₀,v,r,c,by omega,a,vW,far,?_⟩
  rw [show s+1-i=s-i+1 by omega]
  exact z0b.snoc run br.2.1
 | @yQ s p j w q b r t trace ok vW edge far wm br nc ih=>
  exact ⟨s,j,w,q,b,by omega,by simpa using trace,vW,far,
   by simpa using z0b.snoc (z0b.nil b) br.2.1⟩
def CX0.S6 {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(hp:2≤p):
 n/2≤ s∧BJ n b≤(s:ℤ)-((n/2:ℕ):ℤ)+2:=by
 obtain ⟨i,t,u,r,c,hi,l,a,_,e⟩:=h.xO (by omega)
 obtain ⟨k,v,x,z,d,A,y,m,f,g⟩:=l.xO (by omega)
 have B:=JO g f a
 have eq:=JJ (l.Kj (by omega)) a e
 exact ⟨by omega,by omega⟩
def CX0.k3 {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(clock:(s:ℤ)+3≤((n/2:ℕ):ℤ)):
 p≤1:=by
 by_contra hh
 have a:=(h.S6 (by omega)).1
 omega
end OMA.BH
namespace OMA.BH
def NR {n k a w b d e t p j:ℤ}
 (zp0:2*k+1≤n)
 (start:k-1≤a∧a≤k+1)
 (depth:e≤b∧e≤n-1-b)
 (c:(w-b=d∧t-p-j≤a-w)∨(b-w=d∧t-p-j≤ w-a)):
 t+d+e≤n-1-k+1+p+j:=by
 rcases c with h | h <;> omega
def z0t {n:ℕ}{k:ℤ}{a w b:Point}
  {d t p j:ℤ}(zp0:2*k+1≤n)
  (start:k-1≤ a.1∧a.1≤k+1∧k-1≤ a.2∧a.2≤k+1)
  (c:
   ((w.1-b.1=d∧t-p-j≤ a.1-w.1)∨(b.1-w.1=d∧t-p-j≤ w.1-a.1))∨
   ((w.2-b.2=d∧t-p-j≤ a.2-w.2)∨(b.2-w.2=d∧t-p-j≤ w.2-a.2))):
  t+d+BJ n b≤(n:ℤ)-1-k+1+p+j:=by
 have e:BJ n b≤b.1∧BJ n b≤(n:ℤ)-1-b.1:=by
  unfold BJ
  omega
 have f:BJ n b≤b.2∧BJ n b≤(n:ℤ)-1-b.2:=by
  unfold BJ
  omega
 rcases c with x | y
 ·exact NR zp0 ⟨start.1,start.2.1⟩ e x
 ·exact NR zp0 ⟨start.2.2.1,start.2.2.2⟩ f y
end OMA.BH
namespace OMA.BH
open OMA.S_oeis_a225552
def Gv (w b:Point):ℤ:=
 max |b.1-w.1| |b.2-w.2|
def G8 (d:ℤ)(w b:Point):Far d w b↔d≤Gv w b:=by
 unfold Far Gv
 by_cases a:0≤b.1-w.1 <;> by_cases hy:0≤b.2-w.2
 all_goals
 first | rw [abs_of_nonneg a] | rw [abs_of_neg (lt_of_not_ge a)]
 first | rw [abs_of_nonneg hy] | rw [abs_of_neg (lt_of_not_ge hy)]
 omega
private def QN {E:Prop}{s p j:ℕ}{a w b d:ℤ}
  (axis:vQ E s p j a w b)(c:p≤2)
  (f:5≤d)(e: |b-w|=d):
  (w-b=d∧(s:ℤ)-p-j≤ a-w)∨(b-w=d∧(s:ℤ)-p-j≤ w-a):=by
 rcases axis.critical c (by omega:5≤|b-w|) with ⟨pos,h⟩ | ⟨neg,h⟩
 ·rw [abs_of_pos pos] at e
  exact ks ⟨e,h⟩
 ·rw [abs_of_neg (by omega:b-w<0)] at e
  exact kr ⟨by omega,h⟩
def CX0.contact_clock {n s p j:ℕ}{k:ℤ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)(zp0:2*k+1≤n)
 (central:k-1≤ w₀.1∧w₀.1≤k+1∧k-1≤ w₀.2∧w₀.2≤k+1)
 (few:p≤2)(gap:Far 5 w b):
 (s:ℤ)+Gv w b+BJ n b≤(n:ℤ)-1-k+1+p+j:=by
 have a:=(G8 5 w b).mp gap
 have c:=h.axis_accounts
 apply z0t zp0 central
 by_cases d: |b.2-w.2|≤|b.1-w.1|
 ·exact kr (QN c.1 few a (by unfold Gv;omega))
 ·exact ks (QN c.2 few a (by unfold Gv;omega))
def CX0.YI {n s p j:ℕ}{k:ℤ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b)
 (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
 (central:k-1≤ w₀.1∧w₀.1≤k+1∧k-1≤ w₀.2∧w₀.2≤k+1):
 p≤2:=by
 induction h with
 | nil=>omega
 | king tr wide choice mv rep nc ih=>exact ih
 | @yQ s p j w q b r t tr wide th on far mv rep nc ih=>
 have e:=tr.contact_clock zp0.1 central ih (by unfold Far at*;omega)
 have f:=tr.Jv.1
 have c:=(G8 7 w b).mp wide
 have board:=tr.X6.2
 have depth:0≤BJ n b:=by unfold BJ OnBoard at*;omega
 have a:(s:ℤ)+3≤((n/2:ℕ):ℤ):=by omega
 have d:=tr.k3 a
 omega
def z0x {n T:ℕ}{k:ℤ}{a c b₀:Point}
  (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (central:k-1≤ a.1∧a.1≤k+1∧k-1≤ a.2∧a.2≤k+1)
  (start:Start n a c b₀)(D:(n:ℤ)-1-k≤T)
  (d:∀ s p j w q b,CX0 n a c b₀ s p j w q b→
   Start n w q b→ ¬ Far 7 w b→Win n (T-s) w q b):
  Win n T a c b₀:=by
 let z8 (s:ℕ) (w q b:Point):=
  ∃ p j,CX0 n a c b₀ s p j w q b∧Start n w q b
 have i:∀ s w q b,z8 s w q b→ ¬ Far 7 w b→Win n (T-s) w q b:=by
  rintro s w q b ⟨p,j,h,start⟩ active
  exact d s p j w q b h start active
 have l:∀ s w q b,z8 s w q b→ ¬ (¬ Far 7 w b)→
   s<T∧∃ u r,WMove n w q b u r∧(∃ t,BMove n u r b t)∧
    ∀ t,BMove n u r b t→t≠r∧z8 (s+1) u r t:=by
  rintro s w q b ⟨p,j,h,start⟩ active
  have e:Far 7 w b:=Classical.byContradiction active
  have x:=h.YI zp0 central
  have E:=h.Jv.1
  have F:=(G8 7 w b).mp e
  have v:=h.contact_clock zp0.1 central x (by unfold Far at*;omega)
  have board:=start.2.2.1
  have G:0≤BJ n b:=by unfold BJ OnBoard at*;omega
  obtain ⟨u,r,y,z,move,f,all⟩:=h.play (by omega) start e
  refine ⟨by omega,u,r,move,f,?_⟩
  intro A hr
  obtain ⟨B,C,g,_⟩:=all A hr
  exact ⟨B,y,z,g,C⟩
 have m:z8 0 a c b₀:=⟨0,0,CX0.nil start,start⟩
 simpa using XV (z8:=z8) (Exit:=fun _ w _ b=> ¬ Far 7 w b)
  i l 0 a c b₀ m
def z0z {n T:ℕ}{k:ℤ}{c g b₀:Point}
 (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
 (B:n+1≤T)(x:c.1≤k∧c.2≤k)(m:c.1≤ c.2)
 (e:Start n c g b₀)
 (y:∀ s l p w q b,SX0 n k c s l p w q b→
  Start n w q b→ ¬ WX0 k w b→Win n (T-s) w q b)
 (z:∀ s₀ l p₀ u r a,SX0 n k c s₀ l p₀ u r a→
  k-1≤ u.1→k-1≤ u.2→Far 7 u a→
  ∀ s p j w q b,CX0 n u r a s p j w q b→
  Start n w q b→ ¬ Far 7 w b→Win n (T-(s₀+s)) w q b):
 Win n T c g b₀:=by
 apply z0y hn zp0 (by omega) x m e
 intro s₀ l p₀ u r a d start t h
 rcases z0r h with ⟨stop,_⟩ | ⟨cx,cy,far⟩
 ·exact y s₀ l p₀ u r a d start stop
 have v:=d.clock.2
 have first:=d.summary.2.2.2.1
 have upper:=d.summary.2.2.2.2.1
 have C:=d.Jr hn zp0
 have ux:u.1≤k:=by unfold vV at upper;omega
 have uy:u.2≤k:=by unfold vV at upper;omega
 apply z0x hn zp0 ⟨cx,by omega,cy,by omega⟩ start (by omega)
 intro s p j w q b i A f
 have paid:=z s₀ l p₀ u r a d cx cy far s p j w q b i A f
 simpa [Nat.sub_sub] using paid
abbrev z08 (n:ℕ):ℕ:=2*n-3+(n+1)/2-n/6
def z0n
  (e:∀ n:ℕ,25≤n→ ∀ a s l p w q b,
   SX0 n (((n-1)/2:ℕ):ℤ) a s l p w q b→
   Start n w q b→ ¬ WX0 (((n-1)/2:ℕ):ℤ) w b→
   Win n (z08 n-s) w q b)
  (f:∀ n:ℕ,25≤n→ ∀ a s₀ l p₀ u r b₀,
   SX0 n (((n-1)/2:ℕ):ℤ) a s₀ l p₀ u r b₀→
   (((n-1)/2:ℕ):ℤ)-1≤ u.1→(((n-1)/2:ℕ):ℤ)-1≤ u.2→Far 7 u b₀→
   ∀ s p j w q b,CX0 n u r b₀ s p j w q b→
   Start n w q b→ ¬ Far 7 w b→Win n (z08 n-(s₀+s)) w q b):
  ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
   (∃ k,Win n k w q b)→Win n (z08 n) w q b:=by
 intro n hn w q b g h
 apply OMA.Bq.z0o n _ w q b g h
 intro a r z c order half _
 have d:2*(((n-1)/2:ℕ):ℤ)+1≤n∧
   (n:ℤ)≤2*(((n-1)/2:ℕ):ℤ)+2:=by omega
 have cap:a.1≤(((n-1)/2:ℕ):ℤ)∧a.2≤(((n-1)/2:ℕ):ℤ):=by omega
 have i:n+1≤ z08 n:=by unfold z08;omega
 exact z0z (by omega) d i cap order c
  (e n (by omega) a) (f n (by omega) a)
end OMA.BH
namespace Bn.AY
open Bn.D9 OMA.Bq OMA.S_oeis_a225552
def RZ {a:Type}(A:GI→ a)(n:Nat)(b:Square)(i:Point):=
 (L9 n b i).map fun (fx,fy,sw,p,k)=>(fx,fy,sw,p,A k)
structure xG (A D:Plane)(n m:Nat)(b B:Square):Prop where
 hn:25≤n
 hm:25≤ m
 hf:FI n b
 hF:FI m B
 clock:B3 m B≤B3 n b
 axes:BZ 9 n (A8 b).1=BZ 9 m (A8 B).1∧
 BZ 9 n (A8 b).2=BZ 9 m (A8 B).2
 here:A (Dp n b)=D (Dp m B)
 next:∀ i:Point,-1≤ i.1∧i.1≤1→ -1≤ i.2∧i.2≤1→
 RZ A n b i=RZ D m B i
def y9 (A:Plane)(n:Nat)(b:Square):Prop:=
 ∃ m B D,xG A D n m b B∧U5 D m B
def z04 (A:Plane):Prop:=∀ n b,25≤n→FI n b→y9 A n b
variable {n m:Nat} {b B:Square} {A D:Plane}
def xG.tZ (A:Plane)(r:GI→GI)
  (hn:25≤n)(hm:25≤ m)(hf:FI n b)(hF:FI m B)
  (clock:B3 m B≤B3 n b)
  (hx:min 11 b.x=min 11 B.x)(hy:min 11 b.y=min 11 B.y)
  (here:Dp n b=r (Dp m B))
  (next:∀ i:Point,-1≤ i.1∧i.1≤1→ -1≤ i.2∧i.2≤1→
   L9 n b i=RZ r m B i):
  xG A (A ∘ r) n m b B:=by
 refine ⟨hn,hm,hf,hF,clock,?_,congrArg A here,?_⟩
 ·unfold FI at hf hF
  simp only [A8]
  exact ⟨GZ (by omega) (by omega) (by omega),
   GZ (by omega) (by omega) (by omega)⟩
 ·intro i x y
  unfold RZ
  rw [next i x y]
  unfold RZ
  cases L9 m B i <;> rfl
def xG.child (h:xG A D n m b B){v V:Square}{i:Point}
  (hv:OnBoard n (A8 v))(hV:OnBoard m (A8 V))
  (ex:-1≤ i.1∧i.1≤1)(ey:-1≤ i.2∧i.2≤1)
  (ev:A8 v=AS (A8 b) i)(eV:A8 V=AS (A8 B) i):
  zp0 n v=zp0 m V∧(B3 n v:Int)-B3 n b=(B3 m V:Int)-B3 m B∧
   A (Dp n (rnK n v))=D (Dp m (rnK m V)):=by
 have e:=h.next i ex ey
 simp only [RZ,WU (jp (by decide) h.hn) h.hf hv ev,
  WU (jp (by decide) h.hm) h.hF hV eV,Option.map_some,
  Option.some.injEq,Prod.mk.injEq] at e
 refine ⟨?_,e.2.2.2⟩
 exact show (⟨(zp0 n v).fx,(zp0 n v).fy,(zp0 n v).sw⟩:Frame)=zp0 m V by
  rw [e.1,e.2.1,e.2.2.1]
def y9.extend (h:y9 A m B)(s:Shadow n m b B):y9 A n b:=by
 obtain ⟨l,a,P,t,c⟩:=h
 refine ⟨l,a,P,⟨s.hn,t.hm,s.hf,t.hF,jp t.clock s.clock,
 ⟨s.axes.1.trans t.axes.1,s.axes.2.trans t.axes.2⟩,(congrArg A s.here).trans t.here,?_⟩,c⟩
 intro i x y
 rw [←t.next i x y]
 simp only [RZ,s.next i x y]
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def e8 {n:Nat}{b:Square}(hn:25≤n)(hf:FI n b):OnBoard n (A8 b):=by
 unfold FI at hf
 simp only [OnBoard,A8]
 omega
def Pk (w b:Square):A8 w=AS (A8 b) (DX0 w b):=by
 simp [A8,DX0,AS]
def Kz {w b:Square}:
 BT 9 b w=true↔Bl 9 (DX0 w b):=by
 simp only [BT,decide_eq_true_eq,max_lt_iff,Bl,DX0]
 omega
private def lB {A D:Plane}{n m:Nat}{u v U V:Square}
 (a:A (Dp n v)=D (Dp m V))(h:DX0 u v=DX0 U V):
 PX0 A n u v=PX0 D m U V:=by
 have b:BT 9 v u=BT 9 V U:=Bool.eq_iff_iff.mpr (by rw [Kz,Kz,h])
 simp only [PX0,b,a,h]
private def Ya {b B u v U V:Square}{i d:Point}
 (a:A8 u=AS (A8 b) d)(c:A8 U=AS (A8 B) d)
 (e:A8 v=AS (A8 b) i)(f:A8 V=AS (A8 B) i):
 DX0 u v=DX0 U V:=by
 simp only [A8,AS,Prod.mk.injEq,DX0] at*
 omega
private def jZ (f:Frame){n m:Nat}{u v U V:Square}
 (a:OnBoard n (A8 u))(b:OnBoard n (A8 v))
 (c:OnBoard m (A8 U))(d:OnBoard m (A8 V))
 (e:DX0 u v=DX0 U V):
 DX0 (AO n f u) (AO n f v)=
  DX0 (AO m f U) (AO m f V):=by
 simp only [OnBoard,A8,Prod.mk.injEq,DX0] at*
 obtain ⟨fx,fy,sw⟩:=f
 cases sw <;> cases fx <;> cases fy <;>
 simp [AO,z0g] <;> omega
def xG.lZ {A D:Plane}{n m:Nat}{b B u v U V r R:Square}{i d:Point}
  (s:xG A D n m b B)
  (hs:Start n (A8 u) (A8 r) (A8 v))
  (hS:Start m (A8 U) (A8 R) (A8 V))
  (ix':-1≤ i.1∧i.1≤1)(iy':-1≤ i.2∧i.2≤1)
  (eu:A8 u=AS (A8 b) d)(eU:A8 U=AS (A8 B) d)
  (ev:A8 v=AS (A8 b) i)(eV:A8 V=AS (A8 B) i)
  (code:Ac 9 n (A8 v) (A8 r)=Ac 9 m (A8 V) (A8 R)):
  (B3 n v:Int)-B3 n b=(B3 m V:Int)-B3 m B∧
  z0c n 9 (PX0 A n) u r v=z0c m 9 (PX0 D m) U R V:=by
 have hn:2≤n:=jp (by decide) s.hn
 have hm:2≤ m:=jp (by decide) s.hm
 obtain ⟨f,hp,c⟩:=s.child hs.2.2.1 hS.2.2.1 ix' iy' ev eV
 have gap:=jZ (zp0 n v) hs.1 hs.2.2.1 hS.1 hS.2.2.1
  (Ya eu eU ev eV)
 unfold rnK at c
 rw [f] at c gap
 have a:=lB c gap
 change Ac (9:Nat) n _ _=Ac (9:Nat) m _ _ at code
 rw [EU n 9 v r hn,EU m 9 V R hm] at code
 obtain ⟨e,g⟩:=Ga hs.2.2.1
 obtain ⟨h,j⟩:=Ga hS.2.2.1
 obtain ⟨k,l⟩:=Ga hs.2.1
 obtain ⟨p,q⟩:=Ga hS.2.1
 refine ⟨hp,?_⟩
 simp only [z0c,f,a,← LY n 9 (zp0 m V) v r hn e g k l,
  ← LY m 9 (zp0 m V) V R hm h j p q,WE code]
def xG.source {A D:Plane}{n m:Nat}{b B w q:Square}(s:xG A D n m b B)
  (hs:Start n (A8 w) (A8 q) (A8 b))
  (lo:5≤z0e n 9 (PX0 A n) w q b):
  ∃ W Q,OnBoard m (A8 W)∧OnBoard m (A8 Q)∧BT 9 B W=true∧
   A8 W=AS (A8 B) (DX0 w b)∧
   AG n 9 b q=AG m 9 B Q∧
   z0e n 9 (PX0 A n) w q b=z0e m 9 (PX0 D m) W Q B:=by
 have f:BT 9 b w=true:=by
  by_contra no
  simp [z0e,PX0,no,AH] at lo
 have j:=Pk w b
 obtain ⟨g,i⟩:=s.axes
 have h:=(Ej g i (Kz.mp f)).1.mp (by rw [← j];exact hs.1)
 let W:=B4 (AS (A8 B) (DX0 w b))
 have d:A8 W=AS (A8 B) (DX0 w b):=Dj h
 have e:DX0 w b=DX0 W B:=by
  simp only [A8,AS,DX0,Prod.mk.injEq] at d ⊢
  omega
 have hn:3≤n:=jp (by decide) s.hn
 have hm:3≤ m:=jp (by decide) s.hm
 obtain ⟨Q,k,eq⟩:=VF (c:=9) hn hm (by decide) g i hs.2.2.1 (e8 s.hm s.hF) hs.2.1
 rw [EU n 9 b q (by omega),EU m 9 B Q (by omega)] at eq
 have a:=WE eq
 refine ⟨W,Q,by rwa [d],k,?_,d,a,?_⟩
 ·rw [Kz,←e];exact Kz.mp f
 ·rw [z0e,z0e,lB s.here e,a]
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 OMA.Bq OMA.S_oeis_a225552
def P9 {n m c:Nat}{b B s:Square}
 (hn:3≤n)(hm:3≤ m)
 (e:BZ c n (A8 b).1=BZ c m (A8 B).1)
 (f:BZ c n (A8 b).2=BZ c m (A8 B).2)
 (a:s.x<2*c+3)(d:s.y<2*c+3):
 (z02 n c b).testBit (8*ix (2*c+3) s)=true↔
 (z02 m c B).testBit (8*ix (2*c+3) s)=true:=
 (KW n c b s hn a d).trans ((and_congr (Fd e _)
 (Fd f _)).trans (KW m c B s hm a d).symm)
private def ZR {n m c:Nat}{b B w W:Square}{d:Point}
  (hn:3≤n)(hm:3≤ m)
  (a:BZ c n (A8 b).1=BZ c m (A8 B).1)
  (f:BZ c n (A8 b).2=BZ c m (A8 B).2)
  (g:Bl c d)(h:A8 w=AS (A8 b) d)
  (i:A8 W=AS (A8 B) d):
  AG n c b w=AG m c B W:=by
 have e:=(Ej a f g).2
 rw [←h,←i,EU n c b w (by omega),EU m c B W (by omega)] at e
 have inj (p q:Square) (eq:DM c p=DM c q):p=q:=by
  cases p;cases q
  simp only [DM,Prod.mk.injEq,Square.mk.injEq] at*
  omega
 exact inj _ _ e
private def tM {R:Nat}{s t:Square}(a:s.y<R)(b:t.y<R)
  (e:ix R s=ix R t):s=t:=by
 have d (p:Square) (h:p.y<R):ix R p/R=p.x:=by
  rw [ix,Nat.mul_add_div (by omega),jl h,Nat.add_zero]
 have c:=(d s a).symm.trans ((congrArg (fun i=>i/R) e).trans (d t b))
 cases s;cases t
 simp only [ix,Square.mk.injEq] at*
 rw [c] at e
 omega
private def ZS {c:Nat}{B W:Square}{d:Point}
 (hr:BT c B W=true)(a:A8 W=AS (A8 B) d):
 Bl c d:=by
 simp only [BT,decide_eq_true_eq,max_lt_iff,A8,AS,Prod.mk.injEq] at*
 unfold Bl
 omega
def Um {n m c:Nat}{b B w W q U s:Square}{v:Point}
  (hn:3≤n)(hm:3≤ m)(hc:1≤ c)
  (j:BZ c n (A8 b).1=BZ c m (A8 B).1)
  (k:BZ c n (A8 b).2=BZ c m (A8 B).2)
  (M:W ∈ B8 m c B)(N:U ∈ B8 m c B)
  (J:A8 w=AS (A8 b) v)(C:A8 W=AS (A8 B) v)
  (K:OnBoard n (A8 q))
  (O:s.x<2*c+3)(D:s.y<2*c+3)(P:sep U B=true)
  (hf:(z02 m c B).testBit (8*ix (2*c+3) s)=true)
  (E:s≠AG m c B U)
  (F:Lz m c B W (ix (2*c+3) (AG n c b q)) U (ix (2*c+3) s)):
  ∃ (u r:Square) (d:Point),WMove n (A8 w) (A8 q) (A8 b) (A8 u) (A8 r)∧
   A8 u=AS (A8 b) d∧A8 U=AS (A8 B) d∧
   Bl c d∧Ac c n (A8 b) (A8 r)=DM c s:=by
 let R:=2*c+3
 let d:Point:=((U.x:Int)-B.x,(U.y:Int)-B.y)
 have l:A8 U=AS (A8 B) d:=by simp [A8,d,AS]
 obtain ⟨ux,uy,hr⟩:=F9 N
 have G:=ZS hr l
 have Q:OnBoard m (AS (A8 B) d):=by
  rw [←l]
  simp only [OnBoard,A8];omega
 have g:=(Ej j k G).1.mpr Q
 let u:=B4 (AS (A8 b) d)
 have A:A8 u=AS (A8 b) d:=Dj g
 rw [←A] at g
 have L:=ZS (F9 M).2.2 C
 have S:=ZR hn hm j k L J C
 have T:=ZR hn hm j k G A l
 have V:AG n c b b=AG m c B B:=
  ZR (d:=(0,0)) hn hm j k (by unfold Bl;dsimp;omega)
   (by simp [AS]) (by simp [AS])
 have eq:=And.intro J (And.intro C (And.intro A l))
 simp only [A8,AS,Prod.mk.injEq] at eq
 have X:BT c b w=true:=by
  simp only [BT,decide_eq_true_eq,max_lt_iff];unfold Bl at L;omega
 have H:sep u b=true:=by
  simp only [sep,j1,decide_eq_true_eq] at P ⊢
  omega
 have p:Lz n c b w (ix R (AG n c b q)) u (ix R s):=by
  rcases F with ⟨e,t,ht,tx,ty⟩|⟨h,zAg⟩
  ·exact .inl ⟨e,t,ht,by omega,by omega⟩
  ·refine .inr ⟨?_,?_⟩
   ·rw [h] at eq
    have Y:u.x=w.x∧u.y=w.y:=by omega
    exact (show ∀ a z:Square,a.x=z.x∧a.y=z.y→a=z by
     rintro ⟨a,b⟩ ⟨z,t⟩ hh;simp only [Square.mk.injEq];exact hh) _ _ Y
   ·simp only [K4,Qv,S,V]
    exact zAg
 have i (z:Square) (_:z.x<R) (zy:z.y<R) (e:ix R z=ix R s):
   (z02 n c b).testBit (8*ix R s)=true∧z≠AG n c b u:=by
  rw [tM zy D e,T]
  exact ⟨(P9 hn hm j k O D).mpr hf,E⟩
 simp only [OnBoard,A8] at g K
 obtain ⟨t,_,ty,Z,r,zQ,ec⟩:=
  aR hn (by omega) (by omega) X (by omega) (by omega) H i p
 rw [tM ty D Z] at ec
 have f:OnBoard n r:=by
  rcases zQ with ⟨e,_⟩|⟨_,f,_⟩
  ·rw [e];exact K
  ·exact f
 exact ⟨u,B4 r,d,by rwa [Dj f],A,l,G,by rwa [Dj f]⟩
end Bn.AY
namespace Bn.AY
open Bn.Aw Bn.D9 OMA.Bq
def Yl {c:Nat}{b B w W:Square}{d:Point}
 (a:A8 w=AS (A8 b) d)(e:A8 W=AS (A8 B) d)
 (h:BT c B W=true):BT c b w=true:=by
 simp only [BT,decide_eq_true_eq,max_lt_iff,A8,AS,Prod.mk.injEq] at*
 omega
def Vv {n m c p:Nat}{b B w W s:Square}{d:Point}
 (_hx:BZ c n (A8 b).1=BZ c m (A8 B).1)
 (e:BZ c n (A8 b).2=BZ c m (A8 B).2)
 (f:A8 w=AS (A8 b) d)(g:A8 W=AS (A8 B) d)
 (h:O4 c W B s p):O4 c w b s p:=by
 obtain ⟨i,j,k,a⟩:=h
 have y:=congrArg ku e
 simp only [BZ,A8,AS,Prod.mk.injEq] at f g y
 refine ⟨by omega,by omega,by omega,?_⟩
 dsimp only
 rw [show w.y=W.y by omega,show w.x-b.x=W.x-B.x by omega]
 exact a
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.Bq OMA.S_oeis_a225552
private def tQ {n:Nat}{w q b u r:Point}(a:Start n w q b)
 (hm:WMove n w q b u r):OnBoard n u∧OnBoard n r∧r≠u:=by
 rcases hm with ⟨rfl,h,_,ne,_⟩|⟨rfl,h,ne,_⟩
 ·exact ⟨h,a.2.1,Ne.symm ne⟩
 ·exact ⟨a.1,h,ne⟩
private def pC {a b x y p q:Nat}
 (d:(a:Int)-b=(x:Int)-y)(h:x+q≤y+(p-1))(hp:5≤p):
 a+q<b+p:=by omega
private def nU {n:Nat}{w q b:Square}{A:Plane}
  (hn:25≤n)(hf:FI n b)(atlas:z04 A)
  (H:Start n (A8 w) (A8 q) (A8 b)):
  let p:=z0e n 9 (PX0 A n) w q b
  5≤p→p≤118→
  (∀ u r v:Square,Start n (A8 u) (A8 r) (A8 v)→
   let a:=z0c n 9 (PX0 A n) u r v
   5≤a→a≤118→B3 n v+a<B3 n b+p→
   Win n (B3 n v+a-48) (A8 u) (A8 r) (A8 v))→
  Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
 intro p lo hi ih
 obtain ⟨m,B,D,h,g,T,hg,c,check⟩:=atlas n b hn hf
 obtain ⟨W,Q,hW,hQ,hw,U,eq,ep⟩:=h.source H lo
 have C:=check W Q hW hQ hw
 dsimp only at C
 rw [←ep] at C
 obtain ⟨k,hk,rfl,z⟩:=C lo hi
 have X:=jb hk
 rw [Dw,←eq] at z
 have sx:(AG n 9 b q).x<2*9+3:=Ak _ _ _ _
 have sy:(AG n 9 b q).y<2*9+3:=Ak _ _ _ _
 obtain ⟨J,S⟩:=h.axes
 have Y:=Pk w b
 rcases z with ⟨_,paid⟩ | term
 ·have f:3≤n:=by omega
  have hm:3≤ m:=jp (by decide) h.hm
  obtain ⟨qx,qy⟩:=Ga H.2.1
  have L:=(P9 f hm J S sx sy).mp
   (P8 n 9 b q f qx qy)
  obtain ⟨K,Z⟩:=NV m 9 B c
  obtain ⟨l,j,hl,hj,sep,M,hop⟩:=
   (hg _ K).2 k _ p hk (BK sx sy) hi L paid
  obtain ⟨x,y,ax,ay,rfl⟩:=F6 hj
  obtain ⟨N,nw⟩:=Z _ hl sep ⟨x,y⟩ ax ay (Nat.lt_of_succ_le (jp M hi))
  have lu:=jb hl
  obtain ⟨u,r,d,O,eu,eU,hd,er⟩:=Um (s:=⟨x,y⟩) f hm (by decide) J S X lu
   Y U H.2.1 ax ay sep N nw hop
  obtain ⟨hu,hr,ne⟩:=tQ H O
  obtain ⟨ns,E⟩:=WA (t:=p-1) f hm (by decide) J S H.2.2.1
   (e8 h.hm h.hF) hu hr ne hl (F9 lu).2.2 eu eU hd er c
   (by omega) (Nat.le_sub_one_of_lt M)
  have play (x:Point) (hmv:BMove n (A8 u) (A8 r) (A8 b) x):
    x≠A8 r∧48<B3 n b+p∧Win n (B3 n b+p-49) (A8 u) (A8 r) x:=by
   obtain ⟨P,start,i,V,R,ix',iy',ex,eV,F,code,low,high,le⟩:=E x hmv
   let v:=B4 x
   have K:A8 v=x:=Dj hmv.1
   have sv:Start n (A8 u) (A8 r) (A8 v):=by rwa [K]
   obtain ⟨delta,G⟩:=h.lZ sv F ix' iy' eu eU (K.trans ex) eV
    (by rwa [K])
   have e:=G
   have drop:B3 n v+z0c m 9 (PX0 D m) (B8 m 9 B)[l] R V<B3 n b+p:=
    pC delta le lo
   have win:=ih u r v sv (by rwa [e]) (by rwa [e]) (by rwa [e])
   rw [K,e] at win
   refine ⟨P,?_,UG (by omega) win⟩
   by_contra bad
   rw [show B3 n v+z0c m 9 (PX0 D m) (B8 m 9 B)[l] R V-48=0
    by omega] at win
   exact win
  have pos:48<B3 n b+p:=by
   rcases ns with ⟨_,enough⟩ | ⟨x,J⟩
   ·have:=h.clock
    omega
   ·exact (play x J).2.1
  rw [show B3 n b+p-48=B3 n b+p-49+1 by omega]
  exact ⟨_,_,O,ns.imp_left And.left,fun x hm=>⟨(play x hm).1,(play x hm).2.2⟩⟩
 ·exact bT hn (by decide) (by decide) hf (Yl Y U hw) H.2.1
   (Vv J S Y U term)
def z04.win {A:Plane}(atlas:z04 A){n:Nat}(hn:25≤n)
  {w q b:Square}(hs:Start n (A8 w) (A8 q) (A8 b)):
  let p:=z0c n 9 (PX0 A n) w q b
  5≤p→p≤118→Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
 have c (t:Nat) (w q b:Square) (s:Start n (A8 w) (A8 q) (A8 b)):
   let p:=z0c n 9 (PX0 A n) w q b
   5≤p→p≤118→B3 n b+p≤t→
   Win n (B3 n b+p-48) (A8 w) (A8 q) (A8 b):=by
  induction t generalizing w q b with
  | zero=>intro p lo hi h;omega
  | succ t ih=>
   intro p lo hi e
   obtain ⟨f,i⟩:=Rr (zp0 n b) s.1 s.2.1 s.2.2.1
   have j:=M5 n (zp0 n b) b s.2.2.1
   apply (i _).mp
   rw [← j]
   apply nU hn (I7 n b) atlas (f.mpr s) lo hi
   intro a r u k v g d l
   change B3 n u+v<B3 n (AO n (zp0 n b) b)+p at l
   exact ih a r u k g d (by omega)
 exact fun lo hi=>c _ w q b hs lo hi (jn _)
def z04.remainder {A:Plane}(atlas:z04 A){n s:Nat}
  (hn:25≤n){w q b:Point}(hs:Start n w q b):
  let p:=z0c n 9 (PX0 A n) (B4 w) (B4 q) (B4 b)
  5≤p→p≤118→(p:Int)-48≤ z07 n s (B4 b)→
  Win n (2*n-3+(n+1)/2-n/6-s) w q b:=by
 intro p lo hi pay
 have a:Start n (A8 (B4 w)) (A8 (B4 q)) (A8 (B4 b)):=by
  rwa [Dj hs.1,Dj hs.2.1,Dj hs.2.2.1]
 have win:=UG (z0v hn a.2.2.1 pay) (atlas.win hn a lo hi)
 rwa [Dj hs.1,Dj hs.2.1,Dj hs.2.2.1] at win
end Bn.AY
namespace Bn.AY
open OMA.S_oeis_a225552 OMA.BH
def F7 (A:Plane)(n s:ℕ)(w q b:Point):Prop:=
 let p:=z0c n 9 (PX0 A n) (B4 w) (B4 q) (B4 b)
 5≤p∧p≤118∧(p:Int)-48≤ z07 n s (B4 b)
def z04.R8 {A:Plane}(atlas:z04 A)
 {n s:ℕ}{w q b:Point}(hn:25≤n)(hs:Start n w q b)
 (hi:F7 A n s w q b):Win n (z08 n-s) w q b:=
 atlas.remainder hn hs hi.1 hi.2.1 hi.2.2
def WC {A:Plane}(atlas:z04 A)
  (d:∀ n:ℕ,25≤n→ ∀ a s l p w q b,
   SX0 n (((n-1)/2:ℕ):ℤ) a s l p w q b→
   Start n w q b→ ¬ WX0 (((n-1)/2:ℕ):ℤ) w b→
   F7 A n s w q b)
  (c:∀ n:ℕ,25≤n→ ∀ a s₀ l p₀ u r b₀,
   SX0 n (((n-1)/2:ℕ):ℤ) a s₀ l p₀ u r b₀→
   (((n-1)/2:ℕ):ℤ)-1≤ u.1→(((n-1)/2:ℕ):ℤ)-1≤ u.2→Far 7 u b₀→
   ∀ s p j w q b,CX0 n u r b₀ s p j w q b→
   Start n w q b→ ¬ Far 7 w b→F7 A n (s₀+s) w q b):
  ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
   ∀ k,Win n k w q b→Win n (2*n-3+(n+1)/2-n/6) w q b:=by
 intro n hn w q b f k g
 refine z0n ?_ ?_ n hn w q b f ⟨k,g⟩
 ·intro n hn a s l p w q b h f e
  exact atlas.R8 hn f (d n hn a s l p w q b h f e)
 ·intro n hn a s₀ l p₀ u r b₀ h i m far s p j w q b t f e
  exact atlas.R8 hn f
   (c n hn a s₀ l p₀ u r b₀ h i m far s p j w q b t f e)
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw Bn.D9 Bn.DX
open OMA.B7 OMA.S_oeis_a225552 OMA.BH OMA.Bq
def E9 (A:Plane)(e b g r p q a z:Int):Nat:=
 AH (A (key 9 7 10 (e+b+g) r (e+b) e) (p,q))
 (21*(a+10).toNat+(z+10).toNat)
def yF {A:Plane}{n:Nat}{W Q B:Square}
 (hn:2≤n)(a:BT 9 B W=true):
 E9 A (B.y:Int) ((B.x:Int)-B.y) ((((n-1)/2:ℕ):Int)-B.x) ((n-1)%2:ℕ)
  ((W.x:Int)-B.x) ((W.y:Int)-B.y)
  (encode 9 n B.x Q.x) (encode 9 n B.y Q.y)=
  z0e n 9 (PX0 A n) W Q B:=by
 have k:(B.x:Int)+((((n-1)/2:ℕ):Int)-B.x)=(((n-1)/2:ℕ):Int):=by omega
 have x:(B.y:Int)+((B.x:Int)-B.y)=B.x:=by omega
 have b:=DJ n 9 B.x Q.x hn
 have c:=DJ n 9 B.y Q.y hn
 change (B6 n 9 B.x Q.x:ℤ)=encode 9 n B.x Q.x+9+1 at b
 change (B6 n 9 B.y Q.y:ℤ)=encode 9 n B.y Q.y+9+1 at c
 have d:(encode 9 n B.x Q.x+10).toNat=B6 n 9 B.x Q.x:=by omega
 have e:(encode 9 n B.y Q.y+10).toNat=B6 n 9 B.y Q.y:=by omega
 simp only [E9,x,k,d,e,z0e,PX0,a,if_true,Dp,
 DX0,AG,ix] <;> rfl
def OE {n:Nat}{w b:Int×Int}
 (d:OnBoard n w)(e:OnBoard n b)(near:¬ Far 7 w b)(f:Frame):
 BT 9 (AO n f (B4 b)) (AO n f (B4 w))=true:=by
 rw [Kz]
 rw [←Dj d,←Dj e] at near
 have a:=d
 have c:=e
 rw [←Dj d] at a
 rw [←Dj e] at c
 unfold Far at near
 simp only [OnBoard,A8] at a c near
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;>
 simp [Bl,DX0,AO,z0g] <;> omega
def KO {A:Plane}{n s:ℕ}{w q b:Int×Int}
 (hn:2≤n)
 (h:let B:=rnK n (B4 b)
   let W:=AO n (zp0 n (B4 b)) (B4 w)
   let Q:=AO n (zp0 n (B4 b)) (B4 q)
   let e:Int:=B.y
   let x:Int:=B.x
   let g:=(((n-1)/2:ℕ):Int)-x
   let r:Int:=((n-1)%2:ℕ)
   let p:=E9 A e (x-e) g r ((W.x:Int)-x) ((W.y:Int)-e)
    (encode 9 n B.x Q.x) (encode 9 n B.y Q.y)
   BT 9 B W=true∧5≤p∧p≤118∧(p:Int)-48≤ z03 e (x-e) g r s):
 F7 A n s w q b:=by
 let B:=rnK n (B4 b)
 let W:=AO n (zp0 n (B4 b)) (B4 w)
 let Q:=AO n (zp0 n (B4 b)) (B4 q)
 obtain ⟨a,lo,hi,pay⟩:=h
 have eq:=yF (A:=A) (W:=W) (Q:=Q) (B:=B) hn a
 change F7 A n s w q b
 unfold F7
 rw [WX]
 dsimp only
 change 5≤z0e n 9 (PX0 A n) W Q B∧
 z0e n 9 (PX0 A n) W Q B≤118∧
 (z0e n 9 (PX0 A n) W Q B:Int)-48≤ z07 n s (B4 b)
 rw [←eq]
 exact ⟨lo,hi,pay⟩
end Bn.AY
namespace OMA.B7
open Bn.D9 Bn.AY OMA.Bq
def Dk (e b g r p q a z:Int):Prop:=
 let B:Point:=(e+b,e)
 let n:=2*(e+b+g)+r+1
 let W:=AS B (p,q)
 (0≤W.1∧W.1<n)∧(0≤W.2∧W.2<n)∧
 Da 9 n B.1 a∧Da 9 n B.2 z∧
 JZ (Ac 9 n B W) (a,z) (Ac 9 n B B)=true
private theorem rim9 {e b g r:Int}(hk:12≤ e+b+g)(hr:0≤ r)(hb:0≤ b)(hg:0≤ g):
 (9:Int)+2≤2*(e+b+g)+r+1-1-(e+b)∧
 (9:Int)+2≤2*(e+b+g)+r+1-1-e:=by omega
def Cut.nI {e b g E B J r:Int}(h:Cut e b g E B J)
 (hk:12≤e+b+g)(hr:0≤ r):
 BZ 9 (2*(e+b+g)+r+1) (e+b)=BZ 9 (2*(E+B+J)+r+1) (E+B)∧
 BZ 9 (2*(e+b+g)+r+1) e=BZ 9 (2*(E+B+J)+r+1) E:=by
 obtain ⟨i,j,-,-,-,-⟩:=h.key (a:=10) (c:=11) (m:=7) (by decide) (by decide) (by decide)
 have d:=rim9 hk hr (le_trans h.db.1 h.db.2.1) (le_trans h.dg.1 h.dg.2.1)
 have f:=rim9 h.zR.1 hr h.db.1 h.dg.1
 exact ⟨GZ d.1 f.1 ((min_comm _ _).trans (j.symm.trans (min_comm _ _))),
  GZ d.2 f.2 ((min_comm _ _).trans (i.symm.trans (min_comm _ _)))⟩
def Cut.YC {e b g E B J r p q a z:Int}(h:Cut e b g E B J)
 (hk:12≤e+b+g)(hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6):
 Dk e b g r p q a z↔Dk E B J r p q a z:=by
 obtain ⟨d,f⟩:=h.nI hk hr
 obtain ⟨i,l⟩:=Ih (e:=p) d (by omega) (by omega)
 obtain ⟨j,m⟩:=Ih (e:=q) f (by omega) (by omega)
 obtain ⟨_,k⟩:=Ih (e:=0) d (by omega) (by omega)
 obtain ⟨_,c⟩:=Ih (e:=0) f (by omega) (by omega)
 simp only [Int.add_zero] at k c
 unfold Dk
 dsimp only [AS,Ac]
 rw [i,j,Fd d a,Fd f z,l,m,k,c]
def Cut.yF {e b g E B J r p q a z:Int}{A:Plane}(h:Cut e b g E B J):
  E9 A e b g r p q a z=E9 A E B J r p q a z:=by
 obtain ⟨d,f,i,j,k,l⟩:=h.key (a:=10) (c:=11) (m:=7)
  (by decide) (by decide) (by decide)
 have K:Bn.DX.key 9 7 10 (e+b+g) r (e+b) e=Bn.DX.key 9 7 10 (E+B+J) r (E+B) E:=by
  unfold Bn.DX.key
  simp only [show e+b+g-(e+b)=g by omega,show E+B+J-(E+B)=J by omega,
   show e+b+g-e=b+g by omega,show E+B+J-E=B+J by omega,
   show e+b-e=b by omega,show E+B-E=B by omega]
  have n:min 11 (e+b)=min 11 (E+B):=
   (Int.min_comm _ _).trans (f.symm.trans (Int.min_comm _ _))
  have s:min 11 e=min 11 E:=
   (Int.min_comm _ _).trans (d.symm.trans (Int.min_comm _ _))
  have t:min 7 g=min 7 J:=
   (Int.min_comm _ _).trans (j.symm.trans (Int.min_comm _ _))
  have u:min 7 (b+g)=min 7 (B+J):=
   (Int.min_comm _ _).trans (i.symm.trans (Int.min_comm _ _))
  have v:min 10 b=min 10 B:=
   (Int.min_comm _ _).trans (k.symm.trans (Int.min_comm _ _))
  show (r,min 11 (e+b),min 11 e,min 7 g,min 7 (b+g),min 10 b,e%3)=
   (r,min 11 (E+B),min 11 E,min 7 J,min 7 (B+J),min 10 B,E%3)
  rw [n,s,t,u,v,l]
 unfold E9
 rw [K]
end OMA.B7
namespace Bn.Aw
open Bn.AY Bn.DE Bn.D9
open OMA.S_oeis_a225552 OMA.Bq OMA.B7
def GF (n:Nat)(b w:Square):Nat:=
 z02 n 9 b &&& FZ 21 (AG n 9 b w) (AG n 9 b b) &&&
 (z01 21 ^^^ OM n 9 b w)
def TV (n:Nat)(b w:Square):
 Aa 441 (GF n b w):=
 Ea (Ea (GW n 9 b) _) _
private def YH {q s:Square}(a:q.y<21)(b:s.y<21)(h:q≠s):
  (bit 21 s).testBit (8*ix 21 q)=false:=by
 have ne:8*ix 21 s≠8*ix 21 q:=by
  intro eq
  apply h
  have c:q.x=s.x∧q.y=s.y:=by unfold ix at eq;omega
  cases q;cases s;simp_all
 unfold bit
 rw [show AN=8 by decide,jqa,ka,
  Nat.testBit_two_pow,decide_eq_false_iff_not]
 exact ne
def TU {n:Nat}{b w q:Square}
  (hn:3≤n)(f:q.x<21)(a:q.y<21)
  (fx:Da 9 n b.x (DM 9 q).1)
  (fy:Da 9 n b.y (DM 9 q).2)
  (g:q≠AG n 9 b w)(l:q≠AG n 9 b b)
  (m:¬ Attacked (A8 (AG n 9 b w)) (A8 q) (A8 (AG n 9 b b))):
  AH (GF n b w) (ix 21 q)=1:=by
 have j:ix 21 q<441:=BK f a
 have i:=Ak n 9 b.y w.y
 have p:=Ak n 9 b.x w.x
 have k:=Ak n 9 b.y b.y
 have c:(z01 21).testBit (8*ix 21 q)=true:=
  (Eb (by decide:0<AN)).mpr ⟨ix 21 q,j,jqc AN _⟩
 have d:=YH a i g
 have e:=YH a k l
 have hall:(OM n 9 b w).testBit (8*ix 21 q)=false:=by
  change (attack 21 (AG n 9 b w) (AG n 9 b b)).testBit (8*ix 21 q)=false
  cases h:(attack 21 (AG n 9 b w) (AG n 9 b b)).testBit (8*ix 21 q)
  ·rfl
  ·exact j2 (m ((Z6 _ _ _ p i k f a g).mp h))
 have hf:=(KW n 9 b q hn f a).mpr ⟨fx,fy⟩
 change (z02 n 9 b).testBit (8*ix 21 q)=true at hf
 rw [←Bc (TV n b w) j]
 simp only [GF,FZ,kh,Nat.testBit_xor,kl]
 rw [hf,c,d,e,hall]
 rfl
def Zm (P:Ds)(k:GI)(d:Int×Int):
  Ao 441 (Dd P k d):=by
 unfold Dd
 split
 ·rename_i near
  refine ⟨PW _ _ _,?_⟩
  intro i hi
  rw [Ku _ _ hi]
  apply (LH (P k)).1.2
  have b:(d.1+8).toNat<17:=by
   have a:d.1.natAbs<9:=ju (Nat.le_max_left _ _) near
   omega
  have c:(d.2+8).toNat<17:=by
   have a:d.2.natAbs<9:=ju (Nat.le_max_right _ _) near
   omega
  unfold BL
  omega
 ·exact ⟨ke (by decide),by simp [AH]⟩
end Bn.Aw
namespace OMA.B7
def x6 (e b g:Int):Prop:=
 0≤e∧0≤b∧0≤g∧e≤14∧
 b≤ max 14 (20-g)∧g≤ max 7 (20-b)∧12≤e+b+g
def x6.bounds {e b g:Int}(h:x6 e b g):
 b+g≤21∧e+b+g≤35:=by
 unfold x6 at h
 omega
def x6.fixed {e b g:Int}(h:x6 e b g):
 depth e=e∧zp5 b g=b∧margin (zp5 b g) g=g:=by
 unfold x6 at h
 unfold depth zp5 margin
 split <;> omega
def z0q {e b g:Int}(a:0≤e)(c:0≤b)
 (d:0≤g)(f:12≤e+b+g):
 x6 (depth e) (zp5 b g) (margin (zp5 b g) g):=by
 have h:=trim a c d f
 have E:=h.de
 have B:=h.db
 have J:=h.dg
 have i:=h.zR
 have j:=h.small
 unfold x6
 exact ⟨E.1,B.1,J.1,j,by unfold zp5 margin;omega,
 by unfold margin;omega,i.1⟩
def E5:List (Nat×Nat×Nat):=
 (jqd 15).flatMap fun e=>(jqd 22).flatMap fun b=>
 ((jqd (22-b)).filter fun g=>
  decide (b≤ max 14 (20-g)∧g≤ max 7 (20-b)∧12≤e+b+g)).map
  fun g=>(e,b,g)
def LV {e b g:Int}(h:x6 e b g):
 (e.toNat,b.toNat,g.toNat) ∈ E5:=by
 have f:=h.bounds
 have i:=h.1
 have j:=h.2.1
 have k:=h.2.2.1
 have a:e.toNat<15:=by have ee:=h.2.2.2.1;omega
 have c:b.toNat<22:=by omega
 have d:g.toNat<22-b.toNat:=by omega
 unfold E5
 refine List.mem_flatMap.mpr ⟨e.toNat,List.mem_range.mpr a,?_⟩
 refine List.mem_flatMap.mpr ⟨b.toNat,List.mem_range.mpr c,?_⟩
 apply List.mem_map.mpr
 refine ⟨g.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr d,?_⟩,rfl⟩
 simp only [decide_eq_true_eq]
 have l:=h.2.2.2.2.1
 have m:=h.2.2.2.2.2.1
 have n:=h.2.2.2.2.2.2
 omega
def Ec:List (Int×Int):=
 (jqd 13).flatMap fun (p:Nat)=>
 ((jqd 13).filter fun (q:Nat)=>
  decide (2≤ max ((p:Int)-6).natAbs ((q:Int)-6).natAbs)).map
  fun (q:Nat)=>((p:Int)-6,(q:Int)-6)
def Lq {p q:Int}
 (hp:-6≤p∧p≤6)(e:-6≤q∧q≤6)
 (d:2≤ max p.natAbs q.natAbs):(p,q) ∈ Ec:=by
 let a:=(p+6).toNat
 let b:=(q+6).toNat
 have c:(a:Int)-6=p:=by dsimp [a];omega
 have eq:(b:Int)-6=q:=by dsimp [b];omega
 unfold Ec
 refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by dsimp [a];omega),?_⟩
 apply List.mem_map.mpr
 refine ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [b];omega),?_⟩,
 kt c eq⟩
 simp only [decide_eq_true_eq,c,eq]
 exact d
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.Aw Bn.D9
open OMA.S_oeis_a225552 OMA.Bq
private def Yb (w z b:Point):
 Attacked (w.1+10,w.2+10) (z.1+10,z.2+10) (b.1+10,b.2+10)↔Attacked w z b:=by
 rw [DA,DA]
 dsimp only
 omega
private def QS (n:Nat)(b w:Square)(hn:2≤n):
  let z:=Ac 9 n (A8 b) (A8 w)
  A8 (AG n 9 b w)=(z.1+10,z.2+10):=by
 dsimp [A8,Ac,AG]
 apply kt
 ·have a:=DJ n 9 b.x w.x hn
  change (B6 n 9 b.x w.x:Int)=encode 9 n b.x w.x+9+1 at a
  omega
 ·have c:=DJ n 9 b.y w.y hn
  change (B6 n 9 b.y w.y:Int)=encode 9 n b.y w.y+9+1 at c
  omega
def Jb (e b g r:Int):Nat:=(2*(e+b+g)+r+1).toNat
def Gm (e b:Int):Square:=⟨(e+b).toNat,e.toNat⟩
def Jw (e b p q:Int):Square:=⟨(e+b+p).toNat,(e+q).toNat⟩
def Dm (a z:Int):Square:=⟨(a+10).toNat,(z+10).toNat⟩
def Ml {e b g r p q a z:Int}
  (A:0≤e)(C:0≤b)(D:12≤e+b+g)(hr:0≤ r)
  (E:-10≤a∧a≤10)(F:-10≤z∧z≤10)
  (legal:Dk e b g r p q a z):
  AH (GF (Jb e b g r) (Gm e b) (Jw e b p q))
   (ix 21 (Dm a z))=1:=by
 let n:=Jb e b g r
 let B:=Gm e b
 let W:=Jw e b p q
 let Q:=Dm a z
 have k:(n:Int)=2*(e+b+g)+r+1:=by dsimp [n,Jb];omega
 have hn:3≤n:=by omega
 have l:A8 B=(e+b,e):=by dsimp [B,Gm,A8];apply kt <;> omega
 obtain ⟨hx,hy,fx,fy,legal⟩:=legal
 have m:0≤e+b+p:=hx.1
 have s:0≤e+q:=hy.1
 have t:A8 W=AS (e+b,e) (p,q):=by
  dsimp [W,Jw,A8,AS]
  apply kt <;> omega
 have eq:A8 Q=(a+10,z+10):=by
  dsimp [Q,Dm,A8];apply kt <;> omega
 have i:DM 9 Q=(a,z):=by
  dsimp [Q,Dm,DM];apply kt <;> omega
 have u:(B.x:Int)=e+b:=congrArg ku l
 have v:(B.y:Int)=e:=congrArg kv l
 have d:=QS n B W (by omega)
 have f:=QS n B B (by omega)
 rw [l,t,k] at d
 rw [l,k] at f
 let w:=Ac 9 (2*(e+b+g)+r+1) (e+b,e) (AS (e+b,e) (p,q))
 let bc:=Ac 9 (2*(e+b+g)+r+1) (e+b,e) (e+b,e)
 change JZ w (a,z) bc=true at legal
 simp only [JZ,jqb,decide_eq_true_eq] at legal
 refine TU hn (by dsimp [Q,Dm];omega) (by dsimp [Q,Dm];omega)
  (by rw [i,k,u];exact fx) (by rw [i,k,v];exact fy) ?_ ?_ ?_
 ·intro h
  apply legal.1.1
  have h':=congrArg A8 h
  rw [eq,d] at h'
  change (a+10,z+10)=(w.1+10,w.2+10) at h'
  apply kt
  ·have hx:=congrArg ku h';dsimp at hx;omega
  ·have hy:=congrArg kv h';dsimp at hy;omega
 ·intro h
  apply legal.1.2
  have h':=congrArg A8 h
  rw [eq,f] at h'
  change (a+10,z+10)=(bc.1+10,bc.2+10) at h'
  apply kt
  ·have hx:=congrArg ku h';dsimp at hx;omega
  ·have hy:=congrArg kv h';dsimp at hy;omega
 ·intro j
  rw [d,eq,f] at j
  have c:Attacked w (a,z) bc:=(Yb _ _ _).mp j
  have flag:=QJ.mpr c
  simp [flag] at legal
end OMA.B7
namespace OMA.B7
def z0f (g p q d:Int):Prop:=
 6≤g∧p≤0∧q≤0∧(4≤d∨(p=-3∧q=-3))
variable {e b g E B J r d t st ch j δ η p q f:Int} {z00:Prop}
def Cut.forward (h:Cut e b g E B J):
 z0f J p q d↔z0f g p q d:=by
 have c:=h.dg
 have a:6≤J↔6≤g:=by omega
 unfold z0f
 rw [a]
def Wt {k u y x w:Int}(a:u≤k)
 (hf:(y≤k∧x=y∧w=u-y)∨(k<y∧w=y-u)):
 (x≤k-6∧w≤0↔y≤k-6∧u≤y)∧
 (x≤k-6→w≤0→w=u-y):=by
 omega
end OMA.B7
namespace OMA.B7
open Bn.D9
variable {e b g E B J r d p q u z k:Int}
def zp6 (e b g r:Int):Prop:=
 b+g≤2∧(2*(e+b+g)+r+1) % 6=0
def Cut.central (h:Cut e b g E B J):
 zp6 E B J r↔zp6 e b g r:=by
 have a:=h.de
 have c:=h.db
 have d:=h.dg
 have f:=h.long
 unfold zp6
 omega
def Cut.bF (h:Cut e b g E B J)(hc:zp6 e b g r):
 B=b∧J=g∧(E+B+J)=e+b+g-(e-E):=by
 have a:=h.long
 have c:=h.db
 have d:=h.dg
 unfold zp6 at hc
 omega
def Cut.late (h:Cut e b g E B J):
 (5≤d∨5≤J)↔(5≤d∨5≤g):=by
 have a:=h.dg
 omega
def SM (k m a:Int):Prop:=
 a=10∨a=9∨(a≠-10∧k+7≤ m+a)
def qE {m:Int}(a:12≤k)(b:k+7≤z):
 SM k m (encode 9 (2*k+r+1) m z):=by
 unfold SM encode clip
 repeat' first | split | omega
end OMA.B7
namespace OMA.B7
inductive yI
 | all
 | anchored
 | upper
 | diagonal
 deriving DecidableEq
structure vY where
 xW:yI
 spent:Int
def Fp (e b g r p q d:Int):Nat→Prop
 | 0=> ¬ z0f g p q d∧d≤6
 | 1=> ¬ z0f g p q d∧d≤6∧(5≤d∨5≤g)
 | 2=> ¬ z0f g p q d∧d≤6∧(5≤d∨5≤g)∧
  vV e b g r q p=vP e b g r q p+1
 | 3=> ¬ z0f g p q d∧d≤6∧(5≤d∨5≤g)∧
  0< r∧e≤vP e b g r q p+2-(e+b+g+r)+9
 | 4=> ¬ z0f g p q d∧d≤6∧5≤d∧
  vV e b g r q p=vP e b g r q p+1∧
  3≤p∧3≤q∧4≤g
 | _=>False
def Bm (e b g r p q:Int)(i:Nat):vY:=
 let u:=vP e b g r q p
 match i with
 | 0=>⟨.all,u⟩
 | 1=>⟨if b+g≤2∧(2*(e+b+g)+r+1) % 6=0 then .upper else .anchored,u+1⟩
 | 2=>⟨if b+g≤2∧(2*(e+b+g)+r+1) % 6=0 then .diagonal else .all,u+1⟩
 | _=>⟨.anchored,u+2⟩
def FH (e b g r p q d:Int)(i:Nat):Bool:=
 let c:=!(decide (6≤g∧p≤0∧q≤0∧(4≤d∨(p=-3∧q=-3)))) && decide (d≤6)
 let a:=c && decide (5≤d∨5≤g)
 let f:=decide (vV e b g r q p=vP e b g r q p+1)
 match i with
 | 0=>c
 | 1=>a
 | 2=>a && f
 | 3=>a && decide (0< r∧e≤vP e b g r q p+2-(e+b+g+r)+9)
 | 4=>c && f && decide (5≤d∧3≤p∧3≤q∧4≤g)
 | _=>false
def Nc (e b g r p q d:Int)(i:Nat):
 FH e b g r p q d i=true↔Fp e b g r p q d i:=by
 match i with
 | 0=>simp [FH,Fp,z0f] <;> omega
 | 1=>simp [FH,Fp,z0f] <;> omega
 | 2=>simp [FH,Fp,z0f,and_assoc] <;> omega
 | 3=>simp [FH,Fp,z0f,and_assoc] <;> omega
 | 4=>simp [FH,Fp,z0f] <;> omega
 | i+5=>simp [FH,Fp]
def Mw (e b g r p q d:Int):List vY:=
 (jqd 5).filterMap fun i=>
 if FH e b g r p q d i then some (Bm e b g r p q i) else none
def Uk {e b g r p q d:Int}{i:Nat}
 (h:Fp e b g r p q d i)(a:i<5):
 Bm e b g r p q i ∈ Mw e b g r p q d:=by
 unfold Mw
 refine List.mem_filterMap.mpr ⟨i,List.mem_range.mpr a,?_⟩
 simp [(Nc e b g r p q d i).mpr h]
def EW (r L p d s ch j:Int):Prop:=
 ∃ δ:Int,-1≤ δ∧δ≤ r+1∧
 -(s-ch)≤L+δ-p∧L+δ-p≤ s-ch∧
 (p=d→s≤L+δ-p+ch+j)
def LW (r L p:Int):Int:=
 max 0 (max (p-L-r-1) (L-p-1))
def Ow {r L p d s ch j:Int}
  (hr:0≤ r)(c:0≤j):
  EW r L p d s ch j↔
   LW r L p+ch≤ s∧(p=d→s≤L+r+1-d+ch+j):=by
 unfold EW LW
 constructor
 ·rintro ⟨δ,hl,hh,lo,hi,adv⟩
  exact ⟨by omega,fun e=>by have h:=adv e;omega⟩
 ·rintro ⟨lo,hi⟩
  let v:=min (r+1) (s-ch-L+p)
  have a:-1≤v∧v≤ r+1∧-(s-ch)≤L+v-p∧L+v-p≤ s-ch:=by
   dsimp [v]
   omega
  refine ⟨v,a.1,a.2.1,a.2.2.1,a.2.2.2,?_⟩
  intro e
  have b:=hi e
  dsimp [v]
  omega
def QE (r x g p q ch j:Int):Int:=
 max (max (LW r g p) (LW r x q)+ch)
 (if 0<j∧0< ch then 7 else 1)
def K9 (r x g p q d ch j:Int):Int:=
 let top:=x+r+4-d
 min (if p=d then g+r+1-d+ch+j else top)
 (min top (if q=d then x+r+1-d+ch+j else top))
def Fh (e k r st ch:Int):Int:=
 1+(st+ch-1)*(k+r-1)+e-2-(if 0< r∧0< st then 7 else 0)
def jM {e b g r d p q s st ch j:Int}
  (hr:0≤ r)(u:0≤j)(w:1≤ s)
  (c:EW r g p d s ch j)
  (a:EW r (b+g) q d s ch j)
  (cap:s≤b+g+r+4-d)
  (f:0<j→0< ch→7≤ s)
  (v:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+s):
  let top:=K9 r (b+g) g p q d ch j
  s≤top∧QE r (b+g) g p q ch j≤top∧
   (2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+top)∧
   z03 e b g r (e+b+g+st+top)≤ z03 e b g r (e+b+g+st+s):=by
 obtain ⟨k,l⟩:=(Ow hr u).mp c
 obtain ⟨m,n⟩:=(Ow hr u).mp a
 have late:s≤K9 r (b+g) g p q d ch j:=by
  unfold K9
  dsimp
  by_cases i:p=d <;> by_cases e₂:q=d <;> simp [i,e₂] at*
  all_goals omega
 have t:QE r (b+g) g p q ch j≤ s:=by
  unfold QE
  split
  ·have h:=f (by omega) (by omega)
   omega
  ·omega
 dsimp
 refine ⟨late,by omega,fun hp=> ?_,?_⟩
 ·have:=v hp
  omega
 ·unfold z03
  omega
def Ox (e b g r p q d:Int)(st ch j:Nat):Option vY:=
 let top:=K9 r (b+g) g p q d ch j
 let s:=e+b+g+st+top
 if QE r (b+g) g p q ch j≤top∧
  (st+ch<2∨Fh e (e+b+g) r st ch≤ s) then
 some ⟨if st+ch=0 then .all else .anchored,s⟩
 else none
def JI (e b g r p q d:Int):List vY:=
 if 5≤d∧d≤6∧p≠-d∧q≠-d∧(d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r)) then
 (jqd 3).flatMap fun st=>(jqd 3).flatMap fun ch=>
 (jqd (if st=0 then 2 else 1)).filterMap fun j=>Ox e b g r p q d st ch j
 else []
def SD {e b g r p q d t:Int}{st ch j:Nat}
  (hr:0≤ r)(s:5≤d∧d≤6)
  (forward:p≠-d∧q≠-d)
  (zo:d=5→(p=d∧d≤g+r)∨(q=d∧d≤b+g+r))
  (counts:st≤2∧ch≤2∧j≤1∧(st=0∨j=0))
  (u:1≤t)(cap:t≤b+g+r+4-d)
  (a:EW r g p d t ch j)
  (c:EW r (b+g) q d t ch j)
  (i:0<j→0< ch→7≤t)
  (v:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+t):
  ∃ vq ∈ JI e b g r p q d,
   vq.xW=(if st+ch=0 then .all else .anchored)∧
   z03 e b g r vq.spent≤ z03 e b g r (e+b+g+st+t):=by
 let top:=K9 r (b+g) g p q d ch j
 have l:=jM (st:=(st:Int)) (ch:=(ch:Int)) (j:=(j:Int))
  hr (by omega) u a c cap (by intro x y;exact i (by omega) (by omega))
  (by intro h;exact v (by omega))
 have m:QE r (b+g) g p q ch j≤top:=l.2.1
 have f:z03 e b g r (e+b+g+st+top)≤ z03 e b g r (e+b+g+st+t):=l.2.2.2
 have hf:d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r):=by
  by_cases h:d=5
  ·exact ks (zo h)
  ·exact kr h
 have n:st+ch<2∨Fh e (e+b+g) r st ch≤e+b+g+st+top:=by
  by_cases small:st+ch<2
  ·exact kr small
  ·exact ks (l.2.2.1 (by omega))
 let k:vY:=⟨if st+ch=0 then .all else .anchored,e+b+g+st+top⟩
 refine ⟨k,?_,rfl,f⟩
 rw [JI,if_pos (And.intro s.1 (And.intro s.2 (And.intro forward.1 (And.intro forward.2 hf))))]
 apply List.mem_flatMap.mpr
 refine ⟨st,List.mem_range.mpr (by omega),?_⟩
 apply List.mem_flatMap.mpr
 refine ⟨ch,List.mem_range.mpr (by omega),?_⟩
 apply List.mem_filterMap.mpr
 refine ⟨j,List.mem_range.mpr (by split <;> omega),?_⟩
 simpa only [Ox,top,if_pos (And.intro m n),k]
def DN (a:Bool)(r L t:Int):Int:=
 max (-9) (min 9 (if a then L+r+t else L-t))
def Fk (r L w:Int):Int:=
 if L< w then w-L-r else L-w
def NU (k r L w:Int)(hr:0≤ r)(a:r≤1):
 k-min (k-L+w) (2*k+r-(k-L+w))=Fk r L w:=by
 unfold Fk
 split <;> omega
def RM (r g X p q:Int)
 (hr:0≤ r)(b:0≤g)(a:g≤X)(c:X≤2)
 (hp:-7≤p∧p≤7)(d:-7≤q∧q≤7):
 max (Fk r g p) (Fk r X q)- 1≤11:=by
 unfold Fk
 split <;> split <;> omega
def KT (a:Bool)(r L t:Int)
 (hr:0≤ r)(c:0≤L)(b:L≤2)(d:11≤t):
 DN a r L t=DN a r L 11:=by
 cases a <;> simp [DN] <;> omega
def S9 (fx fy:Bool)(r g X k c a b:Int)
  (hr:0≤ r)(e:0≤g)(f:g≤X)(i:X≤2)
  (j:12≤k)(d:c≤11):
  (∃ t:Int,1≤t∧c≤t∧t≤k-1∧
   DN fx r g t=a∧DN fy r X t=b)↔
  (∃ t:Int,1≤t∧c≤t∧t≤11∧
   DN fx r g t=a∧DN fy r X t=b):=by
 constructor
 ·rintro ⟨t,ht,hl,j,ax,ay⟩
  by_cases h:t≤11
  ·exact ⟨t,ht,hl,h,ax,ay⟩
  ·exact ⟨11,by omega,d,by omega,
    (KT fx r g t hr e (by omega) (by omega)).symm.trans ax,
    (KT fy r X t hr (by omega) i (by omega)).symm.trans ay⟩
 ·rintro ⟨t,ht,hl,hh,ax,ay⟩
  exact ⟨t,ht,hl,by omega,ax,ay⟩
end OMA.B7
namespace OMA.B7
open Bn.D9
def D3 (a:Bool)(c:Int):Int:=if a then -c else c
def Lb (a:Bool)(r L b:Int):Prop:=
 SM 0 (if a then r+L else -L) (D3 a b)
def Ln (k r L z:Int)(flag:Bool)(hn:2≤2*k+r+1):
  D3 flag
   (encode 9 (2*k+r+1) (k-L) (if flag then 2*k+r-z else z))=
  encode 9 (2*k+r+1) (if flag then k+r+L else k-L) z:=by
 cases flag
 ·rfl
 ·simp only [D3,if_true]
  have eq:=ZJ 9 (2*k+r+1) (k+r+L) z (by decide) hn
  rw [show 2*k+r+1-1-(k+r+L)=k-L by omega,
   show 2*k+r+1-1-z=2*k+r-z by omega] at eq
  omega
def ZM (k r L z:Int)(f:Bool)
  (a:12≤k)(hn:2≤2*k+r+1)(b:k+7≤z):
  Lb f r L (encode 9 (2*k+r+1) (k-L) (if f then 2*k+r-z else z)):=by
 unfold Lb
 rw [Ln k r L z f hn]
 have hi:=qE
  (r:=r) (m:=if f then k+r+L else k-L) a b
 unfold SM at hi ⊢
 cases f <;> simp at* <;> omega
def IZ (r g x p q:Int):Int:=
 max (Fk r g p) (Fk r x q)-1
def HW (fx fy:Bool)(r g x p q a b:Int):Bool:=
 (jqd 11).any fun i=>
 let t:Int:=(i:Int)+1
 decide (IZ r g x p q≤t∧
  DN fx r g t=a∧DN fy r x t=b)
def LO {r g x k p q a b:Int}{fx fy:Bool}
 (hr:0≤ r)(e:0≤g)(d:g≤x)(f:x≤2)(h:12≤k)
 (hp:-7≤p∧p≤7)(j:-7≤q∧q≤7)
 (c:∃ t:Int,1≤t∧IZ r g x p q≤t∧t≤k-1∧
  DN fx r g t=a∧DN fy r x t=b):
 HW fx fy r g x p q a b=true:=by
 have lo:IZ r g x p q≤11:=RM r g x p q hr e d f hp j
 obtain ⟨t,u,l,v,m,n⟩:=(S9 fx fy r g x k
 (IZ r g x p q) a b hr e d f h lo).mp c
 unfold HW
 apply List.any_eq_true.mpr
 let i:=(t-1).toNat
 have hi:i<11:=by unfold i;omega
 have s:(i:Int)+1=t:=by unfold i;omega
 exact ⟨i,List.mem_range.mpr hi,by simp [s,l,m,n]⟩
end OMA.B7
namespace OMA.B7
open Bn.AY
def D5 (_e b g r p q a z:Int)(c:yI):Prop:=
 let fx:=decide (g<p)
 let fy:=decide (b+g<q)
 match c with
 | .all=>True
 | .anchored=> |a|=10∨ |z|=10
 | .upper=>
  D3 fx a=10∨D3 fy z=10∨
  (D3 fx a=-10∧Lb fy r (b+g) z)∨
  (D3 fy z=-10∧Lb fx r g a)
 | .diagonal=>HW fx fy r g (b+g) p q a z=true
def Cut.YA {e b g E B J r p q d:Int}(h:Cut e b g E B J)
  (hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6)
  {i:Nat}(old:Fp e b g r p q d i):
  Fp E B J r p q d i:=by
 have n:=h.stage hr hq hp
 have f:vV e b g r q p=vP e b g r q p+1→
   vV E B J r q p=vP E B J r q p+1:=by
  intro z
  have eq:=n.2.2 z
  omega
 have j:¬ z0f g p q d→ ¬ z0f J p q d:=
  fun a b=>a (h.forward.mp b)
 have c:(5≤d∨5≤g)→5≤d∨5≤J:=h.late.mpr
 match i with
 | 0=>exact ⟨j old.1,old.2⟩
 | 1=>exact ⟨j old.1,old.2.1,c old.2.2⟩
 | 2=>exact ⟨j old.1,old.2.1,c old.2.2.1,f old.2.2.2⟩
 | 3=>
  obtain ⟨k,l,s,t,lim⟩:=old
  have de:=h.de
  have db:=h.db
  have dg:=h.dg
  exact ⟨j k,l,c s,t,by omega⟩
 | 4=>
  obtain ⟨k,l,m,u,hp,hq,v⟩:=old
  have w:=h.dg
  exact ⟨j k,l,m,f u,hp,hq,by omega⟩
 | i+5=>exact j2 old
def Cut.Tx {e b g E B J r p q:Int}(h:Cut e b g E B J)
  (hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6)(i:Nat):
  let u:=Bm e b g r p q i
  let v:=Bm E B J r p q i
  v.xW=u.xW∧v.spent=u.spent-(e-E):=by
 have c:=(h.stage hr hq hp).1
 have a:=h.central (r:=r)
 unfold zp6 at a
 dsimp only
 match i with
 | 0=>exact ⟨rfl,c⟩
 | 1=>
  refine ⟨?_,?_⟩
  ·simp only [Bm,a]
  ·change vP E B J r q p+1=vP e b g r q p+1-(e-E)
   omega
 | 2=>
  refine ⟨?_,?_⟩
  ·simp only [Bm,a]
  ·change vP E B J r q p+1=vP e b g r q p+1-(e-E)
   omega
 | i+3=>
  refine ⟨rfl,?_⟩
  change vP E B J r q p+2=vP e b g r q p+2-(e-E)
  omega
def Cut.Tw {e b g E B J r p q a z:Int}
  (h:Cut e b g E B J)(hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6)
  (i:Nat)(orig:D5 e b g r p q a z (Bm e b g r p q i).xW):
  D5 E B J r p q a z (Bm E B J r p q i).xW:=by
 rw [(h.Tx hr hp hq i).1]
 by_cases c:zp6 e b g r
 ·obtain ⟨d,f,_⟩:=h.bF c
  simpa only [d,f,D5] using orig
 ·unfold zp6 at c
  match i with
  | 0=>trivial
  | 1=>
   simpa only [Bm,if_neg c,D5] using orig
  | 2=>simp only [Bm,if_neg c,D5]
  | i+3=>
   simpa only [Bm,D5] using orig
def y4 (A:Plane):Prop:=
 ∀ e b g r p q a z:Int,
 0≤e→0≤b→0≤g→(e.toNat,b.toNat,g.toNat) ∈ E5→0≤ r→ r≤1→
 (p,q) ∈ Ec→Dk e b g r p q a z→
 ∀ vq ∈ Mw e b g r p q (max |p| |q|),
  D5 e b g r p q a z vq.xW→
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r vq.spent
def UH {A:Plane}(scan:y4 A)
  {e b g r p q a z s:Int}{i:Nat}(hi:i<5)
  (n:0≤e)(t:0≤b)(u:0≤g)(l:12≤e+b+g)
  (hr:0≤ r)(m:r≤1)(hp:-6≤p∧p≤6)(j:-6≤q∧q≤6)
  (x:2≤ max p.natAbs q.natAbs)
  (legal:Dk e b g r p q a z)
  (zpb:Fp e b g r p q (max |p| |q|) i)
  (y:D5 e b g r p q a z (Bm e b g r p q i).xW)
  (k:s≤(Bm e b g r p q i).spent):
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r s:=by
 let E:=depth e
 let B:=zp5 b g
 let J:=margin B g
 have h:Cut e b g E B J:=trim n t u l
 let w:=Bm E B J r p q i
 have f:=LV (z0q n t u l)
 have d:=Uk (h.YA hr hp j zpb) hi
 have c:=scan E B J r p q a z h.de.1 h.db.1 h.dg.1 f hr m
  (Lq hp j x) ((h.YC l hr hp j).mp legal)
  w d (h.Tw hr hp j i y)
 have eq:=(h.yF (r:=r) (p:=p) (q:=q) (a:=a) (z:=z) (A:=A))
 dsimp only at c ⊢
 rw [eq]
 have shift:=(h.Tx hr hp j i).2
 have pay:=h.pay r s w.spent (by
  change s-(Bm E B J r p q i).spent≤_
  have C:=h.db.2.1
  have D:=h.dg.2.1
  omega)
 exact ⟨c.1,c.2.1,Int.le_trans c.2.2 pay⟩
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.DE Bn.Aw
private def Gk (_e b g r p q:Int)(i:Nat):Square:=
 let t:=(i:Int)+1
 Dm (DN (decide (g<p)) r g t)
 (DN (decide (b+g<q)) r (b+g) t)
private def Lv (e b g r p q:Int)(i:Nat):
 (Gk e b g r p q i).x<21∧(Gk e b g r p q i).y<21:=by
 dsimp only [Gk,Dm,DN]
 omega
private def KR (e b g r p q:Int)(i a:Nat):Nat:=
 if IZ r g (b+g) p q≤(i:Int)+1
 then bit 21 (Gk e b g r p q i) ||| a else a
def GJ (e b g r p q:Int):Nat:=
 (jqd 11).foldr (KR e b g r p q) 0
def Pq (e b g r p q:Int):
 Aa 441 (GJ e b g r p q):=by
 unfold GJ
 generalize jqd 11=is
 induction is with
 | nil=>exact ⟨ke (by decide),by simp [AH]⟩
 | cons i is ih=>
 simp only [List.foldr_cons,KR]
 split
 ·obtain ⟨a,c⟩:=Lv e b g r p q i
  exact Db (GO 21 _ a c) ih
 ·exact ih
def QV {e b g r p q a z:Int}
  (d:D5 e b g r p q a z .diagonal):
  AH (GJ e b g r p q) (ix 21 (Dm a z))=1:=by
 change HW _ _ _ _ _ _ _ a z=true at d
 unfold HW at d
 obtain ⟨i,f,t⟩:=List.any_eq_true.mp d
 simp only [decide_eq_true_eq] at t
 obtain ⟨h,j,k⟩:=t
 have l:Gk e b g r p q i=Dm a z:=by
  simp only [Gk,j,k]
 obtain ⟨m,n⟩:=Lv e b g r p q i
 rw [←l]
 have c:ix 21 (Gk e b g r p q i)<441:=BK m n
 apply (Bc (Pq e b g r p q) c).mp
 unfold GJ
 generalize jqd 11=is at f ⊢
 induction is with
 | nil=>cases f
 | cons u is ih=>
  simp only [List.foldr_cons,KR]
  rcases List.mem_cons.mp f with rfl|mem
  ·rw [if_pos h,kl,j1]
   apply kr
   simp [bit,AN,km]
  ·split
   ·rw [kl,j1]
    exact ks (ih mem)
   ·exact ih mem
private def MJ (f:Bool):Nat:=if f then 0 else 20
private def QZ (f:Bool):Nat:=MJ (!f)
private def Kt (f:Bool)(r L:Int):Nat×Nat:=
 let t:=min 9 (max (-9) (7-(if f then r+L else -L)))
 if f then (0,(11-t).toNat) else ((t+10).toNat,21)
private def TI (f:Bool)(r L:Int):(Kt f r L).2≤21:=by
 cases f <;> simp [Kt];omega
private def Lj {f:Bool}{r L z:Int}(a:-10≤z∧z≤10)
 (on:Lb f r L z):
 (Kt f r L).1≤(z+10).toNat∧(z+10).toNat<(Kt f r L).2:=by
 cases f <;> simp [Kt,Lb,SM,D3] at on ⊢ <;> omega
private def VY {f:Bool}{z:Int}(on:D3 f z=10):
 (z+10).toNat=MJ f:=by
 cases f <;> simp [D3,MJ] at on ⊢ <;> omega
private def VE {f:Bool}{z:Int}(on:D3 f z=-10):
 (z+10).toNat=QZ f:=by
 cases f <;> simp [D3,QZ,MJ] at on ⊢ <;> omega
private def kQ {y lo hi:Nat}(a:y<21)(e:hi≤21):
 Aa 441 (FQ 21 y lo hi):=by
 apply JK
 intro j b
 obtain ⟨i,c,d⟩:=(Br (by decide:0<21*AN)).mp b
 exact ⟨21*(lo+i)+y,BK (show lo+i<21 by omega) a,by rw [d];simp only [AN];omega⟩
private def lH {x lo hi:Nat}(a:x<21)(e:hi≤21):
 Aa 441 (FU 21 x lo hi):=by
 apply JK
 intro j b
 obtain ⟨i,c,d⟩:=(Br (by decide:0<AN)).mp b
 exact ⟨21*x+(lo+i),BK a (show lo+i<21 by omega),by rw [d];simp only [AN];omega⟩
private def pO {x y lo hi:Nat}(a:lo≤x)(b:x<hi):
 (FQ 21 y lo hi).testBit (8*ix 21 ⟨x,y⟩)=true:=
 (Br (by decide:0<21*AN)).mpr ⟨x-lo,by omega,by simp only [AN,ix];omega⟩
private def pU {x y lo hi:Nat}(a:lo≤y)(b:y<hi):
 (FU 21 x lo hi).testBit (8*ix 21 ⟨x,y⟩)=true:=
 (Br (by decide:0<AN)).mpr ⟨y-lo,by omega,by simp only [AN,ix];omega⟩
def Iz (_e b g r p q:Int):Nat:=
 let f:=decide (g<p)
 let h:=decide (b+g<q)
 let a:=Kt f r g
 let c:=Kt h r (b+g)
 FU 21 (MJ f) 0 21 ||| FQ 21 (MJ h) 0 21 |||
 FU 21 (QZ f) c.1 c.2 ||| FQ 21 (QZ h) a.1 a.2
private def Kh (f:Bool):MJ f<21∧QZ f<21:=by
 cases f <;> decide
def SH (e b g r p q:Int):
  Aa 441 (Iz e b g r p q):=by
 dsimp [Iz]
 exact Db (Db (Db (lH (Kh _).1 (by decide))
  (kQ (Kh _).1 (by decide))) (lH (Kh _).2 (TI _ _ _)))
  (kQ (Kh _).2 (TI _ _ _))
def T9 {e b g r p q a z:Int}
  (f:-10≤a∧a≤10)(h:-10≤z∧z≤10)
  (c:D5 e b g r p q a z .upper):
  AH (Iz e b g r p q) (ix 21 (Dm a z))=1:=by
 let u:=(a+10).toNat
 let v:=(z+10).toNat
 let fx:=decide (g<p)
 let fy:=decide (b+g<q)
 have i:u<21:=by unfold u;omega
 have j:v<21:=by unfold v;omega
 have d:ix 21 (Dm a z)<441:=BK i j
 apply (Bc (SH e b g r p q) d).mp
 simp only [Iz,kl,j1]
 change D3 fx a=10∨D3 fy z=10∨
  (D3 fx a=-10∧Lb fy r (b+g) z)∨
  (D3 fy z=-10∧Lb fx r g a) at c
 rcases c with ux | uy | ⟨lx,ry⟩ | ⟨ly,rx⟩
 ·apply kr;apply kr;apply kr
  rw [←VY ux]
  exact pU (Nat.zero_le v) j
 ·apply kr;apply kr;apply ks
  rw [←VY uy]
  exact pO (Nat.zero_le u) i
 ·apply kr;apply ks
  rw [←VE lx]
  exact pU (Lj h ry).1 (Lj h ry).2
 ·apply ks
  rw [←VE ly]
  exact pO (Lj f rx).1 (Lj f rx).2
private def h2A:Nat:=
 FU 21 0 0 21 ||| FU 21 20 0 21 ||| FQ 21 0 0 21 ||| FQ 21 20 0 21
private def Z1:Nat:=eval% h2A
private def Xh:Z1=h2A:=by decide+kernel
private def h2z {s:Square}(a:s.x<21)(b:s.y<21)
 (c:s.x=0∨s.x=20∨s.y=0∨s.y=20):AH h2A (ix 21 s)=1:=by
 have d:Aa 441 h2A:=by
  unfold h2A
  exact Db (Db (Db (lH (by decide:0<21) (by decide:21≤21))
   (lH (by decide:20<21) (by decide:21≤21)))
   (kQ (by decide:0<21) (by decide:21≤21)))
   (kQ (by decide:20<21) (by decide:21≤21))
 apply (Bc d (BK a b)).mp
 rcases s with ⟨x,y⟩
 simp only [h2A,kl,j1]
 rcases c with hx'|hx'|hy'|hy'
 ·change x=0 at hx'
  subst x
  exact kr (kr (kr (pU (Nat.zero_le y) b)))
 ·change x=20 at hx'
  subst x
  exact kr (kr (ks (pU (Nat.zero_le y) b)))
 ·change y=0 at hy'
  subst y
  exact kr (ks (pO (Nat.zero_le x) a))
 ·change y=20 at hy'
  subst y
  exact ks (pO (Nat.zero_le x) a)
def Ob (e b g r p q:Int):yI→Nat
 | .all=>z01 21
 | .anchored=>Z1
 | .upper=>Iz e b g r p q
 | .diagonal=>GJ e b g r p q
def WH {e b g r p q a z:Int}{c:yI}
  (j:-10≤a∧a≤10)(k:-10≤z∧z≤10)
  (d:D5 e b g r p q a z c):
  AH (Ob e b g r p q c) (ix 21 (Dm a z))=1:=by
 let s:=Dm a z
 have h:s.x<21:=by dsimp [s,Dm];omega
 have i:s.y<21:=by dsimp [s,Dm];omega
 have l:(s.x:Int)-10=a:=by dsimp [s,Dm];omega
 have m:(s.y:Int)-10=z:=by dsimp [s,Dm];omega
 cases c
 ·exact (Bp 441).2 _ (BK h i)
 ·rw [Ob,Xh]
  apply h2z h i
  simp only [D5] at d
  by_cases f:0≤a <;> by_cases hzy:0≤z <;>
   simp [abs_of_nonneg,abs_of_neg,f,hzy,lt_of_not_ge] at d <;> omega
 ·exact T9 j k d
 ·exact QV d
end OMA.B7
namespace OMA.BH
open OMA.B7 OMA.S_oeis_a225552
def Az (k r:ℤ)(a:Bool)(x:ℤ):ℤ:=
 if a then 2*k+r-x else x
def Ls {k r a:ℤ}(f:Bool)(hr:0≤ r)
 (b:k-1≤a∧a≤k+1):
 k-1≤Az k r f a∧Az k r f a≤k+r+1:=by
 cases f <;> simp [Az] <;> omega
def Kr (k r w b:ℤ)(f:Bool):
  |Az k r f w-Az k r f b|=|b-w|:=by
 cases f
 ·simpa [Az] using (abs_sub_comm w b)
 ·simp only [Az,if_true]
  rw [show 2*k+r-w-(2*k+r-b)=b-w by omega]
def GQ {k r b:ℤ}{f:Bool}(hr:0≤ r)
 (a:Az k r f b≤k):
 min b (2*k+r-b)=Az k r f b:=by
 cases f <;> simp [Az] at* <;> omega
private def vQ.Yd {E:Prop}{s ch j:ℕ}
 {a₀ w b k r:ℤ}(h:vQ E s ch j a₀ w b)(f:Bool)
 (few:ch≤2)
 (critical:5≤|Az k r f w-Az k r f b|):
 let U:=Az k r f w
 let V:=Az k r f b
 let A:=Az k r f a₀
 (0<U-V∧(s:ℤ)-ch-j≤A-U)∨(U-V<0∧(s:ℤ)-ch-j≤U-A):=by
 rw [Kr] at critical
 rcases h.critical few critical with pos | neg
 all_goals
 cases f <;> simp [Az] <;> omega
def vQ.YF {E:Prop}{s ch j:ℕ}
  {a₀ w b k r d:ℤ}(h:vQ E s ch j a₀ w b)(f:Bool)
  (hr:0≤ r)(center:k-1≤a₀∧a₀≤k+1)
  (lower:Az k r f b≤k)
  (few:ch≤2)(skip:j≤1)(large:5≤d):
  let L:=k-Az k r f b
  let p:=Az k r f w-Az k r f b
  EW r L p d s ch j∧p≠-d:=by
 let U:=Az k r f w
 let V:=Az k r f b
 let A:=Az k r f a₀
 let L:=k-V
 let p:=U-V
 have c:=Ls f hr center
 have e:k-1≤A∧A≤k+r+1:=c
 have g:V≤k:=lower
 obtain ⟨lo,hi⟩:=abs_le.mp h.DX0
 have move:-(s-(ch:ℤ))≤A-U∧A-U≤ s-(ch:ℤ):=by
  cases f <;> simp [A,U,Az] <;> omega
 have a:∀ big:5≤|p|,
   (0<p∧(s:ℤ)-ch-j≤A-U)∨(p<0∧(s:ℤ)-ch-j≤U-A):=
  fun big=>h.Yd f few big
 have delta:L+(A-k)-p=A-U:=by dsimp [L,p];omega
 change EW r L p d s ch j∧p≠-d
 refine ⟨⟨A-k,by omega,by omega,by rw [delta];exact move.1,
  by rw [delta];exact move.2,?_⟩,?_⟩
 ·intro eq
  have big:5≤|p|:=by rw [eq,abs_of_nonneg (by omega:0≤d)];exact large
  have hw:=a big
  rw [delta]
  omega
 ·intro eq
  have big:5≤|p|:=by
   rw [eq,abs_of_neg (by omega:-d<0)]
   omega
  have hw:=a big
  dsimp only [p] at*
  omega
def Oy {a w b k r:ℤ}(f:Bool)
 (hr:0≤ r)(c:k-1≤a∧a≤k+1)
 (forward:Az k r f w-Az k r f b≠-5)
 (d:(b-w=5∧a+1≤ w)∨(w-b=5∧w+1≤a)):
 Az k r f w-Az k r f b=5∧
  5≤k-Az k r f b+r:=by
 have bounds:=Ls f hr c
 cases f <;> simp [Az] at* <;> omega
structure vZ (r L₁ L₂ p q d:ℤ)(s ch j:ℕ):Prop where
 distance:5≤d∧d≤6
 used:0< s
 counts:ch≤2∧j≤1
 first:EW r L₁ p d s ch j
 second:EW r L₂ q d s ch j
 forward:p≠-d∧q≠-d
 zo:d=5→(p=d∧d≤L₁+r)∨(q=d∧d≤L₂+r)
 cap:(s:ℤ)≤ max L₁ L₂+r+4-d
def vZ.swap {r L₁ L₂ p q d:ℤ}{s ch j:ℕ}
 (h:vZ r L₁ L₂ p q d s ch j):
 vZ r L₂ L₁ q p d s ch j:=
 ⟨h.distance,h.used,h.counts,h.second,h.first,
 ⟨h.forward.2,h.forward.1⟩,fun hd=>(h.zo hd).symm,
 by simpa only [max_comm] using h.cap⟩
private def ZD {n s ch j:ℕ}{c e d w q b:Point}
 (h:CX0 n c e d s ch j w q b)
 (a:Far 7 c d)(contact:¬ Far 7 w b):0< s:=by
 cases h
 ·exact (contact a).elim
 ·omega
 ·omega
def CX0.jR {n s ch j:ℕ}{k r:ℤ}
  {w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s ch j w q b)
  (initial:Far 7 w₀ b₀)(contact:¬ Far 7 w b)
  (hr:0≤ r∧r≤1)(side:(n:ℤ)=2*k+r+1)
  (center:k-1≤ w₀.1∧w₀.1≤k+1∧k-1≤ w₀.2∧w₀.2≤k+1)
  (fx fy:Bool)
  (lx:Az k r fx b.1≤k)(ly:Az k r fy b.2≤k):
  vZ r (k-Az k r fx b.1) (k-Az k r fy b.2)
   (Az k r fx w.1-Az k r fx b.1)
   (Az k r fy w.2-Az k r fy b.2)
   (Gv w b) s ch j:=by
 have zp0:2*k+1≤n∧(n:ℤ)≤2*k+2:=by omega
 have used:=ZD h initial contact
 have c:=h.YI zp0 center
 have d:=h.Jv.1
 have a:=h.kP used
 have g:=(G8 5 w b).mp a
 have l:Gv w b≤6:=by
  by_contra ht
  exact contact ((G8 7 w b).mpr (by omega))
 obtain ⟨m,p⟩:=h.axis_accounts
 have x:=m.YF fx hr.1 ⟨center.1,center.2.1⟩ lx c d g
 have y:=p.YF fy hr.1 ⟨center.2.2.1,center.2.2.2⟩ ly c d g
 have e:=h.contact_clock zp0.1 center c a
 have depth:BJ n b=
   min (Az k r fx b.1) (Az k r fy b.2):=by
  unfold BJ
  rw [show (n:ℤ)-1-b.1=2*k+r-b.1 by omega,show (n:ℤ)-1-b.2=2*k+r-b.2 by omega,
   GQ hr.1 lx,GQ hr.1 ly]
 rw [depth] at e
 refine ⟨⟨g,l⟩,used,⟨c,d⟩,x.1,y.1,⟨x.2,y.2⟩,?_,by omega⟩
 intro f
 have ht:¬ Far 6 w b:=by
  intro i
  have:=(G8 6 w b).mp i
  omega
 rcases h.contact_five_progress used c ht with L | R
 ·have fwd:=x.2
  rw [f] at fwd
  have res:=Oy fx hr.1 ⟨center.1,center.2.1⟩ fwd L
  exact kr ⟨res.1.trans f.symm,by simpa only [f] using res.2⟩
 ·have fwd:=y.2
  rw [f] at fwd
  have res:=Oy fy hr.1 ⟨center.2.2.1,center.2.2.2⟩ fwd R
  exact ks ⟨res.1.trans f.symm,by simpa only [f] using res.2⟩
end OMA.BH
namespace OMA.B7
def Cut.Vg
  {e b g E B J r d t ch j δ η p q:Int}
  (h:Cut e b g E B J)
  (hr:0≤ r∧r≤1)(hd:5≤d∧d≤6)
  (hj:0≤j∧j≤1)
  (_hch:0≤ ch∧ch≤2)
  (hdc:-1≤ δ∧δ≤ r+1)(hec:-1≤ η∧η≤ r+1)
  (hp:-d≤p∧p≤d)(hq:-d≤q∧q≤d)
  (hbehind:q≠-d)
  (pn:-(t-ch)≤b+g+δ-p∧b+g+δ-p≤t-ch)
  (qn:-(t-ch)≤g+η-q∧g+η-q≤t-ch)
  (qa:q=d→t≤g+η-q+ch+j)
  (gap:d=5→(p=d∧d≤b+g+r)∨(q=d∧d≤g+r)):
  let T:=t-((b-B)+(g-J))
  (-(T-ch)≤B+J+δ-p∧B+J+δ-p≤T-ch)∧
  (-(T-ch)≤J+η-q∧J+η-q≤T-ch)∧
  (d=5→(p=d∧d≤B+J+r)∨(q=d∧d≤J+r)):=by
 have s:=h.db
 have u:=h.dg
 have v:=h.long
 have l:b+g-7≤t-ch:=by omega
 have c:B≠b→q≠d:=by
  intro w m
  have i:=qa m
  omega
 dsimp
 refine ⟨by omega,?_,?_⟩
 ·by_cases eq:B=b
  ·omega
  ·have x:=c eq
   have k:-d+1≤q:=by omega
   have f:q≤d-1:=by omega
   omega
 ·intro n
  obtain a | a:=gap n
  ·exact kr ⟨a.1,by omega⟩
  ·exact ks ⟨a.1,by omega⟩
end OMA.B7
namespace OMA.B7
open OMA.BH
private def Cut.WZ {e b g E B J r t:Int}{st ch:Nat}
  (h:Cut e b g E B J)(hr:0≤ r∧r≤1)
  (s₂:st≤2)(c₂:ch≤2)(many:2≤ st+ch)
  (change:(b-B)+(g-J)=0∨13≤t-((b-B)+(g-J)))
  (old:Fh e (e+b+g) r st ch≤e+b+g+st+t):
  Fh E (E+B+J) r st ch≤E+B+J+st+t-((b-B)+(g-J)):=by
 let loss:ℤ:=if 0< r∧0<(st:ℤ) then 7 else 0
 have a:0≤loss:=by unfold loss;split <;> omega
 have f:=h.de.2.1
 have i:=h.db.2.1
 have j:=h.dg.2.1
 have small:=h.small
 change 1+((st:ℤ)+ch-1)*(e+b+g+r-1)+e-2-loss≤e+b+g+st+t at old
 change 1+((st:ℤ)+ch-1)*(E+B+J+r-1)+E-2-loss≤E+B+J+st+t-((b-B)+(g-J))
 by_cases d:st+ch=2
 ·have m:(st:ℤ)+ch-1=1:=by omega
  simp only [m,Int.one_mul] at old ⊢
  omega
 ·by_cases c:st+ch=3
  ·have m:(st:ℤ)+ch-1=2:=by omega
   rw [m] at old ⊢
   omega
  ·have m:(st:ℤ)+ch-1=3:=by omega
   rw [m] at old ⊢
   omega
def Cut.jN {e b g E B J r p q d:Int}{s st ch j:Nat}
  (cut:Cut e b g E B J)(hr:0≤ r∧r≤1)
  (trace:vZ r g (b+g) p q d s ch j)
  (hp:-d≤p∧p≤d)(hq:-d≤q∧q≤d)
  (st₂:st≤2)(zAH:st=0∨j=0)
  (wait:0<j→0< ch→7≤ s)
  (yZ:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+s):
  ∃ vq ∈ JI E B J r p q d,
   vq.xW=(if st+ch=0 then .all else .anchored)∧
   z03 E B J r vq.spent≤ z03 e b g r (e+b+g+st+s):=by
 obtain ⟨δ,u,v,H,K,A⟩:=trace.first
 obtain ⟨P,w,x,L,M,N⟩:=trace.second
 have Q:=trace.distance
 have f:=trace.counts
 have C:=trace.forward
 have Y:=trace.used
 have D:=trace.zo
 obtain ⟨k,y,F⟩:=cut.Vg hr Q
  (by omega:0≤(j:ℤ)∧(j:ℤ)≤1) (by omega:0≤(ch:ℤ)∧(ch:ℤ)≤2)
  ⟨w,x⟩ ⟨u,v⟩ hq hp C.1 ⟨L,M⟩ ⟨H,K⟩ A
  (fun h=>(D h).symm)
 let T:=(s:ℤ)-((b-B)+(g-J))
 have a:EW r J p d T ch j:=by
  refine ⟨δ,u,v,y.1,y.2,?_⟩
  intro R
  have a:=A R
  have Z:=cut.db.2.1
  dsimp [T]
  omega
 have c:EW r (B+J) q d T ch j:=by
  refine ⟨P,w,x,k.1,k.2,?_⟩
  intro S
  have b:=N S
  dsimp [T]
  omega
 have l:(b-B)+(g-J)=0∨13≤T:=by
  rcases cut.long with ⟨eqB,eqJ⟩ | zR
  ·exact kr (by omega)
  ·exact ks (by
    have i:=k.2
    change B+J+P-q≤T-ch at i
    omega)
 have G:1≤T:=by rcases l with t | t <;> dsimp [T] at* <;> omega
 have m:0<j→0< ch→7≤T:=by
  intro U V
  have old:=wait U V
  rcases l with t | t <;> dsimp [T] at* <;> omega
 have cap:T≤B+J+r+4-d:=by
  have old:=trace.cap
  have hb:=cut.db.1
  have W:=cut.db.2.1
  dsimp [T]
  omega
 have X:∀ q:2≤ st+ch,Fh E (E+B+J) r st ch≤E+B+J+st+T:=by
  intro z
  have paid:=cut.WZ hr st₂ f.1 z l (yZ z)
  dsimp [T]
  omega
 obtain ⟨vq,O,n,paid⟩:=SD
  hr.1 Q C (fun h=>(F h).symm) ⟨st₂,f.1,f.2,zAH⟩
  G cap a c m X
 refine ⟨vq,O,n,paid.trans ?_⟩
 apply cut.pay
 dsimp [T]
 omega
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.BH
def Ly (A:Plane):Prop:=
 ∀ e b g r p q a z:Int,
 0≤e→0≤b→0≤g→(e.toNat,b.toNat,g.toNat) ∈ E5→0≤ r→ r≤1→
 (p,q) ∈ Ec→Dk e b g r p q a z→
 ∀ vq ∈ JI e b g r p q (max |p| |q|),
  D5 e b g r p q a z vq.xW→
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r vq.spent
def Se {A:Plane}(scan:Ly A)
  {e b g r p q a z elapsed:Int}{s st ch j:Nat}
  (x:0≤e)(y:0≤b)(C:0≤g)(t:12≤e+b+g)
  (hr:0≤ r∧r≤1)
  (f:vZ r g (b+g) p q (max |p| |q|) s ch j)
  (i:st≤2)(u:st=0∨j=0)
  (n:0<j→0< ch→7≤ s)
  (H:2≤ st+ch→Fh e (e+b+g) r st ch≤e+b+g+st+s)
  (anchored:0< st+ch→ |a|=10∨ |z|=10)
  (legal:Dk e b g r p q a z)
  (clock:elapsed≤e+b+g+st+s):
  let v:=E9 A e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r elapsed:=by
 let E:=depth e
 let B:=zp5 b g
 let J:=margin B g
 have cut:Cut e b g E B J:=trim x y C t
 have K:=f.distance
 have k:=(abs_le.mp (le_max_left |p| |q|))
 have l:=(abs_le.mp (le_max_right |p| |q|))
 have hp:-6≤p∧p≤6:=by omega
 have D:-6≤q∧q≤6:=by omega
 have size:2≤ max p.natAbs q.natAbs:=by
  rw [←Int.natCast_natAbs p,←Int.natCast_natAbs q] at K
  omega
 obtain ⟨F,w,xW,paid⟩:=cut.jN hr f k l i u n H
 have d:D5 E B J r p q a z F.xW:=by
  by_cases G:st+ch=0
  ·simp [xW,G,D5]
  ·simp only [xW,if_neg G,D5]
   exact anchored (by omega)
 have m:=LV (z0q x y C t)
 have c:=scan E B J r p q a z cut.de.1 cut.db.1 cut.dg.1 m hr.1 hr.2
  (Lq hp D size) ((cut.YC t hr.1 hp D).mp legal)
  F w d
 have h:z03 e b g r (e+b+g+st+s)≤ z03 e b g r elapsed:=by
  unfold z03
  omega
 dsimp only at c ⊢
 rw [cut.yF]
 exact ⟨c.1,c.2.1,c.2.2.trans (paid.trans h)⟩
end OMA.B7
namespace OMA.B7
private def Jy (m:yI):List vY→Option Int
 | []=>none
 | t::ts=>
 let tail:=Jy m ts
 if t.xW=m then some (max t.spent (tail.getD t.spent)) else tail
private def W5 {t:vY}{b:List vY}(h:t ∈ b):
 ∃ s,Jy t.xW b=some s∧t.spent≤ s:=by
 induction b with
 | nil=>cases h
 | cons u b ih=>
 rcases List.mem_cons.mp h with eq | tail
 ·subst u
  exact ⟨max t.spent ((Jy t.xW b).getD t.spent),by simp [Jy],by omega⟩
 ·obtain ⟨s,eq,le⟩:=ih tail
  by_cases a:u.xW=t.xW
  ·exact ⟨max u.spent s,by simp [Jy,a,eq],by omega⟩
  ·exact ⟨s,by simp [Jy,a,eq],le⟩
private inductive Ticket4
 | box : Option Int→Option Int→Option Int→Option Int→Ticket4
private def tickAdd (a:Option Int)(s:Int):Option Int:=some (max s (a.getD s))
private def tickFold : List vY→Ticket4
 | []=>.box none none none none
 | t::ts=>
  match tickFold ts,t.xW with
  | .box a b c d,.all=>.box (tickAdd a t.spent) b c d
  | .box a b c d,.anchored=>.box a (tickAdd b t.spent) c d
  | .box a b c d,.upper=>.box a b (tickAdd c t.spent) d
  | .box a b c d,.diagonal=>.box a b c (tickAdd d t.spent)
private def tickAt : Ticket4→yI→Option Int
 | .box a _ _ _,.all=>a
 | .box _ b _ _,.anchored=>b
 | .box _ _ c _,.upper=>c
 | .box _ _ _ d,.diagonal=>d
private def tickExact (ts:List vY)(m:yI):tickAt (tickFold ts) m=Jy m ts:=by
 induction ts with
 | nil=>cases m <;> rfl
 | cons t ts ih=>
  cases h:tickFold ts <;> cases k:t.xW <;> cases m <;>
   simp_all [tickFold,tickAt,tickAdd,Jy]
def MW (e:List vY):List vY:=
 match tickFold e with
 | .box a b c d=>
  ([.all,.anchored,.upper,.diagonal]:List yI).filterMap fun m=>
  (tickAt (.box a b c d) m).map fun s=>⟨m,s⟩
def UN {e b g r:Int}{t:vY}{ts:List vY}
 (h:t∈ts):
 ∃ u∈MW ts,u.xW=t.xW∧z03 e b g r u.spent≤z03 e b g r t.spent:=by
 obtain ⟨s,f,i⟩:=W5 h
 let u:vY:=⟨t.xW,s⟩
 unfold MW
 cases hh:tickFold ts with
 | box a b c d=>
  have eq:tickAt (.box a b c d) t.xW=Jy t.xW ts:=by
   simpa only [hh] using tickExact ts t.xW
  refine ⟨u,List.mem_filterMap.mpr ⟨t.xW,?_,by simp [eq,f,u]⟩,rfl,?_⟩
  ·cases t.xW <;> simp
  ·unfold z03
   dsimp only [u]
   omega
end OMA.B7
namespace OMA.B7
open Bn.D9 Bn.DX Bn.AY Bn.Aw Bn.DE
open OMA.Bq
def F8 (e b g r p q:Int):List vY:=
 Mw e b g r p q (max |p| |q|)++JI e b g r p q (max |p| |q|)
def LX (a:Nat)(e b g r p q:Int):Bool:=
 if 0≤e+b+p∧e+b+p<2*(e+b+g)+r+1∧0≤e+q∧e+q<2*(e+b+g)+r+1 then
  match MW (F8 e b g r p q) with
  | []=>true
  | t::ts=>
   (AQ a fun word=>
   AQ (GF (Jb e b g r) (Gm e b) (Jw e b p q)) fun legal=>
    if (t::ts).all (fun z=>
    e6 441 (legal &&& Ob e b g r p q z.xW) word (z03 e b g r z.spent))
    then 1 else 0)==1
 else true
def Rm (P:Ds)(e b g r p q:Int):Bool:=
 LX (Dd P (key 9 7 10 (e+b+g) r (e+b) e) (p,q)) e b g r p q
def Nk (a:Nat)(p q:Int):Nat:=
 if max p.natAbs q.natAbs<9 then
 slice a (BL (p+8).toNat (q+8).toNat 0) 441
 else 0
def Kq {n b z:Int}(h:Da 9 n b z):
  -10≤z∧z≤10:=by
 rcases h with e|e|⟨lo,hi⟩
 ·omega
 ·omega
 ·have a:=Ho 9 (1-b) (by decide)
  have c:=Ho 9 (n-2-b) (by decide)
  omega
def SF {P:Ds}{e b g r p q a z:Int}{t:vY}
  (w:0≤e)(x:0≤b)(y:12≤e+b+g)(hr:0≤ r)
  (c:Rm P e b g r p q=true)
  (legal:Dk e b g r p q a z)
  (A:t ∈ F8 e b g r p q)
  (B:D5 e b g r p q a z t.xW):
  let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent:=by
 have k:=legal.1
 have l:=legal.2.1
 have m:=Kq legal.2.2.1
 have n:=Kq legal.2.2.2.1
 obtain ⟨u,j,C,paid⟩:=UN (e:=e) (b:=b) (g:=g) (r:=r) A
 simp only [Rm,LX] at c
 rw [if_pos ⟨k.1,k.2,l.1,l.2⟩] at c
 obtain ⟨D,E,hm⟩:=List.exists_cons_of_ne_nil
  (show MW (F8 e b g r p q)≠[] from fun h=>by simpa [h] using j)
 rw [hm] at j
 rw [hm] at c
 dsimp only at c
 rw [Bd,Bd,beq_iff_eq] at c
 split at c
 ·next ok=>
  have h:=List.all_eq_true.mp ok u j
  rw [C] at h
  have f:=Zm P (key 9 7 10 (e+b+g) r (e+b) e) (p,q)
  have s:=Ml w x y hr m n legal
  have i:=WH m n B
  simp only [ix,Dm] at s i
  have d:=ZK f h
   (BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega))
   (by rw [EK,s,i];decide)
  exact ⟨d.1,d.2.1,Int.le_trans d.2.2 paid⟩
 ·contradiction
end OMA.B7
namespace Bn.Aw
open Bn.AY Bn.DE
def Mh (m a raw b:Nat):Nat:=
 let guard:=Bj m
 let c:=A9 8 m*5
 let paid:=DZ guard raw c &&& DZ guard b raw
 a ^^^ (a &&& paid)
def QO {m d raw a i:Nat}
 (hr:Ao m raw)(h:Ao m a)(hi:i< m)
 (c:AH d i=1)(b:AH (Mh m d raw a) i=0):
 5≤AH raw i∧AH raw i≤AH a i:=by
 obtain ⟨j,k⟩:=Bp m
 obtain ⟨l,n⟩:=BW j (by decide:5<128)
 have f:=(Dt hr l).2 i hi
 have g:=(Dt h hr).2 i hi
 simp only [Mh,IE,EK,c,f,g,n i hi,k i hi,ka] at b
 by_cases e:5≤AH raw i <;> by_cases upper:AH raw i≤AH a i <;>
 simp [e,upper] at b ⊢
def Tn (n:Nat)(b:Square):
 (B8 n 9 b).length=Dr n b.y*Dr n b.x:=
 DS _ _ _ _
def Fj (n:Nat)(b:Square):Nat:=
 let r:=A9 3528 (Dr n b.y*Dr n b.x)
 let check:=LR (H7 n b) r ((r<<<3527)-r) (AG n 9 b b)
 RV n b &&& TN n b &&& (z01 21*r ^^^ check) &&& (z02 n 9 b*r)
def SG {n:Nat}{b w:Square}{j k:Nat}
  (d:b.x+10≤n)(c:b.y+10≤n)
  (e:k<(B8 n 9 b).length)(hi:j<441)(g:(B8 n 9 b)[k]=w)
  (far:sep w b=true)(a:AH (GF n b w) j=1):
  AH (Fj n b) (441*k+j)=1:=by
 rw [Fj,←Tn n b,X0 d c]
 have eq:=(DQ (f:=Tk n 9 b) (fun z _=>VQ n 9 b z)).2 k j e hi
 rw [eq,g]
 have all:=(Bp 441).2 j hi
 change AH (z01 21) j=1 at all
 simp only [Tk,LI,far,if_true,Qv,GF,OM,EK,IE] at a ⊢
 rw [all]
 rw [all] at a
 have i:=(NC 21 (AG n 9 b w) (AG n 9 b b)
  (Ak n 9 b.x w.x) (Ak n 9 b.y w.y)
  (Ak n 9 b.x b.x) (Ak n 9 b.y b.y)).2 j hi
 have h:1 &&& AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j=
   AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j:=by
  rcases show AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j=0∨
    AH (FZ 21 (AG n 9 b w) (AG n 9 b b)) j=1 by omega with h|h
  ·rw [h];decide
  ·rw [h];decide
 rw [h]
 rw [Nat.and_assoc,Nat.and_comm (AH (z02 n 9 b) j)] at a
 exact a
end Bn.Aw
namespace OMA.B7
open Bn.AY Bn.Aw Bn.DE Bn.D9 OMA.Bq
def OQ {p q:Int}(h:(p,q)∈Ec):
 (-6≤p∧p≤6)∧(-6≤q∧q≤6)∧2≤ max p.natAbs q.natAbs:=by
 unfold Ec at h
 obtain ⟨i,b,a⟩:=List.mem_flatMap.mp h
 obtain ⟨j,c,eq⟩:=List.mem_map.mp a
 obtain ⟨hj,gap⟩:=List.mem_filter.mp c
 have hi:=List.mem_range.mp b
 have hj:=List.mem_range.mp hj
 simp only [decide_eq_true_eq] at gap
 have d:=Prod.mk.inj eq
 obtain ⟨hp,e⟩:=d
 rw [←hp,←e]
 exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,gap⟩
def Gb (e b g r p q:Int):Nat:=
 let n:=Jb e b g r
 let B:=Gm e b
 let W:=Jw e b p q
 Dr n B.y*(W.x-BG 9 B.x)+(W.y-BG 9 B.y)
def XC {e b g r p q a z:Int}
  (w:0≤e)(A:0≤b)(Q:0≤g)(C:12≤e+b+g)(hr:0≤ r)
  (m:(p,q)∈Ec)(legal:Dk e b g r p q a z)
  (D:-10≤a∧a≤10)(E:-10≤z∧z≤10):
  let n:=Jb e b g r
  let B:=Gm e b
  let i:=ix 21 (Dm a z)
  let k:=Gb e b g r p q
  k<(B8 n 9 B).length∧
   AH (Fj n B) (441*k+i)=1∧
   (∀ v,AH (Fv n B v) (441*k+i)=
    AH v (BL (p+8).toNat (q+8).toNat i)):=by
 let n:=Jb e b g r
 let B:=Gm e b
 let W:=Jw e b p q
 let i:=ix 21 (Dm a z)
 have R:(n:Int)=2*(e+b+g)+r+1:=by dsimp [n,Jb];omega
 have S:(B.x:Int)=e+b:=by dsimp [B,Gm];omega
 have F:(B.y:Int)=e:=by dsimp [B,Gm];omega
 have s:B.x+10≤n:=by omega
 have t:B.y+10≤n:=by omega
 have T:0≤e+b+p:=legal.1.1
 have U:0≤e+q:=legal.2.1.1
 have V:(W.x:Int)=e+b+p:=by dsimp [W,Jw];omega
 have X:(W.y:Int)=e+q:=by dsimp [W,Jw];omega
 have G:W.x<n:=by have h:=legal.1.2;change e+b+p<2*(e+b+g)+r+1 at h;omega
 have H:W.y<n:=by have h:=legal.2.1.2;change e+q<2*(e+b+g)+r+1 at h;omega
 obtain ⟨hp,Y,far⟩:=OQ m
 have J:BT 9 B W=true:=by rw [IL];omega
 have f:sep W B=true:=by
  simp only [sep,j1,decide_eq_true_eq]
  omega
 let x:=W.x-BG 9 B.x
 let y:=W.y-BG 9 B.y
 have K:BG 9 B.x≤W.x:=by unfold BG;omega
 have L:BG 9 B.y≤W.y:=by unfold BG;omega
 have j:x<Dr n B.x:=by dsimp [x,Dr,BG,FL];omega
 have l:y<Dr n B.y:=by dsimp [y,Dr,BG,FL];omega
 let k:=Gb e b g r p q
 have c:k<(B8 n 9 B).length:=by
  rw [B8,DS]
  exact BK j l
 have u:(B8 n 9 B)[k]=W:=by
  have h:=JX (BG 9 B.x) (BG 9 B.y) j l
  change (B8 n 9 B)[k]=_ at h
  rw [h]
  have M:BG 9 B.x+x=W.x:=by dsimp [x];omega
  have N:BG 9 B.y+y=W.y:=by dsimp [y];omega
  rw [M,N]
 have hi:i<441:=BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega)
 have d:=Ml w A C hr D E legal
 refine ⟨c,SG s t c hi u f d,?_⟩
 intro v
 change AH (Fv n B v) (441*k+i)=AH v (BL (p+8).toNat (q+8).toNat i)
 rw [(Nj n B v).2 k c i hi,u]
 have O:W.x+8-B.x=(p+8).toNat:=by omega
 have P:W.y+8-B.y=(q+8).toNat:=by omega
 rw [O,P]
end OMA.B7
namespace Bn.Aw
open Bn.AY Bn.DE
def Oq {m raw:Nat}(h:Ao m raw)(i:Nat):
  AH raw i<128:=by
 by_cases hi:i< m
 ·exact h.2 i hi
 ·unfold AH
  rw [jl (jx h.1
   (kc (by decide) (by omega))),Nat.zero_mod]
  decide
def Uz {n:Nat}{b:Square}{raw:Nat}
 (h:∀ i,AH raw i<128):
 Ao (441*(B8 n 9 b).length) (Fv n b raw):=by
 have hp:=Nj n b raw
 refine ⟨by simpa [jT] using hp.1,?_⟩
 intro i hi
 obtain ⟨k,j,a,c,rfl⟩:=F6 hi
 rw [hp.2 k a j c]
 exact h _
end Bn.Aw
namespace OMA.B7
open Bn.Aw Bn.DE Bn.AY
def WK {e b g r p q d:Int}{t:vY}
  (c:t∈Mw e b g r p q d):
  ¬z0f g p q d∧d≤6∧t.spent≤vP e b g r q p+2:=by
 obtain ⟨i,_,h⟩:=List.mem_filterMap.mp c
 split at h
 ·next good=>
  have a:=(Nc e b g r p q d i).mp good
  have eq:=Option.some.inj h
  subst t
  match i with
  | 0=>exact ⟨a.1,a.2,by simp [Bm]⟩
  | 1=>exact ⟨a.1,a.2.1,by simp [Bm]⟩
  | 2=>exact ⟨a.1,a.2.1,by simp [Bm]⟩
  | 3=>exact ⟨a.1,a.2.1,Int.le_refl _⟩
  | 4=>exact ⟨a.1,a.2.1,Int.le_refl _⟩
  | i+5=>exact j2 a
 ·contradiction
def VZ (b:Bool):Nat:=
 let a:=Gt 17 2 2 13 13 ^^^ Gt 17 7 7 3 3
 if b then
 a ^^^ (Gt 17 2 2 3 7 ||| Gt 17 5 2 4 3 ||| Gt 17 5 5 1 1)
 else a
def Ez (g:Int):Nat:=VZ (decide (6≤g))*z01 21
private abbrev h2H (a:Bool)(i j:Nat):Prop:=
 let p:Int:=(i:Int)-8
 let q:Int:=(j:Int)-8
 let d:Int:=max |p| |q|
 2≤d∧d≤6∧¬ (a=true∧p≤0∧q≤0∧(4≤d∨p=-3∧q=-3))
private def Ri (a:Bool)(i j:Nat):Nat:=
 if h2H a i j then z01 21 else 0
private def h2J (a:Bool)(w:Square):Nat:=
 let c:=Qo 2 2 13 13 w ^^^ Qo 7 7 3 3 w
 if a then c ^^^ (Qo 2 2 3 7 w ||| Qo 5 2 4 3 w ||| Qo 5 5 1 1 w) else c
private def h2a (x y a b:Nat)(h:x+a≤17)(k:y+b≤17):
 zp3 (D6 17 17 0 0) (Gt 17 x y a b) (Qo x y a b):=by
 simpa only [Nat.zero_add] using WB (by decide:0<17) h k 0 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private def WJ (a:Bool):
 ((jqd 17).all fun i=>(jqd 17).all fun j=>
   h2J a ⟨i,j⟩==(if h2H a i j then 1 else 0))=true:=by
 cases a <;> decide+kernel
private def h2I (a:Bool):
 zp3 (D6 17 17 0 0) (VZ a*z01 21) (fun w=>Ri a w.x w.y):=by
 have c:=(h2a 2 2 13 13 (by decide) (by decide)).bxor (h2a 7 7 3 3 (by decide) (by decide))
 have p:zp3 (D6 17 17 0 0) (VZ a) (h2J a):=by
  cases a
  ·exact c
  ·exact c.bxor (((h2a 2 2 3 7 (by decide) (by decide)).bor
    (h2a 5 2 4 3 (by decide) (by decide))).bor (h2a 5 5 1 1 (by decide) (by decide)))
 have h:zp3 (D6 17 17 0 0) (VZ a) (fun w=>if h2H a w.x w.y then 1 else 0):=by
  apply p.congr
  intro w b
  obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp b
  obtain ⟨j,d,rfl⟩:=List.mem_map.mp hm
  simpa only [Nat.zero_add] using beq_iff_eq.mp
   (List.all_eq_true.mp (List.all_eq_true.mp (WJ a) i hi) j d)
 exact zp3.mask h (DH 21).1
def Uh (g:Int){i j l:Nat}(hi:i<17)(a:j<17)(b:l<441):
 AH (Ez g) (BL i j l)=AH (Ri (decide (6≤g)) i j) l:=by
 let d:=decide (6≤g)
 have h (w:Square) (_:w∈D6 17 17 0 0):Aa 441 (Ri d w.x w.y):=by
  unfold Ri
  split
  ·exact DH 21
  ·exact M6 441
 have eq:=(DQ h).2 (17*i+j) l (by rw [DS];exact BK hi a) b
 rw [JX 0 0 hi a] at eq
 rw [show Ez g=BU 3528 (fun w=>Ri d w.x w.y) (D6 17 17 0 0) from (h2I d).eq]
 simpa only [BL,Nat.zero_add] using eq
def WI {g p q:Int}{j:Nat}(hp:-6≤p∧p≤6)(l:-6≤q∧q≤6)
  (c:2≤ max |p| |q|)(d:max |p| |q|≤6)(a:¬z0f g p q (max |p| |q|))
  (b:j<441):
  AH (Ez g) (BL (p+8).toNat (q+8).toNat j)=1:=by
 let x:=(p+8).toNat
 let y:=(q+8).toNat
 have e:x<17:=by dsimp [x];omega
 have f:y<17:=by dsimp [y];omega
 have h:(x:Int)-8=p:=by dsimp [x];omega
 have i:(y:Int)-8=q:=by dsimp [y];omega
 have eq:=Uh g e f b
 have st:¬ (decide (6≤g)=true∧p≤0∧q≤0∧(4≤ max |p| |q|∨p=-3∧q=-3)):=by
  simpa only [z0f,decide_eq_true_eq] using a
 have k:2≤ max |p| |q|∧max |p| |q|≤6∧
  ¬ (decide (6≤g)=true∧p≤0∧q≤0∧(4≤ max |p| |q|∨p=-3∧q=-3)):=⟨c,d,st⟩
 simpa only [Ri,h2H,h,i,if_pos k,z01,show AN=8 by decide,
  show 21*21=441 by decide,(Bp 441).2 j b] using eq
private def Ru {m:Nat}{xs:List Nat}
 (h:∀ x∈xs,Ao m x):
 Ao (m*xs.length) (Fw (8*m) xs)∧
 ∀ k i,(hk:k<xs.length)→i< m→
  AH (Fw (8*m) xs) (m*k+i)=AH xs[k] i:=by
 obtain ⟨a,b⟩:=JN (fun x hx=>(h x hx).1)
 refine ⟨⟨a,?_⟩,b⟩
 intro j c
 obtain ⟨k,i,hk,hi,rfl⟩:=F6 c
 rw [b k i hk hi]
 exact (h _ (jb hk)).2 i hi
private def M4 (m:Nat)(top:Nat→Nat):Nat:=
 AQ (A9 8 m) fun unit=>
 Fw (8*m) ((jqd 17).map fun i=>unit*top i)
private def QC {m:Nat}{top:Nat→Nat}(h:∀ i,top i<128):
  Ao (m*17) (M4 m top)∧
  ∀ i j,i<17→j< m→AH (M4 m top) (m*i+j)=top i:=by
 have f (x:Nat) (mem:x∈(jqd 17).map (fun i=>A9 8 m*top i)):
   Ao m x:=by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  exact (BW (Bp m).1 (h i)).1
 obtain ⟨c,a⟩:=Ru f
 refine ⟨by simpa only [M4,Bd,List.length_map,List.length_range] using c,?_⟩
 intro i j hi b
 simp only [M4,Bd]
 rw [a i j (by simpa only [List.length_map,List.length_range] using hi) b,
  List.getElem_map,List.getElem_range,
  (BW (Bp m).1 (h i)).2 j b,
  (Bp m).2 j b,ka]
private def OY (a:Nat):Nat:=
 AQ a fun a=>Fw (8*7497) (List.replicate 17 a)
private def Y4 {row:Nat}(h:Ao 7497 row):
  Ao (7497*17) (OY row)∧
  ∀ i j,i<17→j<7497→AH (OY row) (7497*i+j)=AH row j:=by
 have hf:∀ x∈List.replicate 17 row,Ao 7497 x:=by
  intro x hm
  have eq:x=row:=List.eq_of_mem_replicate hm
  rwa [eq]
 have ⟨hp,he⟩:=Ru hf
 refine ⟨by simpa only [OY,Bd,List.length_replicate] using hp,?_⟩
 intro i j hi a
 simp only [OY,Bd]
 rw [he i j (by simpa only [List.length_replicate] using hi) a,List.getElem_replicate]
def Fz (N a z:Int):Nat:=min 118 (a-min z (N-z)).toNat
def Q0 (e b g r:Int):Nat:=
 let N:=2*(e+b+g)+r
 let a:=z03 e b g r 2+48
 let x:=M4 7497 fun i=>Fz N a (e+b+(i:Int)-8)
 let y:=OY (M4 441 fun i=>Fz N a (e+(i:Int)-8))
 FJ (Bj (441*289)) (DY (441*289)) x y
private theorem capPair (a u v:Int):
 max (min 118 (a-u).toNat) (min 118 (a-v).toNat)=min 118 (a-min v u).toNat:=by
 rcases le_total u v with h|h
 ·rw [min_eq_right h,max_eq_left (min_le_min_left _ (show (a-v).toNat≤(a-u).toNat by omega))]
 ·rw [min_eq_left h,max_eq_right (min_le_min_left _ (show (a-u).toNat≤(a-v).toNat by omega))]
private theorem capAxis (e g r p:Int):
 min (e+p) (2*(e+g)+r-(e+p))=e+Dl r g p:=by unfold Dl;omega
private theorem capMove (e b g r d:Int):
 z03 e b g r 2+48-d=z03 e b g r (d+2)+48:=by unfold z03;omega
private def Y9 (e b g r p q:Int):
 let N:=2*(e+b+g)+r
 let a:=z03 e b g r 2+48
 max (Fz N a (e+b+p)) (Fz N a (e+q))=
  min 118 ((z03 e b g r (vP e b g r q p+2)+48).toNat):=by
 dsimp only
 unfold Fz vP
 rw [capPair,capAxis (e+b) g r p,add_assoc e b g,capAxis e (b+g) r q,capMove]
def Nb (e b g r:Int):
 Ao (441*289) (Q0 e b g r)∧
 ∀ i j l,i<17→j<17→l<441→
  AH (Q0 e b g r) (BL i j l)=
  min 118 ((z03 e b g r (vP e b g r ((j:Int)-8) ((i:Int)-8)+2)+48).toNat):=by
 let N:=2*(e+b+g)+r
 let a:=z03 e b g r 2+48
 let x:=fun i:Nat=>Fz N a (e+b+(i:Int)-8)
 let y:=fun i:Nat=>Fz N a (e+(i:Int)-8)
 have d:=QC (m:=7497) (top:=x) (by intro i;unfold x Fz;omega)
 have f:=QC (m:=441) (top:=y) (by intro i;unfold y Fz;omega)
 have c:=Y4 f.1
 have H:=U9 (n:=441*289) d.1 c.1
 refine ⟨H.1,?_⟩
 intro i j l hi h k
 have t:BL i j l<441*289:=by unfold BL;omega
 have m:441*j+l<7497:=by omega
 have p:=d.2 i (441*j+l) hi m
 have q:=c.2 i (441*j+l) hi m
 have s:=f.2 j l h k
 change AH (FJ (Bj (441*289)) (DY (441*289)) _ _) (BL i j l)=_
 rw [H.2 _ t]
 rw [show BL i j l=7497*i+(441*j+l) by unfold BL;omega,p,q,s]
 simpa only [x,y,show e+b+(i:Int)-8=e+b+((i:Int)-8) by omega,
 show e+(j:Int)-8=e+((j:Int)-8) by omega] using
 Y9 e b g r ((i:Int)-8) ((j:Int)-8)
end OMA.B7
namespace OMA.B7
def Dz (b g r d:Int)(a:Bool):Int×Int×Int×Int:=
 if a then
 if d=6∨d≤g+r then (d,d+1,1-d,d+1)
 else if d≤b+g+r then (d,d+1,d,d+1) else (0,0,0,0)
 else
 if d=6∨d≤b+g+r then (1-d,d,d,d+1) else (0,0,0,0)
def Fy (box:Int×Int×Int×Int)(p q:Int):Prop:=
 box.1≤p∧p<box.2.1∧box.2.2.1≤q∧q<box.2.2.2
private def h2G {b g r p q d:Int}
 (e:5≤d)(f:d≤6)(h:p≠-d)(i:q≠-d)
 (j:-d≤p∧p≤d)(k:-d≤q∧q≤d)(c:p=d∨q=d)
 (zpb:d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r)):
 Fy (Dz b g r d (decide (p=d))) p q:=by
 by_cases a:p=d
 ·rw [decide_eq_true a]
  unfold Dz Fy
  simp only [if_true]
  split <;> try (dsimp only;omega)
  split <;> dsimp only <;> omega
 ·rw [decide_eq_false a]
  unfold Dz Fy
  simp only [j0,if_false]
  split <;> dsimp only <;> omega
private def Vf {b g r p q:Int}
  (e:5≤ max |p| |q|)(f:max |p| |q|≤6)
  (h:p≠-(max |p| |q|))(i:q≠-(max |p| |q|))
  (zpb:let d:=max |p| |q|;d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r)):
  let d:=max |p| |q|
  (d=5∨d=6)∧(p=d∨q=d)∧Fy (Dz b g r d (decide (p=d))) p q:=by
 let d:=max |p| |q|
 have j:5≤d:=e
 have k:d≤6:=f
 change p≠-d at h
 change q≠-d at i
 change d≠5∨(p=d∧d≤g+r)∨(q=d∧d≤b+g+r) at zpb
 have l:-d≤p∧p≤d:=abs_le.mp (le_max_left _ _)
 have m:-d≤q∧q≤d:=abs_le.mp (le_max_right _ _)
 have a:p=d∨q=d:=by
  have c: |p|=d∨ |q|=d:=by unfold d;omega
  rcases c with x | y
  ·left;by_cases s:0≤p
   ·rw [abs_of_nonneg s] at x;exact x
   ·rw [abs_of_neg (by omega:p<0)] at x;omega
  ·right;by_cases s:0≤q
   ·rw [abs_of_nonneg s] at y;exact y
   ·rw [abs_of_neg (by omega:q<0)] at y;omega
 change (d=5∨d=6)∧(p=d∨q=d)∧Fy (Dz b g r d (decide (p=d))) p q
 exact ⟨by omega,a,h2G j k h i l m a zpb⟩
private def Vi {e b g r t:Int}{st ch j:Nat}
  (i:0≤e)(k:12≤e+b+g)(hr:0≤ r∧r≤1)
  (l:st≤2)(m:ch≤2)(n:j≤1)(a:st=0∨j=0)
  (cap:t≤e+b+g-e+r-1)
  (c:st+ch<2∨Fh e (e+b+g) r st ch≤e+b+g+st+t):
  st+ch+j≤3:=by
 by_contra! no
 have d:st=2:=by omega
 have f:ch=2:=by omega
 subst st
 subst ch
 rcases c with h | pay
 ·omega
 ·unfold Fh at pay
  change 1+3*(e+b+g+r-1)+e-2-(if 0< r∧0<(2:Int) then 7 else 0)≤e+b+g+2+t at pay
  by_cases pos:0< r
  ·rw [if_pos ⟨pos,by decide⟩] at pay
   omega
  ·rw [if_neg (fun h=>pos h.1)] at pay
   omega
def Bw (e b g r d:Int)(a:Bool):Int:=
 e+b+g+(if a then g else b+g)+r+4-d
private def h2F {base a r d s:Int}{st ch j:Nat}
 (b:st+ch+j≤3)(lim:s≤a+r+1-d+ch+j):
 base+st+s≤base+a+r+4-d:=by omega
def Vq {e b g r p q:Int}{t:vY}
  (z:0≤e)(A:12≤e+b+g)(hr:0≤ r∧r≤1)
  (h:t∈JI e b g r p q (max |p| |q|)):
  let d:=max |p| |q|
  let f:=decide (p=d)
  (d=5∨d=6)∧Fy (Dz b g r d f) p q∧
   t.spent≤Bw e b g r d f:=by
 let d:=max |p| |q|
 unfold JI at h
 split at h
 case isFalse=>simp at h
 rename_i geo
 obtain ⟨st,k,hm⟩:=List.mem_flatMap.mp h
 obtain ⟨ch,l,hm⟩:=List.mem_flatMap.mp hm
 obtain ⟨j,m,hm⟩:=List.mem_filterMap.mp hm
 have B:=List.mem_range.mp k
 have C:=List.mem_range.mp l
 have D:=List.mem_range.mp m
 have bounds:j≤1∧(st=0∨j=0):=by split at D <;> omega
 change Ox e b g r p q d st ch j=some t at hm
 let s:=K9 r (b+g) g p q d ch j
 unfold Ox at hm
 dsimp only at hm
 split at hm
 ·rename_i yes
  simp only [Option.some.injEq] at hm
  subst t
  obtain ⟨n,u,E,F,forward⟩:=geo
  have v:=yes.2
  obtain ⟨G,c,w⟩:=Vf n u E F forward
  have lim:s≤b+g+r+4-d:=(min_le_right _ _).trans (min_le_left _ _)
  have cap:s≤e+b+g-e+r-1:=lim.trans (by omega)
  have a:=Vi z A hr (by omega:st≤2) (by omega:ch≤2)
   bounds.1 bounds.2 cap v
  refine ⟨G,w,?_⟩
  change e+b+g+st+s≤Bw e b g r d (decide (p=d))
  by_cases i:p=d
  ·have x:s≤g+r+1-d+ch+j:=by
    dsimp only [s,K9]
    rw [if_pos i]
    exact min_le_left _ _
   simpa only [Bw,decide_eq_true i,if_true] using h2F (base:=e+b+g) a x
  ·have y:=c.resolve_left i
   have x:s≤b+g+r+1-d+ch+j:=by
    dsimp only [s,K9]
    rw [if_pos y]
    exact (min_le_right _ _).trans (min_le_right _ _)
   simpa only [Bw,decide_eq_false i,j0,if_false] using
    h2F (base:=e+b+g) a x
 ·contradiction
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.DE Bn.Aw
def Ep (v:Int×Int×Int×Int):Prop:=
 -8≤v.1∧v.1≤v.2.1∧v.2.1≤9∧-8≤v.2.2.1∧
 v.2.2.1≤v.2.2.2∧v.2.2.2≤9
def K5 (v:Int×Int×Int×Int):Nat:=
 Gt 17 (v.1+8).toNat (v.2.2.1+8).toNat
 (v.2.1-v.1).toNat (v.2.2.2-v.2.2.1).toNat*z01 21
private def UZ {v:Int×Int×Int×Int}(h:Ep v):
  let x:=(v.1+8).toNat
  let y:=(v.2.2.1+8).toNat
  let a:=(v.2.1-v.1).toNat
  let b:=(v.2.2.2-v.2.2.1).toNat
  zp3 (D6 17 17 0 0) (K5 v)
   (fun w=>if x≤ w.x∧w.x<x+a∧y≤ w.y∧w.y<y+b then z01 21 else 0):=by
 unfold Ep at h
 dsimp only
 have c:=WB (R:=17) (C:=17) (x:=(v.1+8).toNat) (y:=(v.2.2.1+8).toNat)
  (rows:=(v.2.1-v.1).toNat) (width:=(v.2.2.2-v.2.2.1).toNat)
  (by decide) (by omega) (by omega) 0 0
 simp only [Nat.zero_add] at c
 exact c.mask (DH 21).1
def Tm {v:Int×Int×Int×Int}(h:Ep v):
  Aa (441*289) (K5 v)∧
  ∀ (p q:Int) (i:Nat),-8≤p∧p≤8→ -8≤q∧q≤8→i<441→
   AH (K5 v) (441*(17*(p+8).toNat+(q+8).toNat)+i)=
    if v.1≤p∧p<v.2.1∧v.2.2.1≤q∧q<v.2.2.2 then 1 else 0:=by
 have b:=UZ h
 unfold Ep at h
 have a:=DQ (m:=441) (vN:=D6 17 17 0 0)
  (f:=fun w=>if (v.1+8).toNat≤w.x∧w.x<(v.1+8).toNat+(v.2.1-v.1).toNat∧
   (v.2.2.1+8).toNat≤w.y∧w.y<(v.2.2.1+8).toNat+(v.2.2.2-v.2.2.1).toNat then z01 21 else 0) (by
  intro w _
  split
  ·exact DH 21
  ·exact ⟨ke (by decide),fun _ _=>by simp [AH]⟩)
 refine ⟨by rw [b.eq];simpa only [DS] using a.1,?_⟩
 intro p q i hp d hi
 have x:(p+8).toNat<17:=by omega
 have y:(q+8).toNat<17:=by omega
 have c:17*(p+8).toNat+(q+8).toNat<(D6 17 17 0 0).length:=by
  rw [DS];exact BK x y
 rw [b.eq,a.2 _ _ c hi,JX 0 0 x y]
 simp only [Nat.zero_add]
 have eq:(v.1+8).toNat≤(p+8).toNat∧(p+8).toNat<(v.1+8).toNat+(v.2.1-v.1).toNat∧
   (v.2.2.1+8).toNat≤(q+8).toNat∧(q+8).toNat<(v.2.2.1+8).toNat+(v.2.2.2-v.2.2.1).toNat
    ↔v.1≤p∧p<v.2.1∧v.2.2.1≤q∧q<v.2.2.2:=by omega
 simp only [eq]
 split
 ·exact (Bp 441).2 _ hi
 ·simp [AH]
def WD {v:Int×Int×Int×Int}(h:Ep v)
 {p q:Int}(a:Fy v p q){i:Nat}(hi:i<441):
 AH (K5 v) (441*(17*(p+8).toNat+(q+8).toNat)+i)=1:=by
 have c:=h
 unfold Ep at c
 have b:=a
 unfold Fy at b
 rw [(Tm h).2 p q i (by omega) (by omega) hi,if_pos b]
def QI {b g r d:Int}{f:Bool}(h:d=5∨d=6):
 Ep (Dz b g r d f):=by
 rcases h with rfl|rfl <;> cases f <;> by_cases near:5≤b+g+r <;> by_cases far:5≤g+r <;>
 simp [Dz,Ep,near,far]
def Ee (b g r d:Int)(f:Bool):Nat:=
 K5 (Dz b g r d f)
def UJ {e b g r p q:Int}{t:vY}
 (c:0≤e)(j:12≤e+b+g)(hr:0≤ r∧r≤1)(h:t∈JI e b g r p q (max |p| |q|)){i:Nat}(hi:i<441):
 let d:=max |p| |q|
 let f:=decide (p=d)
 (d=5∨d=6)∧
  AH (Ee b g r d f) (441*(17*(p+8).toNat+(q+8).toNat)+i)=1∧
  t.spent≤Bw e b g r d f:=by
 obtain ⟨distance,box,a⟩:=Vq c j hr h
 exact ⟨distance,WD (QI distance) box hi,a⟩
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.Aw Bn.DE Bn.DX
private def h2M (u raw:Nat)(f:(Nat→Nat→Nat)→Nat):Nat:=
 AQ (u*128) fun guard=>AQ (DZ guard raw (u*5)) fun lo=>
 f fun need lim=>need^^^(need&&&(lo&&&DZ guard lim raw))
private def niRaw (e b g r:Int)(a:Nat):Nat:=
 AQ (A9 8 (441*289)) fun u=>h2M u a fun pay=>
 pay (Ez g) (Q0 e b g r) |||
 ([(5,false),(5,true),(6,false),(6,true)]:List (Int×Bool)).foldr
 (fun v acc=>pay (Ee b g r v.1 v.2)
  (u*min 118 (z03 e b g r (Bw e b g r v.1 v.2)+48).toNat)|||acc) 0
def Ni (e b g r:Int)(a:Nat):Nat:=
 let n:=Jb e b g r
 let B:=Gm e b
 Fj n B &&& Fv n B (niRaw e b g r a)
end OMA.B7
namespace Bn.AY
open Bn.DX
private def YQ {k p x e K X E:Int}
 (h:key 10 7 10 (k+1) p (x+1) (e+1)=key 10 7 10 (K+1) p (X+1) (E+1)):
 key 9 7 10 k p x e=key 9 7 10 K p X E:=by
 have a (u v:Int):u+1-(v+1)=u-v:=by omega
 have b {u v:Int}(c:min (10+2) (u+1)=min (10+2) (v+1)):
  min (9+2) u=min (9+2) v:=by clear h;omega
 have d {u v:Int}(c:(u+1)%3=(v+1)%3):u%3=v%3:=by clear h;omega
 simp only [key,Prod.mk.injEq,a] at h ⊢
 obtain ⟨t,q,r,k,j,l,m⟩:=h
 exact ⟨t,b q,b r,k,j,l,d m⟩
private def XQ {k p x e i j:Int}(l:0≤e)(c:e≤x)
  (hi:-1≤ i)(m:-1≤j):
  let u:=fold k p x i
  let v:=fold k p e j
  let z:=max u v
  let y:=min u v
  edge 10 7 10 (k+1) p (x+1) (e+1) i j=
   some (decide (x+i > k),decide (e+j > k),decide (u<v),
    zp8 (z+1) (y+1)-zp8 (x+1) (e+1),key 10 7 10 (k+1) p (z+1) (y+1)):=by
 have f (a b:Int):fold (k+1) p (a+1) b=fold k p a b+1:=by
  unfold fold
  split <;> split <;> omega
 have g (a b:Int):a+1+b > k+1↔a+b > k:=by omega
 have t (a b:Int):a+1<b+1↔a<b:=by omega
 have d (a b:Int):min (a+1) (b+1)=min a b+1:=by omega
 have h (a b:Int):max (a+1) (b+1)=max a b+1:=by omega
 simp only [edge,if_pos (show 0≤x+1+i∧0≤e+1+j by omega),f,g,t,d,h]
private def jz {x e z y X E Z Y:Int}
  (h:zp8 (z+1) (y+1)- zp8 (x+1) (e+1)=zp8 (Z+1) (Y+1)- zp8 (X+1) (E+1))
  (c:(e+1)%3=(E+1)%3)(f:(y+1)%3=(Y+1)%3):
  zp8 z y-zp8 x e=zp8 Z Y-zp8 X E:=by
 have delta (a b:Int) (ha:(a+1)%3=(b+1)%3):
   8*(a+1)/3-8*a/3=8*(b+1)/3-8*b/3:=by
  let d:=8*((a+1)/3-(b+1)/3)
  rw [show 8*(a+1)=8*(b+1)+d*3 by omega,show 8*a=8*b+d*3 by omega,
   Int.add_mul_ediv_right _ _ (by decide),Int.add_mul_ediv_right _ _ (by decide)]
  omega
 have s:=delta e E c
 have t:=delta y Y f
 unfold zp8 at h ⊢
 omega
private def q7 {k p x e K X E i j:Int}
  (s:Same (k+1) (x+1) (e+1) (K+1) (X+1) (E+1))
  (m:0≤e)(d:e≤x)(r:x≤k)(n:0≤E)(f:E≤X)(v:X≤K)
  (hi:-1≤ i∧i≤1)(l:-1≤j∧j≤1)(hp:0≤p∧p≤1):
  edge 9 7 10 k p x e i j=edge 9 7 10 K p X E i j:=by
 have h:=qz (c:=10) (g:=7) (t:=10) (by decide) (by decide) (by decide)
  s (by omega) (by omega) (by omega) (by omega) hi l hp
 rw [XQ m d hi.1 l.1,XQ n f hi.1 l.1] at h
 have eq:(0≤x+i∧0≤e+j)↔(0≤X+i∧0≤E+j):=by
  have w:=s.zAG
  have y:=s.zAF
  omega
 obtain ⟨fx,h⟩:=Prod.mk.inj (Option.some.inj h)
 obtain ⟨fy,h⟩:=Prod.mk.inj h
 obtain ⟨sw,h⟩:=Prod.mk.inj h
 obtain ⟨b,a⟩:=Prod.mk.inj h
 have q:=congrArg (fun u:GI=>u.2.2.2.2.2.2) a
 simp only [edge,eq,fx,fy,sw,jz b s.residue q,YQ a]
def Tight (m:Nat)(B:Square):Prop:=
 25≤ m∧FI m B∧B.y≤14∧B.x≤B.y+12∧(m-1)/2≤ max 12 (B.x+8)
private theorem shapeX {e E x:Nat}(u:E≤ e)(v:e≤ x)(t:min 12 e=min 12 E):
 let X:=E+min 12 (x-e)
 E≤ X∧X≤ x∧X≤ E+12∧min 12 x=min 12 X∧min 12 (x-e)=X-E:=by
 dsimp only
 omega
private theorem shapeK {x X k:Nat}(d:12≤ k)(u:x≤ k)(v:min 12 x=min 12 X):
 let K:=max 12 (X+min 8 (k-x))
 X≤ K∧12≤ K∧K≤ max 12 (X+8)∧min 8 (k-x)=min 8 (K-X):=by
 dsimp only
 omega
private theorem shapeSame {k K x X e E:Nat}
 (a:e≤ x)(b:x≤ k)(c:E≤ X)(d:X≤ K)
 (u:min 12 x=min 12 X)(v:min 12 e=min 12 E)
 (f:min 8 (k-x)=min 8 (K-X))(g:min 12 (x-e)=X-E)(l:e%3=E%3):
 Same ((k:Int)+1) ((x:Int)+1) ((e:Int)+1) ((K:Int)+1) ((X:Int)+1) ((E:Int)+1):=by
 have bump {i j:Nat}(h:min 12 i=min 12 j):min 13 ((i:Int)+1)=min 13 ((j:Int)+1):=by
  clear u v f g l;omega
 refine ⟨bump u,bump v,?_,?_,?_,?_⟩
 ·clear u v g l;omega
 ·clear u v l;omega
 ·clear u v f l;omega
 ·clear u v f g;omega
private theorem shapeSize {K p:Nat}(v:12≤ K)(h:p≤1):
 let m:=2*K+p+1
 25≤ m∧(m-1)/2=K∧(m-1)%2=p:=by dsimp only;omega
def kA {n:Nat}{b:Square}(hn:25≤ n)(hf:FI n b):
  ∃ m B,Tight m B∧Shadow n m b B:=by
 let k:=(n-1)/2
 let p:=(n-1)%2
 let E:=min b.y (12+b.y%3)
 let X:=E+min 12 (b.x-b.y)
 let K:=max 12 (X+min 8 (k-b.x))
 let B:Square:=⟨X,E⟩
 let m:=2*K+p+1
 have g:=hf.1
 have l:b.x≤k:=hf.2
 have d:E≤b.y∧E≤14∧min 12 b.y=min 12 E∧b.y%3=E%3:=by unfold E;omega
 obtain ⟨leX,xle,cap,eq,diff⟩:=shapeX d.1 g d.2.2.1
 have a:E≤ X∧X≤ b.x∧X≤ E+12∧min 12 b.x=min 12 X:=⟨leX,xle,cap,eq⟩
 have h:X≤ K∧12≤ K∧K≤ max 12 (X+8)∧min 8 (k-b.x)=min 8 (K-X):=
  shapeK (show 12≤ k by unfold k;clear a d eq diff;omega) l eq
 have hp0:p≤1:=Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<2))
 have hp:0≤(p:Int)∧(p:Int)≤1:=⟨Int.ofNat_nonneg _,by exact_mod_cast hp0⟩
 have sizes:25≤ m∧(m-1)/2=K∧(m-1)%2=p:=shapeSize h.2.1 hp0
 obtain ⟨hm,c,e⟩:=sizes
 have hF:FI m B:=⟨a.1,by change X≤(m-1)/2;rw [c];exact h.1⟩
 have f:=shapeSame g l a.1 h.1 eq d.2.2.1 h.2.2.2 diff d.2.2.2
 refine ⟨m,B,⟨hm,hF,d.2.1,a.2.2.1,by rw [c];exact h.2.2.1⟩,hn,hm,hf,hF,?_,?_,?_⟩
 ·rw [Fe (jp (by decide) hn) hf,Fe (jp (by decide) hm) hF]
  exact Nat.add_le_add (Nat.div_le_div_right (k0 8 d.1)) a.2.1
 ·simp only [Dp,c,e,B]
  exact YQ (uj (by decide) (by decide) (by decide) f)
 ·intro i hi j
  simp only [L9,c,e,B]
  exact q7 f (Int.ofNat_nonneg _) (by exact_mod_cast g) (by exact_mod_cast l)
   (Int.ofNat_nonneg _) (by exact_mod_cast a.1) (by exact_mod_cast h.1) hi j hp
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw OMA.S_oeis_a225552
end Bn.AY
namespace Bn.AY
def R5 (m:Nat)(B:Square):
  ((m-1)/2,B) ∈ Fo↔Tight m B:=by
 constructor
 ·intro h
  obtain ⟨e,he,r⟩:=List.mem_flatMap.mp h
  obtain ⟨d,a,s⟩:=List.mem_flatMap.mp r
  obtain ⟨i,hi,eq⟩:=List.mem_map.mp s
  simp only [Prod.mk.injEq] at eq
  rw [←eq.2]
  simp only [List.mem_range] at he a hi
  simp only [Tight,FI]
  omega
 ·rintro ⟨hm,⟨he,hx⟩,hy,hg,hk⟩
  refine List.mem_flatMap.mpr ⟨B.y,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨B.x-B.y,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.add_sub_of_le he]
  refine List.mem_map.mpr ⟨(m-1)/2-max 12 B.x,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le (show max 12 B.x≤(m-1)/2 by omega)]
def zL (A:Plane)(p:Nat)(rows:List (Nat×Square)):Prop:=
 ∀ u ∈ rows,kC A (2*u.1+p+1) u.2
def zL.append {A:Plane}{p:Nat}{a b:List (Nat×Square)}
 (x:zL A p a)(y:zL A p b):zL A p (a++b):=
 fun u h=>(List.mem_append.mp h).elim (x u) (y u)
def y5 (A:Plane)(p:Nat)(rows:List (Nat×Square)):Prop:=
 ∀ u ∈ rows,y9 A (2*u.1+p+1) u.2
def y5.append {A:Plane}{p:Nat}{a b:List (Nat×Square)}
 (x:y5 A p a)(y:y5 A p b):y5 A p (a++b):=
 fun u h=>(List.mem_append.mp h).elim (x u) (y u)
def z0p {A:Plane}(c:y5 A 0 Fo)
 (d:y5 A 1 Fo):z04 A:=by
 intro n b hn hf
 obtain ⟨m,B,h,s⟩:=kA hn hf
 apply y9.extend _ s
 have a:=(R5 m B).mpr h
 have hm:=h.1
 rcases show m=2*((m-1)/2)+0+1∨m=2*((m-1)/2)+1+1 by omega with e|e
 ·exact e.symm ▸ c _ a
 ·exact e.symm ▸ d _ a
def MQ (n:Nat)(b:Square):=71*(32*b.y+b.x)+n
def RY (jobs:List KS):Nat:=
 jobs.foldr (fun j t=>
 if j.1<71∧j.2.x<32∧j.2.y<16 then (1<<< MQ j.1 j.2) ||| t else t) 0
def Mb (rows:List (Nat×Square)):Nat:=
 rows.foldr (fun u t=>(3<<< MQ (2*u.1+1) u.2) ||| t) 0
def z05 (A:Plane)(mask:Nat):Prop:=
 ∀ n b,n<71→b.x<32→b.y<16→mask.testBit (MQ n b)=true→y9 A n b
variable {A:Plane} {x y:Nat}
def z05.merge (a:z05 A x)(b:z05 A y):z05 A (x ||| y):=by
 intro n u hn c d h
 rw [kl,j1] at h
 exact h.elim (a _ _ hn c d) (b _ _ hn c d)
def jW {jobs:List KS}
  (h:∀ j ∈ jobs,y9 A j.1 j.2):z05 A (RY jobs):=by
 induction jobs with
 | nil=>intro n b _ _ _ bad;simp [RY] at bad
 | cons j js ih=>
  have tail:=ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))
  change z05 A (if j.1<71∧j.2.x<32∧j.2.y<16 then
   (1<<< MQ j.1 j.2) ||| RY js else RY js)
  split
  ·apply z05.merge _ tail
   intro n b hn d e a
   rw [km,jqb,decide_eq_true_eq,
    kj] at a
   unfold MQ at a
   have c:b=j.2:=by
    change (⟨b.x,b.y⟩:Square)=j.2
    rw [show b.x=j.2.x by omega,show b.y=j.2.y by omega]
   rw [show n=j.1 by omega,c]
   exact h _ List.mem_cons_self
  ·exact tail
private def qu (p k:Nat)(b:Square)(hp:p≤1)
 (rows:List (Nat×Square))(h:(k,b) ∈ rows):
 (Mb rows).testBit (MQ (2*k+p+1) b)=true:=by
 induction rows with
 | nil=>cases h
 | cons u us ih=>
 change ((3<<< MQ (2*u.1+1) u.2) ||| Mb us).testBit _=_
 rw [kl,j1]
 rcases List.mem_cons.mp h with e | e
 ·subst u
  left
  simp only [km,jqb,decide_eq_true_eq,MQ]
  rw [show 71*(32*b.y+b.x)+(2*k+p+1)-(71*(32*b.y+b.x)+(2*k+1))=p by omega]
  refine ⟨by omega,?_⟩
  rcases show p=0∨p=1 by omega with rfl|rfl <;> decide
 ·exact ks (ih e)
def z05.rows (h:z05 A x)
 (cover:Mb Fo &&& x=Mb Fo)(p:Nat)(hp:p≤1):
 y5 A p Fo:=by
 rintro ⟨k,b⟩ row
 have t:=(R5 (2*k+p+1) b).mp (by rw [show (2*k+p+1-1)/2=k by omega];exact row)
 simp only [Tight,FI] at t
 have a:=qu p k b hp Fo row
 rw [←cover,kh,jqb] at a
 exact h (2*k+p+1) b (by omega) (by omega) (by omega) a.2
def z05.atlas (h:z05 A x)
 (cover:Mb Fo &&& x=Mb Fo):z04 A:=
 z0p (h.rows cover 0 (by decide)) (h.rows cover 1 (by decide))
end Bn.AY
namespace Bn.AY
open Bn.DX
def LG (K near a:Int):Int:=if near<11 then near else K-a
def Y3 (k p x e K X E:Int)(u:GI):GI:=
 key 9 7 10 k p (x+LG K u.2.1 u.2.2.2.1-X) (e+LG K u.2.2.1 u.2.2.2.2.1-E)
private def Zt {k p x e K P X E z y Z Y:Int}(b:K≤16)
  (c:z-x=Z-X)(dy:y-e=Y-E):
  key 9 7 10 k p z y=Y3 k p x e K X E (key 9 7 10 K P Z Y):=by
 have inv (a:Int):LG K (min (9+2) a) (min 7 (K-a))=a:=by
  unfold LG;split <;> omega
 change _=key 9 7 10 k p (x+LG K (min (9+2) Z) (min 7 (K-Z))-X)
  (e+LG K (min (9+2) Y) (min 7 (K-Y))-E)
 rw [inv,inv,show x+Z-X=z by omega,show e+Y-E=y by omega]
private def YL {k p x K P X i:Int}(a:x≤k)(b:X≤K)
 (hp:0≤p∧p≤1)(hm:x=k↔X=K)(c:x=k→p=P)(hi:-1≤ i∧i≤1):
 (x+i > k↔X+i > K)∧fold k p x i-x=fold K P X i-X∧
 (-1≤fold k p x i-x∧fold k p x i-x≤1)∧fold k p x i≤k:=by
 unfold fold
 split <;> split <;> omega
private def lQ {x e X E a b A B:Int}
 (m:min 2 (x-e)=min 2 (X-E))(l:e≤x)(r:E≤X)
 (u:a-x=A-X)(v:b-e=B-E)
 (c:-1≤a-x∧a-x≤1)(d:-1≤b-e∧b-e≤1):
 (a<b↔A<B)∧max a b-x=max A B-X∧min a b-e=min A B-E∧-1≤ min a b-e:=by
 omega
private def lP {k x e X E z y Z Y:Int}
  (c:z-x=Z-X)(dy:y-e=Y-E)(d:-1≤y-e)(f:y≤k)
  (hr:e%3=E%3∨(e=14∧E=12∧e=k)):
  zp8 z y-zp8 x e=zp8 Z Y-zp8 X E:=by
 unfold zp8
 rcases hr with h | h
 ·have q:∀ a b:Int,a-b=e-E→8*a/3=8*b/3+8*(e/3-E/3):=by
   intro a b h'
   rw [show 8*a=8*b+8*(e/3-E/3)*3 by omega,Int.add_mul_ediv_right _ _ (by decide)]
  rw [q y Y (by omega),q e E rfl]
  omega
 ·rcases show y=13∨y=14 by omega with h'|h' <;> omega
structure yA (k p x e K P X E:Int):Prop where
 order:e≤x∧x≤k∧E≤X∧X≤K
 small:K≤16
 parity:0≤p∧p≤1
 zAG:min 11 x=min 11 X
 zAF:min 11 e=min 11 E
 axis:min 2 (x-e)=min 2 (X-E)
 center:x=k↔X=K
 play:x=k→p=P
 residue:e%3=E%3∨(e=14∧E=12∧e=k)
def yA.uh {k p x e K P X E i j:Int}
  (s:yA k p x e K P X E)
  (hi:-1≤ i∧i≤1)(hj:-1≤j∧j≤1):
  edge 9 7 10 k p x e i j=(edge 9 7 10 K P X E i j).map
   (fun (fx,fy,sw,v,q)=>(fx,fy,sw,v,Y3 k p x e K X E q)):=by
 obtain ⟨⟨f,g,h,l⟩,m,hp,C,ne,n,b,a,c⟩:=s
 have r:(0≤x+i∧0≤e+j)↔0≤X+i∧0≤E+j:=by omega
 obtain ⟨fx,t,u,_⟩:=YL g l hp b a hi
 obtain ⟨fy,w,y,z⟩:=YL (Int.le_trans f g) (Int.le_trans h l)
  hp (by omega) (P:=P) (fun eq=>a (by omega)) hj
 obtain ⟨sw,dx,de,d⟩:=lQ n f h t w u y
 have A:=lP dx de d (Int.le_trans (min_le_right _ _) z) c
 have B:=Zt (k:=k) (p:=p) (P:=P) m dx de
 simp only [edge,r,fx,fy,sw,A,B]
 split <;> rfl
def ZA (n m:Nat)(b B:Square):GI→GI:=
 Y3 ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y ((m-1)/2:Nat) B.x B.y
def Zo (A:Plane)(n:Nat)(b:Square):Plane:=
 A ∘ ZA n (z00 n b).1 b (z00 n b).2
private def uL {k x y:Nat}(a:12≤k)(b:y≤14):
  let e:=if y<11 then y else 11+(y-11)%3
  let E:=if (x==k) && x==y && e==11 then 12 else e
  (E=y∧y≤13)∨(y=14∧((E=11∧(x≠k∨x≠y))∨(E=12∧y=k))):=by
 have eq:(if y<11 then y else 11+(y-11)%3)=if y=14 then 11 else y:=by
  split <;> split <;> omega
 rw [eq]
 simp only [jqb,beq_iff_eq]
 split <;> split <;> omega
private def q9 {k x y E:Nat}(a:12≤k)(b:y≤14)(d:y≤x)
 (c:(E=y∧y≤13)∨(y=14∧((E=11∧(x≠k∨x≠y))∨(E=12∧y=k)))):
 let X:=if x<11 then x else max (if x==k then 12 else 11) (E+min 2 (x-y))
 E≤X∧X≤x∧X≤15∧min 11 x=min 11 X∧min 2 (x-y)=min 2 (X-E)∧
  (x=k→12≤X):=by
 simp only [beq_iff_eq]
 split
 ·omega
 split <;> omega
private def jF {n:Nat}{b:Square}(h:Tight n b):
  let m:=(z00 n b).1
  let B:=(z00 n b).2
  25≤ m∧m≤33∧B3 m B≤B3 n b∧
  yA ((n-1)/2:Nat) ((n-1)%2:Nat) b.x b.y ((m-1)/2:Nat) ((m-1)%2:Nat) B.x B.y:=by
 let k:=(n-1)/2
 let p:=(n-1)%2
 let a:=b.x==k
 let e:=if b.y<11 then b.y else 11+(b.y-11)%3
 let E:=if a && b.x==b.y && e==11 then 12 else e
 let X:=if b.x<11 then b.x else max (if a then 12 else 11) (E+min 2 (b.x-b.y))
 let K:=if a then X else max 12 (X+1)
 let P:=if a then p else 0
 let m:=2*K+P+1
 let B:Square:=⟨X,E⟩
 change 25≤ m∧m≤33∧B3 m B≤B3 n b∧
  yA k p b.x b.y ((m-1)/2:Nat) ((m-1)%2:Nat) X E
 obtain ⟨hn,hf,d,_⟩:=h
 have f:12≤k:=by omega
 have c:=hf.1
 have u:b.x≤k:=hf.2
 have i:=uL (x:=b.x) f d
 have j:(E=b.y∧b.y≤13)∨(b.y=14∧((E=11∧(b.x≠k∨b.x≠b.y))∨(E=12∧b.y=k))):=i
 obtain ⟨g,l,ux,q,r,s⟩:=q9 f d c j
 have t:X≤b.x:=l
 have v:X≤K∧12≤K∧K≤16∧2*K+P≤32∧(b.x=k↔X=K)∧(b.x=k→p=P)∧P≤1:=by
  change X≤15 at ux
  change b.x=k→12≤X at s
  simp only [K,P,a,beq_iff_eq]
  split <;> omega
 have hm:25≤ m:=by omega
 have hF:FI m B:=⟨g,by change X≤ _;omega⟩
 refine ⟨hm,by omega,?_,?_⟩
 ·rw [Fe (jp (by decide) hn) hf,Fe (jp (by decide) hm) hF]
  exact Nat.add_le_add (Nat.div_le_div_right (k0 8 (show E≤b.y by omega))) t
 ·change min 11 b.x=min 11 X at q
  change min 2 (b.x-b.y)=min 2 (X-E) at r
  change E≤X at g
  constructor <;> omega
def aE (A:Plane){n:Nat}{b:Square}(h:Tight n b):
 xG A (Zo A n b) n (z00 n b).1 b (z00 n b).2:=by
 obtain ⟨hm,_,zp8,a⟩:=jF h
 have c:=a.order
 apply xG.tZ A _ h.1 hm h.2.1 _ zp8
 ·have:=a.zAG;omega
 ·have:=a.zAF;omega
 ·exact Zt a.small (by omega) (by omega)
 ·exact fun _ i j=>a.uh i j
 ·unfold FI;omega
def nQ {A:Plane}{n:Nat}{b:Square}(h:Tight n b)
 (a:U5 (Zo A n b) (z00 n b).1 (z00 n b).2):
 y9 A n b:=
 ⟨_,_,_,aE A h,a⟩
end Bn.AY
namespace Bn.AY
def Qw (P:Ds)(n:Nat)(b:Square):Ds:=
 P ∘ ZA n (z00 n b).1 b (z00 n b).2
def routed (m:Nat)(B:Square)(j:KS):Bool:=
 let n:=j.1
 let b:=j.2
 decide (25≤n∧(b.y≤b.x∧b.x≤(n-1)/2)∧b.y≤14∧
 b.x≤b.y+12∧(n-1)/2≤ max 12 (b.x+8)∧z00 n b=(m,B))
def lM {P:Ds}{m:Nat}{B:Square}{jobs:List KS}
 (h:jobs.all (routed m B)=true)
 (pay:∀ j ∈ jobs,U5 (Dd (Qw P j.1 j.2)) m B):
 z05 (Dd P) (RY jobs):=by
 apply jW
 intro j a
 have b:=List.all_eq_true.mp h j a
 simp only [routed,decide_eq_true_eq] at b
 obtain ⟨hn,hf,c,d,e,eq⟩:=b
 apply nQ ⟨hn,hf,c,d,e⟩
 rw [eq]
 exact pay _ a
end Bn.AY
namespace Bn.AY
open Bn.DE Bn.Aw
def YD (x:Nat):Nat:=
 AQ (E3 x) fun y=>y ||| (DZ (Bj (441*289)) 0 y*DG)
def TK (datum:Nat→Nat)(b:List Nat):Nat:=
 match b with
 | [i]=>datum i
 | _=>b.foldl (fun a i=>
  FJ (Bj (441*289)) (DY (441*289)) a (YD (datum i))) 0
def Yh {datum:Nat→Nat}{b:List Nat}{i k:Nat}
  (hi:i ∈ b)(f:k<441*289):
  let q:=AH (E3 (TK datum b)) k
  let p:=AH (E3 (datum i)) k
  5≤q→q≤118→5≤p∧p≤q:=by
 dsimp only [TK]
 split
 ·rename_i j
  have h:i=j:=by simpa using hi
  subst i
  exact fun h _=>⟨h,jn _⟩
 simp only [YD,Bd]
 let zp8:=fun j=>let word:=E3 (datum j)
  word ||| (DZ (Bj (441*289)) 0 word*DG)
 have d:=VG (n:=441*289) zp8 b
  (fun j _=>(Nu (LH (datum j))).1.1) 0
  ⟨by exact Nat.two_pow_pos _,by simp [AH]⟩
 let raw:=b.foldl (fun a j=>FJ (Bj (441*289)) (DY (441*289)) a (zp8 j)) 0
 change 5≤AH (E3 raw) k→AH (E3 raw) k≤118→ _
 have e:5≤AH (E3 raw) k→E3 raw=raw:=by
  simp only [E3,Bd]
  split <;> simp [AH]
 intro l
 rw [e l]
 intro t
 have u:AH (zp8 i) k≤AH raw k:=
  ((d.2 k f (AH raw k)).mp (jn _)).2 i hi
 obtain ⟨m,g⟩:=Nu (LH (datum i))
 have r:E4 (AH (zp8 i) k):=m.2 k f
 unfold E4 at r
 have c:AH (E3 (datum i)) k≠0:=by
  intro s
  have h:AH (zp8 i) k=123:=(g _ f).trans (if_pos s)
  omega
 have eq:AH (zp8 i) k=AH (E3 (datum i)) k:=(g _ f).trans (if_neg c)
 omega
def qZ (tag:Ds)(datum:Nat→Nat)(jobs:List KS):Ds:=
 fun key=>TK datum ((jobs.map fun j=>Qw tag j.1 j.2 key).eraseDups)
def aO (n:Nat)(b:Square)(w:vh)(g:x7)
 (a source:Nat)(Q:Ds):Bool:=
 let c:=fun u=>E3 (Q (Dp n (rnK n u)))
 AQ (Fv n b (E3 source)) fun assigned=>
 AQ (Fn n 9 b g (Y6 n b c)) fun post=>
 AQ (En w post) fun out=>
 UC (441*(Dr n b.y*Dr n b.x)) assigned out a
private def swK (datum:Nat→Nat)(b:List Nat):Nat:=
 match b with
 | [i]=>datum i
 | _=>E3 (b.foldl (fun a i=>
  FJ (Bj (441*289)) (DY (441*289)) a (Y8 (datum i))) 0)
private def swK_eq {datum:Nat→Nat}(ok:∀ i,E3 (datum i)=datum i)(b:List Nat):
 swK datum b=E3 (TK datum b):=by
 cases b with
 | nil=>rfl
 | cons i is=>
  cases is with
  | nil=>exact (ok i).symm
  | cons j js=>simp only [swK,TK,YD,Y8,Bd,ok]
private def swO (n:Nat)(b:Square)(w:vh)(g:x7)
 (a i:Nat)(tag:Ds)(datum:Nat→Nat)(jobs:List KS):Bool:=
 let c:=fun u=>swK datum ((jobs.map fun j=>
  Qw tag j.1 j.2 (Dp n (rnK n u))).eraseDups)
 AQ (Fv n b (datum i)) fun assigned=>
 AQ (Fn n 9 b g (Y6 n b c)) fun post=>
 AQ (En w post) fun out=>
 UC (441*(Dr n b.y*Dr n b.x)) assigned out a
private def swO_eq {datum:Nat→Nat}(ok:∀ i,E3 (datum i)=datum i)
 (n:Nat)(b:Square)(w:vh)(g:x7)(a i:Nat)(tag:Ds)(jobs:List KS):
 swO n b w g a i tag datum jobs=aO n b w g a (datum i) (qZ tag datum jobs):=by
 simp only [swO,aO,qZ,swK_eq ok,ok]
private def syDir (rep:Nat)(first up:Bool):yT:=
 let g:=if first then G9 21 else KV 21
 let f:=g 0 1 ||| g 20 21
 let e:=if up then g 1 2 else g 19 20
 let d:=if up then g 2 20 else g 1 19
 let tail:=WS 21 first (if up then 19 else 1)*rep
 ⟨(f ||| e)*rep*bad,d*rep*bad,tail⟩
private def syLoad (m:yT)(k:yT→Nat):Nat:=
 AQ m.fixed fun a=>AQ m.moved fun b=>AQ m.tail fun c=>k ⟨a,b,c⟩
private def syMoves:List vT→(List (vT×Nat×Nat)→Nat)→Nat
 | [],k=>k []
 | r::rs,k=>
  AQ (r.legal) fun f=>AQ (r.legal*r.delta.natAbs) fun t=>
  syMoves rs fun q=>k ((r,f,t)::q)
private def syMovesEq (rs:List vT)(k:List (vT×Nat×Nat)→Nat):
 syMoves rs k=k (rs.map fun r=>(r,r.legal,r.legal*r.delta.natAbs)):=by
 induction rs generalizing k with
 | nil=>rfl
 | cons r rs ih=>simp only [syMoves,Bd,ih,List.map_cons]
structure sy4 where
 xu:yT
 xd:yT
 yu:yT
 yd:yT
 guard:Nat
 head:Nat
 low:Nat
 active:Nat
 deny:Nat
 mate:Nat
 moves:List (vT×Nat×Nat)
private def syPure (g:x7):sy4:=
 ⟨syDir g.rep true true,syDir g.rep true false,
  syDir g.rep false true,syDir g.rep false false,
  (z01 21*g.rep)<<< EH,g.all<<< EH,g.all*bad,
  (g.all*bad) ^^^ (g.reject*bad),g.reject*DG,g.mate*g.x5,
  g.xB.map fun r=>(r,r.legal,r.legal*r.delta.natAbs)⟩
private def syForce (g:x7)(k:sy4→Nat):Nat:=
 syLoad (syDir g.rep true true) fun xu=>
 syLoad (syDir g.rep true false) fun xd=>
 syLoad (syDir g.rep false true) fun yu=>
 syLoad (syDir g.rep false false) fun yd=>
 AQ ((z01 21*g.rep)<<< EH) fun guard=>
 AQ (g.all<<< EH) fun head=>AQ (g.all*bad) fun low=>
 AQ (low ^^^ (g.reject*bad)) fun active=>
 AQ (g.reject*DG) fun deny=>AQ (g.mate*g.x5) fun mate=>
 syMoves g.xB fun moves=>k ⟨xu,xd,yu,yd,guard,head,low,active,deny,mate,moves⟩
private def syForceEq (g:x7)(k:sy4→Nat):syForce g k=k (syPure g):=by
 simp only [syForce,syLoad,Bd,syMovesEq,syPure] <;> rfl
private def syGet (v:sy4)(first up:Bool):yT:=
 if first then (if up then v.xu else v.xd) else (if up then v.yu else v.yd)
private def syGetEq (g:x7)(first up:Bool):
 syGet (syPure g) first up=syDir g.rep first up:=by
 cases first <;> cases up <;> rfl
private def syIp (n a b:Nat)(first:Bool)(v:sy4)(child:Nat):Nat:=
 if a=b then child else
 let up:=decide (a<b)
 let y:=syGet v first up
 let bits:=AN*(if first then 21 else 1)
 AQ child fun x=>
 AQ ((x &&& y.fixed) ||| (shift (!up) bits x &&& y.moved)) fun p=>
 let h:=if up then decide (a+9+1<n-1) else decide (9+2≤a)
 if h then spRise v.guard p y.tail x else p
private def syIpEq (n a b:Nat)(first:Bool)(g:x7)(child:Nat):
 syIp n a b first (syPure g) child=Ip n 9 a b g.rep first child:=by
 simp only [syIp,Ip,syGetEq,syDir] <;> rfl
private def syFn (n:Nat)(b:Square)(g:x7)(d:vT→Nat)(v:sy4):Nat:=
 AQ (v.moves.foldl (fun best z=>
 let r:=z.1
 AQ (d r) fun rnK=>
 AQ (orFast g.R g.rep r.sw r.fx r.fy rnK) fun incoming=>
 let a:=incoming ||| (DZ v.head 0 incoming*DG)
 let y:=syIp n b.y r.u.y false v a
 let t:=syIp n b.x r.u.x true v y
 AQ best fun k=>spRise v.head k z.2.1 (if r.delta<0 then t-z.2.2 else t+z.2.2)) 0) fun best=>
 (best &&& v.active) ||| v.deny ||| v.mate
private def syFnEq (n:Nat)(b:Square)(g:x7)(d:vT→Nat):
 syFn n b g d (syPure g)=Fn n 9 b g d:=by
 simp only [syFn,syIpEq,Fn,IG,Bd,Bv] <;> simp only [syPure,List.foldl_map] <;> rfl
private def syO (v:sy4)(n:Nat)(b:Square)(w:vh)(g:x7)
 (a i:Nat)(tag:Ds)(datum:Nat→Nat)(jobs:List KS):Bool:=
 let c:=fun u=>swK datum ((jobs.map fun j=>
  Qw tag j.1 j.2 (Dp n (rnK n u))).eraseDups)
 AQ (Fv n b (datum i)) fun assigned=>
 AQ (syFn n b g (Y6 n b c) v) fun post=>
 AQ (En w post) fun out=>
 UC (441*(Dr n b.y*Dr n b.x)) assigned out a
private def syOE (n:Nat)(b:Square)(w:vh)(g:x7)(a i:Nat)(tag:Ds)
 (datum:Nat→Nat)(jobs:List KS):
 syO (syPure g) n b w g a i tag datum jobs=swO n b w g a i tag datum jobs:=by
 simp only [syO,swO,syFnEq]
def Pz (tag:Ds)(datum:Nat→Nat)(m:Nat)(B:Square)
 (jobs:List KS):Bool:=
 let source:=fun j:KS=>Qw tag j.1 j.2 (Dp m B)
 jobs.isEmpty || jobs.all (routed m B) && decide (B.x+10≤ m∧B.y+10≤ m) &&
 (Vz m B (fun w g=>
  AQ (KG m B) fun terms=>
  syForce g fun kit=>
  if (jobs.map source).eraseDups.all (fun i=>
  syO kit m B w g terms i tag datum
   (jobs.filter fun j=>source j==i)) then 1 else 0)==1)
def aP {n:Nat}{b:Square}{w:vh}{P Q:Ds}
  (r:O7 n 9 b (B8 n 9 b) w)
  (z:∀ key i,i<441*289→
   let q:=AH (E3 (Q key)) i
   let p:=AH (E3 (P key)) i
   5≤q→q≤118→5≤p∧p≤q)
  (f:aO n b w (DB n 9 b (B8 n 9 b))
   (KG n b) (P (Dp n b)) Q=true):U5 (Dd P) n b:=by
 let c:=fun u=>E3 (Q (Dp n (rnK n u)))
 have s:=jv (n:=n) (b:=b) (pages:=c)
  (TW Q n) (fun _ _=>J5 Q n _)
 have hf:JE n 9 b (B8 n 9 b) (PX0 (Dd P) n)
   (Y6 n b c):=by
  intro u t
  refine ⟨(s u t).1,?_⟩
  intro k A j g
  dsimp only
  intro lo hi
  obtain ⟨l,e⟩:=(s u t).2 k A j g lo hi
  let v:=AO n (zp0 n u) u
  let a:=AO n (zp0 n u) (B8 n 9 b)[k]
  have eq:=(J5 Q n v).2 a j g
  rw [eq] at l e
  rw [(J5 P n v).2 a j g]
  split
  ·next h=>
   have E:=(IL v a).mp h
   have d:BL (a.x+8-v.x) (a.y+8-v.y) j<441*289:=by
    unfold BL
    omega
   simp only [h,if_true] at l e
   obtain ⟨p,q⟩:=z _ _ d l (jp e hi)
   exact ⟨p,jp q e⟩
  ·next h=>simp [h] at l
 have B:(B8 n 9 b).length=Dr n b.y*Dr n b.x:=DS _ _ _ _
 simp only [aO,Bd] at f
 rw [←B] at f
 have C:=(r _ (NV n 9 b hf).1).1
 refine ⟨w,_,r,hf,?_⟩
 intro W R D _ m
 exact lA (TW P n) (J5 P n b) C f W R D m
def Ue {tag:Ds}{datum:Nat→Nat}
  {m:Nat}{B:Square}{jobs:List KS}
  (ok:∀ i,E3 (datum i)=datum i)
  (c:Pz tag datum m B jobs=true):
  z05 (Dd (datum ∘ tag)) (RY jobs):=by
 by_cases l:jobs=[]
 · subst jobs
   exact jW (jobs:=[]) (by simp)
 have hn:jobs.isEmpty=false:=by cases jobs <;> simp_all
 simp only [Pz,hn,Bool.false_or,jqb,decide_eq_true_eq,beq_iff_eq] at c
 obtain ⟨⟨a,e,b⟩,h⟩:=c
 apply lM a
 intro j d
 obtain ⟨w,f,k⟩:=W0 e b
 rw [k,Bd,syForceEq] at h
 split at h
 ·next good=>
  have g:=List.all_eq_true.mp good (Qw tag j.1 j.2 (Dp m B))
   (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨j,d,rfl⟩))
  rw [syOE,swO_eq ok] at g
  refine aP f ?_ g
  intro key i hi
  apply Yh (datum:=datum) (i:=Qw tag j.1 j.2 key) _ hi
  exact List.mem_eraseDups.mpr
   (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨d,beq_self_eq_true _⟩,rfl⟩)
 ·contradiction
end Bn.AY
namespace Bn.AY
def Q9 (q:GI):Nat:=
 let (_,x,e,g,h,a,r):=q
 Eh (if g=7 then (0,x,e,g,h,a,r) else q)
def Z5 (a:Array Nat)(pages:Array (Array Nat))(tag:Nat):Nat:=
 let i:=((a.getD (tag/1024) 0)>>>(10*(tag%1024)))&&&1023
 if i=0 then 0 else n6 32 pages (i-1)
def Iw (s:Nat):KS:=(s%71,⟨(s/71)%32,s/(71*32)⟩)
def Xv (width:Nat):Array (Nat×List Nat):=
 let rows:=Fo.flatMap fun (k,b)=>
 ([2*k+1,2*k+2]:List Nat).map fun n=>
  let (m,B):=z00 n b
  (MQ m B,Q9 (Dp n b),MQ n b)
 let order:=rows.mergeSort fun a b=>a.1<b.1 || (a.1==b.1 && a.2.1≤b.2.1)
 let c:=order.splitBy fun a b=>a.1==b.1
 (c.flatMap fun us=>
 let d:=us.splitBy fun a b=>a.2.1==b.2.1
 let key:=(us.headD (0,0,0)).1
 (jqd ((d.length+width-1)/width)).map fun i=>
  (key,((d.drop (i*width)).take width).flatMap fun xs=>xs.map (·.2.2))).toArray
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def jd:Array (Nat×List Nat):=eval% Xv 4
def packet (i:Nat):=jd.getD i (25,[])
def YK (datum:Nat→Nat)(i:Nat):Bool:=
 let (m,B):=Iw (packet i).1
 Pz Q9 datum m B ((packet i).2.map Iw)
def Lm:Nat→Nat→Nat
 | 0,i=>RY ((packet i).2.map Iw)
 | d+1,i=>Lm d (2*i) ||| Lm d (2*i+1)
def O5 (datum:Nat→Nat)(d i:Nat):Prop:=
 z05 (Dd (datum ∘ Q9)) (Lm d i)
private def swNode (d i:Nat):Prop:=
 ∀ j,j<32*2^d→Bn.Aw.z09 (441*289) (n6 32 VN (i+j))=true
private def swJoin {d i:Nat}
 (a:swNode d i)(b:swNode d (i+32*2^d)):swNode (d+1) i:=by
 intro j h
 rw [Nat.pow_succ] at h
 by_cases e:j<32*2^d
 ·exact a j e
 ·have w:=b (j-32*2^d) (by omega)
  rwa [show i+32*2^d+(j-32*2^d)=i+j by omega] at w
private def swLeaf {i:Nat}
 (h:(jqd 32).all (fun j=>Bn.Aw.z09 (441*289) (n6 32 VN (i+j)))=true):
 swNode 0 i:=by
 intro j e
 exact List.all_eq_true.mp h j (List.mem_range.mpr e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem swPass:swNode 5 0:=by
 iterate 5 all_goals apply swJoin
 all_goals (apply swLeaf; decide+kernel)
private def swOK (tag:Nat):E3 (Z5 VL VN tag)=Z5 VL VN tag:=by
 let i:=((VL.getD (tag/1024) 0)>>>(10*(tag%1024)))&&&1023
 have hi:i<1024:=jj _ (by decide:1023<2^10)
 change E3 (if i=0 then 0 else n6 32 VN (i-1))=(if i=0 then 0 else n6 32 VN (i-1))
 by_cases e:i=0
 ·simp only [if_pos e,E3,Bn.DE.Bd,ite_self]
 ·have h:=swPass (i-1) (show i-1<1024 by omega)
  rw [Nat.zero_add] at h
  simp only [if_neg e,E3,Bn.DE.Bd,h,if_true]
def v7 {i:Nat}(h:YK (Z5 VL VN) i=true):
  O5 (Z5 VL VN) 0 i:=by
 unfold YK at h
 unfold O5
 rw [Lm]
 exact Ue (m:=(Iw (packet i).1).1)
  (B:=(Iw (packet i).1).2) (jobs:=((packet i).2.map Iw)) swOK h
def Nt {datum:Nat→Nat}{d i:Nat}(a:O5 datum d (2*i))
 (b:O5 datum d (2*i+1)):O5 datum (d+1) i:=
 z05.merge a b
private def T0 (i:Nat):List KS:=
 let a:=Fo.drop (512*i)
 if i=2 then a else a.take 512
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def T1:Array Nat:=eval% (Array.range 19).map fun i=>
 if i<16 then Lm 5 i else Mb (T0 (i-16))
private def T2 (i:Nat):Nat:=T1.getD i 0
private def T3:Nat→Nat→Nat
 | 0,i=>T2 i
 | d+1,i=>T3 d (2*i)|||T3 d (2*i+1)
private def T4 {d i:Nat}
 (a:Lm (d+5) (2*i)=T3 d (2*i))(b:Lm (d+5) (2*i+1)=T3 d (2*i+1)):
 Lm (d+6) i=T3 (d+1) i:=congrArg₂ Nat.lor a b
private def T5 (a b:List KS):Mb (a++b)=Mb a|||Mb b:=by
 induction a with
 |nil=>simp [Mb]
 |cons x xs ih=>
  simp only [Mb,List.cons_append,List.foldr_cons] at *
  rw [ih,Nat.or_assoc]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
def SJ:Mb Fo &&& Lm 9 0=Mb Fo:=by
 have l:Lm 9 0=T3 4 0:=by
  apply T4 <;> apply T4 <;> apply T4 <;> apply T4 <;> decide+kernel
 have g:Fo=T0 0++T0 1++T0 2:=by
  change Fo=Fo.take 512++(Fo.drop 512).take 512++Fo.drop 1024
  have e:(Fo.drop 512).drop 512=Fo.drop 1024:=List.drop_drop
  rw [List.append_assoc,←e,List.take_append_drop,List.take_append_drop]
 have a:Mb (T0 0)=T2 16:=by decide+kernel
 have b:Mb (T0 1)=T2 17:=by decide+kernel
 have c:Mb (T0 2)=T2 18:=by decide+kernel
 rw [l,g,T5,T5,a,b,c] <;> decide+kernel
def qK {datum:Nat→Nat}(h:O5 datum 9 0):
 z04 (Dd (datum ∘ Q9)):=z05.atlas h SJ
def Uw:Ds:=Z5 VL VN ∘ Q9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
mutual
 theorem h2b:O5 (Z5 VL VN) 7 0:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
 theorem h2c:O5 (Z5 VL VN) 7 1:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
 theorem h2d:O5 (Z5 VL VN) 7 2:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
 theorem h2e:O5 (Z5 VL VN) 7 3:=by
  iterate 7 all_goals apply Nt
  all_goals (apply v7; decide+kernel)
end
def bR:z04 (Dd Uw):=qK (Nt (Nt h2b h2c) (Nt h2d h2e))
end Bn.AY
namespace OMA.B7
open Bn.DX Bn.AY Bn.Aw
def JM (e b g:Int):Int×Int×Int:=
 let E:=if e<11 then e else 12+e%3
 let fixed:=b<3∨e+b<11
 let a:=if fixed then b else max 3 (11-E)
 let c:=min 7 g
 let L:=max (min 7 (b+g)) (12-E)
 let B:=if fixed then a else max a (L-c)
 let J:=if g<7 then g else max 7 (L-B)
 (E,B,J)
structure vX (e b g E B J:Int):Prop where
 scan:x6 E B J
 near:min 11 E=min 11 e
 far:min 11 (E+B)=min 11 (e+b)
 gap:min 7 J=min 7 g
 depth:min 7 (B+J)=min 7 (b+g)
 angle:min 3 B=min 3 b
 residue:E%3=e%3
 zAB:J≤g
 z7:B+J≤b+g
private theorem opSmall {e E b:Int}(k:0≤ e)(l:0≤ b)(m:0≤ E)
 (h:min 11 E=min 11 e):
 let a:=if b<3∨e+b<11 then b else max 3 (11-E)
 0≤ a∧a≤ b∧a≤11∧min 3 a=min 3 b∧min 11 (E+a)=min 11 (e+b)∧
  ((b<3∨e+b<11)→a=b):=by
 dsimp only
 split <;> omega
private theorem opMid {e b g E L a:Int}(m:0≤ g)(ub:L≤12)(la:L≤ b+g)
 (i:0≤ a∧a≤ b∧a≤11∧min 3 a=min 3 b∧min 11 (E+a)=min 11 (e+b)∧
  ((b<3∨e+b<11)→a=b)):
 let B:=if b<3∨e+b<11 then a else max a (L-min 7 g)
 0≤ B∧B≤12∧min 3 B=min 3 b∧min 11 (E+B)=min 11 (e+b)∧
  L≤ B+g∧B+min 7 g≤ b+g:=by
 obtain ⟨na,ab,ma,sm,cut,eq⟩:=i
 dsimp only
 split
 ·next f=>
  have t:=eq f
  exact ⟨na,le_trans ma (by decide),sm,cut,by rw [t];exact la,
   by rw [t];exact Int.add_le_add_left (min_le_right _ _) _⟩
 ·clear eq
  omega
private theorem opHigh {g b L B:Int}(m:0≤ g)(ub:L≤12)(la:L≤ b+g)
 (lo:L≤ B+g)(hi:B+min 7 g≤ b+g):
 let J:=if g<7 then g else max 7 (L-B)
 0≤ J∧J≤ g∧min 7 J=min 7 g∧J≤ max 7 (20-B)∧L≤ B+J∧B+J≤ b+g:=by
 dsimp only
 split <;> omega
def OP {e b g:Int}(k:0≤ e)(l:0≤ b)(m:0≤ g)
  (n:12≤e+b+g):
  let (E,B,J):=JM e b g
  vX e b g E B J:=by
 unfold JM
 dsimp only
 let E:=if e<11 then e else 12+e%3
 let fixed:=b<3∨e+b<11
 let a:=if fixed then b else max 3 (11-E)
 let f:=min 7 g
 let L:=max (min 7 (b+g)) (12-E)
 let B:=if fixed then a else max a (L-f)
 let J:=if g<7 then g else max 7 (L-B)
 change vX e b g E B J
 have c:0≤E∧E≤14∧min 11 E=min 11 e∧E%3=e%3∧12≤E+b+g:=by
  dsimp only [E]
  split <;> omega
 have lo:0≤L∧L≤12∧L≤b+g∧min 7 (b+g)≤L∧12-E≤L:=by
  dsimp only [L]
  omega
 have i:=opSmall k l c.1 c.2.2.1
 obtain ⟨nB,tB,sm,far,lg,up⟩:=opMid m lo.2.1 lo.2.2.1 i
 obtain ⟨nJ,bJ,gap,bd,sum,down⟩:=opHigh m lo.2.1 lo.2.2.1 lg up
 have size:12≤ E+B+J:=by
  have u:12-E≤ B+J:=le_trans lo.2.2.2.2 sum
  rw [add_assoc,add_comm E]
  exact sub_le_iff_le_add.mp u
 have deep:min 7 (B+J)=min 7 (b+g):=by
  have u:min 7 (b+g)≤ B+J:=le_trans lo.2.2.2.1 sum
  exact le_antisymm (min_le_min_left _ down) (le_min (min_le_left _ _) u)
 exact ⟨⟨c.1,nB,nJ,c.2.1,le_trans (le_trans tB (by decide: (12:Int)≤14))
   (le_max_left _ _),bd,size⟩,c.2.2.1,far,gap,deep,sm,c.2.2.2.1,bJ,down⟩
def vX.Wh {e b g E B J r:Int}
  (h:vX e b g E B J):
  Eh (key 9 7 10 (e+b+g) r (e+b) e)=
   Eh (key 9 7 10 (E+B+J) r (E+B) E):=by
 unfold Eh key
 have a:min 3 (min 10 b).toNat=min 3 (min 10 B).toNat:=by
  have:=h.angle
  omega
 simp only [show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
  show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
  show e+b-e=b by omega,show E+B-E=B by omega,
  show (9:Int)+2=11 by decide,h.near,h.far,h.gap,h.depth,h.residue,a]
def vX.qd {e b g E B J:Int}(h:vX e b g E B J):
  Ez J=Ez g:=by
 have flag:decide (6≤J)=decide (6≤g):=by
  simp only [decide_eq_decide]
  have:=h.gap
  omega
 unfold Ez
 rw [flag]
def vX.n7 {e b g E B J r d:Int}{f:Bool}
 (h:vX e b g E B J)(hr:0≤ r)(hd:d=5∨d=6):
 Dz B J r d f=Dz b g r d f:=by
 have a:(d≤J+r)↔d≤g+r:=by have:=h.gap;omega
 have z:(d≤B+J+r)↔d≤b+g+r:=by have:=h.depth;omega
 simp only [Dz,a,z]
end OMA.B7
namespace OMA.B7
private def Ij (delta X r:Int):Int:=
 3*delta-8*delta/3+2*r-(2*(X+delta)+r+1)/6
private def KI (X g r p q:Int):Int:=
 min (Dl r X q) (X-g+Dl r g p)
private def Uj {X Y g J r p q:Int}
  (c:Y≤X)(d:J≤g):
  KI X g r p q-KI Y J r p q≤2*(X-Y)+(g-J):=by
 have a:Dl r X q-Dl r Y q≤2*(X-Y):=by
  unfold Dl
  omega
 have b:(X-g+Dl r g p)-(Y-J+Dl r J p)≤X-Y+(g-J):=by
  unfold Dl
  omega
 unfold KI
 omega
private def Mr {δ X Y r:Int}(a:Y≤X):
 Ij δ Y r-Ij δ X r≤X-Y:=by
 unfold Ij
 omega
private def PZ (e b g r p q:Int)(hr:0≤ r)(a:r≤1):
  z03 e b g r (vP e b g r q p+2)=
   4*(b+g)+g+Ij (e%3) (b+g) r-KI (b+g) g r p q-2:=by
 have f:vP e b g r q p=e+KI (b+g) g r p q:=by
  unfold vP KI
  rw [show b+g-g=b by omega]
  omega
 rw [f]
 unfold z03 clock Ij
 omega
private def OC (e b g r d:Int)(f:Bool)(hr:0≤ r)(a:r≤1):
 z03 e b g r (Bw e b g r d f)=
  3*(b+g)+g+Ij (e%3) (b+g) r-(if f then g else b+g)-r-4+d:=by
 unfold z03 clock Ij Bw
 cases f <;> simp only [j0,if_false,if_true] <;> omega
def vX.lV {e b g E B J r p q:Int}(h:vX e b g E B J)
 (hr:0≤ r)(rr:r≤1):
 z03 E B J r (vP E B J r q p+2)+(b+g-(B+J))≤z03 e b g r (vP e b g r q p+2):=by
 rw [PZ _ _ _ _ _ _ hr rr,PZ _ _ _ _ _ _ hr rr,h.residue]
 have a:=Uj (r:=r) (p:=p) (q:=q) h.z7 h.zAB
 have z:=Mr (r:=r) (δ:=e%3) h.z7
 have x:=h.z7
 have j:=h.zAB
 omega
def vX.jL {e b g E B J r d:Int}(h:vX e b g E B J)
 (hr:0≤ r)(rr:r≤1)(f:Bool):
 z03 E B J r (Bw E B J r d f)+(b+g-(B+J))≤
  z03 e b g r (Bw e b g r d f):=by
 rw [OC _ _ _ _ _ _ hr rr,OC _ _ _ _ _ _ hr rr,h.residue]
 have z:=Mr (r:=r) (δ:=e%3) h.z7
 have a:=h.zAB
 have c:=h.z7
 cases f <;> simp only [j0,if_false,if_true] <;> omega
end OMA.B7
namespace OMA.B7
open Bn.D9 Bn.DX Bn.AY Bn.Aw
def vX.vI {e b g E B J r:Int}(h:vX e b g E B J)
  (tag:GI→Nat)
  (share:∀ s x y v X a z:Int,
   tag (s,x,y,v,X,a,z)=
    Eh (if v=7 then (0,x,y,v,X,a,z) else (s,x,y,v,X,a,z))):
  tag (key 9 7 10 (e+b+g) r (e+b) e)=
   tag (key 9 7 10 (E+B+J) r (E+B) E):=by
 simp only [key,show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
  show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
  show e+b-e=b by omega,show E+B-E=B by omega,share,h.gap]
 split
 ·next hh=>
  have eq:=h.Wh (r:=0)
  simpa only [key,show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
   show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
   show e+b-e=b by omega,show E+B-E=B by omega,h.gap] using eq
 ·next hh=>
  have eq:=h.Wh (r:=r)
  simpa only [key,show e+b+g-(e+b)=g by omega,show e+b+g-e=b+g by omega,
   show E+B+J-(E+B)=J by omega,show E+B+J-E=B+J by omega,
   show e+b-e=b by omega,show E+B-E=B by omega,h.gap] using eq
def vX.legal {e b g E B J r p q a z:Int}(h:vX e b g E B J)
  (_he:0≤e)(hb:0≤b)(hg:0≤g)(hk:12≤e+b+g)
  (hr:0≤ r)(hp:-6≤p∧p≤6)(hq:-6≤q∧q≤6):
  Dk e b g r p q a z↔Dk E B J r p q a z:=by
 obtain ⟨t,u,v,_,_,_,w⟩:=h.scan
 have x:=rim9 hk hr hb hg
 have y:=rim9 w hr u v
 have f:=GZ x.1 y.1 h.far.symm
 have i:=GZ x.2 y.2 h.near.symm
 obtain ⟨j,m⟩:=Ih (e:=p) f (by omega) (by omega)
 obtain ⟨k,s⟩:=Ih (e:=q) i (by omega) (by omega)
 obtain ⟨_,l⟩:=Ih (e:=0) f (by omega) (by omega)
 obtain ⟨_,d⟩:=Ih (e:=0) i (by omega) (by omega)
 simp only [Int.add_zero] at l d
 unfold Dk
 dsimp only [OMA.Bq.AS,OMA.Bq.Ac]
 rw [j,k,Fd f a,Fd i z,m,s,l,d]
end OMA.B7
namespace OMA.B7
open Bn.DE Bn.Aw Bn.AY Bn.DX
private def niPair {x y:Nat} (h:1 &&& (x ||| y)=0):
 1 &&& x=0∧1 &&& y=0:=by
 have e:(1:Nat) &&& (x ||| y)=(1 &&& x) ||| (1 &&& y):=by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [kh,kl]
  cases (1:Nat).testBit k <;> simp
 rw [e,Nat.or_eq_zero_iff] at h
 exact h
private def niBit (x:Nat)(h:1 &&& (1 ^^^ (1 &&& x))=0):
 1 ^^^ (1 &&& x)=0:=by
 have u:1 &&& x≤1:=ji
 rcases (show 1 &&& x=0∨1 &&& x=1 by omega) with e|e
 ·rw [e] at h
  exact j2 ((by decide:(1:Nat) &&& (1 ^^^ 0)≠0) h)
 ·rw [e] <;> decide
private def niMh {m d raw a i:Nat}(c:AH d i=1)
 (h:1 &&& AH (Mh m d raw a) i=0):AH (Mh m d raw a) i=0:=by
 rw [Mh,IE,EK,c] at h ⊢
 exact niBit _ h
private def l6 {c:Type}{xs:List c}{f:c→Nat}{i:Nat}
 (eq:1 &&& AH (xs.foldr (fun a x=>f a ||| x) 0) i=0){a:c}(h:a∈xs):
 1 &&& AH (f a) i=0:=by
 induction xs with
 | nil=>cases h
 | cons b bs ih=>
  simp only [List.foldr_cons,GC] at eq
  have E:=niPair eq
  rcases List.mem_cons.mp h with rfl|tail
  ·exact E.1
  ·exact ih E.2 tail
def vX.paid {P:Ds}{e b g E B J r p q a z:Int}{t:vY}
  (h:vX e b g E B J)
  (he:0≤e)(hb:0≤b)(hg:0≤g)(hk:12≤e+b+g)(hr:0≤ r)(rr:r≤1)
  (ha:-10≤a∧a≤10)(hz:-10≤z∧z≤10)
  (off:(p,q)∈Ec)(legal:Dk e b g r p q a z)
  (vq:t∈F8 e b g r p q)
  (shared:P (key 9 7 10 (e+b+g) r (e+b) e)=P (key 9 7 10 (E+B+J) r (E+B) E))
  (good:AH (Ni E B J r (E3 (P (key 9 7 10 (E+B+J) r (E+B) E))))
   (441*Gb E B J r p q+ix 21 (Dm a z))=0):
  let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent:=by
 let n:=Jb E B J r
 let C:=Gm E B
 let j:=Gb E B J r p q
 let i:=ix 21 (Dm a z)
 let size:=441*289
 let k:=E3 (P (key 9 7 10 (E+B+J) r (E+B) E))
 let idx:=BL (p+8).toNat (q+8).toNat i
 obtain ⟨U,V,W,_,_,_,kp⟩:=h.scan
 obtain ⟨hp,T,X⟩:=OQ off
 have s:=(h.legal he hb hg hk hr hp T).mp legal
 obtain ⟨S,H,m⟩:=XC U V W kp hr off s ha hz
 have K:i<441:=BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega)
 have u:idx< size:=by dsimp only [idx,size,BL];omega
 have L:Ao size k:=(LH (P (key 9 7 10 (E+B+J) r (E+B) E))).1
 have A:E9 (Dd P) e b g r p q a z=AH k idx:=by
  have hn:max p.natAbs q.natAbs<9:=by omega
  unfold E9 Dd
  rw [if_pos hn,shared]
  change AH (slice k (BL (p+8).toNat (q+8).toNat 0) 441) i=AH k idx
  simpa only [idx,BL,Nat.add_zero] using Ku k (BL (p+8).toNat (q+8).toNat 0) K
 change AH (Fj n C &&& Fv n C (niRaw E B J r k)) (441*j+i)=0 at good
 rw [EK,H,m] at good
 change 1 &&& AH (niRaw E B J r k) idx=0 at good
 simp only [niRaw,h2M,Bd,GC] at good
 have both:=niPair good
 rw [F8,List.mem_append] at vq
 rcases vq with walk|chase
 ·have w:=WK walk
  have gap:2≤ max |p| |q|:=by
   by_contra! small
   have Z:=abs_lt.mp (lt_of_le_of_lt (le_max_left |p| |q|) small)
   have aq:=abs_lt.mp (lt_of_le_of_lt (le_max_right |p| |q|) small)
   omega
  have M:=WI hp T gap w.2.1 w.1 K
  have F:AH (Ez J) idx=1:=by rw [h.qd];exact M
  have pay:=QO L (Nb E B J r).1 u F
   (niMh F (by simpa only [Mh,Bj] using both.1))
  dsimp only [idx] at pay
  have G:=(Nb E B J r).2 (p+8).toNat (q+8).toNat i (by omega) (by omega) K
  rw [G,show (((p+8).toNat:Nat):Int)-8=p by omega,
   show (((q+8).toNat:Nat):Int)-8=q by omega] at pay
  change 5≤AH k idx∧AH k idx≤ min 118
   (z03 E B J r (vP E B J r q p+2)+48).toNat at pay
  have N:(AH k idx:Int)-48≤ z03 E B J r (vP E B J r q p+2):=by omega
  rw [A]
  have c:=h.lV (p:=p) (q:=q) hr rr
  have x:=h.z7
  have ht:=w.2.2
  unfold z03 at *
  exact ⟨pay.1,by omega,by omega⟩
 ·let d:=max |p| |q|
  let f:=decide (p=d)
  obtain ⟨l,O,Q⟩:=UJ he hk ⟨hr,rr⟩ chase K
  let alternatives:List (Int×Bool):=[(5,false),(5,true),(6,false),(6,true)]
  let D:=fun v:Int×Bool=>
   Mh size (Ee B J r v.1 v.2) k (A9 8 size*
     min 118 (z03 E B J r (Bw E B J r v.1 v.2)+48).toNat)
  have Y:(d,f)∈alternatives:=by
   change d=5∨d=6 at l
   rcases l with hd|hd <;> cases h:f <;> simp [alternatives,hd]
  have eq:=l6 (xs:=alternatives) (f:=D) (i:=idx)
   (by simpa only [D,Mh,Bj] using both.2) Y
  have F:AH (Ee B J r d f) idx=1:=by
   rw [Ee,h.n7 hr l]
   exact O
  let cap:=min 118 (z03 E B J r (Bw E B J r d f)+48).toNat
  obtain ⟨y,R⟩:=BW (Bp size).1
   (show cap<128 by unfold cap;omega)
  have pay:=QO L y u F (niMh F eq)
  rw [R _ u,(Bp size).2 _ u,ka] at pay
  rw [A]
  change 5≤AH k idx∧AH k idx≤ cap at pay
  change t.spent≤Bw e b g r d f at Q
  have N:(AH k idx:Int)-48≤ z03 E B J r (Bw E B J r d f):=by unfold cap at pay;omega
  have c:=h.jL (d:=d) hr rr f
  have x:=h.z7
  unfold cap at pay
  unfold z03 at *
  exact ⟨pay.1,by omega,by omega⟩
end OMA.B7
namespace OMA.B7
open Bn.AY Bn.DX Bn.DE Bn.Aw
abbrev ED:=Nat×Nat×Nat
abbrev IU:=ED×List ED
private def Xx (p:Int×Int×Int):ED:=
 (p.1.toNat,p.2.1.toNat,p.2.2.toNat)
private def Xq (p:ED):Int×Int×Int:=
 (p.1,p.2.1,p.2.2)
def Rb (p:ED):ED:=
 Xx (JM p.1 p.2.1 p.2.2)
private def GU (p:ED):Nat:=
 (p.1*22+p.2.1)*22+p.2.2
private def Yf:List IU:=
 let c:=E5.map (fun q=>(Rb q,q))
 let d:=c.mergeSort (fun a b=>decide (GU a.1≤GU b.1))
 (d.splitBy (fun a b=>a.1==b.1)).filterMap fun rows=>
 rows.head?.map (fun h=>(h.1,rows.map kv))
private def jc (s:IU):Nat:=
 GU s.1 ||| (s.2.length<<<13) |||
 (s.2.foldr (fun q tail=>GU q ||| (tail<<<13)) 0<<<25)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def TD:Array Nat:=eval% (Yf.toArray.map jc)
private def Wk (u:Nat):ED:=
 (u/484,(u/22)%22,u%22)
def Zd (i:Nat):IU:=
 let w:=TD.getD i 0
 (Wk (w &&& 8191),(jqd ((w >>> 13) &&& 4095)).map
 (fun j=>Wk ((w >>> (25+13*j)) &&& 8191)))
private def kf (a:Nat)(e b g r p q:Int):Bool:=
 let d:=max |p| |q|
 let f:=decide (p=d)
 let k:=Dz b g r d f
 AQ (GF (Jb e b g r) (Gm e b) (Jw e b p q)) fun w=>
 (if 6≤g∧p≤0∧q≤0∧(4≤d∨p=-3∧q=-3) then true
  else e6 441 w a (z03 e b g r (vP e b g r q p+2)+2)) &&
 (if (d=5∨d=6)∧k.1≤p∧p<k.2.1∧k.2.2.1≤q∧q<k.2.2.2
  then e6 441 w a (z03 e b g r (Bw e b g r d f)+2) else true)
private def kp {w i:Nat}{e b g E B J r p q:Int}{t:vY}
 (h:vX e b g E B J)(F:0≤e)(G:12≤e+b+g)(hr:0≤r)(s:r≤1)
 (y:B+J+2≤b+g)(A:Ao 441 w)(hi:i<441)
 (C:AH (GF (Jb E B J r) (Gm E B) (Jw E B p q)) i=1)
 (k:t∈F8 e b g r p q)(x:kf w E B J r p q=true):
 5≤AH w i∧AH w i≤118∧(AH w i:Int)-48≤z03 e b g r t.spent:=by
 simp only [kf,Bd,jqb] at x
 rw [F8,List.mem_append] at k
 let d:=max |p| |q|
 rcases k with a|a
 ·have D:=WK a
  have eq:=h.gap
  have m:¬(6≤J∧p≤0∧q≤0∧(4≤d∨p=-3∧q=-3)):=by
   intro z
   exact D.1 ⟨by omega,z.2⟩
  have pass:=x.1
  rw [if_neg m] at pass
  obtain ⟨l,u,v⟩:=ZK A pass hi C
  have c:=h.lV (p:=p) (q:=q) hr s
  have z:=D.2.2
  unfold z03 at *
  exact ⟨l,u,by omega⟩
 ·have n:=Vq F G ⟨hr,s⟩ a
  let f:=decide (p=d)
  have j:=n.2.1
  rw [←h.n7 hr n.1] at j
  unfold Fy at j
  have pass:=x.2
  rw [if_pos (And.intro n.1 j)] at pass
  obtain ⟨l,u,v⟩:=ZK A pass hi C
  have c:=h.jL (d:=d) hr s f
  have z:=n.2.2
  dsimp only [d,f] at c z
  unfold z03 at *
  exact ⟨l,u,by omega⟩
def Wb (P:Ds)(s:IU)(r:Nat):Bool:=
 let (E,B,J):=s.1
 (AQ (E3 (P (key 9 7 10 ((E:Int)+B+J) r ((E:Int)+B) E))) fun page=>
 AQ (Ni E B J r page) fun zAu=>
 if zAu==0 || Ec.all (fun (p,q)=>
  if slice zAu (441*Gb E B J r p q) 441==0 then true
  else (AQ (Nk page p q) fun row=>
  let xs:=if decide (2<s.2.length) && kf row E B J r p q then
   s.2.filter fun v=>decide (v.2.1+v.2.2<B+J+2) else s.2
  if xs.all (fun (e,b,g)=>LX row e b g r p q) then 1 else 0)==1)
 then 1 else 0)==1
def KQ (P:Ds)(s:IU):Bool:=
 s.2.isEmpty || ((s.2.all fun q=>Rb q==s.1) &&
 (jqd 2).all (Wb P s))
private def XE {e b g:Int}
 (f:0≤e)(h:0≤b)(i:0≤g)(j:12≤e+b+g):
 Xq (Xx (JM e b g))=JM e b g:=by
 have s:=OP f h i j
 generalize zAk:JM e b g=C at s ⊢
 obtain ⟨E,B,J⟩:=C
 obtain ⟨a,c,d,_,_,_,_⟩:=s.scan
 simp [Xq,Xx,ja a,ja c,ja d]
private def bD {e b g:Nat}(h:(e,b,g)∈E5):
 12≤e+b+g:=by
 unfold E5 at h
 obtain ⟨u,_,c⟩:=List.mem_flatMap.mp h
 obtain ⟨v,_,hr⟩:=List.mem_flatMap.mp c
 obtain ⟨w,hm,eq⟩:=List.mem_map.mp hr
 have a:=(List.mem_filter.mp hm).2
 simp only [decide_eq_true_eq] at a
 cases eq
 exact a.2.2
def Oi (P:Ds):Prop:=
 ∀ {e b g E B J:Int},vX e b g E B J→ ∀ r:Int,
 P (key 9 7 10 (e+b+g) r (e+b) e)=P (key 9 7 10 (E+B+J) r (E+B) E)
def Yj {tag:GI→Nat}{c:Nat→Nat}
 (f:∀ s x e g X a d:Int,
  tag (s,x,e,g,X,a,d)=
  Eh (if g=7 then (0,x,e,g,X,a,d) else (s,x,e,g,X,a,d))):
 Oi (c ∘ tag):=by
 intro e b g E B J h r
 exact congrArg c (h.vI tag f (r:=r))
def Vk {P:Ds}(s:Oi P)
  {G:IU}(K:KQ P G=true)
  {e b g r p q a z:Int}
  (w:0≤e)(y:0≤b)(C:0≤g)
  (d:(e.toNat,b.toNat,g.toNat) ∈ G.2)
  (u:(e.toNat,b.toNat,g.toNat) ∈ E5)
  (hr:0≤ r)(O:r≤1)(off:(p,q)∈Ec)
  (legal:Dk e b g r p q a z)
  {t:vY}(L:t∈F8 e b g r p q)
  (T:D5 e b g r p q a z t.xW):
  let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent:=by
 let E:Int:=G.1.1
 let B:Int:=G.1.2.1
 let J:Int:=G.1.2.2
 let l:=E3 (P (key 9 7 10 (E+B+J) r (E+B) E))
 let bad:=Ni E B J r l
 let j:=441*Gb E B J r p q
 let i:=ix 21 (Dm a z)
 have Q:=Kq legal.2.2.1
 have R:=Kq legal.2.2.2.1
 have hi:i<441:=BK (show (a+10).toNat<21 by omega) (show (z+10).toNat<21 by omega)
 have D:12≤e+b+g:=by have:=bD u;omega
 have hp:G.2.isEmpty=false:=by
  cases h:G.2 <;> simp_all
 simp only [KQ,hp,Bool.false_or,jqb] at K
 have f:=beq_iff_eq.mp (List.all_eq_true.mp K.1 _ d)
 simp only [Rb,ja w,ja y,ja C] at f
 have U:JM e b g=(E,B,J):=
  (XE w y C D).symm.trans (congrArg Xq f)
 have c:=OP w y C D
 rw [U] at c
 have angle:=s c r
 have A:=List.all_eq_true.mp K.2 r.toNat (List.mem_range.mpr (by omega))
 simp only [Wb,ja hr,Bd,beq_iff_eq] at A
 have pay (zC:AH bad (j+i)=0):=
  c.paid w y C D hr O Q R off legal L angle zC
 split at A
 ·next zAW=>
  rw [j1,beq_iff_eq] at zAW
  rcases zAW with none | rest
  ·apply pay
   change bad=0 at none
   simp only [none,AH,Nat.zero_div,Nat.zero_mod]
  ·have n:=List.all_eq_true.mp rest (p,q) off
   dsimp only at n
   split at n
   ·next clear=>
    apply pay
    have eq:slice bad j 441=0:=clear
    have zC:=Ku bad j hi
    rw [eq] at zC
    simpa only [AH,Nat.zero_div,Nat.zero_mod] using zC.symm
   ·simp only [beq_iff_eq] at n
    have k:Nk l p q=
      Dd P (key 9 7 10 (e+b+g) r (e+b) e) (p,q):=by
     simp only [Nk,Dd,angle,l]
    have F {xs:List ED}
      (pass:xs.all (fun (e,b,g)=>LX (Nk l p q) e b g r p q)=true)
      (m:(e.toNat,b.toNat,g.toNat)∈xs):=
     SF (P:=P) w y D hr (by
      simpa only [Rm,←k,ja w,ja y,ja C]
       using List.all_eq_true.mp pass _ m) legal L T
    split at n
    ·next fast=>
     split at n
     ·next enough=>
      by_cases H:B+J+2≤b+g
      ·obtain ⟨V,W,_,_,_,_,M⟩:=c.scan
       obtain ⟨X,Y,_⟩:=OQ off
       have N:=Ml V W M hr Q R ((c.legal w y C D hr X Y).mp legal)
       have S:=Zm P (key 9 7 10 (e+b+g) r (e+b) e) (p,q)
       rw [←k] at S
       simpa only [k,E9,i,ix,Dm] using
        kp c w D hr O H S hi N L (by simp only [jqb] at fast; exact fast.2)
      ·apply F enough
       refine List.mem_filter.mpr ⟨d,?_⟩
       simp only [decide_eq_true_eq]
       have x:(b.toNat:ℤ)+g.toNat<(G.1.2.1:ℤ)+G.1.2.2+2:=by
        rw [ja y,ja C]
        exact lt_of_not_ge H
       exact_mod_cast x
     ·contradiction
    ·split at n
     ·exact F (by assumption) d
     ·contradiction
 ·contradiction
def KB:Nat→Nat→List IU
 | 0,i=>(jqd 4).map (fun j=>Zd (4*i+j))
 | d+1,i=>KB d (2*i)++KB d (2*i+1)
def IT (P:Ds)(d i:Nat):Prop:=
 (KB d i).all (KQ P)=true
def JL {P:Ds}{d i:Nat}(a:IT P d (2*i))
 (b:IT P d (2*i+1)):IT P (d+1) i:=by
 unfold IT at a b ⊢
 simp only [KB,List.all_append,a,b,Bool.and_self]
private def M7:List ED:=(KB 7 0).flatMap kv
private def O9 (rows:List ED):Nat:=
 rows.foldr (fun row hit=>(1<<< GU row) ||| hit) 0
private def Sd {rows:List ED}{i:Nat}:
 (O9 rows).testBit i=true↔∃ row∈rows,GU row=i:=by
 induction rows with
 | nil=>simp [O9]
 | cons row rows ih=>
 change ((1<<< GU row) ||| O9 rows).testBit i=true↔_
 rw [kl,j1,ih]
 simp only [jqa,ka,Nat.testBit_two_pow,decide_eq_true_eq]
 constructor
 ·rintro (here | ⟨q,qm,qc⟩)
  ·exact ⟨row,List.mem_cons_self,here⟩
  ·exact ⟨q,List.mem_cons_of_mem _ qm,qc⟩
 ·rintro ⟨q,qm,qc⟩
  rcases List.mem_cons.mp qm with rfl | tail
  ·exact kr qc
  ·exact ks ⟨q,tail,qc⟩
private def h2q (a b:List ED):O9 (a++b)=O9 a|||O9 b:=by
 induction a with
 | nil=>simp [O9]
 | cons q a ih=>
  change ((1<<<GU q)|||O9 (a++b))=(((1<<<GU q)|||O9 a)|||O9 b)
  rw [ih,Nat.or_assoc]
private def h2v (d i:Nat):Nat:=O9 ((KB d i).flatMap kv)
private def h2u (i:Nat):List ED:=
 (List.range' i 5).flatMap fun e=>(jqd 22).flatMap fun b=>
 ((jqd (22-b)).filter fun g=>
  decide (b≤ max 14 (20-g)∧g≤ max 7 (20-b)∧12≤e+b+g)).map
  fun g=>(e,b,g)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def h2r:Array Nat:=eval%
 ((jqd 8).map (h2v 4)++
  [O9 (h2u 0),O9 (h2u 5),O9 (h2u 10)]).toArray
private def h2y (i:Nat):Nat:=h2r.getD i 0
private def h2x:Nat→Nat→Nat
 | 0,i=>h2y i
 | d+1,i=>h2x d (2*i)|||h2x d (2*i+1)
private def h2t (d i:Nat)
 (a:h2v (d+4) (2*i)=h2x d (2*i))
 (b:h2v (d+4) (2*i+1)=h2x d (2*i+1)):
 h2v (d+5) i=h2x (d+1) i:=by
 change O9 ((KB (d+4) (2*i)++KB (d+4) (2*i+1)).flatMap kv)=_
 rw [List.flatMap_append,h2q]
 change h2v (d+4) (2*i)|||h2v (d+4) (2*i+1)=
  h2x d (2*i)|||h2x d (2*i+1)
 rw [a,b]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2f:h2v 4 0=h2y 0:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2g:h2v 4 1=h2y 1:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2i:h2v 4 2=h2y 2:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2j:h2v 4 3=h2y 3:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2k:h2v 4 4=h2y 4:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2l:h2v 4 5=h2y 5:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2m:h2v 4 6=h2y 6:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2n:h2v 4 7=h2y 7:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2o:O9 (h2u 0)=h2y 8:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2p:O9 (h2u 5)=h2y 9:=by decide+kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private def h2h:O9 (h2u 10)=h2y 10:=by decide+kernel
private def h2w:E5=h2u 0++h2u 5++h2u 10:=by
 unfold E5 h2u
 rw [show jqd 15=List.range' 0 5++List.range' 5 5++List.range' 10 5 from by decide]
 simp only [List.flatMap_append]
private def h2s:h2x 3 0=(h2y 8|||h2y 9)|||h2y 10:=by
 decide+kernel
def Ze:O9 M7=O9 E5:=by
 have l:=h2t 2 0
  (h2t 1 0 (h2t 0 0 h2f h2g) (h2t 0 1 h2i h2j))
  (h2t 1 1 (h2t 0 2 h2k h2l) (h2t 0 3 h2m h2n))
 have r:O9 E5=(h2y 8|||h2y 9)|||h2y 10:=by
  rw [h2w,h2q,h2q,h2o,h2p,h2h]
 exact l.trans (h2s.trans r.symm)
private def Yk {d i:Nat}{q:ED}
 (b:q∈(KB d i).flatMap kv):q.2.1<22∧q.2.2<22:=by
 induction d generalizing i with
 | zero=>
  rw [KB] at b
  obtain ⟨a,e,c⟩:=List.mem_flatMap.mp b
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp e
  unfold Zd at c
  dsimp only at c
  obtain ⟨u,_,rfl⟩:=List.mem_map.mp c
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
 | succ d ih=>
  simp only [KB,List.flatMap_append,List.mem_append] at b
  exact b.elim (ih (i:=2*i)) (ih (i:=2*i+1))
private def ZC {a b:ED}
  (c:a.2.1<22∧a.2.2<22)(d:b.2.1<22∧b.2.2<22)
  (eq:GU a=GU b):a=b:=by
 obtain ⟨e,w,g⟩:=a
 obtain ⟨E,W,G⟩:=b
 dsimp only [GU] at eq c d
 have u:=congrArg (fun x:Nat=>x%22) eq
 have f:g=G:=by
  simpa only [Nat.mul_add_mod_self_right,jH c.2,jH d.2] using u
 have m:e*22+w=E*22+W:=by omega
 have v:=congrArg (fun x:Nat=>x%22) m
 have h:w=W:=by
  simpa only [Nat.mul_add_mod_self_right,jH c.1,jH d.1] using v
 have i:e=E:=by omega
 rw [i,h,f]
private def Xk {a:ED}(h:a∈E5):
 a.2.1<22∧a.2.2<22:=by
 unfold E5 at h
 obtain ⟨e,_,hm⟩:=List.mem_flatMap.mp h
 obtain ⟨b,c,hr⟩:=List.mem_flatMap.mp hm
 obtain ⟨g,d,rfl⟩:=List.mem_map.mp hr
 have u:=List.mem_range.mp c
 have v:=List.mem_range.mp (List.mem_filter.mp d).1
 change b<22∧g<22
 exact ⟨u,by omega⟩
def Xw {q:ED}(a:q∈E5):
 q∈M7:=by
 have c:=Sd.mpr ⟨q,a,rfl⟩
 rw [←Ze] at c
 obtain ⟨b,e,f⟩:=Sd.mp c
 have h:=Yk (d:=7) (i:=0) e
 rwa [ZC h (Xk a) f] at e
def XD {P:Ds}(c:Oi P)
 (j:IT P 7 0):y4 (Dd P)∧Ly (Dd P):=by
 have pay {e b g r p q a z:Int} (he:0≤e) (hb:0≤b) (hg:0≤g)
  (domain:(e.toNat,b.toNat,g.toNat)∈E5)
  (hr:0≤ r) (rr:r≤1) (off:(p,q)∈Ec)
  (legal:Dk e b g r p q a z) {t:vY}
  (vq:t∈F8 e b g r p q) (xT:D5 e b g r p q a z t.xW):=
 show let v:=E9 (Dd P) e b g r p q a z
  5≤v∧v≤118∧(v:Int)-48≤ z03 e b g r t.spent from by
  have h:(e.toNat,b.toNat,g.toNat)∈ (KB 7 0).flatMap kv:=
  Xw domain
  obtain ⟨G,f,i⟩:=List.mem_flatMap.mp h
  have d:=List.all_eq_true.mp j G f
  exact Vk c d he hb hg i domain hr rr off legal vq xT
 constructor <;> intro e b g r p q a z he hb hg dom hr rr off legal t vq xT
 ·exact pay he hb hg dom hr rr off legal (List.mem_append.mpr (.inl vq)) xT
 ·exact pay he hb hg dom hr rr off legal (List.mem_append.mpr (.inr vq)) xT
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.S_oeis_a225552
private def wkProof {P:Ds}{s:IU}
 (a:(s.2.isEmpty || s.2.all (fun q=>Rb q==s.1))=true)
 (b:(s.2.isEmpty || Wb P s 0)=true)
 (c:(s.2.isEmpty || Wb P s 1)=true):KQ P s=true:=by
 cases h:s.2.isEmpty
 ·simp only [h,Bool.false_or] at a b c
  unfold KQ
  rw [h]
  change (false || (s.2.all (fun q=>Rb q==s.1) &&
   (Wb P s 0 && (Wb P s 1 && true))))=true
  simp [a,b,c]
 ·simp [KQ,h]
private def wkFour {P:Ds}{i:Nat}
 (a:KQ P (Zd (4*i))=true)(b:KQ P (Zd (4*i+1))=true)
 (c:KQ P (Zd (4*i+2))=true)(d:KQ P (Zd (4*i+3))=true):IT P 0 i:=by
 have e:KB 0 i=[Zd (4*i),Zd (4*i+1),Zd (4*i+2),Zd (4*i+3)]:=rfl
 unfold IT
 rw [e]
 simp [a,b,c,d]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti0:IT Uw 4 0:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti1:IT Uw 4 1:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti2:IT Uw 4 2:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti3:IT Uw 4 3:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti4:IT Uw 4 4:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti5:IT Uw 4 5:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti6:IT Uw 4 6:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def ti7:IT Uw 4 7:=by
 iterate 4 all_goals apply JL
 all_goals (apply wkFour <;> apply wkProof <;> decide+kernel)
def Vt:IT Uw 7 0:=JL (JL (JL ti0 ti1) (JL ti2 ti3)) (JL (JL ti4 ti5) (JL ti6 ti7))
end OMA.B7
namespace OMA.B7
def MO (k r u a:Int):Prop:=
 u≤k∧(a=u∨a=2*k+r-u)
def U3 {k r u m p:Int}(hr:0≤ r)
 (h:MO k r u (m+p)):
 m+Dl r (k-m) p=u:=by
 unfold MO at h
 unfold Dl
 omega
end OMA.B7
namespace OMA.B7
open OMA.BH
def vk (k r w b f p:Int):Prop:=
 (b≤k∧f=b∧p=w-b)∨
 (k<b∧f=2*k+r-b∧p=b-w)
def vk.gap {k r w b f p:Int}(h:vk k r w b f p):
 |p|=|b-w|:=by
 rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
 ·exact abs_sub_comm _ _
 ·rfl
def vk.forward {k r w b f p:Int}(h:vk k r w b f p)
 (hw:w≤k):
 (f≤k-6∧p≤0↔b≤k-6∧w≤b)∧
  (f≤k-6→p≤0→p=w-b):=by
 apply Wt hw
 rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,_,h₃⟩
 ·exact kr ⟨h₁,h₂,h₃⟩
 ·exact ks ⟨h₁,h₃⟩
def RO {k r x e p q:Int}{w b:Point}
  (order:e≤x)(m:w.1≤k)(n:w.2≤k)
  (f:vk k r w.1 b.1 x p)
  (i:vk k r w.2 b.2 e q):
  GR k w b↔z0f (k-x) p q (max |p| |q|):=by
 have c:=f.forward m
 have d:=i.forward n
 have a:Gv w b=max |p| |q|:=by
  unfold Gv
  rw [f.gap,i.gap]
 unfold GR z0f
 rw [G8 4 w b,a]
 constructor
 ·rintro ⟨wx,wy,bx,byy,near⟩
  obtain ⟨s,hp⟩:=c.1.mpr ⟨bx,wx⟩
  obtain ⟨_,hq⟩:=d.1.mpr ⟨byy,wy⟩
  refine ⟨by omega,hp,hq,?_⟩
  rcases near with h | ⟨h₁,h₂⟩
  ·exact kr h
  ·rw [c.2 s hp,d.2 (by omega) hq]
   exact ks ⟨by omega,by omega⟩
 ·rintro ⟨g,hp,hq,near⟩
  have hf:x≤k-6:=by omega
  have j:e≤k-6:=by omega
  obtain ⟨bx,wx⟩:=c.1.mp ⟨hf,hp⟩
  obtain ⟨byy,wy⟩:=d.1.mp ⟨j,hq⟩
  refine ⟨wx,wy,bx,byy,?_⟩
  rcases near with h | ⟨ap,aq⟩
  ·exact kr h
  ·have l:=c.2 hf hp
   have t:=d.2 j hq
   exact ks ⟨by omega,by omega⟩
end OMA.B7
namespace OMA.B7
open OMA.S_oeis_a225552 OMA.Bq OMA.BH Bn.AY
open Bn.DE Bn.Aw Bn.D9
def Bh (n:Nat)(b p:OMA.Bq.Point):OMA.Bq.Point:=
 if (zp0 n (B4 b)).sw then swap p else p
def B5 (n:Nat)(flag:Bool)(z:Int):Int:=
 if flag then (n:Int)-1-z else z
private def U7 (f:Frame):Bool:=if f.sw then f.fy else f.fx
private def U8 (f:Frame):Bool:=if f.sw then f.fx else f.fy
private def nY {n:Nat}(f:Frame){p:OMA.Bq.Point}(h:OnBoard n p):
 let u:=if f.sw then swap p else p
 A8 (AO n f (B4 p))=
 (B5 n (U7 f) u.1,B5 n (U8 f) u.2):=by
 obtain ⟨x,y⟩:=p
 have a:=ja h.1
 have b:=ja h.2.2.1
 simp only [OnBoard,ku,kv] at h
 obtain ⟨fx,fy,sw⟩:=f
 cases fx <;> cases fy <;> cases sw <;> apply kt
 all_goals simp [B5,U7,U8,swap,AO,z0g,B4,A8,a,b] <;> omega
private def jX {n:Nat}{b:OMA.Bq.Point}(h:OnBoard n b):
  let k:Int:=((n-1)/2:Nat)
  let f:=zp0 n (B4 b)
  let v:=Bh n b b
  U7 f=decide (k<v.1)∧U8 f=decide (k<v.2):=by
 have c:(zp0 n (B4 b)).fx=decide ((((n-1)/2:Nat):Int)<b.1):=by
  change decide ((n-1)/2<b.1.toNat)=_
  simp only [decide_eq_decide]
  have h:=h.1
  omega
 have a:(zp0 n (B4 b)).fy=decide ((((n-1)/2:Nat):Int)<b.2):=by
  change decide ((n-1)/2<b.2.toNat)=_
  simp only [decide_eq_decide]
  have h:=h.2.2.1
  omega
 dsimp only
 cases hs:(zp0 n (B4 b)).sw <;>
  simp [U7,U8,Bh,swap,hs,c,a]
def DO {n:Nat}{b p:OMA.Bq.Point}(c:OnBoard n b)(hp:OnBoard n p):
 let k:Int:=((n-1)/2:Nat)
 let w:=Bh n b p
 let v:=Bh n b b
 A8 (AO n (zp0 n (B4 b)) (B4 p))=
  (B5 n (decide (k<v.1)) w.1,
  B5 n (decide (k<v.2)) w.2):=by
 have a:=nY (zp0 n (B4 b)) hp
 obtain ⟨d,e⟩:=jX c
 simpa only [Bh,d,e] using a
def Qd (n:Nat)(w b:OMA.Bq.Point):
 Gv (Bh n b w) (Bh n b b)=Gv w b:=by
 unfold Bh
 split <;> simp [Gv,swap,max_comm]
def TQ (n:Nat)(k:Int)(w b:OMA.Bq.Point):
 GR k (Bh n b w) (Bh n b b)↔GR k w b:=by
 unfold Bh
 split <;> simp [GR,Far,swap] <;> omega
def NW {n:Nat}{k r w b:Int}(a:(n:Int)=2*k+r+1):
 let f:=decide (k<b)
 let x:=B5 n f b
 vk k r w b x (B5 n f w-x):=by
 by_cases h:k<b <;> simp [vk,B5,h] <;> omega
def NY {n:Nat}{k r w:Int}(a:(n:Int)=2*k+r+1)
 (b:w≤k)(f:Bool):MO k r w (B5 n f w):=by
 cases f <;> simp [MO,B5,b] <;> omega
def Ka {n:Nat}{k r b:Int}
 (c:(n:Int)=2*k+r+1)(hr:0≤ r)(d:r≤1):
 B5 n (decide (k<b)) b=min b ((n:Int)-1-b):=by
 by_cases a:k<b <;> simp [B5,a] <;> omega
def OX {n:Nat}(f:Bool)(w b:Int):
  |B5 n f w-B5 n f b|=|b-w|:=by
 cases f
 ·exact abs_sub_comm _ _
 ·change |((n:Int)-1-w)-((n:Int)-1-b)|=_
  congr 1
  omega
def NX {n:Nat}{k w b:Int}(c:(n:Int)=2*k+2)
 (d:w≤k):
 decide (k<B5 n (decide (k<b)) w)=decide (k<b):=by
 by_cases a:k<b <;> simp [B5,a] <;> omega
def Dq {n:Nat}(hn:2≤n)(flag:Bool)(b z:Int)
 (on:z=0∨z=(n:Int)-1):
 |encode 9 n b (B5 n flag z)|=10:=by
 have ne:(n:Int)-1≠0:=by omega
 rcases on with rfl | rfl <;> cases flag <;> simp [B5,encode,ne]
def Ll {n:Nat}{w q b:OMA.Bq.Point}(hn:25≤n)
  (j:Start n w q b)(near:¬Far 7 w b):
  let k:Int:=((n-1)/2:Nat)
  let r:Int:=((n-1)%2:Nat)
  let f:=zp0 n (B4 b)
  let B:=rnK n (B4 b)
  let W:=AO n f (B4 w)
  let Q:=AO n f (B4 q)
  let d:=DX0 W B
  let i:=Ac 9 n (A8 B) (A8 Q)
  Dk B.y ((B.x:Int)-B.y) (k-B.x) r d.1 d.2 i.1 i.2:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let f:=zp0 n (B4 b)
 let B:=rnK n (B4 b)
 let W:=AO n f (B4 w)
 let Q:=AO n f (B4 q)
 let d:=DX0 W B
 have e:Start n (A8 (B4 w)) (A8 (B4 q)) (A8 (B4 b)):=by
  rwa [Dj j.1,Dj j.2.1,Dj j.2.2.1]
 have l:=(Rr f e.1 e.2.1 e.2.2.1).1.mpr e
 have a:Start n (A8 W) (A8 Q) (A8 B):=l
 have hp:=OE j.1 j.2.2.1 near f
 have h:Bl 9 d:=Kz.mp hp
 have g:=Pk W B
 have m:=a
 rw [g] at m
 have rook:=Py (c:=9) (by decide) (by omega) h m
 rw [←g] at rook
 have p:=(Xy (show 24<n by omega)).2.2
 change Dk (B.y:Int) ((B.x:Int)-B.y) (k-B.x) r d.1 d.2 _ _
 unfold Dk
 dsimp only
 rw [show (B.y:Int)+((B.x:Int)-B.y)=B.x by omega,
   show 2*((B.x:Int)+(k-B.x))+r+1=n by dsimp only [k,r];omega]
 have s:AS ((B.x:Int),(B.y:Int)) (d.1,d.2)=A8 W:=by
  simpa only [A8,Prod.mk.eta] using g.symm
 rw [s]
 refine ⟨⟨a.1.1,a.1.2.1⟩,⟨a.1.2.2.1,a.1.2.2.2⟩,?_,?_,rook⟩
 ·apply (El 9 n B.x _ (by decide) (by omega)).mpr
  exact ⟨Q.x,⟨a.2.1.1,a.2.1.2.1⟩,rfl⟩
 ·apply (El 9 n B.y _ (by decide) (by omega)).mpr
  exact ⟨Q.y,⟨a.2.1.2.2.1,a.2.1.2.2.2⟩,rfl⟩
private def XM {n:Nat}{k r L z:Int}(c:(n:Int)=2*k+r+1)
  (hr:0≤ r)(d:1≤z)(e:z<k)(f:Bool):
  encode 9 n (k-L) (B5 n f z)=DN f r L (k-z):=by
 cases f
 ·have a:z≠0:=by omega
  have b:z≠(n:Int)-1:=by omega
  change encode 9 n (k-L) z=clip 9 (L-(k-z))
  simp only [encode,a,b,if_false]
  rw [show z-(k-L)=L-(k-z) by omega]
 ·have a:(n:Int)-1-z≠0:=by omega
  have b:(n:Int)-1-z≠(n:Int)-1:=by omega
  change encode 9 n (k-L) ((n:Int)-1-z)=clip 9 (L+r+(k-z))
  simp only [encode,a,b,if_false]
  rw [show (n:Int)-1-z-(k-L)=L+r+(k-z) by omega]
private def Tz {n:Nat}{k r L z a:Int}(b:(n:Int)=2*k+r+1)
  (hn:2≤n)(e:12≤k)(f:Bool)
  (c:a=encode 9 n (k-L) (B5 n f z)):
  (z=(n:Int)-1→D3 f a=10)∧
  (z=0→D3 f a=-10)∧(k+7≤z→Lb f r L a):=by
 have d:2≤2*k+r+1:=by omega
 have raw:D3 f a=encode 9 n (if f then k+r+L else k-L) z:=by
  simpa only [c,B5,b,show 2*k+r+1-1-z=2*k+r-z by omega]
   using Ln k r L z f d
 have ne:(n:Int)-1≠0:=by omega
 refine ⟨fun h=>by simp [raw,h,encode,ne],
  fun h=>by simp [raw,h,encode],?_⟩
 intro h
 simpa only [c,B5,b,show 2*k+r+1-1-z=2*k+r-z by omega]
  using ZM k r L z f e d h
def UQ {n s K zE:Nat}{V w rook black:OMA.Bq.Point}
  (hn:25≤n)(u:SX0 n (((n-1)/2:Nat):Int) V s K zE w rook black)
  (st:Start n w rook black)(v:¬ WX0 (((n-1)/2:Nat):Int) w black):
  let k:Int:=((n-1)/2:Nat)
  let r:Int:=((n-1)%2:Nat)
  let F:=zp0 n (B4 black)
  let B:=rnK n (B4 black)
  let W:=AO n F (B4 w)
  let R:=AO n F (B4 rook)
  let e:Int:=B.y
  let b:=(B.x:Int)-e
  let g:=k-B.x
  let p:=(W.x:Int)-B.x
  let q:=(W.y:Int)-B.y
  let a:=encode 9 n B.x R.x
  let z:=encode 9 n B.y R.y
  ∃ i:Nat,i<5∧Fp e b g r p q (max |p| |q|) i∧
   D5 e b g r p q a z (Bm e b g r p q i).xW∧
   (s:Int)≤(Bm e b g r p q i).spent:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let R:=AO n F (B4 rook)
 let e:Int:=B.y
 let x:Int:=B.x
 let b:=x-e
 let g:=k-x
 let p:=(W.x:Int)-x
 let q:=(W.y:Int)-e
 let a:=encode 9 n x R.x
 let z:=encode 9 n e R.y
 let d:=max |p| |q|
 let f:=Bh n black w
 let c:=Bh n black black
 let R₀:=Bh n black rook
 let fx:=decide (k<c.1)
 let fy:=decide (k<c.2)
 change ∃ i:Nat,i<5∧Fp e b g r p q d i∧
  D5 e b g r p q a z (Bm e b g r p q i).xW∧
  (s:Int)≤(Bm e b g r p q i).spent
 have ⟨hkn,hrn,side⟩:=Xy (show 24<n by omega)
 have hk:12≤k:=by dsimp only [k];omega
 have H:r≤1:=by dsimp only [r];omega
 change (n:Int)=2*k+r+1 at side
 have hr:0≤ r:=by dsimp only [r];omega
 have X:(W.x:Int)=B5 n fx f.1:=
  congrArg ku (DO st.2.2.1 st.1)
 have Y:(W.y:Int)=B5 n fy f.2:=
  congrArg kv (DO st.2.2.1 st.1)
 have bx:x=B5 n fx c.1:=
  congrArg ku (DO st.2.2.1 st.2.2.1)
 have Z:e=B5 n fy c.2:=
  congrArg kv (DO st.2.2.1 st.2.2.1)
 have rx:(R.x:Int)=B5 n fx R₀.1:=
  congrArg ku (DO st.2.2.1 st.2.1)
 have ry:(R.y:Int)=B5 n fy R₀.2:=
  congrArg kv (DO st.2.2.1 st.2.1)
 have zBV:x+p=B5 n fx f.1:=by dsimp only [p];omega
 have zBW:e+q=B5 n fy f.2:=by dsimp only [q];omega
 have ab:a=encode 9 n (k-g) (B5 n fx R₀.1):=by
  unfold a
  rw [rx,show k-g=x by dsimp only [g];omega]
 have zb:z=encode 9 n (k-(b+g)) (B5 n fy R₀.2):=by
  unfold z
  rw [ry,show k-(b+g)=e by dsimp only [b,g];omega]
 have ba:vk k r f.1 c.1 x p:=by
  have h:=NW (w:=f.1) (b:=c.1) side
  dsimp only at h
  simpa only [p,bx,X,fx] using h
 have bb:vk k r f.2 c.2 e q:=by
  have h:=NW (w:=f.2) (b:=c.2) side
  dsimp only at h
  simpa only [q,Z,Y,fy] using h
 have hw:=u.summary.2.2.2.2.1
 have U:f.1≤k∧f.2≤k:=by
  dsimp only [f,Bh]
  unfold OMA.BH.vV at hw
  split <;> (try simp only [swap]) <;> omega
 have zAv:=U3 hr (m:=x) (p:=p) (by
  rw [zBV]
  exact NY side U.1 fx)
 have zAw:=U3 hr (m:=e) (p:=q) (by
  rw [zBW]
  exact NY side U.2 fy)
 have J:e+b+g=k:=by dsimp only [b,g];omega
 have ef:b+g=k-e:=by dsimp only [b,g];omega
 have lo:vP e b g r q p=OMA.BH.vP w:=by
  unfold vP OMA.BH.vP
  rw [ef,show e+b=x by dsimp only [b];omega,show g=k-x from rfl,zAw,zAv]
  dsimp only [f,Bh]
  split <;> simp [swap,min_comm]
 have hi:vV e b g r q p=OMA.BH.vV w:=by
  unfold vV OMA.BH.vV
  rw [ef,show e+b=x by dsimp only [b];omega,show g=k-x from rfl,zAw,zAv]
  dsimp only [f,Bh]
  split <;> simp [swap,max_comm]
 have order:e≤x:=by
  have h:B.y≤B.x:=(I7 n (B4 black)).1
  dsimp only [e,x]
  omega
 have zAy:Gv w black=d:=by
  rw [←Qd n w black]
  unfold Gv d
  rw [←ba.gap,←bb.gap]
 have L:d≤6:=by
  have nc:¬ Far 7 w black:=fun a=>v (kr a)
  rw [G8,zAy] at nc
  omega
 have z4:¬ z0f g p q d:=by
  intro h
  apply v
  apply ks
  apply (TQ n k w black).mp
  exact (RO order U.1 U.2 ba bb).mpr h
 have T:2*k+1≤n∧(n:Int)≤2*k+2:=by omega
 have depth:BJ n black=e:=by
  have ex:=Ka (b:=c.1) side hr H
  have ey:=Ka (b:=c.2) side hr H
  rw [←bx] at ex
  rw [←Z] at ey
  unfold BJ
  change min (min black.1 ((n:Int)-1-black.1)) (min black.2 ((n:Int)-1-black.2))=e
  have eq:=congrArg₂ min ex ey
  rw [min_eq_right order] at eq
  rw [eq]
  dsimp only [c,Bh]
  split <;> simp [swap,min_comm]
 have tail (h:Far 5 w black∨(black.1≤k-5∧black.2≤k-5)):5≤d∨5≤g:=by
  rcases h with h | h
  ·exact kr (zAy ▸ (G8 5 w black).mp h)
  ·have xs:c.1≤k-5:=by
    dsimp only [c,Bh]
    split <;> (try simp only [swap]) <;> omega
   exact ks (by
    change 5≤k-x
    rw [bx]
    simp [fx,B5,show ¬k<c.1 by omega]
    omega)
 have anchored (h:OnEdge n rook): |a|=10∨ |z|=10:=by
  have hh:OnEdge n R₀:=by
   dsimp only [R₀,Bh]
   split <;> simp [OnEdge,swap] at* <;> omega
  unfold OnEdge at hh
  rw [ab,zb]
  rcases hh with h | h | h | h
  ·exact kr (Dq (by omega) fx _ _ (kr h))
  ·exact kr (Dq (by omega) fx _ _ (ks h))
  ·exact ks (Dq (by omega) fy _ _ (kr h))
  ·exact ks (Dq (by omega) fy _ _ (ks h))
 have zB (cen:zp6 e b g r):n%6=0∧r=1:=by
  unfold zp6 at cen
  rw [J,←side] at cen
  omega
 have A (ev:r=1):decide (g<p)=fx∧decide (b+g<q)=fy:=by
  have zAh:(n:Int)=2*k+2:=by omega
  have tx:=NX (b:=c.1) zAh U.1
  have ty:=NX (b:=c.2) zAh U.2
  change decide (k<B5 n fx f.1)=fx at tx
  change decide (k<B5 n fy f.2)=fy at ty
  rw [←zBV] at tx
  rw [←zBW] at ty
  have px:decide (g<p)=decide (k<x+p):=by
   simp only [decide_eq_decide]
   dsimp only [g]
   omega
  have qy:decide (b+g<q)=decide (k<e+q):=by
   simp only [decide_eq_decide]
   rw [ef]
   omega
  exact ⟨px.trans tx,qy.trans ty⟩
 have zAS (h:OMA.BH.vV w=OMA.BH.vP w+1):
   vV e b g r q p=vP e b g r q p+1:=by rw [hi,lo,h]
 have t (hh:GS n k rook) (ev:r=1):
   D5 e b g r p q a z .upper:=by
  have j:GS n k R₀:=by
   dsimp only [R₀,Bh]
   split <;> simp [GS,swap] at* <;> omega
  obtain ⟨C,D⟩:=A ev
  simp only [D5,C,D]
  obtain ⟨xt,xl,xh⟩:=Tz side (by omega) hk fx ab
  obtain ⟨yt,yl,yh⟩:=Tz side (by omega) hk fy zb
  rcases j with h|h|⟨X,Y⟩|⟨Y,X⟩
  ·exact kr (xt h)
  ·exact ks (kr (yt h))
  ·exact ks (ks (kr ⟨xl X,yh Y⟩))
  ·exact ks (ks (ks ⟨yl Y,xh X⟩))
 have diag (cen:zp6 e b g r)
   (h:∃ l:Int,rook=(l,l)∧1≤l∧l≤OMA.BH.vP w+1∧l<k):
   D5 e b g r p q a z .diagonal:=by
  obtain ⟨l,hl,h1,hlow,E⟩:=h
  have j:R₀=(l,l):=by dsimp only [R₀,Bh];split <;> simp [swap,hl]
  obtain ⟨C,D⟩:=A (zB cen).2
  have hG:0≤g:=by
   have bound:B.x≤(n-1)/2:=(I7 n (B4 black)).2
   change 0≤(((n-1)/2:Nat):Int)-B.x
   omega
  have hGX:g≤b+g:=by dsimp only [b];omega
  have hX:=cen.1
  have d₁: |p|≤6:=by unfold d at L;omega
  have d₂: |q|≤6:=by unfold d at L;omega
  have c₁:=abs_le.mp d₁
  have c₂:=abs_le.mp d₂
  have aa:DN fx r g (k-l)=a:=by
   rw [ab,j,XM side hr h1 E]
  have zz:DN fy r (b+g) (k-l)=z:=by
   rw [zb,j,XM side hr h1 E]
  have dl:IZ r g (b+g) p q=k-OMA.BH.vP w-1:=by
   unfold IZ
   rw [←NU k r g p hr H,←NU k r (b+g) q hr H,
    ←lo]
   unfold vP Dl
   dsimp only [b,g]
   omega
  simp only [D5,C,D]
  exact LO hr hG hGX hX hk
   ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
   ⟨k-l,by omega,by rw [dl];omega,by omega,aa,zz⟩
 have pay (i:Nat):(Bm e b g r p q i).spent=
   OMA.BH.vP w+(if i=0 then 0 else if i≤2 then 1 else 2):=by
  match i with
  | 0=>simpa [Bm] using lo
  | 1=>simp [Bm,lo]
  | 2=>simp [Bm,lo]
  | i+3=>simp [Bm,lo,show ¬ i+3≤2 by omega]
 have M:¬Far 7 w black:=fun h=>v (kr h)
 rcases u.contact_roles hn T M with h|h|h|h|h
 ·exact ⟨0,by decide,⟨z4,L⟩,trivial,by rw [pay];simpa using h⟩
 ·obtain ⟨N,edge,up,late⟩:=h
  refine ⟨1,by decide,⟨z4,L,tail late⟩,?_,by rw [pay];simpa using N⟩
  change D5 e b g r p q a z
   (if b+g≤2∧(2*(e+b+g)+r+1)%6=0 then .upper else .anchored)
  by_cases cen:zp6 e b g r
  ·have test:=cen
   unfold zp6 at test
   rw [if_pos test]
   exact t (up (zB cen).1) (zB cen).2
  ·unfold zp6 at cen
   rw [if_neg cen]
   exact anchored edge
 ·obtain ⟨N,K,S,late⟩:=h
  refine ⟨2,by decide,⟨z4,L,tail late,zAS K⟩,?_,by rw [pay];simpa using N⟩
  change D5 e b g r p q a z
   (if b+g≤2∧(2*(e+b+g)+r+1)%6=0 then .diagonal else .all)
  by_cases cen:zp6 e b g r
  ·have test:=cen
   unfold zp6 at test
   rw [if_pos test]
   exact diag cen S
  ·unfold zp6 at cen
   rw [if_neg cen]
   trivial
 ·obtain ⟨N,l,edge,px,qy,bx',by',far⟩:=h
  have G:3≤p∧3≤q∧4≤g:=by
   have BX:c.1≤k-4:=by
    dsimp only [c,Bh]
    split <;> (try simp only [swap]) <;> omega
   have BY:c.2≤k-4:=by
    dsimp only [c,Bh]
    split <;> (try simp only [swap]) <;> omega
   have P:x=c.1∧p=f.1-c.1:=by
    rcases ba with h | h
    ·exact h.2
    ·omega
   have Q:q=f.2-c.2:=by
    rcases bb with h | h
    ·exact h.2.2
    ·omega
   have O:3≤f.1-c.1∧3≤f.2-c.2:=by
    dsimp only [f,c,Bh]
    cases h:(zp0 n (B4 black)).sw <;> simp [swap] <;> omega
   exact ⟨by omega,by omega,by dsimp only [g];omega⟩
  have fd:5≤d:=by have h:=(G8 6 _ _).mp far;omega
  exact ⟨4,by decide,⟨z4,L,fd,zAS l,G⟩,
   anchored edge,by rw [pay];simpa using N⟩
 ·obtain ⟨N,board,edge,bd,late⟩:=h
  have re:0< r:=by omega
  have yZ:e≤vP e b g r q p+2-(e+b+g+r)+9:=by
   rw [lo,J,←depth]
   unfold Jj at bd
   omega
  exact ⟨3,by decide,⟨z4,L,tail late,re,yZ⟩,
   anchored edge,by rw [pay];simpa using N⟩
private def Sb {n:Nat}{w black:OMA.Bq.Point}
 (hw:OnBoard n w)(hb:OnBoard n black):
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let p:=(W.x:Int)-B.x
 let q:=(W.y:Int)-B.y
 max |p| |q|=Gv w black:=by
 let b:=Bh n black w
 let a:=Bh n black black
 let k:Int:=((n-1)/2:Nat)
 let fx:=decide (k<a.1)
 let fy:=decide (k<a.2)
 have hw:=DO hb hw
 have hb:=DO hb hb
 dsimp only [rnK,A8] at hb hw
 dsimp only [rnK]
 rw [show (((AO n (zp0 n (B4 black))) (B4 w)).x:Int)=
 B5 n fx b.1 from congrArg ku hw,
 show (((AO n (zp0 n (B4 black))) (B4 w)).y:Int)=
 B5 n fy b.2 from congrArg kv hw,
 show (((AO n (zp0 n (B4 black))) (B4 black)).x:Int)=
 B5 n fx a.1 from congrArg ku hb,
 show (((AO n (zp0 n (B4 black))) (B4 black)).y:Int)=
 B5 n fy a.2 from congrArg kv hb,
 OX fx b.1 a.1,OX fy b.2 a.2,
 ←Qd n w black]
 rfl
def Pv {n:Nat}{w rook black:OMA.Bq.Point}
  (st:Start n w rook black)(a:¬Far 7 w black):
  let F:=zp0 n (B4 black)
  let B:=rnK n (B4 black)
  let W:=AO n F (B4 w)
  let p:=(W.x:Int)-B.x
  let q:=(W.y:Int)-B.y
  (-6≤p∧p≤6)∧(-6≤q∧q≤6)∧2≤ max p.natAbs q.natAbs:=by
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let p:=(W.x:Int)-B.x
 let q:=(W.y:Int)-B.y
 change (-6≤p∧p≤6)∧(-6≤q∧q≤6)∧2≤ max p.natAbs q.natAbs
 have eq:max |p| |q|=Gv w black:=Sb st.1 st.2.2.1
 have top:max |p| |q|≤6:=by rw [G8,←eq] at a;omega
 have lo:2≤ max |p| |q|:=by
  rw [eq]
  by_contra bad
  apply st.2.2.2.2.2.2.1
  refine ⟨st.2.2.2.2.2.1,?_,?_⟩ <;> rw [abs_sub_comm] <;> unfold Gv at bad <;> omega
 have b: |p|≤6:=by omega
 have c: |q|≤6:=by omega
 have d (m:Int):(m.natAbs:Int)=|m|:=by
  by_cases h:0≤ m
  ·rw [Int.natAbs_of_nonneg h,abs_of_nonneg h]
  ·have e:m≤0:=by omega
   rw [Int.ofNat_natAbs_of_nonpos e,abs_of_nonpos e]
 refine ⟨abs_le.mp b,abs_le.mp c,?_⟩
 rw [←d p,←d q] at lo
 omega
def y4.contact {A:Plane}(scan:y4 A)
 {n s lag zE:Nat}{w₀ w rook black:OMA.Bq.Point}
 (hn:25≤n)(tr:SX0 n (((n-1)/2:Nat):Int) w₀ s lag zE w rook black)
 (st:Start n w rook black)(stop:¬WX0 (((n-1)/2:Nat):Int) w black):
 F7 A n s w rook black:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let F:=zp0 n (B4 black)
 let B:=rnK n (B4 black)
 let W:=AO n F (B4 w)
 let R:=AO n F (B4 rook)
 let e:Int:=B.y
 let b:=(B.x:Int)-e
 let g:=k-B.x
 let p:=(W.x:Int)-B.x
 let q:=(W.y:Int)-e
 let a:=encode 9 n B.x R.x
 let z:=encode 9 n B.y R.y
 have c:¬Far 7 w black:=fun h=>stop (kr h)
 have f:BT 9 B W=true:=OE st.1 st.2.2.1 c F
 obtain ⟨hp,j,l⟩:=Pv st c
 obtain ⟨i,hi,zpb,m,d⟩:=UQ hn tr st stop
 have legal:Dk e b g r p q a z:=Ll hn st c
 have hf:=I7 n (B4 black)
 have G:B.y≤B.x∧B.x≤(n-1)/2:=hf
 have H:=Xy (show 24<n by omega)
 have t:0≤e:=by dsimp only [e];omega
 have u:0≤b:=by dsimp only [b,e];omega
 have v:0≤g:=by dsimp only [g,k];omega
 have C:12≤e+b+g:=by dsimp only [b,g,k];omega
 have hr:0≤ r:=by dsimp only [r];omega
 have D:r≤1:=by dsimp only [r];omega
 have E:=UH scan hi t u v C hr D hp j l legal zpb m d
 apply KO (by omega)
 exact ⟨f,E⟩
private def Iq {n:Nat}{k r:Int}
 (a:(n:Int)=2*k+r+1)(flag:Bool)(z:Int):
 B5 n flag z=Az k r flag z:=by
 cases flag <;> simp [B5,Az]
 omega
def S8 {n s ch j:Nat}
  {u A l w q b:OMA.BH.Point}
  (h:CX0 n u A l s ch j w q b)(first:Far 7 u l)
  (z:Start n w q b)(C:¬Far 7 w b)
  (g:let k:Int:=((n-1)/2:Nat)
   k-1≤u.1∧u.1≤k+1∧k-1≤u.2∧u.2≤k+1):
  let k:Int:=((n-1)/2:Nat)
  let r:Int:=((n-1)%2:Nat)
  let B:=rnK n (B4 b)
  let W:=AO n (zp0 n (B4 b)) (B4 w)
  let dx:=(W.x:Int)-B.x
  let dy:=(W.y:Int)-B.y
  vZ r (k-B.x) (k-B.y) dx dy (max |dx| |dy|) s ch j∧
   BJ n b=B.y:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let f:=zp0 n (B4 b)
 let B:=rnK n (B4 b)
 let W:=AO n f (B4 w)
 let fx:=decide (k<b.1)
 let fy:=decide (k<b.2)
 let bx:=Az k r fx b.1
 let byy:=Az k r fy b.2
 let wx:=Az k r fx w.1
 let wy:=Az k r fy w.2
 have hn:1≤n:=by have hh:=z.1.1;have hl:=z.1.2.1;omega
 have a:(n:Int)=2*k+r+1:=by dsimp [k,r];omega
 have hr:0≤ r∧r≤1:=by dsimp [r];omega
 have F:bx≤k:=by
  dsimp only [bx,fx,Az]
  by_cases K:k<b.1 <;> simp [K] <;> omega
 have G:byy≤k:=by
  dsimp only [byy,fy,Az]
  by_cases L:k<b.2 <;> simp [L] <;> omega
 have c:=h.jR first C hr a g fx fy F G
 have D: |wx-bx|=|b.1-w.1|:=Kr k r w.1 b.1 fx
 have E: |wy-byy|=|b.2-w.2|:=Kr k r w.2 b.2 fy
 have gap:Gv w b=max |wx-bx| |wy-byy|:=by rw [D,E];rfl
 rw [gap] at c
 have depth:BJ n b=min bx byy:=by
  unfold BJ
  rw [show (n:Int)-1-b.1=2*k+r-b.1 by omega,show (n:Int)-1-b.2=2*k+r-b.2 by omega,
   GQ hr.1 F,GQ hr.1 G]
 have H:=DO z.2.2.1 z.2.2.1
 have J:=DO z.2.2.1 z.1
 have i:=(I7 n (B4 b)).1
 change B.y≤B.x at i
 cases order:(zp0 n (B4 b)).sw
 ·have d:((B.x:Int),(B.y:Int))=(bx,byy):=by
   simpa only [B,rnK,bx,byy,fx,fy,k,A8,Bh,order,j0,if_false,Iq a] using H
  have e:((W.x:Int),(W.y:Int))=(wx,wy):=by
   simpa only [W,f,wx,wy,fx,fy,k,A8,Bh,order,j0,if_false,Iq a] using J
  have m:(B.x:Int)=bx:=congrArg ku d
  have p:(B.y:Int)=byy:=congrArg kv d
  have t:(W.x:Int)=wx:=congrArg ku e
  have v:(W.y:Int)=wy:=congrArg kv e
  dsimp only
  change vZ r (k-B.x) (k-B.y) ((W.x:Int)-B.x) ((W.y:Int)-B.y)
   (max |(W.x:Int)-B.x| |(W.y:Int)-B.y|) s ch j∧BJ n b=B.y
  rw [m,p,t,v,depth]
  exact ⟨c,by omega⟩
 ·have d:((B.x:Int),(B.y:Int))=(byy,bx):=by
   simpa only [B,rnK,bx,byy,fx,fy,k,A8,Bh,order,if_true,swap,Iq a] using H
  have e:((W.x:Int),(W.y:Int))=(wy,wx):=by
   simpa only [A8,Bh,order,if_true,swap,Iq a] using J
  have m:(B.x:Int)=byy:=congrArg ku d
  have p:(B.y:Int)=bx:=congrArg kv d
  have t:(W.x:Int)=wy:=congrArg ku e
  have v:(W.y:Int)=wx:=congrArg kv e
  dsimp only
  change vZ r (k-B.x) (k-B.y) ((W.x:Int)-B.x) ((W.y:Int)-B.y)
   (max |(W.x:Int)-B.x| |(W.y:Int)-B.y|) s ch j∧BJ n b=B.y
  rw [m,p,t,v,depth,max_comm]
  exact ⟨c.swap,by omega⟩
def Qc {n:Nat}{q b:OMA.BH.Point}
  (hn:2≤n)(d:OnBoard n b)(f:OnBoard n q)(edge:OnEdge n q):
  let B:=rnK n (B4 b)
  let Q:=AO n (zp0 n (B4 b)) (B4 q)
  |encode 9 n B.x Q.x|=10∨ |encode 9 n B.y Q.y|=10:=by
 let k:Int:=((n-1)/2:Nat)
 let v:=Bh n b b
 let a:=Bh n b q
 let B:=rnK n (B4 b)
 let Q:=AO n (zp0 n (B4 b)) (B4 q)
 have H:OnEdge n a:=by
  unfold a Bh
  split
  ·unfold OnEdge swap at*
   rcases edge with e | e | e | e
   ·exact ks (ks (kr e))
   ·exact ks (ks (ks e))
   ·exact kr e
   ·exact ks (kr e)
  ·exact edge
 have c:=DO d f
 have g:(Q.x:Int)=B5 n (decide (k<v.1)) a.1:=congrArg ku c
 have h:(Q.y:Int)=B5 n (decide (k<v.2)) a.2:=congrArg kv c
 dsimp only
 change |encode 9 n B.x Q.x|=10∨ |encode 9 n B.y Q.y|=10
 rw [g,h]
 rcases H with on | on | on | on
 ·exact kr (Dq hn _ _ _ (kr on))
 ·exact kr (Dq hn _ _ _ (ks on))
 ·exact ks (Dq hn _ _ _ (kr on))
 ·exact ks (Dq hn _ _ _ (ks on))
end OMA.B7
namespace OMA.BH
open OMA.S_oeis_a225552
private def L7 (n:ℕ)(a b:ℤ):
  |DK n a b-B9 a b|≤1:=by
 apply abs_le.mpr
 unfold DK B9 EY
 split
 ·split
  ·omega
  ·split <;> omega
 ·split <;> split <;> try split
  all_goals omega
def z5.qJ {n:ℕ}{w q b u:Point}
  (h:z5 n w q b u): |u.1-q.1|≤1∧ |u.2-q.2|≤1:=by
 obtain ⟨eq,a⟩:=h
 cases a with
 | inl s=>
  rw [←eq,s.2]
  exact ⟨by simp [Gw],L7 _ _ _⟩
 | inr s=>
  rw [←eq,s.2]
  exact ⟨L7 _ _ _,by simp [Gw]⟩
def CX0.XT {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(initial:OnEdge n q₀):
  OnEdge n q∧j=0:=by
 induction h with
 | nil=>exact ⟨initial,rfl⟩
 | king tr active choice mv rep nc ih=>
  rcases choice with ⟨_,rfl⟩ | ⟨_,⟨_,rfl⟩ | ⟨notEdge,_⟩⟩
  ·exact ⟨ih.1,by omega⟩
  ·exact ⟨ih.1,by omega⟩
  ·exact (notEdge ih.1).elim
 | yQ tr active vW edge far mv rep nc ih=>
  exact ⟨edge,ih.2⟩
private def CX0.SI {n s p j:ℕ}
  {w₀ q₀ b₀ w q b:Point}(h:CX0 n w₀ q₀ b₀ s p j w q b)
  (none:p=0)(detour:0<j):
  |w.1-q.1|≤(s:ℤ)∧ |w.2-q.2|≤(s:ℤ):=by
 induction h with
 | nil=>omega
 | @king s p j ex w q b u t tr active choice mv rep nc ih=>
  by_cases c:ex=0
  ·obtain ⟨f,g⟩:=ih none (by omega)
   obtain ⟨ux,uy⟩:=choice.YP
   have a:=abs_le.mp f
   have b':=abs_le.mp g
   exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩
  ·have e:z5 n w q b u:=by
    rcases choice with ⟨_,zero⟩ | ⟨d,_⟩
    ·exact (c zero).elim
    ·exact d
   obtain ⟨f,g⟩:=e.qJ
   exact ⟨by omega,by omega⟩
 | yQ tr active vW edge far mv rep nc ih=>omega
def CX0.Wm {n s p j:ℕ}
  {w₀ q₀ b₀ w q b:Point}(h:CX0 n w₀ q₀ b₀ s p j w q b)
  (detour:0<j)(zAq:0<p):7≤ s:=by
 induction h with
 | nil=>omega
 | @king s p j ex w q b u t tr active choice mv rep nc ih=>
  have c:ex=0:=by
   have edge:=tr.Kj zAq
   rcases choice with ⟨_,zero⟩ | ⟨_,⟨_,zero⟩ | ⟨neg,_⟩⟩
   ·exact zero
   ·exact zero
   ·exact (neg edge).elim
  have prev:=ih (by omega) zAq
  omega
 | @yQ s p j w q b r t tr active vW edge far mv rep nc ih=>
  by_cases a:0<p
  ·have prev:=ih detour a
   omega
  ·obtain ⟨x,y⟩:=tr.SI (by omega) detour
   have d:=abs_le.mp x
   have e:=abs_le.mp y
   have f:=abs_le.mp vW.2.1
   have g:=abs_le.mp vW.2.2
   unfold Far at active
   omega
def z0b.append {s t:ℕ}{a b c:Point}(x:z0b s a b)
 (y:z0b t b c):z0b (s+t) a c:=by
 induction y with
 | nil=>simpa using x
 | snoc run step ih=>simpa [Nat.add_assoc] using z0b.snoc (ih x) step
def CX0.dQ {n s p j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s p j w q b):z0b s b₀ b:=by
 induction h with
 | nil=>exact z0b.nil _
 | king tr wide choice wm rep nc ih=>exact z0b.snoc ih rep.2.1
 | yQ tr wide vW on far wm rep nc ih=>exact z0b.snoc ih rep.2.1
def CX0.VT {n s j:ℕ}{w₀ q₀ b₀ w q b:Point}
 (h:CX0 n w₀ q₀ b₀ s 0 j w q b):q=q₀:=by
 generalize hp:(0:ℕ)=p at h
 induction h with
 | nil=>rfl
 | king tr wide choice wm rep nc ih=>exact ih hp
 | yQ tr wide vW on far wm rep nc ih=>omega
def CX0.k8 {n s p j u:ℕ}{w₀ q₀ b₀ w q b c:Point}{D:ℤ}
  (h:CX0 n w₀ q₀ b₀ s p j w q b)(fromPark:z0b u c b₀)
  (initial:Far D q₀ c)(vW:KAdj b q):
  D-1+(p:ℤ)*(((n/2:ℕ):ℤ)-1)≤(u:ℤ)+s:=by
 induction p using Nat.strong_induction_on generalizing s j w q b with
 | h p ih=>
  by_cases hp:p=0
  ·subst p
   have k:=h.VT
   rw [k] at vW
   have pay:=JO (fromPark.append h.dQ) initial vW
   simpa using pay
  ·obtain ⟨i,e,a,r,b',t,tr,l,d,tail⟩:=h.xO (by omega)
   have f:=ih (p-1) (by omega) tr l
   have m:=JO tail d vW
   have g:(p:ℤ)-1=((p-1:ℕ):ℤ):=by omega
   have eq:(p:ℤ)*(((n/2:ℕ):ℤ)-1)=
     ((p-1:ℕ):ℤ)*(((n/2:ℕ):ℤ)-1)+(((n/2:ℕ):ℤ)-1):=by
    conv_lhs=>rw [show (p:ℤ)=((p-1:ℕ):ℤ)+1 by omega,Int.add_mul,Int.one_mul]
   rw [eq]
   omega
private def SX0.XB {n s l p:ℕ}{k:ℤ}{w₀ w q b:Point}
  (h:SX0 n k w₀ s l p w q b)(hn:25≤n)
  (zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)(hp:0<p):
  ∃ (i:ℕ) (u r c:Point),i< s∧
   SX0 n k w₀ i l (p-1) u r c∧WX0 k u c∧KAdj c r∧
   xQ n k l (p-1) q c∧z0b (s-i) c b∧
   ((p-1:ℕ):ℤ)*(Jj n k-1)≤(i:ℤ)+FK n l:=by
 obtain ⟨i,u,r,c,hi,d,m,g,e,run,_⟩:=h.xO hp
 refine ⟨i,u,r,c,hi,d,m,g,e,run,?_⟩
 have t:=h.Jr hn zp0
 by_cases x:p=1
 ·subst p
  unfold FK
  split <;> simp <;> omega
 ·obtain ⟨j,v,y,z,A,_,_,_,a,f,_⟩:=d.xO (by omega)
  have gap:=JO f a.far g
  have eq:p=2:=by omega
  subst p
  simp [Ed] at gap ⊢
  omega
def Sl {n h l d m a j:ℕ}{k:ℤ}
  {y p s t w q b:Point}
  (stage:SX0 n k y h l d p s t)
  (f:CX0 n p s t m a j w q b)
  (hn:25≤n)(zp0:2*k+1≤n∧(n:ℤ)≤2*k+2)
  (H:a≤2)(D:2≤d+a):
  BJ n b+(((d+a-1:ℕ):ℤ))*(Jj n k-1)
   ≤(h:ℤ)+m+1+(if d=0 then 0 else FK n l):=by
 have half:((n/2:ℕ):ℤ)=Jj n k:=by unfold Jj;omega
 by_cases J:d=0
 ·subst d
  have h2:a=2:=by omega
  have z:=(f.S6 (by omega)).2
  rw [half] at z
  subst a
  simp
  omega
 obtain ⟨i,u,r,c,hi,tr,M,K,A,run,B⟩:=stage.XB hn zp0 (by omega)
 have C:=stage.Jr hn zp0
 by_cases N:a=0
 ·have h2:d=2:=by omega
  subst d
  subst a
  have z00:=tr.summary.2.2.2.2.2.2 (by decide)
  have x:=JJ z00 K (run.append f.dQ)
  simp at B ⊢
  omega
 ·obtain ⟨v,O,P,r',Q,R,g,E,F,tail⟩:=f.xO (by omega)
  have e:=g.k8 run A.far E
  have edge:OnEdge n r':=by
   by_cases S:a=1
   ·have L:a-1=0:=by omega
    rw [L] at g
    rw [g.VT]
    exact A.edge
   ·exact g.Kj (by omega)
  have depth:=JJ edge E tail
  rw [half] at e
  simp only [if_neg J]
  unfold Ed at e
  by_cases T:d=1
  ·have G:FK n l=0∨FK n l=7:=by unfold FK;split <;> simp
   have eq:d-1=0:=by omega
   rw [eq] at e
   simp at e
   rcases (show a=1∨a=2 by omega) with rfl | rfl <;> subst d <;> simp at* <;> omega
  ·have eq:d=2:=by omega
   subst d
   simp at e B
   rcases (show a=1∨a=2 by omega) with rfl | rfl <;> simp at* <;> omega
end OMA.BH
namespace OMA.B7
open OMA.S_oeis_a225552 OMA.BH Bn.AY
open Bn.Aw Bn.D9 Bn.DX
private def Pe {n h l st s ch j:Nat}{k e b g r:Int}
  {x u a c w q v:OMA.BH.Point}
  (stage:SX0 n k x h l st u a c)
  (f:CX0 n u a c s ch j w q v)
  (hn:25≤n)(A:(n:Int)=2*k+r+1)(hr:0≤ r∧r≤1)
  (depth:BJ n v=e)(geom:k=e+b+g)
  (y:ch≤2)(i:2≤ st+ch):
  Fh e (e+b+g) r st ch≤e+b+g+st+s:=by
 have zp0:2*k+1≤n∧(n:Int)≤2*k+2:=by omega
 have paid:=Sl stage f hn zp0 y i
 have C:Jj n k=k+r:=by unfold Jj;omega
 have m:(((st+ch-1:Nat):Nat):Int)=(st:Int)+ch-1:=by omega
 rw [depth,C,m,geom] at paid
 have p:=stage.clock.2
 have t:=stage.summary.2.2.2.1
 have B:(if st=0 then 0 else FK n l)≤
   (if 0< r∧0<(st:Int) then 7 else 0):=by
  by_cases d:st=0
  ·simp [d]
  ·rw [if_neg d]
   unfold FK
   split
   ·rename_i exc
    have z:0< r∧0<(st:Int):=⟨by have hlo:=exc.1;omega,by omega⟩
    rw [if_pos z]
   ·split <;> omega
 unfold Fh
 omega
def Wa {A:Plane}(scan:Ly A)
  (n:Nat)(hn:25≤n)(K:OMA.BH.Point)(i l st:Nat)
  (u G m:OMA.BH.Point)
  (stage:SX0 n (((n-1)/2:Nat):Int) K i l st u G m)
  (R:(((n-1)/2:Nat):Int)-1≤ u.1)
  (S:(((n-1)/2:Nat):Int)-1≤ u.2)(first:Far 7 u m)
  (s ch j:Nat)(w q v:OMA.BH.Point)
  (d:CX0 n u G m s ch j w q v)
  (J:Start n w q v)(t:¬Far 7 w v):
  F7 A n (i+s) w q v:=by
 let k:Int:=((n-1)/2:Nat)
 let r:Int:=((n-1)%2:Nat)
 let f:=zp0 n (B4 v)
 let B:=rnK n (B4 v)
 let W:=AO n f (B4 w)
 let Q:=AO n f (B4 q)
 let e:Int:=B.y
 let b:Int:=(B.x:Int)-B.y
 let g:Int:=k-B.x
 let p:Int:=(W.x:Int)-B.x
 let y:Int:=(W.y:Int)-B.y
 let a:Int:=encode 9 n B.x Q.x
 let z:Int:=encode 9 n B.y Q.y
 have L:(n:Int)=2*k+r+1:=by dsimp [k,r];omega
 have hr:0≤ r∧r≤1:=by dsimp [r];omega
 have E:2*k+1≤n∧(n:Int)≤2*k+2:=by omega
 have C:FI n B:=I7 n (B4 v)
 have T:0≤e:=by dsimp [e];omega
 have U:0≤b:=by have h:=C.1;dsimp [b];omega
 have V:0≤g:=by have h:=C.2;dsimp [g,k];omega
 have geom:k=e+b+g:=by dsimp [e,b,g];omega
 have X:12≤e+b+g:=by rw [←geom];dsimp [k];omega
 have upper:=stage.summary.2.2.2.2.1
 change OMA.BH.vV u≤k at upper
 unfold OMA.BH.vV at upper
 have F:k-1≤u.1∧u.1≤k+1∧k-1≤u.2∧u.2≤k+1:=by exact ⟨R,by omega,S,by omega⟩
 obtain ⟨clock,depth⟩:=S8 d first J t F
 have Y:k-(B.y:Int)=b+g:=by dsimp [b,g];omega
 change vZ r g (k-(B.y:Int)) p y (max |p| |y|) s ch j at clock
 rw [Y] at clock
 have H:=stage.Jr hn E
 have c:=stage.summary.2.2.2.2.2.2
 have O:st=0∨j=0:=by
  by_cases M:st=0
  ·exact kr M
  ·exact ks (d.XT (c (by omega))).2
 have anchored:0< st+ch→ |a|=10∨ |z|=10:=by
  intro paid
  have on:OnEdge n q:=by
   by_cases P:0< ch
   ·exact d.Kj P
   ·exact (d.XT (c (by omega))).1
  exact Qc (by omega) J.2.2.1 J.2.1 on
 have N:=d.Wm
 have Z:=Pe stage d hn L hr depth geom clock.counts.1
 have legal:Dk e b g r p y a z:=Ll hn J t
 have D:((i+s:Nat):Int)≤e+b+g+st+s:=by
  have cap:=stage.clock.2
  have ok:=stage.summary.2.2.2.1
  change (i:Int)+OMA.BH.vP K≤k+st at cap
  omega
 obtain ⟨lo,hi,paid⟩:=Se scan T U V X hr clock H O N Z anchored legal D
 exact KO (by omega)
  ⟨OE J.1 J.2.2.1 t f,lo,hi,paid⟩
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.S_oeis_a225552
def jQ {P:Ds}(e:z04 (Dd P))
  (c:Oi P)(d:IT P 7 0):
  ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
   ∀ k,Win n k w q b→Win n (2*n-3+(n+1)/2-n/6) w q b:=by
 obtain ⟨g,f⟩:=XD c d
 apply WC e
 ·intro n hn a s l p w q b tr i h
  exact g.contact hn tr i h
 ·exact Wa f
end OMA.B7
namespace OMA.B7
open Bn.AY OMA.S_oeis_a225552
theorem z10:
 ∀ n:ℕ,24<n→ ∀ w q b,Start n w q b→
  ∀ k,Win n k w q b→Win n (2*n-3+(n+1)/2-n/6) w q b:=
 jQ bR (Yj (tag:=Q9) (by intros;rfl)) Vt
end OMA.B7

theorem OMA.bound2 : OMA.R_oeis_a225552_R1.H2 := by
  exact OMA.B7.z10

end Bound2
theorem OMA.solution : type_of% @OMA.S_oeis_a225552.main :=
  OMA.R_oeis_a225552_R1.main OMA.bound1 OMA.bound2
