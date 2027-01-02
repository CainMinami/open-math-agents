import OMAStatements.S_oeis_a322041
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! # Coordination numbers of every quotient of the triangular grid

The graph distance from the origin to a residue pair is the least hexagonal norm of one of its
four nearest lifts. The shell of radius k is counted as three axes plus two interiors, and an
interior (three positive cyclic gaps with largest gap h) splits into three intervals.
-/

namespace Conjectures.Eisenstein
open OMA.S_oeis_a322041 Finset

def raw (n a b : ℕ) := min (max a b) (min (max (n-a) (n-b)) (n-(a-b)-(b-a)))
def rad (p : V m) := raw (m+1) p.1 p.2
theorem raw_le (n a b r : ℕ) : raw n a b≤r ↔ a≤r∧b≤r ∨ n≤a+r∧n≤b+r ∨ n+b≤a+r ∨ n+a≤b+r := by
  simp only [raw,min_le_iff,max_le_iff]
  omega

def down (a : Fin (m+1)) : Fin (m+1) := ⟨a-1,(Nat.sub_le _ _).trans_lt a.2⟩
theorem inc_down (a : Fin (m+1)) (h : a.val≠0) : inc (down a)=a := by
  have := a.isLt
  exact Fin.ext ((if_neg (show a.val-1≠m by omega)).trans (show a.val-1+1=a.val by omega))

theorem lipschitz {p q : V m} (h : (G m).Adj p q) (r : ℕ) (hq : rad q≤r) : rad p≤r+1 := by
  rcases h.2 with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;>
    simp only [rad,raw_le,inc] at hq ⊢ <;> split_ifs at * <;> omega

private theorem smaller (p : V m) (h : p≠(0,0)) (r : ℕ) (hr : rad p≤r+1) :
    ∃ q, (posStep p q ∨ posStep q p) ∧ rad q≤r := by
  obtain ⟨a,b⟩ := p
  simp only [rad,raw_le] at hr ⊢
  rcases hr with ⟨_,_⟩|⟨_,_⟩|_|_
  · by_cases ha : a.val=0
    · have hb : b.val≠0 := fun e => h (Prod.ext (Fin.ext ha) (Fin.ext e))
      exact ⟨(a,down b),.inr (.inr (.inl (by simp [inc_down b hb]))),by simp only [down]; omega⟩
    by_cases hb : b.val=0
    · exact ⟨(down a,b),.inr (.inl (by simp [inc_down a ha])),by simp only [down]; omega⟩
    exact ⟨(down a,down b),.inr (.inr (.inr (by simp [inc_down a ha,inc_down b hb]))),
      by simp only [down]; omega⟩
  · exact ⟨(inc a,inc b),.inl (.inr (.inr rfl)),by simp only [inc]; split_ifs <;> omega⟩
  · exact ⟨(inc a,b),.inl (.inl rfl),by simp only [inc]; split_ifs <;> omega⟩
  · exact ⟨(a,inc b),.inl (.inr (.inl rfl)),by simp only [inc]; split_ifs <;> omega⟩

theorem walking (r : ℕ) (p : V m) (h : rad p≤r) : ∃ w : (G m).Walk p (0,0), w.length≤r := by
  induction r generalizing p with
  | zero =>
    obtain rfl : p=(0,0) := by
      obtain ⟨a,b⟩ := p
      have := a.isLt
      have := b.isLt
      simp only [rad,raw_le] at h
      simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]
      omega
    exact ⟨.nil,le_rfl⟩
  | succ r ih =>
    by_cases l : rad p≤r
    · obtain ⟨w,hw⟩ := ih p l
      exact ⟨w,by omega⟩
    obtain ⟨q,s,hq⟩ := smaller p (fun e => l (by simp [e,rad,raw])) r h
    obtain ⟨w,hw⟩ := ih q hq
    exact ⟨.cons ⟨fun e => l (e ▸ hq),s⟩ w,Nat.succ_le_succ hw⟩

theorem distance (p : V m) : (G m).dist (0,0) p=rad p := by
  rw [SimpleGraph.dist_comm]
  obtain ⟨w,hw⟩ := walking _ p le_rfl
  obtain ⟨v,hv⟩ := w.reachable.exists_walk_length_eq_dist
  have bound : ∀ p q : V m, ∀ w : (G m).Walk p q, rad p≤w.length+rad q := by
    intro p q w
    induction w with
    | nil => simp
    | cons ha _ ih =>
      have := lipschitz ha _ le_rfl
      simp
      omega
  have := bound _ _ v
  have := (G m).dist_le w
  have : rad ((0,0) : V m)=0 := rfl
  omega

def inside (n h : ℕ) := {p∈range n ×ˢ range n | 0<p.1 ∧ p.1<p.2 ∧ max p.1 (max (p.2-p.1) (n-p.2))=h}
def window (k a b : ℕ) := Icc (max 1 (k-b)) (min a (k-1))

theorem inside_card {k h : ℕ} (hk : 0<k) (hh : 0<h) :
    #(inside (k+h) h)=#(window k h h)+#(window k (h-1) h)+#(window k (h-1) (h-1)) := by
  rw [←card_filter_add_card_filter_not (s:=inside (k+h) h) (·.1=h),
    ←card_filter_add_card_filter_not (s:={p∈inside (k+h) h | ¬p.1=h}) fun p => p.2-p.1=h,add_assoc]
  refine congr_arg₂ _ (card_nbij' (fun p => p.2-p.1) (fun t => (h,h+t)) ?_ ?_ ?_ ?_)
    (congr_arg₂ _ (card_nbij' Prod.fst (fun t => (t,t+h)) ?_ ?_ ?_ ?_)
      (card_nbij' Prod.fst (fun t => (t,k)) ?_ ?_ ?_ ?_))
  all_goals intro x hx; simp [inside,window,Prod.ext_iff] at hx ⊢ <;> omega

def shell (n k : ℕ) := {p∈range n ×ˢ range n | raw n p.1 p.2=k}
def axis (n k : ℕ) := {t∈range n | min t (n-t)=k}

theorem raw_comm (n a b : ℕ) : raw n a b=raw n b a := eq_of_forall_ge_iff fun r => by
  simp only [raw_le]
  omega
theorem raw_lt {n a b : ℕ} (h : a<b) (h' : b<n) : raw n a b=n-max a (max (b-a) (n-b)) :=
  eq_of_forall_ge_iff fun r => by
    simp only [raw_le]
    omega
theorem raw_zero (n t : ℕ) : raw n 0 t=min t (n-t) := by
  simp [raw]
theorem raw_diag (n t : ℕ) : raw n t t=min t (n-t) := by
  simp [raw]

theorem regions {k h : ℕ} (hk : 0<k) (hh : 0<h) :
    #(shell (k+h) k)=3*#(axis (k+h) k)+2*#(inside (k+h) h) := by
  rw [←card_filter_add_card_filter_not (s:=shell (k+h) k) fun p => p.1<p.2,
    ←card_filter_add_card_filter_not (s:={p∈shell (k+h) k | ¬p.1<p.2}) fun p => p.1=p.2]
  have d : #{p∈{p∈shell (k+h) k | ¬p.1<p.2} | p.1=p.2}=#(axis (k+h) k) := by
    apply card_nbij' Prod.fst (fun t => (t,t)) <;> intro x hx <;>
      simp [shell,axis,Prod.ext_iff] at hx ⊢ <;> grind [raw_diag]
  have s : #{p∈{p∈shell (k+h) k | ¬p.1<p.2} | ¬p.1=p.2}=#{p∈shell (k+h) k | p.1<p.2} :=
    card_equiv (Equiv.prodComm ℕ ℕ) fun ⟨a,b⟩ => by
      simp [shell,raw_comm (k+h) b]
      omega
  have l : #{p∈{p∈shell (k+h) k | p.1<p.2} | p.1=0}=#(axis (k+h) k) := by
    apply card_nbij' Prod.snd (fun t => (0,t)) <;> intro x hx <;>
      simp [shell,axis,Prod.ext_iff] at hx ⊢ <;> grind [raw_zero]
  have i : {p∈{p∈shell (k+h) k | p.1<p.2} | ¬p.1=0}=inside (k+h) h := by
    ext ⟨a,b⟩
    simp [shell,inside]
    by_cases c : a<b∧b<k+h
    · rw [raw_lt c.1 c.2]
      omega
    · omega
  have := card_filter_add_card_filter_not (s:={p∈shell (k+h) k | p.1<p.2}) fun p => p.1=0
  rw [l,i] at this
  omega

theorem coordination (m k : ℕ) : T m k=predicted (m+1) k := by
  have e : T m k=#(shell (m+1) k) := by
    simp only [T,shell,card_filter,sum_product,sum_range,Fintype.sum_prod_type,distance,rad]
  rw [e]
  by_cases h : 0<k ∧ k<m+1
  · obtain ⟨j,hj,e⟩ : ∃ j, 0<j ∧ m+1=k+j := ⟨m+1-k,by omega,by omega⟩
    have a : axis (k+j) k=if k≤j then {k,j} else ∅ := by
      ext
      split_ifs <;> simp [axis] <;> omega
    rw [e,regions h.1 hj,a,inside_card h.1 hj]
    simp only [window,Nat.card_Icc,predicted]
    split_ifs <;> simp [card_insert_eq_ite] <;> (try split_ifs) <;> omega
  rw [show shell (m+1) k=if k=0 then {(0,0)} else ∅ by
    ext ⟨a,b⟩
    have := raw_le (m+1) a b 0
    have := raw_le (m+1) a b m
    split_ifs <;> simp [shell] <;> omega]
  unfold predicted
  split_ifs <;> simp <;> omega

end Conjectures.Eisenstein

open Conjectures.Eisenstein in
theorem OMA.solution : type_of% @OMA.S_oeis_a322041.main := by
  refine ⟨coordination,fun m k _ => ?_,fun m k => ?_,fun _ => by omega⟩ <;>
    rw [coordination] <;> unfold S_oeis_a322041.predicted <;> split_ifs <;> omega
