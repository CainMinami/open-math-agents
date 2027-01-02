import OMAStatements.S_mo_370694
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Root gathering in complete binary trees.
Credit: @Chihiro-g

At each height, clear a band of levels into the root and recurse on the
remaining core. Heights through 62 have explicit checked move certificates.
From height 63 onward a uniform construction clears the deepest six levels.
-/

/- The heap labels start at one. Repeatedly halving the larger label
computes the graph q92. Moves q97 to a smaller tree lift to an ambient
tree with the frogs from the removed levels already gathered at its root. -/
namespace N3
open OMA.S_mo_370694

def steps (a b : ℕ) : ℕ :=
  if a = b then 0 else if a < b then steps a (b / 2) + 1 else steps (a / 2) b + 1
termination_by a + b
decreasing_by all_goals omega

@[simp] theorem self (a : ℕ) : steps a a = 0 := by rw [steps]; simp
lemma left {a b : ℕ} (h : b < a) : steps a b = steps (a/2) b + 1 := by
  rw [steps]; simp [Nat.ne_of_gt h, Nat.not_lt_of_ge h.le]
lemma right {a b : ℕ} (h : a < b) : steps a b = steps a (b/2) + 1 := by
  rw [steps]; simp [Nat.ne_of_lt h, h]

lemma lip (a b : ℕ) : steps a b ≤ steps (a/2) b + 1 ∧
    steps (a/2) b ≤ steps a b + 1 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases lt_trichotomy a b with hlt | he | hgt
    · rw [right hlt, right (show a/2<b by omega)]
      obtain ⟨hl,hr⟩ := ih (b/2) (by omega)
      omega
    · subst b
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rw [right (show a/2<a by omega), self, self]
        omega
    · rw [left hgt]
      omega

lemma q135 {h : ℕ} {u v : Vertex h} (ha : (binaryTree h).Adj u v) (a : ℕ) :
    steps (u.val+1) a ≤ steps (v.val+1) a + 1 := by
  change _ ∧ (_ ∨ _) at ha
  rcases ha.2 with hp | hp
  · change (u.val+1)/2 = v.val+1 at hp
    exact hp ▸ (lip (u.val+1) a).1
  · change (v.val+1)/2 = u.val+1 at hp
    exact hp ▸ (lip (v.val+1) a).2

lemma lower {h : ℕ} {u v : Vertex h} (p : (binaryTree h).Walk u v) :
    steps (u.val+1) (v.val+1) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w ha p ih =>
    have := q135 ha (w.val+1)
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma walk {h : ℕ} (u v : Vertex h) :
    ∃ p : (binaryTree h).Walk u v, p.length = steps (u.val+1) (v.val+1) := by
  rcases lt_trichotomy u.val v.val with hl | he | hg
  · let t : Vertex h := ⟨(v.val+1)/2-1, by have := v.isLt; omega⟩
    have ht : t.val+1=(v.val+1)/2 := by dsimp [t]; omega
    have ha : (binaryTree h).Adj t v := by
      change t ≠ v ∧ (_ ∨ _)
      exact ⟨fun e => by have := congrArg Fin.val e; omega, Or.inr ht.symm⟩
    obtain ⟨p,hp⟩ := walk u t
    refine ⟨p.concat ha,?_⟩
    rw [SimpleGraph.Walk.length_concat,hp,right (by omega : u.val+1<v.val+1),ht]
  · have e : u=v := Fin.ext he
    subst v
    exact ⟨.nil, by simp⟩
  · let t : Vertex h := ⟨(u.val+1)/2-1, by have := u.isLt; omega⟩
    have ht : t.val+1=(u.val+1)/2 := by dsimp [t]; omega
    have ha : (binaryTree h).Adj u t := by
      change u ≠ t ∧ (_ ∨ _)
      exact ⟨fun e => by have := congrArg Fin.val e; omega, Or.inl ht.symm⟩
    obtain ⟨p,hp⟩ := walk t v
    refine ⟨.cons ha p,?_⟩
    rw [SimpleGraph.Walk.length_cons,hp,left (by omega : v.val+1<u.val+1),ht]
termination_by u.val+v.val
decreasing_by all_goals omega

lemma q92 {h : ℕ} (u v : Vertex h) :
    (binaryTree h).dist u v = steps (u.val+1) (v.val+1) := by
  obtain ⟨p,hp⟩ := walk u v
  apply Nat.le_antisymm
  · exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨q,hq⟩ := (show (binaryTree h).Reachable u v from ⟨p⟩).exists_walk_length_eq_dist
    exact hq ▸ lower q
end N3

namespace N14
open OMA.S_mo_370694
lemma q93 {k h : ℕ} (hk : k ≤ h) : 2^(k+1)-1 ≤ 2^(h+1)-1 := by
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) 1

def vertex {k h : ℕ} (hk : k ≤ h) (u : Vertex k) : Vertex h :=
  ⟨u.val, lt_of_lt_of_le u.isLt (q93 hk)⟩

def state {k h : ℕ} (r : Vertex k) (_hk : k ≤ h) (extra : ℕ)
    (a : Vertex k → ℕ) (v : Vertex h) : ℕ :=
  if hi : v.val < 2^(k+1)-1 then a ⟨v.val,hi⟩ + if v.val=r.val then extra else 0 else 0

lemma q94 {k h : ℕ} (r : Vertex k) (hk : k ≤ h) (extra : ℕ)
    (a : Vertex k → ℕ) (u : Vertex k) :
    state r hk extra a (vertex hk u) = a u + if u=r then extra else 0 := by
  by_cases e : u=r
  · subst u; simp [state,vertex,r.isLt]
  · have ne : u.val ≠ r.val := fun eq => e (Fin.ext eq)
    simp [state,vertex,u.isLt,e,ne]

lemma q119 {k h : ℕ} (hk : k ≤ h) (r : Vertex k) (extra : ℕ)
    {a b : Vertex k → ℕ} (run : Relation.ReflTransGen (Move k) a b) (finish : 0<b r) :
    Relation.ReflTransGen (Move h) (state r hk extra a) (state r hk extra b) := by
  induction run with
  | refl => exact .refl
  | @tail b c run step ih =>
    obtain ⟨u,v,huv,hu,hv,hd,hc⟩ := step
    have hru : r ≠ u := by
      intro e
      subst u
      simp [hc] at finish
    have prev : 0 < b r := by
      by_cases hr : r=v
      · simpa [hr] using hv
      · simpa [hc,hru,hr] using finish
    apply (ih prev).tail
    refine ⟨vertex hk u, vertex hk v, fun e => huv (Fin.ext (congrArg (fun z : Vertex h => z.val) e)), ?_, ?_, ?_, ?_⟩
    · rw [q94]; omega
    · rw [q94]; omega
    · rw [N3.q92] at hd ⊢
      rw [q94, if_neg (Ne.symm hru), Nat.add_zero]
      exact hd
    · funext z
      by_cases hz : z.val < 2^(k+1)-1
      · let t : Vertex k := ⟨z.val,hz⟩
        have e : z = vertex hk t := Fin.ext rfl
        have emb (x y : Vertex k) : vertex hk x = vertex hk y ↔ x=y :=
          ⟨fun he => Fin.ext (congrArg (fun z : Vertex h => z.val) he), fun he => congrArg _ he⟩
        rw [e]
        simp only [q94,emb,hc]
        by_cases etu : t=u
        · simp [etu,Ne.symm hru]
        by_cases etv : t=v
        · simp [etv,Ne.symm huv,Ne.symm hru,Nat.add_assoc,Nat.add_comm]
        · simp [etu,etv]
      · have nz (u : Vertex k) : z ≠ vertex hk u := by
          intro e
          exact hz (e ▸ u.isLt)
        simp [state,hz,nz]
open OMA.S_mo_370694

lemma q1 {k h : ℕ} (hk : k ≤ h)
    (win : Relation.ReflTransGen (Move k) (fun _ => 1)
      (fun v => if v.val = 0 then 2^(k+1)-1 else 0)) :
    Relation.ReflTransGen (Move h)
      (fun v => if v.val = 0 then 2^(h+1)-2^(k+1)+1
                else if v.val+1 < 2^(k+1) then 1 else 0)
      (fun v => if v.val = 0 then 2^(h+1)-1 else 0) := by
  have h0 : 1 < 2^(k+1) := by exact one_lt_pow₀ (by decide) (by omega)
  have hle : 2^(k+1) ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let r : Vertex k := ⟨0,by omega⟩
  let E := 2^(h+1)-2^(k+1)
  have run := q119 hk r E win (by simp [r])
  convert run using 1
  · funext v
    by_cases hr : v.val=0
    · simp [state,r,hr,E,show 0<2^(k+1)-1 by omega,Nat.add_comm]
    · by_cases hi : v.val < 2^(k+1)-1
      · have hi' : v.val+1 < 2^(k+1) := by omega
        simp [state,r,hr,hi,hi']
      · have hi' : ¬v.val+1 < 2^(k+1) := by omega
        simp [state,r,hr,hi,hi']
  · funext v
    by_cases hr : v.val=0
    · simp [state,r,hr,E,show 0<2^(k+1)-1 by omega]
      omega
    · by_cases hi : v.val < 2^(k+1)-1 <;> simp [state,r,hr,hi]
end N14

namespace N3

lemma q25 (a b : ℕ) : steps a b = steps b a := by
  rcases lt_trichotomy a b with hab | he | hba
  · rw [right hab, left hab, q25 a (b/2)]
  · subst b; rfl
  · rw [left hba, right hba, q25 (a/2) b]
termination_by a+b
decreasing_by all_goals omega

lemma q26 (e a : ℕ) (hl : 2^e ≤ a) (hr : a < 2^(e+1)) :
    steps a 1 = e := by
  induction e generalizing a with
  | zero =>
    norm_num at hl hr
    have ea : a=1 := by omega
    subst a; exact self 1
  | succ e ih =>
    rw [pow_succ] at hl hr
    have hp : 0 < 2^e := by positivity
    rw [left (by omega : 1 < a), ih (a/2) (by omega) (by omega)]
end N3

namespace N9
open OMA.S_mo_370694
open Finset
variable {h : ℕ} {ι : Type} [DecidableEq ι]

def q8 (a : Vertex h → ℕ) (src dst : ι → Vertex h) (n : ℕ) (s : Finset ι)
    (v : Vertex h) : ℕ :=
  if v ∈ s.image src then 0 else a v + if v ∈ s.image dst then n else 0

lemma q95 (a : Vertex h → ℕ) (src dst : ι → Vertex h) (n : ℕ)
    (hs : Function.Injective src) (hd : Function.Injective dst)
    (q112 : ∀ i j, src i ≠ dst j) (hn : 0<n)
    (source : ∀ i, a (src i)=n) (target : ∀ i, 0<a (dst i))
    (length : ∀ i, (binaryTree h).dist (src i) (dst i)=n) (s : Finset ι) :
    Relation.ReflTransGen (Move h) a (q8 a src dst n s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : q8 a src dst n ∅ = a := by funext v; simp [q8]
    rw [he]
  | @insert i s hi ih =>
    have ns : src i ∉ s.image src := by simpa [Finset.mem_image,hs.eq_iff] using hi
    have nd : dst i ∉ s.image dst := by simpa [Finset.mem_image,hd.eq_iff] using hi
    have nst : src i ∉ s.image dst := by simp [Finset.mem_image, fun j => Ne.symm (q112 i j)]
    have nds : dst i ∉ s.image src := by simp [Finset.mem_image,fun j => q112 j i]
    have vs : q8 a src dst n s (src i)=n := by simp [q8,ns,nst,source]
    have vd : q8 a src dst n s (dst i)=a (dst i) := by simp [q8,nds,nd]
    apply ih.tail
    refine ⟨src i,dst i,q112 i i,by rwa [vs],by rw [vd]; exact target i,by rw [vs]; exact length i,?_⟩
    funext v
    by_cases hx : v=src i
    · subst v; simp [q8]
    by_cases hy : v=dst i
    · subst v; simp [q8, hx,nds,nd,ns,nst,source]
    · simp [q8,hx,hy]

def q9 (a : Vertex h → ℕ) (src : ι → Vertex h) (r : Vertex h)
    (n : ℕ) (s : Finset ι) (v : Vertex h) : ℕ :=
  if v ∈ s.image src then 0 else a v + if v=r then s.card*n else 0

lemma q120 (a : Vertex h → ℕ) (src : ι → Vertex h) (r : Vertex h) (n : ℕ)
    (hs : Function.Injective src) (hr : ∀ i, src i ≠ r) (hn : 0<n)
    (source : ∀ i, a (src i)=n) (target : 0<a r)
    (length : ∀ i, (binaryTree h).dist (src i) r=n) (s : Finset ι) :
    Relation.ReflTransGen (Move h) a (q9 a src r n s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : q9 a src r n ∅ = a := by funext v; simp [q9]
    rw [he]
  | @insert i s hi ih =>
    have ns : src i ∉ s.image src := by simpa [Finset.mem_image,hs.eq_iff] using hi
    have nr : r ∉ s.image src := by simp [Finset.mem_image,hr]
    have vs : q9 a src r n s (src i)=n := by simp [q9,ns,hr,source]
    have vd : q9 a src r n s r=a r+s.card*n := by simp [q9,nr]
    apply ih.tail
    refine ⟨src i,r,hr i,by rwa [vs],by rw [vd]; omega,by rw [vs]; exact length i,?_⟩
    funext v
    by_cases hx : v=src i
    · subst v; simp [q9]
    by_cases hy : v=r
    · subst v; simp [q9, hx,nr,hi,Nat.add_mul,Nat.add_assoc,hr,source,ns]
    · simp [q9,hx,hy]
end N9

namespace N3

/-- Paths meeting just above opposite children of p have length i+j+2. -/
lemma fork (p i j a b : ℕ) (hp : 0<p)
    (ha : (2*p)*2^i ≤ a) (ha' : a < (2*p+1)*2^i)
    (hb : (2*p+1)*2^j ≤ b) (hb' : b < (2*p+2)*2^j) :
    steps a b=i+j+2 := by
  have orderLeft (he : i ≤ j) : a<b :=
    lt_of_lt_of_le ha' ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) he)).trans hb)
  have orderRight (he : j < i) : b<a := by
    have h1 : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) he
    have h2 := Nat.mul_le_mul_left (2*p) h1
    rw [pow_succ] at h2
    have h3 := Nat.mul_le_mul_right (2^j) (by omega : 2*p+2 ≤ 4*p)
    nlinarith
  by_cases he : i ≤ j
  · have hab := orderLeft he
    rw [right hab]
    cases j with
    | zero =>
      have iz : i=0 := by omega
      subst i
      simp only [pow_zero, Nat.mul_one] at *
      have ea : a=2*p := by omega
      have eb : b=2*p+1 := by omega
      subst a; subst b
      rw [show (2*p+1)/2=p by omega, left (by omega : p<2*p), show 2*p/2=p by omega, self]
    | succ j =>
      rw [pow_succ, ← Nat.mul_assoc] at hb hb'
      have shorter := fork p i j a (b/2) hp ha ha' (by omega) (by omega)
      omega
  · have hba := orderRight (by omega)
    rw [left hba]
    cases i with
    | zero => omega
    | succ i =>
      rw [pow_succ, ← Nat.mul_assoc] at ha ha'
      have shorter := fork p i j (a/2) b hp (by omega) (by omega) hb hb'
      omega
termination_by i+j

lemma q10 {z d t u : ℕ} (ht : t < 2^z) (hu : u < 2^d) :
    t*2^d+u < 2^(z+d) := by
  rw [pow_add]
  have hm := Nat.mul_le_mul_right (2^d) (show t+1 ≤ 2^z by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  omega

/-- Toggle one prefix bit, keeping all other copy bits. Local descendants may have
different depths and suffixes. This is the geometry used by each cross-copy row. -/
lemma q27 (p z t d e u v : ℕ) (hp : 0<p)
    (ht : t<2^z) (hu : u<2^d) (hv : v<2^e) :
    steps (((2*p)*2^z+t)*2^d+u) (((2*p+1)*2^z+t)*2^e+v) =
      (z+d)+(z+e)+2 := by
  have su := q10 ht hu
  have sv := q10 ht hv
  have first : ((2*p)*2^z+t)*2^d+u = 2*p*2^(z+d)+(t*2^d+u) := by rw [pow_add]; ring
  have last : ((2*p+1)*2^z+t)*2^e+v = (2*p+1)*2^(z+e)+(t*2^e+v) := by rw [pow_add]; ring
  rw [first,last]
  apply fork p (z+d) (z+e) _ _ hp
  · omega
  · rw [Nat.add_mul,Nat.one_mul]; omega
  · omega
  · calc
      _ < (2*p+1)*2^(z+e)+2^(z+e) := Nat.add_lt_add_left sv _
      _ = _ := by ring
end N3


namespace N1
open OMA.S_mo_370694
open Finset
variable {h : ℕ}
abbrev V (h : ℕ) := Vertex h

def load (p : V h → V h) (w : V h → ℕ) (s : Finset (V h)) (v : V h) : ℕ :=
  if v ∈ s then 0 else 1 + ∑ u ∈ s, if p u = v then w u else 0

lemma q121 (r : V h) (p : V h → V h) (w : V h → ℕ)
    (balance : ∀ v, w v = 1 + ∑ u ∈ univ.erase r, if p u = v then w u else 0)
    (jump : ∀ v, v ≠ r → (binaryTree h).dist v (p v) = w v)
    (s : Finset (V h)) (nr : r ∉ s)
    (closed : ∀ u, u ≠ r → p u ∈ s → u ∈ s) :
    Relation.ReflTransGen (Move h) (fun _ => 1) (load p w s) := by
  classical
  have grows (u : V h) (hu : u ≠ r) : w u < w (p u) := by
    have hu' : u ∈ univ.erase r := by simpa
    have := Finset.single_le_sum (f := fun a => if p a = p u then w a else 0)
      (fun i _ => Nat.zero_le _) hu'
    simp at this
    have hb := balance (p u)
    omega
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with he | hs
  · subst s
    have emp : load p w ∅ = fun _ => 1 := by funext x; simp [load]
    rw [emp]
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s w hs
  have hvr : v ≠ r := fun e => nr (e ▸ hv)
  have hd : p v ∉ s := by
    intro hp
    exact (Nat.not_le_of_lt (grows v hvr)) (hmax _ hp)
  have hne : v ≠ p v := by intro e; exact hd (e ▸ hv)
  have her : r ∉ s.erase v := fun hr => nr (mem_of_mem_erase hr)
  have hc : ∀ u, u ≠ r → p u ∈ s.erase v → u ∈ s.erase v := by
    intro u hu hp
    exact mem_erase.2 ⟨fun he => hd (he ▸ mem_of_mem_erase hp), closed u hu (mem_of_mem_erase hp)⟩
  have prev := ih (s.erase v) (erase_ssubset hv) her hc
  have hsub : s.erase v ⊆ univ.erase r := by
    intro u hu
    exact mem_erase.2 ⟨fun he => her (he ▸ hu), mem_univ _⟩
  have h0 : load p w (s.erase v) v = w v := by
    rw [load, if_neg (notMem_erase _ _), balance v]
    congr 1
    apply Finset.sum_subset hsub
    intro u hu hn
    split_ifs with he
    · exfalso
      have hur := (mem_erase.1 hu).1
      have hmem := closed u hur (he ▸ hv)
      have huv : u ≠ v := by
        intro eq
        subst u
        exact hne he.symm
      exact hn (mem_erase.2 ⟨huv,hmem⟩)
    · rfl
  have h1 : p v ∉ s.erase v := fun hm => hd (mem_of_mem_erase hm)
  apply prev.tail
  refine ⟨v, p v, hne, ?_, ?_, ?_, ?_⟩
  · rw [h0, balance v]; omega
  · simp [load, h1]
  · rw [h0]; exact jump v hvr
  · funext x
    by_cases ex : x = v
    · subst x; simp [load, hv]
    by_cases ep : x = p v
    · subst x
      simp only [if_neg (Ne.symm hne), h0]
      unfold load
      rw [if_neg hd, if_neg h1, ← insert_erase hv]
      simp [Finset.sum_insert, Nat.add_comm, Nat.add_left_comm]
    · have mem : x ∈ s.erase v ↔ x ∈ s := by simp [ex]
      simp only [if_neg ex, if_neg ep]
      unfold load
      simp only [mem]
      split_ifs
      · rfl
      · congr 1
        conv_lhs => rw [← insert_erase hv]
        simp [Ne.symm ep]

lemma q0 (r : V h) (p : V h → V h) (w : V h → ℕ)
    (balance : ∀ v, w v = 1 + ∑ u ∈ univ.erase r, if p u = v then w u else 0)
    (jump : ∀ v, v ≠ r → (binaryTree h).dist v (p v) = w v)
    (total : w r = 2 ^ (h+1) - 1) :
    Relation.ReflTransGen (Move h) (fun _ => 1)
      (fun v => if v = r then 2 ^ (h+1) - 1 else 0) := by
  classical
  have run := q121 r p w balance jump (univ.erase r) (notMem_erase _ _)
    (fun u hu _ => mem_erase.2 ⟨hu,mem_univ _⟩)
  convert run using 1
  funext v
  by_cases hv : v = r
  · subst v
    simpa [load, ← balance] using total.symm
  · simp [load, hv]

end N1

namespace N4

def q122 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => if a=b then 0 else if a<b then q122 n a (b/2)+1 else q122 n (a/2) b+1

lemma q17 (n a b : ℕ) (hn : a+b ≤ n) :
    q122 n a b = N3.steps a b := by
  induction n generalizing a b with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    subst a; subst b; simp [q122]
  | succ n ih =>
    rcases lt_trichotomy a b with hl | he | hg
    · simp only [q122, Nat.ne_of_lt hl, if_false, hl, if_true, N3.right hl]
      rw [ih _ _ (by omega)]
    · subst b; simp [q122]
    · simp only [q122, Nat.ne_of_gt hg, if_false, Nat.not_lt_of_ge hg.le, N3.left hg]
      rw [ih _ _ (by omega)]

open OMA.S_mo_370694
open Finset
lemma q18 {h : ℕ} (r : Vertex h) (p : Vertex h → Vertex h) (w : Vertex h → ℕ)
    (balance : ∀ v, w v = 1 + ∑ u ∈ univ.erase r, if p u = v then w u else 0)
    (jump : ∀ v, v ≠ r → q122 (v.val+1+((p v).val+1)) (v.val+1) ((p v).val+1) = w v)
    (total : w r = 2 ^ (h+1) - 1) :
    Relation.ReflTransGen (Move h) (fun _ => 1)
      (fun v => if v = r then 2 ^ (h+1) - 1 else 0) :=
  N1.q0 r p w balance
    (fun v hv => (N3.q92 v _).trans ((q17 _ _ _ (le_refl _)).symm.trans (jump v hv))) total

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma q123 : Relation.ReflTransGen (Move 0) (fun _ => 1)
    (fun v => if v.val = 0 then 1 else 0) := by
  let p : Vertex 0 → Vertex 0 := fun v =>
    ⟨(#[0] : Array ℕ)[v.val]! % 1, Nat.mod_lt _ (by decide)⟩
  let w : Vertex 0 → ℕ := fun v => (#[1] : Array ℕ)[v.val]!
  have run := q18 (h:=0) (r:=((0 : Fin 1) : Vertex 0)) p w
    (by decide +revert) (by decide +revert) (by decide +revert)
  have root (v : Vertex 0) : v = (0 : Fin 1) ↔ v.val = 0 :=
    ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  convert run using 1
  funext v
  by_cases e : v.val=0
  · simp only [if_pos e,if_pos ((root v).2 e)]
    all_goals decide
  · simp only [if_neg e,if_neg (fun eq => e ((root v).1 eq))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma q124 : Relation.ReflTransGen (Move 1) (fun _ => 1)
    (fun v => if v.val = 0 then 3 else 0) := by
  let p : Vertex 1 → Vertex 1 := fun v =>
    ⟨(#[0, 0, 0] : Array ℕ)[v.val]! % 3, Nat.mod_lt _ (by decide)⟩
  let w : Vertex 1 → ℕ := fun v => (#[3, 1, 1] : Array ℕ)[v.val]!
  have run := q18 (h:=1) (r:=((0 : Fin 3) : Vertex 1)) p w
    (by decide +revert) (by decide +revert) (by decide +revert)
  have root (v : Vertex 1) : v = (0 : Fin 3) ↔ v.val = 0 :=
    ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  convert run using 1
  funext v
  by_cases e : v.val=0
  · simp only [if_pos e,if_pos ((root v).2 e)]
    all_goals decide
  · simp only [if_neg e,if_neg (fun eq => e ((root v).1 eq))]

end N4

/- A local type represents one vertex in each of a family of isomorphic
subtrees. A jump between two distinct types may permute the copies. Injectivity
lets us perform those jumps one at a time without changing the source masses. -/

namespace N10
open OMA.S_mo_370694
open Finset
variable {h : ℕ} {G T : Type} [Fintype G] [DecidableEq T]

structure q143 (h : ℕ) (G T : Type) where
  site : G × T ↪ Vertex h
  root : Vertex h
  avoids : ∀ z, site z ≠ root

noncomputable def paint (F : q143 h G T) (base : Vertex h → ℕ)
    (b : Option T → ℕ) (v : Vertex h) : ℕ := by
  classical
  exact if hv : ∃ z, F.site z = v then b (some hv.choose.2)
    else if v = F.root then base v + Fintype.card G * b none else base v

lemma q136 (F : q143 h G T) (base : Vertex h → ℕ) (b : Option T → ℕ) (g : G) (t : T) :
    paint F base b (F.site (g,t)) = b (some t) := by
  classical
  let hv : ∃ z, F.site z = F.site (g,t) := ⟨_,rfl⟩
  rw [paint, dif_pos hv, F.site.injective hv.choose_spec]

lemma q137 (F : q143 h G T) (base : Vertex h → ℕ) (b : Option T → ℕ) :
    paint F base b F.root = base F.root + Fintype.card G * b none := by
  classical
  simp [paint, F.avoids]

lemma q125 (F : q143 h G T) (base : Vertex h → ℕ) (b : Option T → ℕ)
    (x : Vertex h) (hx : ¬ ∃ z, F.site z=x) (hr : x ≠ F.root) :
    paint F base b x = base x := by classical simp [paint,hx,hr]

def update (b : Option T → ℕ) (i : T) (j : Option T) (t : Option T) : ℕ :=
  if t=some i then 0 else if t=j then b j+b (some i) else b t

lemma q96 (F : q143 h G T) (p : G ≃ G) (i t : T) (g : G) :
    F.site (g,t) ∈ (univ.image (fun a => F.site (p a,i))) ↔ t=i := by
  classical
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨z,hz⟩
    exact (congrArg Prod.snd (F.site.injective hz)).symm
  · rintro rfl
    exact ⟨p.symm g, by simp⟩

lemma q97 (F : q143 h G T) (base : Vertex h → ℕ) (b : Option T → ℕ)
    (i j : T) (ne : i ≠ j) (p : G ≃ G)
    (si : 0<b (some i)) (sj : 0<b (some j))
    (dist : ∀ g, (binaryTree h).dist (F.site (g,i)) (F.site (p g,j)) = b (some i)) :
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (update b i (some j))) := by
  classical
  have run := N9.q95 (paint F base b) (fun g => F.site (g,i))
    (fun g => F.site (p g,j)) (b (some i))
    (fun _ _ hd => congrArg Prod.fst (F.site.injective hd))
    (fun _ _ hd => p.injective (congrArg Prod.fst (F.site.injective hd)))
    (fun _ _ hd => ne (congrArg Prod.snd (F.site.injective hd))) si
    (fun _ => q136 ..) (fun _ => by simpa only [q136] using sj) dist univ
  convert run using 1
  funext x
  by_cases hx : ∃ z, F.site z = x
  · obtain ⟨⟨g,t⟩,rfl⟩ := hx
    have hm := q96 F (Equiv.refl G) i t g
    simp only [Equiv.refl_apply] at hm
    simp only [N9.q8,hm,q96,q136,update,Option.some.injEq]
    split_ifs <;> simp_all [Nat.add_comm]
  · have miss (f : G → G) (v : T) : x ∉ univ.image (fun a => F.site (f a,v)) := by
      rintro he
      obtain ⟨g,_,hg⟩ := mem_image.1 he
      exact hx ⟨_,hg⟩
    have src := miss id i
    simp only [id_eq] at src
    simp only [N9.q8,if_neg src,if_neg (miss p j),Nat.add_zero]
    by_cases hr : x=F.root
    · subst x; simp [q137,update]
    · rw [q125 F base _ x hx hr,q125 F base _ x hx hr]

lemma q138 (F : q143 h G T) (base : Vertex h → ℕ) (b : Option T → ℕ) (i : T)
    (si : 0<b (some i)) (sr : 0<base F.root)
    (dist : ∀ g, (binaryTree h).dist (F.site (g,i)) F.root = b (some i)) :
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (update b i none)) := by
  classical
  have run := N9.q120 (paint F base b) (fun g => F.site (g,i))
    F.root (b (some i)) (fun _ _ hd => congrArg Prod.fst (F.site.injective hd))
    (fun _ => F.avoids _) si (fun _ => q136 ..) (by rw [q137]; omega) dist univ
  convert run using 1
  funext x
  by_cases hx : ∃ z, F.site z = x
  · obtain ⟨⟨g,t⟩,rfl⟩ := hx
    have hm := q96 F (Equiv.refl G) i t g
    simp only [Equiv.refl_apply] at hm
    simp [N9.q9,hm,F.avoids,q136,update]
  · have miss : x ∉ univ.image (fun g => F.site (g,i)) := by
      rintro he
      obtain ⟨g,_,hg⟩ := mem_image.1 he
      exact hx ⟨_,hg⟩
    simp only [N9.q9,if_neg miss,card_univ]
    by_cases hr : x=F.root
    · subst x; simp [q137,update,Nat.mul_add,Nat.add_assoc]
    · simp [q125 F base _ x hx hr,hr]
end N10


namespace N5
def width (i : ℕ) := 2^i.log2
def offset (i : ℕ) := i-width i
def label (p i : ℕ) := p*width i+offset i

lemma wpos (i : ℕ) : 0 < width i := by unfold width; positivity
lemma q28 {i : ℕ} (hi : 0 < i) : offset i < width i := by
  have hl := Nat.log2_self_le (by omega : i≠0)
  have hu := Nat.lt_log2_self (n:=i)
  rw [pow_succ] at hu
  unfold offset width
  omega

lemma level {b p i : ℕ} (lo : 2^b ≤ p) (up : p < 2^(b+1)) (hi : 0 < i) :
    (label p i).log2 = b+i.log2 := by
  have hw := wpos i
  have ho := q28 hi
  have hlo := Nat.mul_le_mul_right (width i) lo
  have hup := Nat.mul_le_mul_right (width i) (show p+1 ≤ 2^(b+1) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hup
  have hp : 0 < 2^b := by positivity
  have hn : 0 < p*width i := Nat.mul_pos (by omega) hw
  apply (Nat.log2_eq_iff (by unfold label; omega)).2
  rw [pow_add,show b+i.log2+1=(b+1)+i.log2 by omega,pow_add (2:ℕ) (b+1)]
  change 2^b*width i ≤ p*width i+offset i ∧ p*width i+offset i < 2^(b+1)*width i
  omega

lemma q126 {b p q i j : ℕ} (pl : 2^b ≤ p) (pu : p < 2^(b+1))
    (ql : 2^b ≤ q) (qu : q < 2^(b+1)) (hi : 0 < i) (hj : 0<j)
    (he : label p i = label q j) : p=q ∧ i=j := by
  have a := congrArg Nat.log2 he
  rw [level pl pu hi,level ql qu hj] at a
  have hw : width i = width j := by unfold width; rw [show i.log2=j.log2 by omega]
  have d (x n : ℕ) (hn : 0<n) : label x n / width n = x := by
    rw [label,Nat.mul_comm x _,Nat.add_comm, Nat.add_mul_div_left _ _ (wpos n),
      Nat.div_eq_of_lt (q28 hn),Nat.zero_add]
  have qeq : p=q := by rw [← d p i hi, he,hw,d q j hj]
  have os : offset i = offset j := by unfold label at he; rw [qeq,hw] at he; omega
  have li := Nat.log2_self_le (by omega : i≠0)
  have lj := Nat.log2_self_le (by omega : j≠0)
  change width i ≤ i at li
  change width j ≤ j at lj
  unfold offset at os
  exact ⟨qeq,by omega⟩

lemma q29 {p i : ℕ} (hp : 0<p) (hi : 0 < i) :
    label p i = (p-1)*width i + i := by
  have w := Nat.log2_self_le (by omega : i≠0)
  change width i ≤ i at w
  have ep : p-1+1=p := by omega
  have a := congrArg (fun n => n*width i) ep
  simp only [Nat.add_mul,Nat.one_mul] at a
  unfold label offset
  omega

lemma q127 {p i j : ℕ} (hp : 0<p) (hi : 0 < i) (hlt : i<j) : label p i < label p j := by
  have hw : width i ≤ width j := Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (by omega : j ≠ 0)).2 ((Nat.log2_self_le (by omega : i ≠ 0)).trans hlt.le))
  rw [q29 hp hi, q29 hp (by omega)]
  have := Nat.mul_le_mul_left (p-1) hw
  omega

lemma halve {p i : ℕ} (hp : 0<p) (hi : 2 ≤ i) : label p i / 2 = label p (i/2) := by
  have l := Nat.log2_self_le (by omega : i/2≠0)
  have u := Nat.lt_log2_self (n:=i/2)
  have e : i.log2=(i/2).log2+1 := by
    apply (Nat.log2_eq_iff (by omega)).2
    rw [pow_succ,pow_succ (2:ℕ) ((i/2).log2+1)]
    omega
  have hw : width i=width (i/2)*2 := by simp [width,e,pow_succ]
  rw [q29 hp (by omega),q29 hp (by omega),hw,← Nat.mul_assoc,
    Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0<2),Nat.add_comm]

lemma q4 (p i j : ℕ) (hp : 0<p) (hi : 0 < i) (hj : 0<j) :
    N3.steps (label p i) (label p j) = N3.steps i j := by
  rcases lt_trichotomy i j with hs | he | hg
  · rw [N3.right (q127 hp hi hs), N3.right hs, halve hp (by omega),
      q4 p i (j/2) hp hi (by omega)]
  · subst j; simp
  · rw [N3.left (q127 hp hj hg), N3.left hg, halve hp (by omega),
      q4 p (i/2) j hp (by omega) hj]
termination_by i+j
decreasing_by all_goals omega
end N5


namespace N15
open OMA.S_mo_370694
open N5
abbrev q148 (z L : ℕ) := {i : ℕ // 2^z ≤ i ∧ i < 2^(L+1)}
abbrev q139 (b : ℕ) := Fin (2^b)
def pref {b : ℕ} (g : q139 b) : ℕ := 2^b+g.val

lemma q7 {b : ℕ} (g : q139 b) : 2^b ≤ pref g ∧ pref g < 2^(b+1) := by
  have := g.isLt
  simp only [pref,pow_succ]; omega

lemma q19 {z L : ℕ} (i : q148 z L) : 0 < i.val ∧ z ≤ i.val.log2 ∧ i.val.log2 ≤ L := by
  obtain ⟨a,d⟩ := i.property
  have hp : 0<2^z := by positivity
  have hi : 0 < i.val := by omega
  exact ⟨hi,(Nat.le_log2 (by omega)).2 a, by have := (Nat.log2_lt (by omega)).2 d; omega⟩

lemma bounds {b z L : ℕ} (g : q139 b) (i : q148 z L) :
    2^(b+z) ≤ label (pref g) i.val ∧ label (pref g) i.val < 2^(b+L+1) := by
  obtain ⟨hp,hq⟩ := q7 g
  obtain ⟨hi,hz,hl⟩ := q19 i
  have he := level hp hq hi
  have hpos : 0<label (pref g) i.val := by
    have pp : 0<2^b := by positivity
    have hh := Nat.mul_pos (lt_of_lt_of_le pp hp) (wpos i.val)
    unfold label; omega
  exact ⟨(Nat.le_log2 (by omega)).1 (by omega),(Nat.log2_lt (by omega)).1 (by omega)⟩

def root (h : ℕ) : Vertex h := ⟨0,by have : 1 < 2^(h+1) := one_lt_pow₀ (by decide) (by omega); omega⟩

def point {h b z L : ℕ} (bh : b+L≤h) (g : q139 b) (i : q148 z L) : Vertex h :=
  ⟨label (pref g) i.val-1, by
    obtain ⟨lo,up⟩ := bounds g i
    have hp : 0<2^(b+z) := by positivity
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show b+L+1 ≤ h+1 by omega)
    omega⟩

lemma q11 {h b z L : ℕ} (bh : b+L≤h) (g : q139 b) (i : q148 z L) :
    (point bh g i).val+1=label (pref g) i.val := by
  have lo := (bounds g i).1
  have hp : 0<2^(b+z) := by positivity
  unfold point; dsimp; omega

def frame {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) : N10.q143 h (q139 b) (q148 z L) where
  site := ⟨fun z => point bh z.1 z.2, by
    rintro ⟨g,i⟩ ⟨g',i'⟩ eq
    have e := congrArg (fun v : Vertex h => v.val+1) eq
    change (point bh g i).val+1=(point bh g' i').val+1 at e
    rw [q11,q11] at e
    obtain ⟨pg,ig⟩ := q126 (q7 g).1 (q7 g).2 (q7 g').1
      (q7 g').2 (q19 i).1 (q19 i').1 e
    exact Prod.ext (Fin.ext (Nat.add_left_cancel pg)) (Subtype.ext ig)⟩
  root := root h
  avoids := by
    rintro ⟨g,i⟩ eq
    have hp : 1<2^(b+z) := one_lt_pow₀ (by decide) (by omega)
    have lo := (bounds g i).1
    have e := q11 bh g i
    change point bh g i=root h at eq
    rw [eq] at e
    change 0+1=label (pref g) i.val at e
    omega

lemma q12 {h b z L : ℕ} (bh : b+L≤h) (x : Vertex h)
    (lo : 2^(b+z) ≤ x.val+1) (up : x.val+1 < 2^(b+L+1)) :
    ∃ g : q139 b, ∃ i : q148 z L, point bh g i=x := by
  let a := x.val+1
  let d := a.log2-b
  have low : b+z ≤ a.log2 := (Nat.le_log2 (by dsimp [a]; omega)).2 lo
  have high : a.log2 < b+L+1 := (Nat.log2_lt (by dsimp [a]; omega)).2 up
  have bd : b+d=a.log2 := by dsimp [d]; omega
  have dl : z ≤ d := by dsimp [d]; omega
  have du : d ≤ L := by dsimp [d]; omega
  let W := 2^d
  have wp : 0<W := by dsimp [W]; positivity
  have alo : 2^b*W ≤ a := by rw [← pow_add,bd]; exact Nat.log2_self_le (by dsimp [a]; omega)
  have ahi : a < 2^(b+1)*W := by
    change a < 2^(b+1)*2^d
    rw [← pow_add,show b+1+d=a.log2+1 by omega]
    exact Nat.lt_log2_self
  let p := a/W
  have pl : 2^b ≤ p := (Nat.le_div_iff_mul_le wp).2 alo
  have pu : p < 2^(b+1) := (Nat.div_lt_iff_lt_mul wp).2 ahi
  let g : q139 b := ⟨p-2^b,by rw [pow_succ] at pu; omega⟩
  have pg : pref g=p := by simp only [pref,g]; omega
  let u := W+a%W
  have rem := Nat.mod_lt a wp
  have ul : u.log2=d := (Nat.log2_eq_iff (by dsimp [u]; omega)).2 (by
    change W ≤ W+a%W ∧ W+a%W < 2^(d+1)
    rw [pow_succ]; change _ ∧ _ < W*2; omega)
  let i : q148 z L := ⟨u,(Nat.le_log2 (by dsimp [u]; omega)).1 (by omega),
    (Nat.log2_lt (by dsimp [u]; omega)).1 (by omega)⟩
  refine ⟨g,i,Fin.ext ?_⟩
  have w : width u=W := by simp [width,ul,W]
  have eql : label (pref g) i.val=a := by
    change pref g * width u + (u-width u) = a
    rw [pg,w]
    have div := Nat.div_add_mod a W
    change p*W + (W+a%W-W)=a
    simpa [p,Nat.mul_comm] using div
  have finish := q11 bh g i
  change (point bh g i).val=x.val
  dsimp [a] at eql; omega
end N15

/- Two labels in different copies meet above the first differing
prefix bit. Switching that bit realizes any length of the right parity between
the two bounds in q144. -/
namespace N15
open OMA.S_mo_370694 N5
def join (a r b : ℕ) (eb : b=a+1+r) : (q139 a × (Fin 2 × q139 r)) ≃ q139 b :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [eb,pow_add,pow_succ]; ring))

lemma q30 {a r b : ℕ} (eb : b=a+1+r) (c : q139 a) (j : Fin 2) (t : q139 r) :
    pref (join a r b eb (c,j,t)) = (2*pref c+j.val)*2^r+t.val := by
  change 2^b + (t.val + 2^r*j.val + (2*2^r)*c.val) =
    (2*(2^a+c.val)+j.val)*2^r+t.val
  rw [eb,pow_add,pow_succ]; ring

def q128 (a r b : ℕ) (eb : b=a+1+r) : q139 b ≃ q139 b :=
  ((join a r b eb).symm.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _)))).trans (join a r b eb)

lemma q20 {a r b : ℕ} (eb : b=a+1+r) (c : q139 a) (j : Fin 2) (t : q139 r) :
    q128 a r b eb (join a r b eb (c,j,t)) =
      join a r b eb (c,Equiv.swap (0 : Fin 2) 1 j,t) := by simp [q128]

lemma across {a r b : ℕ} (eb : b=a+1+r) (g : q139 b) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    N3.steps (label (pref g) i) (label (pref (q128 a r b eb g)) j) =
      (r+i.log2)+(r+j.log2)+2 := by
  obtain ⟨⟨c,f,t⟩,rfl⟩ := (join a r b eb).surjective g
  rw [q20,q30,q30]
  have hp : 0<pref c := Nat.lt_of_lt_of_le (by positivity : 0<2^a) (q7 c).1
  fin_cases f
  · simp only [Equiv.swap_apply_left,Fin.val_zero,Fin.val_one,Nat.add_zero]
    exact N3.q27 (pref c) r t.val i.log2 j.log2 (offset i) (offset j) hp t.isLt
      (q28 hi) (q28 hj)
  · simp only [Equiv.swap_apply_right,Fin.val_zero,Fin.val_one,Nat.add_zero]
    rw [N3.q25, Nat.add_comm (r+i.log2) (r+j.log2)]
    exact N3.q27 (pref c) r t.val j.log2 i.log2 (offset j) (offset i) hp t.isLt
      (q28 hj) (q28 hi)

def q144 (b i j w : ℕ) : Prop :=
  let n := i.log2+j.log2+2
  n ≤ w ∧ (w-n)%2 = 0 ∧ (w-n)/2 < b

lemma q5 {b i j w : ℕ} (hi : 0 < i) (hj : 0 < j)
    (ok : N3.steps i j=w ∨ q144 b i j w) :
    ∃ e : q139 b ≃ q139 b, ∀ g, N3.steps
      (label (pref g) i) (label (pref (e g)) j) = w := by
  rcases ok with he | hc
  · refine ⟨Equiv.refl _,fun g => ?_⟩
    exact (q4 _ i j (Nat.lt_of_lt_of_le (by positivity : 0<2^b)
      (q7 g).1) hi hj).trans he
  · obtain ⟨hle,heven,hr⟩ := hc
    let r := (w-(i.log2+j.log2+2))/2
    let a := b-1-r
    have hb : b=a+1+r := by dsimp [a,r]; omega
    refine ⟨q128 a r b hb,fun g => ?_⟩
    rw [across hb g i j hi hj]
    dsimp [r]
    omega

lemma q21 {h b z L : ℕ} (bh : b+L≤h) (g : q139 b) (i : q148 z L) :
    (binaryTree h).dist (point bh g i) (root h) = b+i.val.log2 := by
  rw [N3.q92,q11]
  change N3.steps (label (pref g) i.val) 1 = _
  have he := level (q7 g).1 (q7 g).2 (q19 i).1
  have pp : 0 < label (pref g) i.val := by
    have := (bounds g i).1
    have : 0<2^(b+z) := by positivity
    omega
  apply N3.q26
  · exact (Nat.le_log2 (by omega)).1 he.ge
  · exact (Nat.log2_lt (by omega)).1 (by omega)
end N15

/- The bounded cases use a sparse binary table of masses. Entry zero
counts the mass sent to the common root per copy. Every other active entry
represents one local heap label. The checker tests positivity, q92 and
the final mass at every active entry. -/
namespace N11

inductive Table where
  | uniform (n : ℕ)
  | branch (left right : Table)

def Table.read (t : Table) (i : ℕ) : ℕ :=
  match t with
  | .uniform n => n
  | .branch l r => if i%2=0 then l.read (i/2) else r.read (i/2)

def Table.putAux : ℕ → Table → ℕ → ℕ → Table
  | 0, _, _, n => .uniform n
  | d+1, t, i, n =>
    let l := match t with | .uniform k => .uniform k | .branch a _ => a
    let r := match t with | .uniform k => .uniform k | .branch _ a => a
    if i%2=0 then .branch (putAux d l (i/2) n) r
    else .branch l (putAux d r (i/2) n)

lemma q98 (d : ℕ) (t : Table) (i j n : ℕ) (hi : i < 2^d) (hj : j < 2^d) :
    (Table.putAux d t i n).read j = if j=i then n else t.read j := by
  induction d generalizing t i j with
  | zero =>
    have e : j=i := by simp at hi hj; omega
    simp [Table.putAux,Table.read,e]
  | succ d ih =>
    rw [pow_succ] at hi hj
    have hi' : i/2 < 2^d := by omega
    have hj' : j/2 < 2^d := by omega
    by_cases pi : i%2=0 <;> by_cases pj : j%2=0 <;> cases t <;>
      simp [Table.putAux,Table.read,pi,pj,ih _ _ _ hi' hj'] <;> (try split_ifs) <;> first | rfl | omega

def q99 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => if a=b then 0 else if a<b then q99 n a (b/2)+1 else q99 n (a/2) b+1

def legal (b z L : ℕ) (t : Table) (i j : ℕ) : Bool :=
  let n := t.read i
  let k := i.log2+j.log2+2
  decide (2^z ≤ i ∧ i<2^(L+1) ∧ 0<n ∧
    (if j=0 then n=b+i.log2 else
      2^z ≤ j ∧ j<2^(L+1) ∧ i≠j ∧ 0<t.read j ∧
      (q99 (i+j) i j = n ∨ (k ≤ n ∧ (n-k)%2=0 ∧ (n-k)/2<b))))

def move (L : ℕ) (t : Table) (i j : ℕ) : Table :=
  Table.putAux (L+1) (Table.putAux (L+1) t i 0) j (t.read j+t.read i)

def start (L : ℕ) := Table.putAux (L+1) (.uniform 1) 0 0

def run (b z L : ℕ) : List (ℕ × ℕ) → Table → Option Table
  | [], t => some t
  | (i,j)::rows, t => if legal b z L t i j then run b z L rows (move L t i j) else none

def q100 (z L : ℕ) (t : Table) : Bool :=
  let n := 2^(L+1)-2^z
  t.read 0 == n && (List.range n).all fun k => t.read (2^z+k) == 0

def check (b z L : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  match run b z L rows (start L) with
  | some t => q100 z L t
  | none => false
end N11


namespace N15
open OMA.S_mo_370694 N11 N10
def key {z L : ℕ} : Option (q148 z L) → ℕ
  | none => 0
  | some i => i.val

lemma q140 {z L : ℕ} : Function.Injective (@key z L) := by
  intro x y e
  cases x <;> cases y <;> simp only [key] at e
  · rfl
  · rename_i j; have := (q19 j).1; omega
  · rename_i j; have := (q19 j).1; omega
  · exact congrArg some (Subtype.ext e)

lemma q145 {z L : ℕ} (i : Option (q148 z L)) : key i < 2^(L+1) := by
  cases i with
  | none => exact Nat.two_pow_pos _
  | some i => exact i.property.2

def view {z L : ℕ} (t : Table) (i : Option (q148 z L)) := t.read (key i)

lemma q101 {z L : ℕ} (t : Table) (i : q148 z L) (j : Option (q148 z L)) (hne : some i ≠ j) :
    view (move L t i.val (key j)) = update (view t) i j := by
  funext x
  simp only [view,move,q98 _ _ _ _ _ (q145 j) (q145 x),
    q98 _ _ _ _ _ i.property.2 (q145 x),update,q140.eq_iff]
  have hx : key x = i.val ↔ x=some i := @Function.Injective.eq_iff _ _ _ (q140 (z:=z) (L:=L)) x (some i)
  split_ifs <;> simp_all [view,key] <;> omega

lemma q129 (n i j : ℕ) (hl : i+j ≤ n) : q99 n i j = N3.steps i j := by
  induction n generalizing i j with
  | zero =>
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i; subst j; simp [q99]
  | succ n ih =>
    rcases lt_trichotomy i j with hlt | he | hgt
    · simp only [q99,Nat.ne_of_lt hlt,if_false,hlt,if_true,N3.right hlt]
      rw [ih _ _ (by omega)]
    · subst j; simp [q99]
    · simp only [q99,Nat.ne_of_gt hgt,if_false,Nat.not_lt_of_ge hgt.le,N3.left hgt]
      rw [ih _ _ (by omega)]

lemma one {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) (base : Vertex h → ℕ)
    (hr : 0<base (root h)) (t : Table) (i j : ℕ) (hl : legal b z L t i j=true) :
    let F := frame (z:=z) hb bh
    Relation.ReflTransGen (Move h) (paint F base (view t)) (paint F base (view (move L t i j))) := by
  simp only [legal,decide_eq_true_eq] at hl
  obtain ⟨hil,hiu,hs,hl⟩ := hl
  let I : q148 z L := ⟨i,hil,hiu⟩
  let F := frame (z:=z) hb bh
  change Relation.ReflTransGen _ (paint F base (view t)) _
  by_cases zero : j=0
  · subst j
    simp only [if_pos rfl] at hl
    have hu := q101 t I none (by simp)
    change view (move L t i 0) = update (view t) I none at hu
    rw [hu]
    apply q138 F base (view t) I hs hr
    intro g
    exact (q21 bh g I).trans hl.symm
  · simp only [if_neg zero] at hl
    obtain ⟨hjl,hju,hne,ht,hroute⟩ := hl
    let J : q148 z L := ⟨j,hjl,hju⟩
    have ne : I≠J := fun e => hne (congrArg Subtype.val e)
    have hu := q101 t I (some J) (by simpa using ne)
    change view (move L t i j) = update (view t) I (some J) at hu
    rw [hu]
    rw [q129 _ _ _ (by omega)] at hroute
    obtain ⟨perm,dist⟩ := q5 (q19 I).1 (q19 J).1 hroute
    apply q97 F base (view t) I J ne perm hs ht
    intro g
    change (binaryTree h).dist (point bh g I) (point bh (perm g) J) = _
    rw [N3.q92,q11,q11]
    exact dist g

lemma many {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) (base : Vertex h → ℕ)
    (hr : 0<base (root h)) (rows : List (ℕ×ℕ)) (t t' : Table)
    (he : run b z L rows t=some t') : let F := frame (z:=z) hb bh
    Relation.ReflTransGen (Move h) (paint F base (view t)) (paint F base (view t')) := by
  induction rows generalizing t with
  | nil => simp only [run,Option.some.injEq] at he; subst t'; exact .refl
  | cons xy rest ih =>
    obtain ⟨i,j⟩ := xy
    rw [run] at he
    split at he
    next hl => exact (one hb bh base hr t i j hl).trans (ih _ he)
    next => contradiction

def core (h k : ℕ) (v : Vertex h) := if v.val=0 then 2^(h+1)-2^(k+1)+1
  else if v.val+1<2^(k+1) then 1 else 0

lemma q31 {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) :
    let F := frame (z:=z) hb bh
    paint F (core h (b+L)) (view (start L)) = core h (b+L) := by
  let F := frame (z:=z) hb bh
  funext v
  by_cases hv : ∃ q, F.site q=v
  · rcases hv with ⟨⟨g,i⟩,rfl⟩
    rw [q136]
    have hn : (point bh g i).val≠0 := fun e => F.avoids (g,i) (Fin.ext e)
    have hu := (bounds g i).2
    have hlab := q11 bh g i
    change (start L).read i.val = core h (b+L) (point bh g i)
    rw [core,if_neg hn,if_pos (by omega)]
    simp [start,q98 _ _ _ _ _ (Nat.two_pow_pos _) i.property.2, (q19 i).1.ne',Table.read]
  · by_cases eq : v=F.root
    · subst v; rw [q137]
      simp [view,key,start,q98 _ _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),F]
    · exact q125 F _ _ v hv eq

lemma q130 {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) (zl : z≤L)
    (t : Table) (hf : q100 z L t=true) : let F := frame (z:=z) hb bh
    paint F (core h (b+L)) (view t) = core h (b+z-1) := by
  let F := frame (z:=z) hb bh
  simp only [q100,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at hf
  obtain ⟨amount,empty⟩ := hf
  have sub : b+z-1+1=b+z := by omega
  have mul : 2^b*(2^(L+1)-2^z)=2^(b+L+1)-2^(b+z) := by
    rw [Nat.mul_sub,←pow_add,←pow_add, Nat.add_assoc]
  have lh := Nat.pow_le_pow_right (by decide : 0<2) (show b+L+1≤h+1 by omega)
  have zh := Nat.pow_le_pow_right (by decide : 0<2) (show b+z≤b+L+1 by omega)
  funext v
  by_cases hv : ∃ q, F.site q=v
  · rcases hv with ⟨⟨g,i⟩,rfl⟩
    rw [q136]
    have e := empty (i.val-2^z) (by have := i.property; omega)
    rw [show 2^z+(i.val-2^z)=i.val by have := i.property.1; omega] at e
    have hn : (point bh g i).val≠0 := fun eq => F.avoids (g,i) (Fin.ext eq)
    have bl := (bounds g i).1
    have hlab := q11 bh g i
    change t.read i.val = core h (b+z-1) (point bh g i)
    simpa [core,hn,sub,hlab,Nat.not_lt_of_ge bl] using e
  · by_cases eq : v=F.root
    · subst v; rw [q137]
      change core h (b+L) (root h) + Fintype.card (q139 b)*t.read 0 = core h (b+z-1) (root h)
      simp only [core,root,if_true,Fintype.card_fin,amount,sub,mul]
      omega
    · rw [q125 F _ _ v hv eq]
      have hn : v.val≠0 := fun e => eq (Fin.ext e)
      simp only [core,if_neg hn,sub]
      split_ifs <;> try rfl
      · exfalso
        obtain ⟨g,i,hi⟩ := q12 (z:=z) bh v (by omega) (by assumption)
        exact hv ⟨(g,i),hi⟩
      · omega

lemma q102 {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) (zl : z≤L) (rows : List (ℕ×ℕ))
    (hc : check b z L rows=true) :
    Relation.ReflTransGen (Move h) (core h (b+L)) (core h (b+z-1)) := by
  unfold check at hc
  cases he : run b z L rows (start L) with
  | none => simp [he] at hc
  | some t =>
    simp only [he] at hc
    have run := many (z:=z) hb bh (core h (b+L)) (by simp [core,root]) rows _ t he
    dsimp only at run
    rwa [q31 (z:=z) hb bh,q130 hb bh zl t hc] at run
end N15

/- The low three bits select a move or a two-move gather. Consecutive
gathers often use adjacent vertices, so we keep the last source and
destination and encode those offsets separately. The upper sentinel
ends a block of at most 48 instructions. The checker uses only the
expanded list of moves. -/
namespace N11
def unpack (L : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ×ℕ)
  | 0, _, _, _ => []
  | fuel+1, w, x, y =>
    if w = 1 then [] else
    let op := w%8
    let r := w/8
    let b := 2^L
    let m := 2*b
    if op=1 ∨ op=2 ∨ op=5 ∨ op=6 then
      let i := if op<3 then r%b else x+op-4
      let z := if op<3 then r/b else if op=5 then r/2 else r
      if op=1 ∨ (op=5 ∧ r%2=0) then
        (2*i,i)::(2*i+1,i)::unpack L fuel z i i
      else
        (i,2*i+1)::(2*i+1,2*i)::unpack L fuel z i (2*i)
    else
      let k := r%4
      let i := if op=0 then r%m else if op=3 ∨ op=7 ∧ k=3 then x-1 else y
      let j := if op=0 then r/m%m else if op≠7 then r%m else
        match k with
        | 0 => 0 | 1 => i-4 | 2 => i-32 | _ => i ^^^ 1
      let z := if op=0 then r/m/m else if op=7 then r/4 else r/m
      (i,j)::unpack L fuel z i j

def rows (L : ℕ) (chunks : List ℕ) : List (ℕ×ℕ) :=
  chunks.flatMap (fun w => unpack L 48 w 0 0)
end N11

namespace N6
/-- The checker verifies the given moves. The other three conditions allow
    the next recursive call at height b+z-1. -/
abbrev Valid (b z L : ℕ) (w : List ℕ) : Prop :=
  0 < b ∧ z ≤ L ∧ b+z-1 ≠ 2 ∧ N11.check b z L (N11.rows L w) = true

private def block58 : ℕ := 0x7c08be0577fd9177e88bf44ff322ef9117c8aeffd22efe117f09fea45df422fa15dffe45dfe22ff13fdc8bbec45f62
private def block59 : ℕ := 0x78c8bbc445e22bbfb48bbd845ec27f29177908bc8577f79177b88bdc4fe722ef311798aeff922efc117e09fe245f12
private def block60 : ℕ := 0x15dc27ea9177508ba8577ef9177788bbc4fd722eeb11758aefe922ef4117a09fc245de022f015dfd645dea22f51711c60
private def block61 : ℕ := 0x15dce22e713f1c8bb8c45c62bbf648bbb045d827e89177408ba0577ed9177688bb44fd322ee911748aefdd22eee0dc8
private def block62 : ℕ := 0x6efc922ee4117209f8245dc022e015df9645dca22e513f0c8bb8445c22bbf348bb9845cc27e29177108b88577e78cf8
private def block63 : ℕ := 0x5509b50377aed36ec5729b722f55a6d58aa536a46ef5f26df0af136f05eae4dae15626d60ddebf4dbf15ea6de8bd5e9b5e2ad4dad1
private def block64 : ℕ := 0x5469b462a14da11bbd6c9b6c2b44db417a9936985489b48377add36dc56a9b6a2f53a6d38a9536946ef5d26dd0ae136e05eaa4daa1
private def block65 : ℕ := 0x1d9c17a3936385189b18377a7d367c53a9b3a2f47a6c78a3536346ef5926d90ac136c05ea24da215026d00ddeb34db3158a6d88a84a30
private def block78 : ℕ := 0x6c08b60577dd9176e88b744fb322ed9116c8aefbd22ede116f09f6a45db422da15df7e45dbe22df13edc8bb6c45b62
private def block79 : ℕ := 0x68c8bb4445a22bbeb48bb5845ac27d29176908b48577d79176b88b5c4fa722ed311698aefb922edc116e09f6245b12
private def block80 : ℕ := 0x159c27ca9176508b28577cf9176788b3c4f9722ecb11658aefa922ed4116a09f4245da022d015df5645daa22d51511460
private def block101 : ℕ := 0x1484d90377ada6db1594db22f4b4d962929b246ef5e4dbc2b89b705e9c9b385313660ddebe9b7c57536e8bd3d3678a6a6cd1
private def block102 : ℕ := 0x3dc8bbd88bd8aef564dac2a89b505e8c9b185113620ddeae9b5c55536a8bd1d3638a2a6c51bbd6936d0ac26d817a526ca1
private def block119 : ℕ := 0x1d9714aa6ca8bd0e9b0e2854d851bbd349b342984d9817a2936285109b10377a6d366c5329b322f45a6c58a2536246ef4f26cf0a71390
private def block120 : ℕ := 0x6effd22efe117f09fea45df422fa15dffe45dfe22ff13fdc8bbec45f62bbd2c9b2c2944d9417a1936185089b08377a5d2f0

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases3 :
    Valid 2 0 1 [0x27d] ∧
    Valid 2 0 2 [0x9e301e55088] ∧
    Valid 2 0 3 [0x218024040ce1163984a8b831fc3685a12818c290] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases6 :
    Valid 4 1 2 [0x13c6259] ∧
    Valid 5 1 2 [0x27702e] ∧
    Valid 6 0 2 [0x27524332a8] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases9 :
    Valid 6 0 3 [0x4f582a38c0271c68b9] ∧
    Valid 7 0 3 [0x2040041181c03609c1a0cd174398758528] ∧
    Valid 7 0 4 [0x8220f0f88ac1c961fa05e4598282196c7cf0e840aa0520168f0c4a62a51a5980bb8fbc71c0aa13488a019] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases12 :
    Valid 9 2 3 [0x13d3a91c42f8172] ∧
    Valid 10 2 3 [0x9db863d034288a9] ∧
    Valid 11 1 3 [0x4f13624384e21ff96c14a48] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases15 :
    Valid 12 0 3 [0x9e886920291c42f8172] ∧
    Valid 13 0 3 [0x274510af0a78869302b1] ∧
    Valid 14 0 3 [0x272805428895c52f8172] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases18 :
    Valid 15 0 3 [0x9c50129421ac15638cb9] ∧
    Valid 13 1 6 [0x9a8e08072dce06eb20a192c4f462bb331dabc805e9c3f1c110b810502610106302bd043d2292828b36a3323300308224022ffe0fcb5d0352b8b0b8a5902529a7098e0a45f22d688953a, 0x13bca03c275918584edab0d89d0da1093a23c22277350724ea7a0a4f4383a558d0ad46c82347af03d50c42856b70b554ec2a46818] ∧
    Valid 14 1 6 [0xc858fe1895500545f6c1f173807252d812971b8707064182811840ab5215ad8606cb7681bafde87eac04162d0d468a93a5646632519c6bd3f518060c411080942433e1d4e668311, 0x272898148e59782d1cd3a06a3904e084724ec128e79703d1ce2d0725ee45e5d381d15c905c56aa16976c47653be1394ce6292b0] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases21 :
    Valid 16 2 5 [0x4e3e40e72e0651f4c0696030c21900627d8a1b4532a112042ff22ef11789ea4da1426c0bd69b6294d91] ∧
    Valid 17 0 5 [0x13a6a8993b090c13a880a140810297424558854f5c0ea23204515c22ae7c5d7030e2c8119432c0c5f6c282f0096f41b2f1c3c562858e962a] ∧
    Valid 18 0 5 [0x9caa8151cc80191c8c81140c082a9a15592432987c60b498d149c8a7b0997e81f28842276386d5170a20ba01473c0eae775d3eab1e1f1] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases24 :
    Valid 19 4 5 [0x27f1eff4b9b0e1da01b47f9a1f4d3d1670193850309f245d822c13ec8bb445a2] ∧
    Valid 20 4 5 [0x4ef743c7ae06e1f13680d93bfa0f9d321b2794c24305ea4da1426c0bd69b6294d91] ∧
    Valid 20 3 6 [0x1e8bbf83b32b10957c9c3e50b80856c90365b8c0dd4e58275c198e1485a2446130316212314cda8ccad502d2991898ac542c2257024aaac2a28e208ca8a4282d740d4aebc2e37aa556b4512, 0x1394400a4720c0108e79e83d1cb0e05a39a720d4e5f8e4bd763d239d038b078302819080bc943c2fe10fcb2dc322eb60] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases27 :
    Valid 21 3 6 [0x3b2d4b86a94a71496ee06e572b17172f0725faa1f95510545e121e171987053de139567856736019a890844af5817a2518128f7407a84e1518408d60623056168b174763a44180da713d9, 0x138aa00a271d901c4e33e0309c6c806938b940b34260a164d43252340917cd83e52bd0954c72265e9b8f56852345b1f8] ∧
    Valid 21 0 7 [0x8ebf83a652484a5e5ec3ca661a198db590b6aa2b85446c640da1410050b90f0e4649c9464ce0cac678d3f9f0fe6b9d743de00f110840408d6b0347d9fb5642c2caf475a3eb11ce6b12c7c284a41, 0x1602a180f7268ee8c1f01849adc269a68a14d3e220f849b78134d4b83514f7513c927e024905c4412d8223612ad205537610dc6285045489282215ca8170b8f90e2778746f5a4cc34a11b6044fe390fc9d4d8753858c30a, 0x97270a6150e580384e1cda03a5eec178a051080723b8645d1183a2aa3015536a18da68ae851470147004d8650b0931a04c3d9f43b20460010a39208e7e9a87d4d04c341ba4117521d30867293c65518d8232, 0x9dcd4873275a4b1689d7d005f2750171409d38704e27705e1c0a5d50964e189803252c81488bf40] ∧
    Valid 21 3 8 [0x98169698691145001419139149b9a09b2878608728a8b08a2cecf0ce2eced0ec23bee03b2a4a50a42dddc0dd22fbc02f2165b80b4fcfd0fc3b8af14812650ca6961aa550abb969aed5faa3cc5acf56e681512, 0x1a9481420812108e00848d4508d32491092483438832da6e8da2e31d8e32eb760eb2a6518a62af140af29e4d89e37a0b0bd4d7690d7295138952c9180c92a1520a12c8670c82b1178b12fb7e0fb2a3a20a331c4788e4848508422726027230c30, 0x1c65680e0b45f4e90fa52e800974ae1a8ae36ca90b65384a89c558508ac41c6400e4464f02354e578a74b5bd0b527c7583e4187d80c5184088c4565882b43508035300468805104188849d9209d3d2718e9588648c441e6b80f5a26d0d1552530, 0x1d02e2b30e22a8db0a82e4980e42f6bb0f629fc609f2cc970cc220be0202cbbf0cb2b8cd0b82d92d0d93720f0b95b6c40db566ac0b3576a70bb52c8c09659ad10cd45a8802d4935a8933302b0985049c08257e0c0bf4ba4e8ba37c230be58c3e0, 0x1ea4997b099236708362fe100fe2c07f8c023f6c83f2385c0382d5788d5294650942e5658e52f54f8f52d6710d6364c50b24df558df2f8680f83c0e80e04f1820f13d05d0e84e1b40e13e4570f24abfa0ab2ca960ca2ffb60ff38a498c54d0b90, 0x1de2646f2b0358582ef37c77ae60fc732f33e479a3139418af43e07a28936044a3827a8024d51a82a961128309739ea39d6386c31d1c1b6401a4e0ae000a35a7f0ad5ee600f75e01c0f05826a8c14f9660f92d4540d42d8720d83d4f20, 0x139caa80e51cddcc06e8e7af403d472456812239e39c0f11ca5820528e74b003a47257b812a390b1c0851cb1e00588e443102247327981923973bc0b91cd1840688e54de02a473344819a] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases30 :
    Valid 25 2 5 [0x27b1efd4a930a19a41a47248b0224f7202e901c408e603930a18a654234085ee4de1626e0befbe2d4dd1] ∧
    Valid 26 2 5 [0x275aa163550350f7e6528848c5808a3af00b980e10473c3331148052470089fa45dc22e13fc8bbc45e2] ∧
    Valid 27 2 5 [0x9cc5c197ee56a858d540d43a24d813273920749391460113014208a654234085ee4de1626e0befbe2d4dd1] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases33 :
    Valid 28 2 5 [0x9c6b818dd60d63dfa9526143360268e3c80e6488689c5202881148052470089fa45dc22e13fc8bbc45e2] ∧
    Valid 29 0 5 [0x1384e00a7191c2ce0327098614ce69268489dd4474a3008980e10473c3331148052450089f7df16a6e8bec8bb445a2] ∧
    Valid 30 0 5 [0x1383b009db41b47bf92c54306ae0551cea01d5088a2fc4a0608130a18a654224085fe45de22f13d69b6294d91] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases36 :
    Valid 29 4 7 [0x1908994c135a83c352f0181e15d2a8babc9c07952c8825a1e1a078a3a088e54d5c532303e0c14442110aaa80aa5c1d070283002091ad6068a1430845d3a87423ff80f950a2140ab950ae602fc8aa86a8aeab5a, 0x1d8be1286dc3d8b894994522989a2617d691f4bdaa0f652918288a48225159c452cf3833954b0150a49d092534a04d2cbfc32946c2118b4f60d24ea401d5fda83fa9cba1391478028bb09876585e430ab09616148238, 0x3bcb7398dc4e329e0c938bab02e44990122e7783996db61b4a7f209e55b00562b5dc2d164c6190acf10b26f0d85e58058302b6f816d715c0e2bbb10775c9b0392c6d018d162602c8d9481b5a08a342c4111896c3e8, 0x27f46e1e91f31bc6647be1217d1c71681c271059040b7b68] ∧
    Valid 30 2 7 [0x13a50e50432f6683d964d6190b29e0ca55c9057239880e13432069055e00a8f3e01e4493009294081296b1b0d6b1308625309a262bc5f1797c3e8f88d9b81b464cca0844011613c2a69be771c07e9884c1, 0x19256228582dba836922ce045164602ca88a8515151c22ad4aa1a9105d020a9b30534540c0aaaa07155470b88eae9085d598fc3328c14119673b0ce9f90c7e2ec383b1071d01ca1328844199006228f60a1175705c8e850, 0x3b11371026b9ad0735e9643d29ce813979680f2a81fc505a0b63423e7007d71378e2ac9e0595d0963a2b45619596056296ea25978491e0bfb18fe56ddc5b2e0da3816f721bcba910ea58c80632ef4c3b972a21c8a4960, 0x4ed3b03493a9790a44e9f382793a0d40824eb9e82e13a4130904e81cc201a8a01516c1f0] ∧
    Valid 31 2 7 [0x108b619c6c46c0c0dab4571694923092a59084b558b02b272751c8b3b18ce55c5c5728488211585e160a32088c4184c062c7883195ebe178baf40ea506004128914221139a04c8b9602e7a2c4a6a808b2bea2a, 0x1ec8398007478de0f2487d120b0270c0571845c2d0ee3416f781bc82ae80a47d941f29d6427161aa184b2d10ca577205d2ef0c3b978e21e0beca0fa652b04a5452428aaa36155716c0e2b2020645652c2ca86b410d04390, 0x1a85ada46b2382a0e17e4c1f8b3350cc5f1e87c2b6742d973fe1ccb4d20d2533804c22be40a96af61a8bd6d0f478298705e5b83caf60e1ed1d4703aa93b0525fd403fada3c1b550340a0a3814475b890372a65c14d760f8, 0x4e40380823913f0228e60a80c23943e0288e68cc0d2392278248e64d60ca4f7313caa2d8] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases39 :
    Valid 30 2 9 [block58, block59, block60, block61, block62, block63, block64, block65, 0x21620a85002a428f200511e680984d104cf024c24411080044841e800823cd40709aa039e01981880a040029023d8004577a6d366c5329b322f45a6c58a2536246ef4f26cf0a71390, 0xcb511cf08cc8c445220114911c402223cb8430972219e10990888240020920390040479783e12f41f3c0f30f10743801d21c7300388f3006c260836781a61a20c860032430f000611e620b84c505cf02c0a8, 0x961a002c23ca457094a2b9e1599588aa5402a92a34805447950a612a4533c293291144a00512506a00a08f2b13c25689e784e64e22693009a498d601311e582584b112cf094c94449240124921c002423cb4470, 0x11a99a88d26803493430006847928ce1254673c333331194c80652646100c88f2618c24c8c678626622309800c24c0c401811e4e2f849d17cf0bccbc45d2e01749718c02e23ca05b09422d9e1699688b25802c9, 0x9ecc15040d04382240d4a103271f20407c3024043404e029005404009c7d3a01f49d0730c73339a1c952072271f8e207e2711c031c0ce086f5601bc9c7f3701fc9b86d0c6d336a1b15a06c27920d612446b335a, 0xc849c769001d8c811509028a9c552288c08a138ef1103b988a201a20710487a3421e4e3c4380f061c8686869c35218a0086138f30b03c985a141a1470a484a842124e3d4200f46108386839c1d20ca4083138f7050, 0x4e3ac8c0ea6469106911c89242890] ∧
    Valid 31 2 9 [0x5d09bd0377bed37ec5f29bf22f75a6f58ba537a46ef7f26ff0bf137f05eee4dee17626f60ddeff4dff17ea6fe8bdde9bde2ed4ded1, 0x5c69bc62e14de11bbdec9bec2f44df417b9937985c89bc8377bdd37dc5ea9bea2f73a6f38b9537946ef7d26fd0be137e05eea4dea1, 0x1ddc17b3937385989b98377b7d377c5ba9bba2f67a6e78b3537346ef7926f90bc137c05ee24de217026f00ddef34df3178a6f88b84e30, 0x1dd716aa6ea8bd8e9b8e2c54dc51bbdb49bb42d84dd817b2937285909b90377b6d376c5b29bb22f65a6e58b2537246ef6f26ef0b71b90, 0x6ef6926e90b4137405ec24dc216026e00dded34dd3168a6e88bd869b862c14dc11bbdac9bac2d44dd417b1937185889b88377b5daf0, block78, block79, block80, 0x2414400280808147480509d3204c4c88261200990902218226114083b00204e9980e26640703001c818050c05302a011da004377cd9176688b344f9322ec911648aef9d22ece09c8, 0x642452288148944500c50328213dc204f274884e12222713409c49a2606261931096e402593a462509191289204a2491203120c9084772811c9d301184c088c450231228881888644421ba00864e98884262442208108904400, 0x8c6c803193a3a3108e9188c20622611803180cc085f64817c9d1e1784788bc5d02f12e8b818b865c42db300b64e8f8b423e45a2c8168964580c5832c215d9a057274805612022b1540ac4aa2a062a19510a6e002993a42290, 0x9d4740c7433a21cd8007327464721192391c40e44e238063819c10dec103793a343708d11b8da06e26d1b031b0cd886b6201ac9d1b1a846c8d4690351348d018d0668433b140ce4e8e0cc238466328198994640c643322, 0x436bf0528240c208606a6040d1c38408071204e04501800404c0160080238743f80eaf9fc8fc7d03f13eac807d470f07c01e43e33e11ecf407b27a5a00f48e1f0f203ebe7923c1dc0f04eeb601dd1d181d84608ec7503b1, 0xc551c2c450059228e2851389044cc49280892385c8880bafc44a210f088187a5810f470c10e01848738714361810d30c5002188e19216032bf0b285424214612a204251c34420069210e1050783041cc19480832386c828, 0x9c2a45c0557e2e5168a8458c55240] ∧
    Valid 32 2 9 [block58, block59, block60, block61, block62, block63, block64, block65, 0x241220050080428f200511cfc0981f904cf024c24411080044841e8008239fc0703fa039e01981880a040029023d8004577a6d366c5329b322f45a6c58a2536246ef4f26cf0a71390, 0x9e5148f7ca245027814093dc4027a39e84e03d2271ef9348984b026125b9004b473d89407b44a3df2491208e04824773008e8e7c1180f888c7be4522210c088486f0010d1cfa2101f5108f082200, 0x98da0031a39d46203aa311ef9848c05f03012fb4805f473b0bc07645e3df2e9170b605c25b6a00b68e771680ee8b47be5922c15c0b04aed6015d1cf02b01e1158f7caa45429815094dc0029a39e4520, 0x1fc14a0903082181b001034738a040715023df809400de10026f6100de8e721b80e48dc7be6d2361ac0d84d6c401ad1ce63501cd1a8f7cd24683381a099d8c033a39d06603a2331ef9948c8630321, 0x86cc8520090a9011512048aa9422a4e0e450038628888451444e229105404409c1d878074c3d0e0d0e38724355210d2707a1801e30c42c342ce1690a5604289c1f84807cc25080d08384241d5a107273820c0705063832, 0x6624e0b4c002c6609786979cbd25c8c0971382f2d00b996a581a5872c495a342564e0c4a80306549486949ca5250a0094138332700c993a4c1a4c726492a8424a4e0d4900346489186919c8d244a409113837210, 0x270566a0153354d026aa684c44d1262890] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases42 :
    Valid 36 3 6 [0x7a2adf8acb2b0322fe50fc8cb80c36240b14af025570e0b978403c47188394872262246251b4119402040446a04113d8125a161a1d5b86abb1e1da2d4816a93a51e7c0f5b9eec683f1, 0x27ccf4668e2910289c6a60697ae07a5c4e1c14d684c5172111b5805ab9421ca9d504ea13a10aa8ac54b03c12f642f2e860] ∧
    Valid 37 1 6 [0x1c15ce02e4701839487e245c1c8e1034a032fd50fcb95039294c094aa342a2a310a0e2ac3146360311ac80d5b050d964763255910ad0a4e0a2885888bb7a3b29c909c8bb00b2f7c0f492bc562, 0x13be203e277478744e8e108cc2982147b303d100808411a0094c6e26599a8cd3452342dd68dcb540352a700a4a0b8202b6f0b4de382f58240] ∧
    Valid 38 1 6 [0x3b158b45854461415b505a5064101a93854b2521928d2046a73713aa4d452a43e1226a286a5bb31b97c947c45700514b584a59f2199e41872b8761c2ac105682210120cc406bb3ed42713d1, 0x13927e094734b81a8e7078393f163f23c603cae4c2e2308030a6882622fc02c90f408513008978bc3c579a0bd606c305e960f53450342d900] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases45 :
    Valid 37 5 8 [block101, block102, 0xaf827f122ef022f02bbfd9177d117d13f991779117915dff48bbf08bf09fd48bbd08bd0aeffe45dfc45fc5d8ee0, 0x959e1532a22928029250270c4e64e84c9804c4fb6250db44a7848c9088c8808c91084310990a10268101bbf791777117713f391773117315dfe48bbe0788, 0x13eba0835d411efc09401d04013a1c86393394384503827d81b86c2373c3666c46a6806a4d06618ccccd0c9200c89f64621b28c4f0c1981179701792e16862d32d42c4902c27da1586d2, 0xefe2962618621c372061a38fb080f8e13043609e0a6029c60153d30539a674053238fe940fcd2a903521efd1951508511a176050a3eb2803595010e2817e1ca1a14218c2a103421c2241a20419, 0x271dea81d9d56a06d43dfd32d2d10d23a2cc0d1471e6801e1d0658682cb3cca79459390192721c01908e3dc703d38ec60d8c628] ∧
    Valid 37 4 9 [block78, block79, block80, 0x15d8e22c713e1c8bb0c45862bbe648bb30459827c89176408b20577cd9176688b344f9322ec911648aef9d22ece09c8, 0x6ef7f26ff0bf137f05eee4dee17626f60ddeff4dff17ea6fe8bdde9bde2ed4ded1bbe348bb18458c27c29176108b08577c788f8, 0x5c89bc8377bdd37dc5ea9bea2f73a6f38b9537946ef7d26fd0be137e05eea4dea17426f40ddefb4dfb17ca6fc8bdd69bd62e94de91, 0x59e9b9e2cd4dcd1bbde49be42f04df017b8937885c09bc0377bcd37cc5e29be22f71a6f18b8537846ef7b26fb0bd137d05ee64de61, 0x38907be4722311408c48ab201151dbc1106f08884302212188418847be4122005808042cb400591dbd0546f482a1400a90a02618267812612208840022420b600415dedf4ddf16ea6ee8b34cf0, 0x45c2d817096c5a0c5a3df2c9160ae0582575200ae8edb8ac36e4562a8158954540c543df299148a20522515300a28edc0a037045027814093c4e0c4e3df2691309604c24b5800968edc89437244a248128924480, 0x13b66370d991b8da06e26d1b031b0f7cd646a3481a89a52c034a3b68340da11a0ce0682671983198f7cca46431819098d40031a3b6a310da9188c20622611803180f7cbe45e2e81789754402ea3b6c2e0db1, 0xc08c050c080a3b60800d81400fe10027f1f831f8f7cfa47c3d81f09ed2003da3b623d0d891e8f207a2791e031e0f7cee4763a81d89d52403aa3b643a0d911d0e60742731c831c8f7ce24703781c09bd28037a, 0x16170818538460c360cf069827606089c3e60407d7f025808b8600c5d160d1638b2455da115276b9141ae28a44c2286268906891efc44a2107088183a10107476bd061af28341420c60a8206821efc0ca05010, 0xe5cf2e9967206589c3665406d7f2a594c98650e4d920d923c92645ca191270e19001c4c83c8163f1c18f38e6343634f1a98c7406309c3a62c0757f1658ac48628e25880d883c4261dd2187270f18601e4c33c31, 0x4e1735a02ebfad2d66ac358756d506d51ea9352cd0d493860d400c26a1ea0b4fa60d39d334a1b4a7a54d23803484e19346032bfa32d1684344742d00685680ce8d02675c219d270d19c01a4ce332338599cc0664e61970cc2] ∧
    Valid 38 4 9 [block63, block64, block65, block119, block120, 0x7908bc8577f79177b88bdc4fe722ef311798aeff922efc117e09fe245df022f815dff645dfa22fd13fcc8bbe445f22, 0x75c8bbac45d62bbfa48bbd045e827f09177808bc0577f59177a88bd44fe322ef111788aefed22ef6117b09fca45e52, 0x9248904702412388c188c646422aa408a4e7e1100fc8887be432211040844822001051000b020205958016273f82a07f4153c0a30a104c240132120443044c22810568040ddfbe45dde22ef16b1ae0, 0x25c3df2d9168b205a2591603160cb085752015c9cf62b01ed158f7caa45429815094c520c5232921454a051273e0a007c4503df2791389a04e24d1303130c9884b54012c9cfa2501f5128f092240, 0x4e771b80ee8dc7be6d2361ac0d84d635063519a90d28d034939e06803c2341ef99c8cc650331328c818c8664431a800c64e791880f28c47be6123017c0c04be2f062f19790baa102e939e85c03d2, 0x1c0249d0a127273a24c0745263df929492461243234883488e449214404849cea9001d5480838902fc1ca0d05083182a081a08704481a242064e764080eca047bf012801c42004e238063819c10de8c0379, 0x1c99e649e48b23900c89c83d01904707f1e01f38f6383638f7f1a58cc58630e2dec0c5a39c98a0392c51efe24b11870c41c3b0c1b0c7864c2a1030a4e736100e6b087bf832c1604304702c00605600938, 0x1697481a53a47203488e0de8c036746d106d11efe84b419f0d01cfb9819f470733c01c39e6743674f338f3859bcd066ce69e00cd2383b9900e9ccb301b307bf972cb65432c72af206551c1eca0078e51930ca2, 0x4e0beec02e776dd06dd1efee4b71b70dc1dbb581b7470636c0183b66d436d4f368f685b3d906ccec9c00d923833b100c9d8b601b15b0356360bfab2d56a4354752e206a51c1ad40068ea1a70da73cd33d31] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases48 :
    Valid 43 4 5 [0x13fcf3cfc5de074f1b0db3cd3d167019384c30a67927228c02260a0413ec8bb445a2] ∧
    Valid 44 4 5 [0x277fc1f3e74374f38f85bd06ce990d93ca615182ad02a68885144e2904840bd69b6294d91] ∧
    Valid 43 4 7 [0x244aaf80aa688e851571342e2f0c61e1107b020aca30595ec303dac66e18d1d3203aa69104d5189c2324413110b7348dc5392c4e230d80c1641b19089cf0265b3686c237bc0d969d01a4a59209676a9e892d0b7a, 0x1e45c600712c58031175ce1d4bbd00ee51ec04739d2833a80d4101607f0c0a80f050561582c23c6b0797f240fea51144a558fc2b2d41f1a935ab8d647c441f28abe2294855120bf2e8fc57e885f2bb702e957b215c88900, 0x198595d865282cc2097a541e8a9380a4553e8542c3e430976e81d8b3160cc5c2d070368702d2fab61f579420f2ba298744590c0b2a67314d5b2f0b68e1241c508f8212867210d3e310f8525d4492bce22f173471ccb93b8, 0x2734650691ca1e814472e5205d1cc93019472a4105526308] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases51 :
    Valid 42 6 9 [block58, block59, block60, block61, block62, 0x1209203d8040577aed36ec5729b722f55a6d58aa536a46ef5f26df0af136f05eae4dae15626d60ddebf4dbf15ea6de8bd5e9b5e2ad4dad1, 0x9588aa5402a92a0a618a678526522289400a24a0f201411ee82785d113cf09cc9c44d2601349304b0c4b3c253251124900492487a00908f7511c2ea88e784664622291008a4882186219e109908882400, 0x8d26803493439006847b78ce16f4673c333331194c806526418c318cf0c4cc4461300184981cc03023dc05f0b822f9e1799788ba5c02e92e0b618b6785a65a22c9600b24b0f001611ee22b85c515cf0ac2a8, 0x3f809400f810027c1ec31ecf0f4cf44793c01e49e1c003c23db4770b6a3b9e1d99d88ea7403a93a0e618e678726722389c00e24e0e201c11edc3785b91bcf0dccdc46d3601b49b06b0c6b3c353351, 0x31528a44c228626d2044d1ed48905a9448f7e22510878440c3d0e0d0e3df8694321610c30b6a02168f6b4282d6a147bf0928441c21060e8306831efc14a0903082181b5810347b620416c5023812, 0x77e525289384a0c9d260d263df929492461243236302468f684882d0a447bf2129047c24063e8f068f1efc74a391b08e18db4011b47b4a3416951a3df8c94622e1183174583458f22a8a0, 0x1fcf4a793b09e19db0013b47b2a7416553a3df9c94e26e1383374d834d8f7e6a5349984d0ccd84099a3d99320b32991efcc4a612f098197a5c1a5c7bf2d2964ac258656c404ad1ece95059d4a8948, 0xd449c7ea801f8d414f0d4f3ca73a715369814d34c52c352ce9694a5605289c7fa481fcd25480d483dfa3951a8a1463455103510e8894356850c9ec8a10591508f7e825409f8500cfd3e0d3e39f2, 0x4e3ed8c0fa6c6b106b11efd84ac1550b01aaaa81555542a232a2a90] ∧
    Valid 44 3 8 [0x1684dd0377bda6fb1794df22f6b4dd62d29ba46ef7e4dfc2f89bf05edc9bb85b13760ddefe9bfc5f537e8bdbd3778b6a6ed1, 0x1634dc62c29b846ef764dec2e89bd05ecc9b985913720ddeee9bdc5d537a8bd9d3738b2a6e51bbde937d0bc26f817b526ea1, 0x15b84faa45da845a8577df22ede22de27d722ed622d62bbdc93790b826f017b126e21604dc0377b9a6f31714de22c2630, 0x4accad0a9a40a89d6c2916c452500524a04e189cf09993112920129241186233234226c022275b8845b910900109200681020d3c0c61841614016428121824c25021b4020ddf748bb705c8, 0x6007e1008fcf0f99f11e9e01e93c1d863b33b43a6503a275a0e45a11c9c01c9381b86373c3666c46a6806a4d06618ccccd0c9a00c89d6a3116a462600624c05e18bcf0b9971169601692c158162, 0xe93393492600922758a4458948c804899047868f3c8e71c51b1811a631161a2ce2d229842289d6489164513101126210e1a1cf219c3142c2042984418683383482640822759a0459940c00409, 0x4e1c5380e5fa72a6a50a634aa40d487bf4654542144685501428e1e5000f4a074053f3c13e6793a1a74f271ce14dcd04d99a5604d23ac1322c0a6660264cc25c34b9e4b39629594095328930] ∧
    Valid 45 3 8 [0x78117815dfec8bbe88be89fcc8bbc88bc8aeffa45df845f84fea45de845e8577ff22efe22fe27f722ef622f62, 0x7191771117115dfb48bbb08bb09f948bb908b90aefde45ddc45dc4fce45dcc45cc577f922ef822f827f122f12, 0x1db82f4e4d9c2989b306ef5f4dbe2ba9b745e9e9b3c5353668ddfa48bba08ba09f848bb808b80aefd645dd445d4588c60, 0x22b2a02b254e402a473e1481f2293c2865044e4c04e4984a1894f091921119101192274011239f8840fd10990a10034101068600690c05860b3c0a61441210012421d8010aef5e4dbc2b8b90, 0x1443882878608730c850d0a7908e10a0e0820cc13302091cf102078a04e052006e2008dcd80dc9b0d431a9e1a33423332033264e0032473d1881ea313c3066045e5c05e4b85a18b4f0b1961, 0x690a8e8828cd13002891ce542072a84e852812e280a5e5825ccb25434a9e4a39429392093324c4092473a4881d2913c9072051f1c11e6391a1a34f231c6145c504598a64045239da240ed449c4a, 0x1383adc038dbad835b1efda95a5985a1b35906b23b24b14c0b12707d80079b05786af3cae75c55b5815a6b1561aacead2a9342a89ce152070aa4f2a1d4153d30539a65286a53ca4518] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases54 :
    Valid 47 0 7 [0x30954380a8b6bc06d4089e0215618158b8290e056d985b2a570291663c198f83b0f093cb84f231ec0c176731d8dc5e0b8bd8f87b45d680ba3c0c079063080cad0585a4e7c83993e0707d5e2f8bc8b1c26f9e4839, 0x1905a8806a314c622a94671294e3409ca192c434d08c3414b6412cb1b70c6480a0104ce823396e9a1b8b2510c84a1bc14483d02094622118915d022a6a804d5d1083a2a2a8145378a8de6816c50574ac2ea15da054c2020, 0x10a9f1887c34c6c29aeee21dd7e120fc98bf8623c48838a24600496c2a8d88d84c1b4aa982a9134904cb0238c07fa007f488322214cd61308cfd032601204048f6423949f4124d94e0b2b5a286b5e9283d2fa861f524350, 0x4fa4ca34a38e3a8384e34ae0d138ebc83a595606527027c0052bf70ae5d698752b1f82c1790a1e4856c0] ∧
    Valid 48 0 7 [0x330b69a0da692305256d282da34900690eac03a4d8f81b5182e23258ac160ca238948f8541f5208a242aca81590a8902a515004522e220b9474311c88c402244a4812286402194082100d42a8a8a0a92aa920a22, 0x7497cc21f0fb270f6873601c2e9803a1183c060a72109c703e8605856830a3cec0796c7e0dec6b1d97d390faad1cc5a5f8c83f2420c108b9368e45cd94732c8983210c9601935af8d6594d86532c3a25a5fa417ca65b0, 0x1b2999a8662eaee3a9796f1e4a9ae0a65aaf06a3e8323d25cce170b7dd0de5dff877375342ea1962064e7130ceaf3405e5fc503fa267104d1428028a693c4d4c5b8311d0691a16e7b0dc941f05029e3827971181c4b4ba0, 0x4eae582b93877000e8e15e002a2ca20591c23180458cea31af0791e151330a28e0364009e0531c1597a0] ∧
    Valid 47 4 9 [0x2145cc39a398ba81d460e9d201d4172ee02eb8e7c74150ae02ab2464c6497c83e0f92ec9f65434e1aa784f44f1704f8282c580059508280da09c99e91e69861db1bf13e1e319e9ed9fb9bb92b9e01ec13a9281b01, 0x13c19f27813e4515080a2af8bf85f143d0d087a3ebe407d5c27043848cac901951cc1d039aae02a15c5cf73039ebeafb07d55bc160b7ada36e1b45c471c388afa0b85f5524140a4aeb3a81d64777640ee8e83b01d11d8ed83b2fb1f71f657f3bfadb9edd050a08, 0x1319155050552f70d03dc54759851ca4a2c09291b45a06d2b35bc2cc5f8fa87e0bba730ee914eb80532e4f1039247e3b81f8a81490a0172b841ca22d5f40b45309f04c0b10650c411c4fa07122d9440b6472eb01c88d1b4034170f9e1c322c5f00b05058784148f0740, 0x13fac81ee1905ec0bc3d8abe18c57d7a4d88f4afd1841fa5e43583c88c241c18548c35091aa590814b53428e26885e1e01788d4fc0351181ca0602d88fc36241816c060bf8e48fe16747219d2fdb863f656d5005b4b08388c216b1881ac2840a62105074c041c8c6ee8, 0x1d4af5abe1eb5687a42d0a4c2b04994b9ec09722624604c4451fc08aa5af204b55944a0b2a24a960495dc45c3b8a263d844d6e4610dca9908e1325c512c38a8e0fd01c14183008328b96d11744b33a0968f61b41ed11cfe023a9981813344a0aa0948ac7ec1591fc928, 0x1d69665201992b74b42dc58d248634ae12e0b8169b521a62f84c83e05722285c8b9ddc0e7168e4c1a32abee42ae5de898778bff680ff9614e01852905442405e5260794b55650d51458361162807142005f9f587e48a5e102910da6801b5516402a2bc28307856a5330, 0x6b2a5679c4ad644dd0c8a8e18311c5942d4328b3e78067d6e0a20dc26e9a61ba29aa0026a50e5c0438ac6ab8b19ffc4aaab70aa979dce1e72b531a2d4544148510888c28221781a31e02bb2e42ec5317e44c4bfcf28ff153daa14f2c1a2c3064797fc1e4b5aef0, 0x1a42cf32219e4646280c8baed4075d5359f0a6a910d81225b3538366b7eca06fd42595084aaa2b21545537b42a6ad8bd85b1628cc8c523610e06c59829e330af66b45ed6543c8caaf69551ed5e82623d0a20110441690f88d22a716314e5a826a350a347f8469564bb0, 0x19c16af3c1ab20975c0245438a050cae7860b9978cc81e32955202545f3d987ccb4b220d291988206628ecdc23a58fc5863cb5d090d711baa606e2c755031c502a68408ad7710b59b8a341715147a02288828801056051c0c0ac5b4818b53766026eb0cdc06195212b0, 0x1c022715d04e53620626c9296ac4a4a8ca18a317a9021ea28f31c23c59b5cc66cba6330e9946de311b2ed35c3b45014e0404ac2950b096f1f31bc281a3a206518410460abab58ae97f58f1fd2a60322985e21b8788a94d28a511e81207a20cefc032504c08410a716c0, 0x1baaadbe815b5d56843aaa32bd046544921089288b5e1115b24fc364a58bc84b14eccd89da8591b10b51525222ab5e4046bd484ed090a9f9d313f5a1230342af47885e97d03d0fa2cb91e1974103d4020b605186c1680a60d022194a0435792c22f2a4e6f049d600fe8, 0x1f79517cc145297ce825e440ba0100ba3b20e8958aea16222a47c0a8558ea8560a4912092168ab61a22c4920312582e40608b0f640c399d08613a52842c250b76c006ed721270e42a93401525e64543ccae89b05d147c1008fa8536010a4484ec090ac8cb85915d44e0, 0xad2a28b493834ef80d15e19c1782e58803964e0face03e5a774069cab4978ad1383cc100f1659391962a82c42a04e0e37c03859a688668b6a920da9559ef156270458701129cc642725d0a90740b39bb0ce159e221672efc283be5be9606f8bdf280, 0x272e99605d473796906f472795004f47231bd046472119a042472f9a705f4731178062472c95605947359b506b47339cb067472698c04d472e15e05c473495a0694704c540132deab037a55e744578b18c48c61] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases57 :
    Valid 48 6 9 [block63, block64, block65, block119, block120, 0x22732711349804d24c12c312cc9684a5601289fe62487cd124f090c9044723011c918450c453c22322110c840432421043104c82840568100ddff645dfa22fd13fcc8bbe445f22, 0x2633c313311184c006126017c317ccbe85e5401789fe22e87c5174f0b8cb845b2d016c968590c593c2c32c115cac0572561543154caa8545481509fe42987c914cf0a4ca44512801449404f0c4f327a, 0x9e0770c773c3b33b11d4e80752741cc31ccce68725201c89fc638878d1c4f0e0ce046f3701bc9b86d0c6d3c3633611acd406b26a1a431a4cd28685281a09fe03387c119cf0ccccc465320194990630322, 0x2c049c30064e9306931efc94a4923092191a441a44722490a802424fe14803c2a4041c4817e0e506828418c15040d043df81940a02102301400202a001f04010f8a103e13f887b0f123d9e1e99e88f27803c9, 0x3fca9653261943936483648f7f22590c78640e3d8e0d8e3c726351818d27efb181df58c3dfc5962b1218a3896203620f7f0e586c28618e15840d843c2260d1a18327f03041e05823dfc09, 0x3aa3dfd496a34e1a83a76983698f7f4a5a4d18690e8da20da23d12685101a127eeb401dd5a03dfcf967b3a19e39d6703670f7f3659acc8668e65980d983cc265d1219727ef32c1de5963cb2, 0xf69be0ed2df1efef4b79bb0de1ddb741b747bfb92dc6dc37076edb06db1ed936a840da93f6db40edada1efeccb65b10d91d8b601b607bfaf2d76b435c75ad606d61eb1356850d593f71aa0ee2, 0xf4cba5d10e91e8bc81d1471fba007e3d073c373cf39cf9c5cde60734f31cb0dcb3ce53e51727901c93c87a03908e3ff1c0fe78ee306e31eff14b89c30e21e1b841b847bfc12e06fc38077ef606fd001da0, 0x9c7dec81f4f65d80dd83dfeb975baa1d63d57503750f3a6e90] ∧
    Valid 50 3 8 [0x68116815df6c8bb688b689f4c8bb488b48aefba45db845b84faa45da845a8577df22ede22de27d722ed622d62, 0x2de9bbc5b53768ddf348bb308b309f148bb108b10aef9e45d9c459c4f8e45d8c458c577d922ed822d827d122d12, 0x1c167814c2882420024842b00215def69bec5e537c8bdad3758b4a6e91bbdf937f0be26fc17b726ee16c4dd8377bfa6ff17d4dfa2da6f0, 0x4d0998c83191ef989181781812f52017a3bd05c3d08b8b40b8968b03161ef95915148151291406283df272262502624aa8025477a8907a912118121231106223df212200c0202180b0, 0xc8948438481874306863df85284830843068c0834778208781414084118140040a800fc402f9f91f1e81f13d1e063c3df3b23a3903a272a003947788e07891c1b81c1371b06363df35234330, 0x738e6b303661efe5965648651c96406c83c84c76d0c7277731877163628631c56206c43dfc32c2c10c2382c00c15804b8c05f972969509632a880954777a507794a4984a1934906923c91480, 0x9c34ed01abfda5d9d61d87add41ba8f7fa4ba39c3a0f3b983731f3272b487293871c8039391f2171f10719e27086e13e14e06a8e02d5d40d53a8d10d45a27a29a0d81a04e1e6780f5fcf2cecd0] ∧
    Valid 51 3 8 [block101, block102, 0x43082c2802c85024304984a04268041bbfd9177d117d13f991779117915dff48bbf08bf09fd48bbd08bd0aeffe45dfc45fc5d8ee0, 0x3be66464620644c46018c0cc10bd240bc9cf85c07c8b8f7cb48b0ac0b0958a83151ef94914138141271306263264254c025273f1201fa243df2322221022242200214400602040c058, 0x7531efd2952518521a35106a23a24a1450a1273c5001e2a021c502fc3943428431854206843df8328281082302800815001c88043948039273d1c01ea383df372363503626a340c68198, 0x3bfa65a5a21a4745a01b40f7f3cb3b34338e6bb03351ce998074b30f7f2cb2b24328e4b203641efe3963628631c56206c43c44c3440c3273b6101dac23dfc12c0a70c034ea60, 0x4e0df300d3e6f20de47bfe25e1c61e078dc41b88f7f84b837c380efb9037d1c1dbc01c779ba1b74f371ee16ded06d9da6c86d93cd87b05afac1ae759d01ac8e0fd500f3aad40da8698] := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
lemma cases60 :
    Valid 55 2 5 [0x9fe79e7e2ef03a78d86d9e69e8b380c9c2618533c939146011301c208e7866622900a48a0113ec8bb445a2] ∧
    Valid 56 2 5 [0x4eff83e7ce86e9e71f0b7a0d9d321b2794c2a3055a054d110a289c52038811cc072614314ca844810bd69b6294d91] ∧
    Valid 57 2 5 [0x139cf83affcbdd0f1eb81b87bfb2d643472c0656098c2fcca510918a011500c20866622900a48a0113ec8bb445a2] := by decide +kernel

open OMA.S_mo_370694 N15

lemma q85 (h k : ℕ) (kh : k≤h) (bound : k≤62) (ne : k≠2) :
    Relation.ReflTransGen (Move h) (core h k) (fun v => if v.val=0 then 2^(h+1)-1 else 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have step {b z L : ℕ} {w : List ℕ} (c : Valid b z L w) (hk : k=b+L) :
        Relation.ReflTransGen (Move h) (core h k) (fun v => if v.val=0 then 2^(h+1)-1 else 0) := by
      obtain ⟨hb,zl,neq,cert⟩ := c
      have less : b+z-1<k := by omega
      have run := q102 hb (show b+L≤h by omega) zl _ cert
      rw [←hk] at run
      exact run.trans (ih _ less (by omega) (by omega) neq)
    match k with
    | 0 => exact N14.q1 kh N4.q123
    | 1 => exact N14.q1 kh N4.q124
    | 2 => exact (ne rfl).elim
    | 3 => exact step cases3.1 rfl
    | 4 => exact step cases3.2.1 rfl
    | 5 => exact step cases3.2.2 rfl
    | 6 => exact step cases6.1 rfl
    | 7 => exact step cases6.2.1 rfl
    | 8 => exact step cases6.2.2 rfl
    | 9 => exact step cases9.1 rfl
    | 10 => exact step cases9.2.1 rfl
    | 11 => exact step cases9.2.2 rfl
    | 12 => exact step cases12.1 rfl
    | 13 => exact step cases12.2.1 rfl
    | 14 => exact step cases12.2.2 rfl
    | 15 => exact step cases15.1 rfl
    | 16 => exact step cases15.2.1 rfl
    | 17 => exact step cases15.2.2 rfl
    | 18 => exact step cases18.1 rfl
    | 19 => exact step cases18.2.1 rfl
    | 20 => exact step cases18.2.2 rfl
    | 21 => exact step cases21.1 rfl
    | 22 => exact step cases21.2.1 rfl
    | 23 => exact step cases21.2.2 rfl
    | 24 => exact step cases24.1 rfl
    | 25 => exact step cases24.2.1 rfl
    | 26 => exact step cases24.2.2 rfl
    | 27 => exact step cases27.1 rfl
    | 28 => exact step cases27.2.1 rfl
    | 29 => exact step cases27.2.2 rfl
    | 30 => exact step cases30.1 rfl
    | 31 => exact step cases30.2.1 rfl
    | 32 => exact step cases30.2.2 rfl
    | 33 => exact step cases33.1 rfl
    | 34 => exact step cases33.2.1 rfl
    | 35 => exact step cases33.2.2 rfl
    | 36 => exact step cases36.1 rfl
    | 37 => exact step cases36.2.1 rfl
    | 38 => exact step cases36.2.2 rfl
    | 39 => exact step cases39.1 rfl
    | 40 => exact step cases39.2.1 rfl
    | 41 => exact step cases39.2.2 rfl
    | 42 => exact step cases42.1 rfl
    | 43 => exact step cases42.2.1 rfl
    | 44 => exact step cases42.2.2 rfl
    | 45 => exact step cases45.1 rfl
    | 46 => exact step cases45.2.1 rfl
    | 47 => exact step cases45.2.2 rfl
    | 48 => exact step cases48.1 rfl
    | 49 => exact step cases48.2.1 rfl
    | 50 => exact step cases48.2.2 rfl
    | 51 => exact step cases51.1 rfl
    | 52 => exact step cases51.2.1 rfl
    | 53 => exact step cases51.2.2 rfl
    | 54 => exact step cases54.1 rfl
    | 55 => exact step cases54.2.1 rfl
    | 56 => exact step cases54.2.2 rfl
    | 57 => exact step cases57.1 rfl
    | 58 => exact step cases57.2.1 rfl
    | 59 => exact step cases57.2.2 rfl
    | 60 => exact step cases60.1 rfl
    | 61 => exact step cases60.2.1 rfl
    | 62 => exact step cases60.2.2 rfl
    | _+63 => omega
end N6

/- A packet occupies a finite set of local types. q146 records how
to gather it at a chosen host starting with a single frog on each type, while
preserving the rest of the board. Disjoint packets can subsequently be merged. -/
namespace N7
open OMA.S_mo_370694 N10 Finset
variable {h : ℕ} {G T : Type} [Fintype G] [DecidableEq T]

def joined (b : Option T → ℕ) (S : Finset T) (i : T) (n : ℕ) : Option T → ℕ
  | none => b none
  | some t => if t∈S then if t=i then n else 0 else b (some t)

def q146 (F : q143 h G T) (S : Finset T) (i : T) (n : ℕ) : Prop :=
  i ∈ S ∧ 0<n ∧ ∀ base b, (∀ t ∈ S, b (some t)=1) →
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (joined b S i n))

lemma single (F : q143 h G T) (i : T) : q146 F {i} i 1 := by
  refine ⟨by simp,by decide,?_⟩
  intro base b one
  have eq : joined b {i} i 1 = b := by
    funext t
    cases t with
    | none => rfl
    | some t =>
      by_cases e : t=i
      · subst t; simpa [joined] using (one i (by simp)).symm
      · simp [joined,e]
  rw [eq]

lemma merge (F : q143 h G T) {S U : Finset T} {i j : T} {m n : ℕ}
    (fs : q146 F S i m) (fu : q146 F U j n) (dis : Disjoint S U)
    (geom : ∃ p : G ≃ G, ∀ g, (binaryTree h).dist (F.site (g,i)) (F.site (p g,j))=m) :
    q146 F (S∪U) j (m+n) := by
  rcases fs with ⟨hi,hm,buildS⟩
  rcases fu with ⟨hj,hn,buildU⟩
  have nj : j ∉ S := fun he => disjoint_left.1 dis he hj
  have ni : i ∉ U := fun he => disjoint_left.1 dis hi he
  have ne : i≠j := fun e => nj (e ▸ hi)
  refine ⟨mem_union_right _ hj,by omega,?_⟩
  intro base b one
  have runS := buildS base b (fun a ha => one a (mem_union_left _ ha))
  let b1 := joined b S i m
  have runU := buildU base b1 (by
    intro a ha
    have ex : a ∉ S := fun hs => disjoint_left.1 dis hs ha
    simpa [b1,joined,ex] using one a (mem_union_right _ ha))
  let b2 := joined b1 U j n
  have bi : b2 (some i)=m := by simp [b2,b1,joined,hi,ni]
  have bj : b2 (some j)=n := by simp [b2,joined,hj]
  rcases geom with ⟨p,hp⟩
  have run := q97 F base b2 i j ne p (by omega) (by omega) (fun g => (hp g).trans bi.symm)
  have finish : update b2 i (some j) = joined b (S∪U) j (m+n) := by
    funext a
    cases a with
    | none => rfl
    | some t =>
      by_cases ei : t=i
      · subst t; simp [update,joined,hi,ne]
      by_cases ej : t=j
      · subst t; simp [update,joined,hj,ei,bi,bj,Nat.add_comm]
      by_cases eu : t ∈ U
      · simp [update,b2,b1,joined,eu,ei,ej]
      · by_cases es : t ∈ S <;> simp [update,b2,b1,joined,eu,es,ei,ej]
  rw [finish] at run
  exact (runS.trans runU).trans run
end N7

/- Partition the six bottom levels into cherries, each consisting of
one parent and its two children. Their frog mass is three, and it can be gathered
at either the parent or its left child. This choice controls the depth parity. -/

namespace N8
open OMA.S_mo_370694 N15 N7 N5 Finset

abbrev q147 (z : ℕ) := Fin (2^(z+4)) ⊕ (Fin (2^(z+2)) ⊕ Fin (2^z))
abbrev T (z : ℕ) := q148 z (z+5)

def depth {z : ℕ} : q147 z → ℕ
  | .inl _ => z+4
  | .inr (.inl _) => z+2
  | .inr (.inr _) => z

def number {z : ℕ} : q147 z → ℕ
  | .inl g => g.val
  | .inr (.inl g) => g.val
  | .inr (.inr g) => g.val

def parent {z : ℕ} (c : q147 z) := 2^(depth c) + number c

lemma q110 {z : ℕ} (c : q147 z) : number c < 2^(depth c) := by
  rcases c with c | c
  · exact c.isLt
  · rcases c with c | c <;> exact c.isLt

lemma q13 {z : ℕ} (c : q147 z) : (parent c).log2 = depth c := by
  have hn := q110 c
  have hp : 0<2^(depth c) := by positivity
  apply (Nat.log2_eq_iff (by unfold parent; omega)).2
  unfold parent; rw [pow_succ]; omega

lemma q14 {z : ℕ} (c : q147 z) : 2^z ≤ parent c ∧ 2*parent c+1 < 2^(z+5+1) := by
  have dl : z ≤ depth c ∧ depth c ≤ z+4 := by rcases c with c | c; simp [depth]; rcases c with c | c <;> simp [depth]
  have h1 := Nat.pow_le_pow_right (by decide : 0<2) dl.1
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) dl.2
  have hn := q110 c
  change _ ∧ _ < 2^((z+4)+2)
  rw [pow_add (2:ℕ) (z+4) 2]
  unfold parent; omega

def center {z : ℕ} (c : q147 z) : T z := ⟨parent c,(q14 c).1,by have := (q14 c).2; omega⟩
def child {z : ℕ} (c : q147 z) (right : Bool) : T z :=
  ⟨2*parent c+right.toNat,by have := (q14 c).1; omega,by
    have := (q14 c).2; cases right <;> simp_all <;> omega⟩

def head {z : ℕ} (c : q147 z) (leaf : Bool) : T z := if leaf then child c false else center c
def q111 {z : ℕ} (c : q147 z) : Finset (T z) := {center c,child c false,child c true}

lemma q22 {z : ℕ} (c : q147 z) (right : Bool) : (child c right).val.log2 = depth c+1 := by
  have hl := Nat.log2_self_le (show parent c≠0 by
    have := (q14 c).1; have hz : 0<2^z := by positivity
    omega)
  have hu := Nat.lt_log2_self (n:=parent c)
  rw [q13] at hl hu
  have hp : 0<2^(depth c) := by positivity
  change (2*parent c+right.toNat).log2=depth c+1
  have hr : right.toNat ≤ 1 := by cases right <;> decide
  apply (Nat.log2_eq_iff (by omega)).2
  rw [pow_succ] at hu
  rw [pow_succ (2:ℕ) (depth c+1),pow_succ]; omega

lemma q86 {z : ℕ} (c : q147 z) (leaf : Bool) :
    (head c leaf).val.log2 = depth c+leaf.toNat := by
  cases leaf
  · simpa [head,center] using q13 c
  · simpa [head] using q22 c false

lemma q87 {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) {i j : q148 z L} {n : ℕ}
    (he : N3.steps i.val j.val=n ∨ q144 b i.val j.val n) :
    let F := frame (z:=z) hb bh
    ∃ p : q139 b ≃ q139 b, ∀ g, (binaryTree h).dist (F.site (g,i)) (F.site (p g,j))=n := by
  obtain ⟨p,hp⟩ := q5 (q19 i).1 (q19 j).1 he
  refine ⟨p,fun g => ?_⟩
  change (binaryTree h).dist (point bh g i) (point bh (p g) j) = n
  rw [N3.q92,q11,q11]
  exact hp g

lemma three {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (c : q147 z) (leaf : Bool) :
    q146 (frame hb bh) (q111 c) (head c leaf) 3 := by
  let F := frame (z:=z) hb bh
  let u := center c
  let l := child c false
  let r := child c true
  have hp : 0<parent c := lt_of_lt_of_le (by positivity : 0<2^z) (q14 c).1
  have hlu : l ≠ u := fun eq => by
    have he := congrArg Subtype.val eq
    change 2*parent c+0=parent c at he; omega
  have hru : r ≠ u := fun eq => by
    have he := congrArg Subtype.val eq
    change 2*parent c+1=parent c at he; omega
  have hrl : r ≠ l := fun eq => by
    have he := congrArg Subtype.val eq
    change 2*parent c+1=2*parent c+0 at he; omega
  have h0 : l.val/2=u.val := by change (2*parent c+0)/2=parent c; omega
  have h1 : r.val/2=u.val := by change (2*parent c+1)/2=parent c; omega
  have ul : u.val<l.val := by change parent c<2*parent c+0; omega
  have ur : u.val<r.val := by change parent c<2*parent c+1; omega
  have lr : l.val<r.val := by change 2*parent c+0<2*parent c+1; omega
  have toL : N3.steps u.val l.val=1 := by rw [N3.right ul,h0,N3.self]
  have toR : N3.steps u.val r.val=1 := by rw [N3.right ur,h1,N3.self]
  cases leaf
  · have first := merge F (single F l) (single F u) (by simpa using hlu)
      (q87 hb bh (Or.inl (by rw [N3.q25]; exact toL)))
    have groups := merge F (single F r) first (by simp [hrl,hru])
      (q87 hb bh (Or.inl (by rw [N3.q25]; exact toR)))
    have eq : {r}∪({l}∪{u})=q111 c := by ext x; simp [q111,u,l,r]; tauto
    simpa only [head,Bool.false_eq_true,if_false,eq] using groups
  · have first := merge F (single F u) (single F r) (by simpa using Ne.symm hru)
      (q87 hb bh (Or.inl toR))
    have across : N3.steps r.val l.val=2 := by rw [N3.left lr,h1,toL]
    have groups := merge F first (single F l) (by simp [hlu,Ne.symm hrl])
      (q87 hb bh (Or.inl across))
    have eq : ({u}∪{r})∪{l}=q111 c := by ext x; simp [q111,u,l,r]; tauto
    simpa only [head,if_true,eq] using groups
open OMA.S_mo_370694 N15 N7 N5 Finset

lemma q88 {z : ℕ} (c : q147 z) : depth c % 2 = z % 2 := by
  rcases c with c | (c | c) <;> simp only [depth] <;> omega

lemma q89 {z : ℕ} : Function.Injective (@parent z) := by
  intro c d he
  have hd : depth c = depth d := by simpa only [q13] using congrArg Nat.log2 he
  have hn : number c = number d := by unfold parent at he; rw [hd] at he; omega
  rcases c with c | (c | c) <;> rcases d with d | (d | d) <;>
    simp only [depth,number] at hd hn <;> first | omega | congr 1 <;> first | exact Fin.ext hn | congr 1; exact Fin.ext hn

lemma owner {z : ℕ} {c : q147 z} {v : T z} (hv : v∈q111 c) :
    (if v.val.log2%2=z%2 then v.val else v.val/2) = parent c := by
  have par := q88 c
  simp only [q111,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · change (if (parent c).log2%2=z%2 then _ else _) = _
    rw [q13,if_pos par]; rfl
  · rw [q22,if_neg (by omega)]
    change (2*parent c+0)/2=parent c; omega
  · rw [q22,if_neg (by omega)]
    change (2*parent c+1)/2=parent c; omega

lemma q112 {z : ℕ} {c d : q147 z} (hne : c≠d) : Disjoint (q111 c) (q111 d) := by
  intro S hc hd
  intro a ha
  exact (hne (q89 ((owner (hc ha)).symm.trans (owner (hd ha))))).elim

def places {z : ℕ} (S : Finset (q147 z)) := S.biUnion q111

lemma q90 {z : ℕ} {S U : Finset (q147 z)} (hd : Disjoint S U) :
    Disjoint (places S) (places U) := by
  apply disjoint_left.2
  intro a h1 h2
  obtain ⟨c,hc,ac⟩ := mem_biUnion.1 h1
  obtain ⟨d,he,ad⟩ := mem_biUnion.1 h2
  exact disjoint_left.1 hd hc ((q89 ((owner ac).symm.trans (owner ad))).symm ▸ he)

lemma q15 {z : ℕ} (S U : Finset (q147 z)) :
    places (S∪U)=places S∪places U := Finset.union_biUnion

lemma covers {z : ℕ} (v : T z) : ∃ c : q147 z, v∈q111 c := by
  let d := v.val.log2
  have lo : z ≤ d := (q19 v).2.1
  have hi : d ≤ z+5 := (q19 v).2.2
  have left := Nat.log2_self_le (show v.val≠0 from (q19 v).1.ne')
  have right := Nat.lt_log2_self (n:=v.val)
  change 2^d≤v.val at left
  change v.val<2^(d+1) at right
  have atLevel (e : ℕ) (f : Fin (2^e) → q147 z) (hf : ∀ a, parent (f a)=2^e+a.val)
      (ed : d=e ∨ d=e+1) : ∃ c : q147 z, v∈q111 c := by
    rcases ed with he | he
    · subst e
      rw [pow_succ (2:ℕ) d] at right
      let a : Fin (2^d) := ⟨v.val-2^d,by omega⟩
      refine ⟨f a, ?_⟩
      have eq : v=center (f a) := Subtype.ext (by
        change v.val=parent (f a); rw [hf]; dsimp [a]; omega)
      simp [q111,eq]
    · rw [he,pow_succ (2:ℕ) e] at left
      rw [he,pow_succ (2:ℕ) (e+1),pow_succ (2:ℕ) e] at right
      let a : Fin (2^e) := ⟨v.val/2-2^e,by omega⟩
      have half : parent (f a) = v.val/2 := by rw [hf]; dsimp [a]; omega
      refine ⟨f a,?_⟩
      by_cases ev : v.val%2=0
      · have eq : v=child (f a) false := Subtype.ext (by change v.val=2*parent (f a)+0; rw [half]; omega)
        simp [q111,eq]
      · have eq : v=child (f a) true := Subtype.ext (by change v.val=2*parent (f a)+1; rw [half]; omega)
        simp [q111,eq]
  by_cases bot : z+4≤d
  · exact atLevel (z+4) Sum.inl (fun _ => rfl) (by omega)
  by_cases mid : z+2≤d
  · exact atLevel (z+2) (fun a => .inr (.inl a)) (fun _ => rfl) (by omega)
  · exact atLevel z (fun a => .inr (.inr a)) (fun _ => rfl) (by omega)

end N8

namespace N16
open OMA.S_mo_370694 N15 N8 N7 N10 Finset

variable {h b z : ℕ} {F : q143 h (q139 b) (T z)}

structure q149 (F : q143 h (q139 b) (T z)) (e : ℕ) (leaf : Bool) where
  trees : Finset (q147 z)
  c : q147 z
  member : c∈trees
  size : trees.card = 2^e
  forms : q146 F (places trees) (head c leaf) (3*2^e)

def q141 (p D : ℕ) (c : q147 z) : Prop :=
  depth c=z+4 ∧ p*2^D ≤ parent c ∧ parent c < (p+1)*2^D

lemma halves (p D : ℕ) {c : q147 z} :
    (q141 (2*p) D c ∨ q141 (2*p+1) D c) → q141 p (D+1) c := by
  simp only [q141,pow_succ]
  rcases Nat.eq_zero_or_pos (2^D) with hx|hx <;> intro ha <;>
    rcases ha with ⟨hd,hl,hu⟩|⟨hd,hl,hu⟩ <;> exact ⟨hd,by nlinarith,by nlinarith⟩

lemma q113 (p D : ℕ) {S U : Finset (q147 z)}
    (ls : ∀ c∈S,q141 (2*p) D c) (rs : ∀ c∈U,q141 (2*p+1) D c) : Disjoint S U := by
  apply disjoint_left.2
  intro c h1 h2
  exact (ls c h1).2.2.not_ge (rs c h2).2.1

lemma q23 {p D : ℕ} {c d : q147 z} (hp : 0<p) (l : q141 (2*p) D c)
    (r : q141 (2*p+1) D d) (u v : Bool) :
    N3.steps (head c u).val (head d v).val = (D+u.toNat)+(D+v.toNat)+2 := by
  obtain ⟨_,cl,cr⟩ := l
  obtain ⟨_,dl,dr⟩ := r
  have scale (c : q147 z) (a : Bool) : (head c a).val=parent c*2^a.toNat := by
    cases a <;> simp [head,center,child,Nat.mul_comm]
  rw [scale,scale]
  apply N3.fork p (D+u.toNat) (D+v.toNat) _ _ hp
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ cl
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right cr (by positivity)
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ dl
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right dr (by positivity)

structure q150 (F : q143 h (q139 b) (T z)) (D e p : ℕ) (leaf : Bool) where
  row : Fin (2^(D-e)) → q149 F e leaf
  inside : ∀ i c, c∈(row i).trees → q141 p D c
  apart : ∀ i j, i≠j → Disjoint (row i).trees (row j).trees

lemma q6 (hb : 0<b) (bh : b+(z+5)≤h)
    (p : ℕ) (l : 2^(z+4)≤p) (r : p<2^(z+5)) (w : Bool) :
    Nonempty (q150 (frame hb bh) 0 0 p w) := by
  have rp : p<2^(z+4)*2 := by simpa only [pow_succ (2:ℕ) (z+4)] using r
  let a : Fin (2^(z+4)) := ⟨p-2^(z+4),by omega⟩
  let c : q147 z := Sum.inl a
  have idp : parent c=p := by change 2^(z+4)+(p-2^(z+4))=p; omega
  let s : q149 (frame hb bh) 0 w := ⟨{c},c,by simp,by simp,
    by simpa [places] using three hb bh c w⟩
  refine ⟨⟨fun _ => s,?_,?_⟩⟩
  · intro i d hd
    have eq : d=c := mem_singleton.1 hd
    subst d; exact ⟨rfl,by simp [idp],by simp [idp]⟩
  · intro i j ne
    exact (ne (show i=j from Fin.ext (by have hi := i.isLt; have hj := j.isLt; change i.val<1 at hi; change j.val<1 at hj; omega))).elim

noncomputable def widen {p D e : ℕ} {w : Bool} (de : e≤D)
    (A : q150 F D e (2*p) w) (B : q150 F D e (2*p+1) w) :
    q150 F (D+1) e p w := by
  let n := 2^(D-e)
  let split : (Fin n ⊕ Fin n) ≃ Fin (2^(D+1-e)) := finSumFinEquiv.trans (finCongr (by
    rw [show D+1-e=D-e+1 by omega,pow_succ]; dsimp [n]; omega))
  let row : (Fin n ⊕ Fin n) → q149 F e w := Sum.elim A.row B.row
  refine ⟨fun i => row (split.symm i),?_,?_⟩
  · intro i c hc
    cases hi : split.symm i with
    | inl a => rw [hi] at hc; exact halves p D (Or.inl (A.inside _ _ hc))
    | inr a => rw [hi] at hc; exact halves p D (Or.inr (B.inside _ _ hc))
  · intro i j hn
    have ne : split.symm i≠split.symm j := fun e => hn (split.symm.injective e)
    cases hi : split.symm i <;> cases hj : split.symm j <;> simp only [hi,hj] at ne
    · exact A.apart _ _ (fun e => ne (congrArg Sum.inl e))
    · exact q113 p D (A.inside _) (B.inside _)
    · exact (q113 p D (A.inside _) (B.inside _)).symm
    · exact B.apart _ _ (fun e => ne (congrArg Sum.inr e))

noncomputable def double (hb : 0<b) (bh : b+(z+5)≤h) {p D e : ℕ} {u w : Bool}
    (hp : 0<p) (dist : (D+u.toNat)+(D+w.toNat)+2=3*2^e)
    (A : q150 (frame hb bh) D e (2*p) u) (B : q150 (frame hb bh) D e (2*p+1) w) :
    q150 (frame hb bh) (D+1) (e+1) p w := by
  have dis (i j) := q113 p D (A.inside i) (B.inside j)
  let row (i : Fin (2^(D-e))) : q149 (frame hb bh) (e+1) w :=
    ⟨(A.row i).trees∪(B.row i).trees, (B.row i).c, mem_union_right _ (B.row i).member,
      by rw [card_union_of_disjoint (dis i i),(A.row i).size,(B.row i).size,pow_succ]; omega,
      by
        rw [q15]
        have geom := (q23 hp (A.inside i _ (A.row i).member) (B.inside i _ (B.row i).member) u w).trans dist
        have joined := merge _ (A.row i).forms (B.row i).forms (q90 (dis i i)) (q87 hb bh (Or.inl geom))
        simpa only [show 3*2^(e+1)=3*2^e+3*2^e by rw [pow_succ]; omega] using joined⟩
  have eq : (D+1)-(e+1)=D-e := by omega
  let conv := finCongr (congrArg (2^·) eq)
  refine ⟨fun i => row (conv i),?_,?_⟩
  · intro i c hi
    rcases mem_union.1 hi with hc|hc
    · exact halves p D (Or.inl (A.inside _ _ hc))
    · exact halves p D (Or.inr (B.inside _ _ hc))
  · intro i j hn
    have ne : conv i≠conv j := fun e => hn (conv.injective e)
    exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨A.apart _ _ ne,dis _ _⟩,
      disjoint_union_right.2 ⟨(dis _ _).symm,B.apart _ _ ne⟩⟩
end N16

/- Dyadically aligned blocks of bottom cherries supply disjoint seeds.
When two equal packets merge, their hosts lie in the two halves of the current
block. Its depth is chosen so their q92 equals the moving packet's mass.
At other depths the independent pools in the two halves are simply combined. -/

namespace N16
open OMA.S_mo_370694 N15 N8 N10

def need : ℕ → Bool → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | e+2, w => 3*2^e-w.toNat

lemma q114 (e : ℕ) (w : Bool) : need e w < need (e+1) w := by
  obtain _|_|e := e
  · cases w <;> decide
  · cases w <;> decide
  · have pos : 0<2^e := by positivity
    change 3*2^e-w.toNat<3*2^(e+1)-w.toNat
    rw [pow_succ]; have le : w.toNat≤1 := by cases w <;> decide
    omega

lemma q91 (e : ℕ) (w : Bool) : e≤need e w := by
  induction e with
  | zero => exact Nat.zero_le _
  | succ e ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (q114 e w))

lemma q115 {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (D e p : ℕ) (w : Bool)
    (en : need e w≤D) (lo : 2^(z+4)≤p*2^D) (hi : (p+1)*2^D≤2^(z+5)) :
    Nonempty (q150 (frame hb bh) D e p w) := by
  induction D generalizing e p w with
  | zero =>
    have ee := q91 e w
    have ez : e=0 := by omega
    subst e
    exact q6 hb bh p (by simpa using lo) (by simpa using hi) w
  | succ D ih =>
    have leftEq : (2*p)*2^D=p*2^(D+1) := by rw [pow_succ]; ring
    have rightEq : ((2*p+1)+1)*2^D=(p+1)*2^(D+1) := by rw [pow_succ]; ring
    have low : 2^(z+4)≤(2*p)*2^D := leftEq.symm ▸ lo
    have up : ((2*p+1)+1)*2^D≤2^(z+5) := rightEq.symm ▸ hi
    have mid : (2*p+1)*2^D≤2^(z+5) := (Nat.mul_le_mul_right _ (by omega : 2*p+1≤2*p+1+1)).trans up
    have mid' : 2^(z+4)≤(2*p+1)*2^D := low.trans (Nat.mul_le_mul_right _ (by omega))
    have pp : 0<p := by by_contra! hz; simp [Nat.le_zero.1 hz] at lo
    by_cases smaller : need e w≤D
    · obtain ⟨A⟩ := ih e (2*p) w smaller low mid
      obtain ⟨B⟩ := ih e (2*p+1) w smaller mid' up
      exact ⟨widen ((q91 e w).trans smaller) A B⟩
    · have fixed : D+1=need e w := by omega
      cases e with
      | zero => simp [need] at smaller
      | succ e =>
        cases e with
        | zero =>
          have D0 : D=0 := by simpa [need] using fixed
          obtain ⟨A⟩ := ih 0 (2*p) (!w) (by simp [need]) low mid
          obtain ⟨B⟩ := ih 0 (2*p+1) w (by simp [need]) mid' up
          exact ⟨double hb bh pp (by subst D; cases w <;> decide) A B⟩
        | succ e =>
          have less : need (e+1) w≤D := by have := q114 (e+1) w; omega
          obtain ⟨A⟩ := ih (e+1) (2*p) w less low mid
          obtain ⟨B⟩ := ih (e+1) (2*p+1) w less mid' up
          have length : (D+w.toNat)+(D+w.toNat)+2=3*2^(e+1) := by
            have positive : 0<2^e := by positivity
            cases w <;> simp only [need,Bool.toNat,pow_succ] at fixed ⊢ <;> omega
          exact ⟨double hb bh pp length A B⟩
open OMA.S_mo_370694 N15 N8 N10 Finset

lemma q131 (e : ℕ) (w : Bool) : need e w≤2^e := by
  obtain _|_|e := e
  · cases w <;> decide
  · cases w <;> decide
  · simp only [need,pow_succ]; omega

lemma select {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (e M : ℕ) (w : Fin M → Bool)
    (enough : ∀ f, need e f≤z+3) (cap : 2^e*M≤8*2^z) :
    ∃ s : (i : Fin M) → q149 (frame hb bh) e (w i),
      (∀ i j, i≠j → Disjoint (s i).trees (s j).trees) ∧
      (∀ i c, c∈(s i).trees → depth c=z+4) := by
  have bound : e≤z+3 := (q91 e false).trans (enough false)
  have le : M≤2^(z+3-e) := by
    apply Nat.le_of_mul_le_mul_left (c:=2^e) _ (Nat.two_pow_pos e)
    rw [←pow_add,show e+(z+3-e)=z+3 by omega,pow_add]
    simpa [Nat.mul_comm] using cap
  let index (i : Fin M) : Fin (2^(z+3-e)) := ⟨i.val,i.isLt.trans_le le⟩
  have inj : Function.Injective index := fun i j he => Fin.ext (congrArg (fun a : Fin (2^(z+3-e)) => a.val) he)
  obtain ⟨A⟩ := q115 hb bh (z+3) e 2 false (enough false)
    (by rw [show z+4=z+3+1 by omega,pow_succ]; omega)
    (by rw [show z+5=z+3+2 by omega,pow_add (2:ℕ) (z+3) 2]; omega)
  obtain ⟨B⟩ := q115 hb bh (z+3) e 3 true (enough true)
    (by rw [show z+4=z+3+1 by omega,pow_succ]; omega)
    (by rw [show z+5=z+3+2 by omega,pow_add (2:ℕ) (z+3) 2]; omega)
  let get (v : Bool) (i : Fin M) : q149 (frame hb bh) e v :=
    match v with | false => A.row (index i) | true => B.row (index i)
  have apart (vi vj : Bool) (i j : Fin M) (hn : i≠j) :
      Disjoint (get vi i).trees (get vj j).trees := by
    have ne : index i≠index j := fun he => hn (inj he)
    cases vi <;> cases vj
    · exact A.apart _ _ ne
    · exact q113 1 (z+3) (A.inside _) (B.inside _)
    · exact (q113 1 (z+3) (A.inside _) (B.inside _)).symm
    · exact B.apart _ _ ne
  have bottom (v : Bool) (i : Fin M) (c : q147 z) (hc : c∈(get v i).trees) : depth c=z+4 := by
    cases v
    · exact (A.inside _ _ hc).1
    · exact (B.inside _ _ hc).1
  exact ⟨fun i => get (w i) i,fun i j hn => apart _ _ i j hn,fun i c hc => bottom _ i c hc⟩
end N16

/- After a seed is large enough, its mass exceeds twice the height
of the local template. Successive jumps can then reach a fresh cherry of any
type by choosing the host parity and permuting the copies. The parity recursion
works backward from the required terminal depth. -/
namespace N12
open OMA.S_mo_370694 N15 N8 N7 N10 Finset

def want (i t p : ℕ) : ℕ := match t with
  | 0 => p%2
  | t+1 => (want (i+1) t p + 3*i)%2

lemma q142 (i t p : ℕ) : want i t p<2 := by cases t <;> exact Nat.mod_lt _ (by decide)

def q132 (d p : ℕ) : Bool := decide (d%2≠p%2)

lemma q116 (d p : ℕ) : (d+(q132 d p).toNat)%2=p%2 := by
  by_cases he : d%2=p%2 <;> simp [q132,he] <;> omega

lemma extend {h b z m : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) {S : Finset (q147 z)}
    {i : T z} (start : q146 (frame hb bh) (places S) i (3*m))
    (c : q147 z) (w : Bool) (new : c∉S)
    (low : 2*(z+5)+2≤3*m) (high : 3*m≤b+(z+5)) (deep : 3<b+z)
    (par : i.val.log2%2=((head c w).val.log2+3*m)%2) :
    q146 (frame hb bh) (places (S∪{c})) (head c w) (3*(m+1)) := by
  have a := (q19 i).2
  have j := (q19 (head c w)).2
  have route : q144 b i.val (head c w).val (3*m) := by
    unfold q144
    exact ⟨by omega,by omega,by omega⟩
  have one : q146 (frame hb bh) (places {c}) (head c w) 3 := by simpa [places] using three hb bh c w
  rw [q15]
  convert merge _ start one (q90 (by simpa using new)) (q87 hb bh (Or.inr route)) using 1 <;> omega

lemma build {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (deep : 3<b+z)
    (rest : List (q147 z)) (terminal : q147 z) (w : Bool) (m : ℕ) (S : Finset (q147 z)) (i : T z)
    (nodup : rest.Nodup) (fresh : ∀ c∈rest, c∉S) (term : terminal∉S) (unused : terminal∉rest)
    (start : q146 (frame hb bh) (places S) i (3*m)) (low : 2*(z+5)+2≤3*m)
    (high : 3*(m+rest.length+1)≤b+(z+5))
    (par : i.val.log2%2=want m (rest.length+1) (head terminal w).val.log2) :
    q146 (frame hb bh) (places (S∪rest.toFinset∪{terminal})) (head terminal w) (3*(m+rest.length+1)) := by
  induction rest generalizing m S i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.toFinset_nil,union_empty] at *
    exact extend hb bh start terminal w term low (by omega) deep (by simp only [want] at par; omega)
  | cons c cs ih =>
    have nol := List.nodup_cons.1 nodup
    have nc := fresh c (by simp)
    have nt : terminal≠c := by intro e; exact unused (by simp [e])
    let p := want (m+1) (cs.length+1) (head terminal w).val.log2
    let v := q132 (depth c) p
    have ep : (head c v).val.log2%2=p := by
      rw [q86,q116,Nat.mod_eq_of_lt (q142 ..)]
    have parity : i.val.log2%2=((head c v).val.log2+3*m)%2 := by
      change i.val.log2%2=(p+3*m)%2 at par
      omega
    have move := extend hb bh start c v nc low (by simp only [List.length_cons] at high; omega) deep parity
    have endrun := ih (m+1) (S∪{c}) (head c v) nol.2 (by
      intro a ha
      have hs := fresh a (List.mem_cons_of_mem _ ha)
      have ne : a≠c := fun e => nol.1 (e ▸ ha)
      simp [hs,ne]) (by simp [term,nt]) (fun he => unused (List.mem_cons_of_mem _ he)) move
      (by omega) (by simp only [List.length_cons] at high; omega) ep
    have sets : S∪(c::cs).toFinset∪{terminal} = (S∪{c})∪cs.toFinset∪{terminal} := by
      ext a; simp <;> tauto
    simpa only [sets,List.length_cons,show m+(cs.length+1)+1=m+1+cs.length+1 by omega] using endrun
end N12

namespace N8
open N15 Finset

def q117 {z : ℕ} (d : ℕ) (B : Finset (q147 z)) :=
  (univ.filter (fun c : q147 z => depth c=d ∨ depth c+1=d)) \ B

lemma room {z d : ℕ} (B : Finset (q147 z)) (bot : ∀ c∈B, depth c=z+4)
    (small : B.card≤8*2^z) (lo : z≤d) (hi : d≤z+5) : 2^z≤(q117 d B).card := by
  classical
  have tier (e : ℕ) (f : Fin (2^e) ↪ q147 z) (he : ∀ a,depth (f a)=e)
      (atD : e=d ∨ e+1=d) :
      let A := univ.map f
      A \ B ⊆ q117 d B := by
    dsimp only
    intro c hc
    obtain ⟨ha,hn⟩ := mem_sdiff.1 hc
    obtain ⟨i,_,rfl⟩ := mem_map.1 ha
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _,by simpa [he] using atD⟩,hn⟩
  have freeTier (e : ℕ) (f : Fin (2^e) ↪ q147 z) (he : ∀ a,depth (f a)=e)
      (atD : e=d ∨ e+1=d) (ne : e≠z+4) : 2^e≤(q117 d B).card := by
    have dis : Disjoint (univ.map f) B := by
      apply disjoint_left.2
      intro a h1 h2; obtain ⟨i,_,rfl⟩ := mem_map.1 h1
      exact ne ((he i).symm.trans (bot _ h2))
    have le := card_le_card (tier e f he atD)
    simpa [sdiff_eq_self_of_disjoint dis] using le
  by_cases hb : z+4≤d
  · let f : Fin (2^(z+4)) ↪ q147 z := ⟨Sum.inl,Sum.inl_injective⟩
    have lower := card_le_card (tier (z+4) f (fun _ => rfl) (by omega))
    have count := le_card_sdiff B (univ.map f)
    have eq : (univ.map f).card=2^z*16 := by simp [pow_add]
    rw [eq] at count
    omega
  by_cases hm : z+2≤d
  · let f : Fin (2^(z+2)) ↪ q147 z := ⟨fun a => Sum.inr (Sum.inl a),Sum.inr_injective.comp Sum.inl_injective⟩
    have lower := freeTier (z+2) f (fun _ => rfl) (by omega) (by omega)
    rw [pow_add] at lower; omega
  · let f : Fin (2^z) ↪ q147 z := ⟨fun a => Sum.inr (Sum.inr a),Sum.inr_injective.comp Sum.inr_injective⟩
    exact freeTier z f (fun _ => rfl) (by omega) (by omega)
end N8

namespace N7
open OMA.S_mo_370694 N10 Finset
variable {h : ℕ} {G T I : Type} [Fintype G] [DecidableEq T] [DecidableEq I]

def q133 (b : Option T → ℕ) (S : Finset T) (mass : ℕ) : Option T → ℕ
  | none => b none+mass
  | some i => if i∈S then 0 else b (some i)

lemma q134 (F : q143 h G T) (base : Vertex h → ℕ) (hr : 0<base F.root)
    (b : Option T → ℕ) (S : I → Finset T) (t : I → T) (n : I → ℕ)
    (forms : ∀ i, q146 F (S i) (t i) (n i)) (apart : ∀ i j, i≠j → Disjoint (S i) (S j))
    (lengths : ∀ i g, (binaryTree h).dist (F.site (g,t i)) F.root=n i)
    (one : ∀ i v, v∈S i → b (some v)=1) (is : Finset I) :
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (q133 b (is.biUnion S) (∑ i∈is,n i))) := by
  induction is using Finset.induction_on with
  | empty =>
    have e : q133 b ∅ 0=b := by funext a; cases a <;> simp [q133]
    simpa [e] using (Relation.ReflTransGen.refl : Relation.ReflTransGen (Move h) (paint F base b) (paint F base b))
  | insert i is hi ih =>
    let U := is.biUnion S
    let m := ∑ j∈is,n j
    let c := q133 b U m
    have free : Disjoint (S i) U := by
      apply disjoint_left.2
      intro a ha he
      obtain ⟨j,hj,ha'⟩ := mem_biUnion.1 he
      exact disjoint_left.1 (apart i j (by rintro rfl; contradiction)) ha ha'
    obtain ⟨ht,hp,make⟩ := forms i
    have build := make base c (by
      intro a ha
      have ex : a∉U := fun he => disjoint_left.1 free ha he
      simp [c,q133,ex,one i a ha])
    let d := joined c (S i) (t i) (n i)
    have pile : d (some (t i))=n i := by simp [d,joined,ht]
    have drop := q138 F base d (t i) (by omega) hr (fun g => (lengths i g).trans pile.symm)
    have e : update d (t i) none=q133 b ((insert i is).biUnion S) (∑ j∈insert i is,n j) := by
      funext a
      cases a with
      | none => simp [update,d,c,joined,q133,ht,m,sum_insert hi,pile,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
      | some a =>
        by_cases et : a=t i
        · subst a; simp [update,q133,ht]
        by_cases us : a∈S i <;> by_cases uu : a∈U <;>
          simp [update,d,c,joined,q133,et,us,U] at *
    rw [e] at drop
    exact (ih.trans build).trans drop
end N7


namespace N2
open Finset
variable {C I : Type} [DecidableEq C] [DecidableEq I] [Fintype C] [Fintype I]

lemma q2 (n : ℕ) (sets : Fin n → Finset C) (enough : ∀ i, n≤(sets i).card) :
    ∃ f : Fin n → C, Function.Injective f ∧ ∀ i, f i∈sets i := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have ht := enough 0
    obtain ⟨c,hc⟩ := card_pos.1 (show 0<(sets 0).card by omega)
    let rest (i : Fin n) := (sets i.succ).erase c
    obtain ⟨g,inj,mem⟩ := ih rest (by
      intro i
      have he := enough i.succ
      by_cases hv : c∈sets i.succ
      · simp only [rest,card_erase_of_mem hv]; omega
      · simpa [rest,erase_eq_of_notMem hv] using le_trans (Nat.le_succ _) he)
    refine ⟨Fin.cons c g,?_,?_⟩
    · refine Fin.cons_injective_of_injective ?_ inj
      rintro ⟨a,ha⟩
      exact (mem_erase.1 (mem a)).1 ha
    · intro i; exact Fin.cases (by simpa using hc) (fun j => by simpa using (mem_erase.1 (mem j)).2) i

lemma divide (used : I → Finset C) (n : I → ℕ) (apart : ∀ i j, i≠j → Disjoint (used i) (used j))
    (amount : (∑ i,((used i).card+n i)) = Fintype.card C) :
    ∃ rest : I → List C,
      (∀ i, (rest i).Nodup ∧ (rest i).length=n i) ∧
      (∀ i j c, c∈rest i → c∉used j) ∧
      (∀ i j, i≠j → Disjoint (rest i).toFinset (rest j).toFinset) ∧
      (∀ c, ∃ i, c∈used i ∨ c∈rest i) := by
  classical
  let U := univ.biUnion used
  let free := univ \ U
  have size : U.card=∑ i,(used i).card := card_biUnion (fun _ _ _ _ ne => apart _ _ ne)
  have eqc : Fintype.card (Σ i, Fin (n i)) = Fintype.card (↥free) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe]
    change _=(univ \ U).card
    rw [card_sdiff_of_subset (subset_univ U),card_univ,size]
    rw [Finset.sum_add_distrib] at amount; omega
  let bij := Fintype.equivOfCardEq eqc
  let get (i : I) (j : Fin (n i)) : C := (bij ⟨i,j⟩).val
  let rest (i : I) := List.ofFn (get i)
  have unique {i j : I} {a : Fin (n i)} {b : Fin (n j)} (he : get i a=get j b) :
      (⟨i,a⟩ : Σ i, Fin (n i))=⟨j,b⟩ := bij.injective (Subtype.ext he)
  refine ⟨rest,?_,?_,?_,?_⟩
  · intro i
    refine ⟨List.nodup_ofFn_ofInjective (fun a b he => ?_),List.length_ofFn⟩
    exact eq_of_heq (Sigma.mk.inj (unique he)).2
  · intro i j c hc hj
    obtain ⟨a,rfl⟩ := List.mem_ofFn.1 hc
    have h0 := (bij ⟨i,a⟩).property
    exact (mem_sdiff.1 h0).2 (mem_biUnion.2 ⟨j,mem_univ _,hj⟩)
  · intro i j ne
    apply disjoint_left.2
    intro c hi hj
    obtain ⟨a,ha⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 hi)
    obtain ⟨b,hb⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 hj)
    exact ne (congrArg Sigma.fst (unique (ha.trans hb.symm)))
  · intro c
    by_cases yes : c∈U
    · obtain ⟨i,_,hi⟩ := mem_biUnion.1 yes
      exact ⟨i,Or.inl hi⟩
    · let v : ↥free := ⟨c,mem_sdiff.2 ⟨mem_univ _,yes⟩⟩
      obtain ⟨⟨i,j⟩,hj⟩ := bij.surjective v
      exact ⟨i,Or.inr (List.mem_ofFn.2 ⟨j,congrArg Subtype.val hj⟩)⟩
end N2

/- Choose disjoint seeds, reserve a fresh terminal at each required
depth, and distribute every remaining cherry among the intermediate positions.
Each chain of k cherries finishes at depth 3k with mass 3k and jumps to the
global root. Together the chains exhaust the six bottom levels. -/
namespace N13
open OMA.S_mo_370694 N15 N7 N10 N8 N16 N12 N2 Finset

lemma strip {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (deep : 3<b+z)
    (e M : ℕ) (k : Fin M → ℕ) (enough : ∀ f, need e f≤z+3) (cap : 2^e*M≤8*2^z)
    (num : M≤2^z) (seedLow : 2*(z+5)+2≤3*2^e) (growth : ∀ i, 2^e<k i)
    (terminalRange : ∀ i, b+z≤3*k i ∧ 3*k i≤b+(z+5)) (count : ∑ i,k i=21*2^z) :
    Relation.ReflTransGen (Move h) (core h (b+(z+5))) (core h (b+z-1)) := by
  classical
  let s := 2^e
  let F := frame (z:=z) hb bh
  let d (i : Fin M) := 3*k i-b
  let w (i : Fin M) := q132 (z+4) (want s (k i-s) (d i))
  obtain ⟨seed,sep,bot⟩ := select hb bh e M w enough cap
  let A (i : Fin M) := (seed i).trees
  let B := univ.biUnion A
  have bmem {c : q147 z} (hc : c∈B) : depth c=z+4 := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.1 hc
    exact bot i c hi
  have bsize : B.card=s*M := by
    have eq := card_biUnion (s:=univ) (t:=A) (fun _ _ _ _ ne => sep _ _ ne)
    simpa [B,A,(fun i => (seed i).size),s,Nat.mul_comm] using eq
  have room' (i : Fin M) : M≤(q117 (d i) B).card := by
    have depthR := terminalRange i
    exact num.trans (room B (fun _ hc => bmem hc) (by simpa only [bsize,s] using cap)
      (by dsimp [d]; omega) (by dsimp [d]; omega))
  obtain ⟨t,inj,allowed⟩ := q2 M (fun i => q117 (d i) B) room'
  have out (i j : Fin M) : t i∉A j := by
    intro hv
    exact (mem_sdiff.1 (allowed i)).2 (mem_biUnion.2 ⟨j,mem_univ _,hv⟩)
  let tw (i : Fin M) := q132 (depth (t i)) (d i)
  have level (i : Fin M) : (head (t i) (tw i)).val.log2=d i := by
    have ht := (mem_filter.1 (mem_sdiff.1 (allowed i)).1).2
    rw [q86]
    rcases ht with he|he
    · simp [tw,q132,he]
    · have ne : depth (t i)%2 ≠ d i%2 := by omega
      simp [tw,q132,ne,he]
  let used (i : Fin M) := A i∪{t i}
  let n (i : Fin M) := k i-s-1
  have uSize (i) : (used i).card=s+1 := by
    change (A i ∪ {t i}).card=s+1
    rw [card_union_of_disjoint (by simpa using out i i),card_singleton]; exact congrArg (·+1) (seed i).size
  have uSep (i j) (ne : i≠j) : Disjoint (used i) (used j) := by
    have tne : t i≠t j := fun h => ne (inj h)
    exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨sep _ _ ne,by simpa using out j i⟩,
      disjoint_union_right.2 ⟨by simpa using out i j,by simpa using tne⟩⟩
  have total : (∑ i, ((used i).card+n i))=Fintype.card (q147 z) := by
    calc
      _ = ∑ i,k i := by
        apply sum_congr rfl; intro i _
        have hi := growth i
        rw [uSize]; dsimp [n,s]; omega
      _ = 21*2^z := count
      _ = _ := by simp [Fintype.card_sum,q147,pow_add] <;> ring
  obtain ⟨cs,csSize,csFree,csSep,coverage⟩ := divide used n uSep total
  let subset (i : Fin M) := A i∪(cs i).toFinset∪{t i}
  have member (i : Fin M) (c : q147 z) : c∈subset i ↔ c∈used i ∨ c∈cs i := by
    simp [subset,used] <;> tauto
  have chains (i : Fin M) : q146 F (places (subset i)) (head (t i) (tw i)) (3*k i) := by
    have bigger := growth i
    change s<k i at bigger
    have len : s+(cs i).length+1=k i := by rw [(csSize i).2]; dsimp [n]; omega
    have ini : (head (seed i).c (w i)).val.log2%2=want s ((cs i).length+1) (head (t i) (tw i)).val.log2 := by
      rw [q86,bot i _ (seed i).member,level,show (cs i).length+1=k i-s by omega]
      exact (q116 _ _).trans (Nat.mod_eq_of_lt (q142 ..))
    have run := build hb bh deep (cs i) (t i) (tw i) s (A i) _ (csSize i).1
      (fun c hc ha => csFree i i c hc (mem_union_left _ ha)) (out i i)
      (fun hc => csFree i i _ hc (mem_union_right _ (mem_singleton_self _)))
      (seed i).forms seedLow (by rw [len]; exact (terminalRange i).2) ini
    simpa only [len] using run
  have dis (i j : Fin M) (ne : i≠j) : Disjoint (places (subset i)) (places (subset j)) := by
    apply q90
    apply disjoint_left.2
    intro c ha hb'
    rcases (member i c).1 ha with a|a <;> rcases (member j c).1 hb' with b'|b'
    · exact disjoint_left.1 (uSep i j ne) a b'
    · exact csFree _ _ _ b' a
    · exact csFree _ _ _ a b'
    · exact disjoint_left.1 (csSep i j ne) (List.mem_toFinset.2 a) (List.mem_toFinset.2 b')
  have all (v : T z) : v∈univ.biUnion (fun i => places (subset i)) := by
    obtain ⟨c,hc⟩ := covers v
    obtain ⟨i,hi⟩ := coverage c
    exact mem_biUnion.2 ⟨i,mem_univ _,mem_biUnion.2 ⟨c,(member i c).2 hi,hc⟩⟩
  let base := core h (b+(z+5))
  let h0 : Option (T z) → ℕ := view (N11.start (z+5))
  have initialOne (v : T z) : h0 (some v)=1 := by
    change (N11.start (z+5)).read v.val=1
    simp [N11.start,N11.q98 _ _ _ _ _ (Nat.two_pow_pos _) v.property.2,(q19 v).1.ne',N11.Table.read]
  have run := q134 F base (by simp [base,F,frame,core,root]) h0 _ _ _ chains dis (by
    intro i g
    change (binaryTree h).dist (point bh g (head (t i) (tw i))) (root h) = 3*k i
    rw [q21,level]
    have l := (terminalRange i).1
    dsimp [d]; omega) (fun _ v _ => initialOne v) univ
  let h1 := 2^(z+5+1)-2^z
  let tab := N11.Table.putAux (z+5+1) (.uniform 0) 0 h1
  have readTab (a : ℕ) (ha : a<2^(z+5+1)) :
      tab.read a=if a=0 then h1 else 0 := by
    simp only [tab,N11.q98 _ _ _ _ _ (Nat.two_pow_pos _) ha,N11.Table.read]
  have finalTab : N11.q100 z (z+5) tab=true := by
    simp only [N11.q100,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
    refine ⟨by simp [readTab 0 (Nat.two_pow_pos _),h1],?_⟩
    intro j hj
    have hp : 0<2^z := by positivity
    rw [readTab _ (by omega),if_neg (by omega)]
  have eq : q133 h0 (univ.biUnion fun i => places (subset i)) (∑ i : Fin M,3*k i)=view tab := by
    funext u
    cases u with
    | none =>
      have sum : (∑ i,3*k i)=3*(21*2^z) := by rw [←Finset.mul_sum,count]
      change (N11.start (z+5)).read 0 + _ = tab.read 0
      rw [readTab 0 (Nat.two_pow_pos _),if_pos rfl,sum]
      simp [N11.start,N11.q98 _ _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),h1,pow_add]
      omega
    | some v =>
      change (if v∈_ then 0 else _) = tab.read v.val
      rw [if_pos (all v),readTab _ v.property.2,if_neg (q19 v).1.ne']
  rw [eq] at run
  exact (q31 (z:=z) hb bh) ▸ (q130 hb bh (by omega : z≤z+5) tab finalTab) ▸ run
end N13

/- For large height t, let q be the integer part of t/3. The
terminal depths 3q and 3(q-1) lie in the bottom six levels. Choose a power-of-two
seed size and split all cherries into chains of q or q-1, subject to the supply
of seeds and terminals. -/

-- Reduction of the root-gathering problem to a bounded core and a six-level strip.
-- Credit: @Chihiro-g
namespace N0

open OMA.S_mo_370694



/-- Exponential supply of available bottom cherries in the large-height regime. -/
lemma q3 (s : ℕ) (hs : 32 ≤ s) : (64*s)^2 ≤ 2^(s-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction n with
  | zero => decide
  | succ n ih =>
    have he : 32+(n+1)-2 = (32+n-2)+1 := by omega
    rw [he, pow_succ]
    calc
      (64*(32+(n+1)))^2 ≤ 2*(64*(32+n))^2 := by nlinarith [Nat.zero_le (n^2)]
      _ ≤ _ := by omega

/-- Split U cherries into chains with q and q-1 cherries. -/
lemma q16 {q U : ℕ} (hq : 2 ≤ q) (hb : q*q ≤ U) :
    ∃ x y : ℕ, q*x + (q-1)*y = U ∧ (q-1)*(x+y) ≤ U := by
  have hd := Nat.div_add_mod U q
  have he : q - 1 + 1 = q := by omega
  have h0 : q ≤ U/q := (Nat.le_div_iff_mul_le (by omega)).2 hb
  by_cases hh : U%q = 0
  · refine ⟨U/q,0,?_,?_⟩
    · simpa [hh] using hd
    · simp only [Nat.add_zero, hh] at *
      nlinarith [Nat.mul_le_mul_right (U/q) (Nat.sub_le q 1)]
  · have hm := Nat.mod_lt U (by omega : 0 < q)
    let y := q-U%q
    have hy : y + U%q = q := by dsimp [y]; omega
    let x := U/q+1-y
    have hx : x+y = U/q+1 := by dsimp [x]; omega
    have mul := congrArg (fun m : ℕ => q*m) hx
    have submul := congrArg (fun m : ℕ => m*y) he
    have eq : q*x+(q-1)*y = U := by nlinarith
    refine ⟨x,y,eq,?_⟩
    nlinarith [Nat.mul_le_mul_right x (Nat.sub_le q 1)]

/-- Per-copy capacities for the six-level strip. One cherry has three frogs.
The two terminal depths are 3q and 3q-3, and a seed contains s cherries. -/
lemma q24 (h : ℕ) (hh : 129 ≤ h) :
    ∃ e x y : ℕ, let s := 2^e; let L := s+3; let A := 2^(L-5); let q := h/3
      16 ≤ s ∧ L < h ∧ 2*L+2 ≤ 3*s ∧ s < q-1 ∧
      q*x+(q-1)*y = 21*A ∧ x+y ≤ A ∧ s*(x+y) ≤ 8*A := by
  have finish (s : ℕ) (hcap : 21*s ≤ 8*(h/3-1))
      (hbig : h/3*(h/3) ≤ 21*2^(s-2)) :
      ∃ x y : ℕ, h/3*x+(h/3-1)*y=21*2^(s-2) ∧ x+y ≤ 2^(s-2) ∧
        s*(x+y) ≤ 8*2^(s-2) := by
    obtain ⟨x,y,hxy,hm⟩ := q16 (q := h/3) (by omega) hbig
    have a := Nat.mul_le_mul_right (x+y) (by omega : 21 ≤ h/3-1)
    have b := Nat.mul_le_mul_right (x+y) hcap
    refine ⟨x,y,hxy,by nlinarith,?_⟩
    nlinarith [Nat.mul_le_mul_left 8 hm]
  by_cases small : h < 1024
  · have hq : h/3 ≤ 341 := by omega
    have hc : 21*16 ≤ 8*(h/3-1) := by omega
    have hb : h/3*(h/3) ≤ 21*2^(16-2) :=
      (Nat.mul_le_mul hq hq).trans (by decide)
    obtain ⟨x,y,hxy,h1,h2⟩ := finish 16 hc hb
    exact ⟨4,x,y,by decide,by omega,by decide,by omega,hxy,h1,h2⟩
  · let e := Nat.log 2 (h/32)
    let s := 2^e
    have lo : s ≤ h/32 := Nat.pow_log_le_self 2 (by omega)
    have hi : h/32 < 2*s := by
      simpa [s,e,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (b:=2) (by decide) (h/32)
    have hs : 32 ≤ s := by
      have he : 5 ≤ e := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega)
      exact Nat.pow_le_pow_right (by decide : 0 < 2) he
    have sq := q3 s hs
    have hq : h/3 ≤ 64*s := by omega
    have hc : 21*s ≤ 8*(h/3-1) := by omega
    have hb : h/3*(h/3) ≤ 21*2^(s-2) := by
      have a := Nat.mul_le_mul hq hq
      nlinarith
    obtain ⟨x,y,hxy,h1,h2⟩ := finish s hc hb
    refine ⟨e,x,y,?_⟩
    change 16 ≤ s ∧ s+3 < h ∧ 2*(s+3)+2 ≤ 3*s ∧ s < h/3-1 ∧
      h/3*x+(h/3-1)*y = 21*2^(s+3-5) ∧ x+y ≤ 2^(s+3-5) ∧ s*(x+y) ≤ 8*2^(s+3-5)
    rw [show s+3-5=s-2 by omega]
    exact ⟨by omega, by omega, by omega, by omega, hxy, h1, h2⟩


end N0

namespace N13
open OMA.S_mo_370694 N15 N16 Finset

lemma q118 {h t e z x y : ℕ} (th : t≤h) (ht : z+5<t) (deep : 9≤t)
    (need : ∀ f, N16.need e f≤z+3) (lower : 2*(z+5)+2≤3*2^e)
    (growth : 2^e<t/3-1) (count : t/3*x+(t/3-1)*y=21*2^z)
    (num : x+y≤2^z) (cap : 2^e*(x+y)≤8*2^z) :
    Relation.ReflTransGen (Move h) (core h t) (core h (t-6)) := by
  let b := t-(z+5)
  have fit : b+(z+5)=t := by dsimp [b]; omega
  let len : Fin x ⊕ Fin y → ℕ := Sum.elim (fun _ => t/3) (fun _ => t/3-1)
  let k (i : Fin (x+y)) := len (finSumFinEquiv.symm i)
  have kg (i) : 2^e<k i := by
    dsimp only [k]
    cases finSumFinEquiv.symm i <;> dsimp [len] <;> omega
  have rng (i) : b+z≤3*k i ∧ 3*k i≤b+(z+5) := by
    dsimp only [k]
    cases finSumFinEquiv.symm i <;> dsimp [len] <;> omega
  have tot : (∑ i,k i)=21*2^z := by
    calc
      _ = ∑ i : Fin x ⊕ Fin y, len i := Equiv.sum_comp finSumFinEquiv.symm len
      _ = _ := by simpa [Fintype.sum_sum_type,len,Nat.mul_comm] using count
  have run := strip (show 0<b by omega) (show b+(z+5)≤h by omega) (by omega) e (x+y) k need cap num lower kg rng tot
  simpa only [fit,show b+z-1=t-6 by omega] using run

lemma uniform {h t : ℕ} (th : t≤h) (ht : 129≤t) :
    Relation.ReflTransGen (Move h) (core h t) (core h (t-6)) := by
  obtain ⟨e,x,y,params⟩ := N0.q24 t ht
  dsimp only at params
  obtain ⟨large,fit,low,grow,cnt,num,cap⟩ := params
  let z := 2^e+3-5
  have zz : z+5=2^e+3 := by dsimp [z]; omega
  exact q118 (z:=z) th (by omega) (by omega) (fun f => (q131 e f).trans (by dsimp [z]; omega))
    (by omega) grow cnt num cap
end N13

/- For heights 63 through 128, the same construction uses the
explicit q24 below. Each line checks the size and capacity inequalities. -/
namespace N13
open OMA.S_mo_370694 N15
set_option maxHeartbeats 8000000 in
lemma middle {h t : ℕ} (th : t≤h) (lo : 63≤t) (hi : t≤128) :
    Relation.ReflTransGen (Move h) (core h t) (core h (t-6)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lo
  have bound : n≤65 := by omega
  interval_cases n
  · apply q118 (e:=2) (z:=0) (x:=1) (y:=0) th <;> decide
  · apply q118 (e:=2) (z:=0) (x:=1) (y:=0) th <;> decide
  · apply q118 (e:=2) (z:=0) (x:=1) (y:=0) th <;> decide
  · apply q118 (e:=2) (z:=0) (x:=0) (y:=1) th <;> decide
  · apply q118 (e:=2) (z:=0) (x:=0) (y:=1) th <;> decide
  · apply q118 (e:=2) (z:=0) (x:=0) (y:=1) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=6) (y:=9) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=6) (y:=9) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=6) (y:=9) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=7) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=7) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=7) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=0) (y:=7) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=0) (y:=7) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=0) (y:=7) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=11) (y:=2) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=11) (y:=2) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=11) (y:=2) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=22) (y:=3) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=22) (y:=3) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=22) (y:=3) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=6) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=6) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=6) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=0) (y:=6) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=0) (y:=6) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=0) (y:=6) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=5) (y:=18) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=5) (y:=18) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=5) (y:=18) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=6) (y:=5) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=6) (y:=5) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=6) (y:=5) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=21) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=21) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=21) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=0) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=0) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=0) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=3) (y:=2) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=3) (y:=2) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=3) (y:=2) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=18) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=18) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=18) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=7) (y:=12) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=7) (y:=12) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=7) (y:=12) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=12) (y:=25) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=12) (y:=25) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=12) (y:=25) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=3) (y:=6) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=3) (y:=6) th <;> decide
  · apply q118 (e:=3) (z:=4) (x:=3) (y:=6) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=14) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=14) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=14) (y:=21) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=9) (y:=8) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=9) (y:=8) th <;> decide
  · apply q118 (e:=3) (z:=5) (x:=9) (y:=8) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=24) (y:=9) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=24) (y:=9) th <;> decide
  · apply q118 (e:=3) (z:=6) (x:=24) (y:=9) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=4) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=4) (y:=0) th <;> decide
  · apply q118 (e:=3) (z:=3) (x:=4) (y:=0) th <;> decide
end N13

open OMA.S_mo_370694

theorem OMA.solution : type_of% @OMA.S_mo_370694.main := by
  intro h ne
  have win (k : ℕ) (kh : k≤h) (nk : k≠2) :
      Relation.ReflTransGen (Move h) (N15.core h k) (fun v => if v.val=0 then 2^(h+1)-1 else 0) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases low : k≤62
      · exact N6.q85 h k kh low nk
      have run : Relation.ReflTransGen (Move h) (N15.core h k) (N15.core h (k-6)) := by
        by_cases mid : k≤128
        · exact N13.middle kh (by omega) mid
        · exact N13.uniform kh (by omega)
      exact run.trans (ih (k-6) (by omega) (by omega) (by omega))
  have initial : N15.core h h=fun _ => 1 := by
    funext v
    have hv := v.isLt
    change v.val<2^(h+1)-1 at hv
    simp [N15.core,show v.val+1<2^(h+1) by omega]
  simpa only [initial] using win h (le_refl _) ne
