import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

/-!
# The small-side triangle and the two marked twos

A vertex missing all triangles would cut out a separate component.
We can therefore construct the leaf at a convenient contact and
then restore the required marks. For a pair of twos, use a digon
with a loop to leave enough residual charge at a triangular face.

The gluing and certificate lemmas are by gp4 and gp11, based on
xa1's marked formulation.
-/
namespace Contact
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

theorem singleEntry {α : Type} (a b : α → ℕ) (L : List α) (u : α) (h : u ∈ L)
    (p : 0 < b u) (k : (L.map b).sum ≤ 1) :
    (L.map b).sum = 1 ∧ (L.map fun i => a i * b i).sum = a u := by
  induction L with
  | nil => simp at h
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons] at k ⊢
    rcases List.mem_cons.mp h with rfl|h
    · have z : (L.map b).sum = 0 := by omega
      have z' : (L.map fun i => a i * b i).sum = 0 := by
        clear ih k h
        induction L with
        | nil => rfl
        | cons j L ih =>
          simp only [List.map_cons,List.sum_cons] at z ⊢
          rw [show b j = 0 by omega,ih (by omega)]
          simp
      rw [show b u = 1 by omega,z,z']
      simp
    · obtain ⟨s,e⟩ := ih h (by omega)
      rw [show b i = 0 by omega,s,e]
      simp

theorem smallEntry {α : Type} (a b : α → ℕ) (L : List α) (u v : α) (hu : u ∈ L) (hv : v ∈ L)
    (pu : 0 < b u) (pv : 0 < b v) (eu : a u = 1) (ev : a v = 0)
    (k : (L.map b).sum ≤ 2) :
    (L.map b).sum = 2 ∧ (L.map fun i => a i * b i).sum = 1 := by
  induction L with
  | nil => simp at hu
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons] at k ⊢
    rcases List.mem_cons.mp hu with h|hu2
    · subst i
      have l := (List.mem_cons.mp hv).resolve_left (by intro h; rw [h] at ev; omega)
      obtain ⟨s,e⟩ := singleEntry a b L v l pv (by omega)
      rw [show b u = 1 by omega,s,e,eu,ev]
      decide
    rcases List.mem_cons.mp hv with h|hv2
    · subst i
      obtain ⟨s,e⟩ := singleEntry a b L u hu2 pu (by omega)
      rw [show b v = 1 by omega,s,e,eu,ev]
      decide
    obtain ⟨s,e⟩ := ih hu2 hv2 (by omega)
    rw [show b i = 0 by omega,s,e]
    simp

theorem occur {α : Type} {a : α → ℕ} {L : List α} (h : 0 < (L.map a).sum) :
    ∃ r ∈ L, 0 < a r := by
  induction L with
  | nil => simp at h
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons] at h
    by_cases p : 0 < a i
    · exact ⟨i,List.mem_cons_self,p⟩
    obtain ⟨r,hr,t⟩ := ih (by omega)
    exact ⟨r,List.mem_cons_of_mem _ hr,t⟩

section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)

include hw hW in
theorem reach {V F : Type} [DecidableEq V] [DecidableEq F]
    (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (f : F)
    (w : W L C) (hi : 0 < (L.map fun r => wt r.1 i).sum)
    (hf : (L.map fun r => wt r.2 f).sum = 3)
    (lo : ∀ j, (L.map fun r => wt r.2 j).sum ≤ 3) :
    ∃ j, (L.map fun r => wt r.2 j).sum = 3 ∧ C i j := by
  classical
  by_contra hn
  obtain ⟨par,inc,_,_,conn⟩ := (hW _ _).mp w
  let D : V → F → Prop := fun v j => v=i ∨
    ∃ r ∈ L, (∃ b, r.1 b = v) ∧ (∃ b, r.1 b = i) ∧ ∃ c, r.2 c = j
  have p {A : Type} [DecidableEq A] (u : Bool → A) (b : Bool) : 0 < wt u (u b) := by
    rw [hw]
    cases b <;> simp
  have go (s) (hs : s ∈ L) (b c) : D (s.1 b) (s.2 c) ↔ ∃ t, s.1 t = i := by
    constructor
    · rintro (e|⟨r,hr,⟨u,hu⟩,⟨v,hv⟩,t,ht⟩)
      · exact ⟨b,e⟩
      by_contra h
      have nv : r.1 u ≠ i := by rw [hu]; exact fun e => h ⟨b,e⟩
      have one : wt r.1 i = 1 := by
        rw [hw]
        cases u <;> cases v <;> first | contradiction | simp [nv,hv]
      have zero : wt s.1 i = 0 := by
        rw [hw,if_neg (show s.1 false ≠ i from fun e => h ⟨_,e⟩),
          if_neg (show s.1 true ≠ i from fun e => h ⟨_,e⟩)]
      have l := lo (s.2 c)
      have k : (L.map fun a => wt a.2 (s.2 c)).sum ≠ 3 := by
        intro e
        exact hn ⟨_,e,hv ▸ ht ▸ inc r hr v t⟩
      have e := (smallEntry (fun a => wt a.1 i) (fun a => wt a.2 (s.2 c)) L r s hr hs
        (by rw [← ht]; exact p _ t) (p _ c) one zero (by omega)).2
      obtain ⟨n,d⟩ := par i (s.2 c)
      omega
    · rintro ⟨t,e⟩
      exact Or.inr ⟨s,hs,⟨b,rfl⟩,⟨t,e⟩,c,rfl⟩
  obtain ⟨r,hr,pr⟩ := occur hi
  obtain ⟨s,hs,ps⟩ := occur (show 0 < (L.map fun r => wt r.2 f).sum by omega)
  have u : ∃ b, r.1 b = i := by
    rw [hw] at pr
    split at pr <;> split at pr <;> first | exact ⟨false,by assumption⟩ | exact ⟨true,by assumption⟩ | omega
  have v : ∃ c, s.2 c = f := by
    rw [hw] at ps
    split at ps <;> split at ps <;> first | exact ⟨false,by assumption⟩ | exact ⟨true,by assumption⟩ | omega
  obtain ⟨c,rfl⟩ := v
  have z := conn (fun a j => decide (D a j))
    (fun a ha b c => by simp only [go a ha]) _ _ _ _ (inc r hr false false) (inc s hs false c)
  have same : D (s.1 false) (s.2 c) := of_decide_eq_true (z.symm.trans (decide_eq_true ((go r hr false false).mpr u)))
  obtain ⟨b,e⟩ := (go s hs false c).mp same
  exact hn ⟨_,hf,e ▸ inc s hs b c⟩
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tailDisk : T 3 1 1 3 (0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 1
    [1110, 1000] [11, 10, 0]
    [11, 10, 0] [11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem loopDisk : T 2 1 0 0 (0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 0 1
    [10] [1, 0]
    [1, 0] [1, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem second : T 4 1 2 2 (0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1112, 1010, 1001] [12, 11, 10, 1, 0]
    [12, 11, 10, 1, 0] [12, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hP in
theorem remark {x a : ℕ} {I J : Multiset ℕ} (hx : 2 ≤ x) (h : ∀ j ∈ J, j ≤ 3)
    (p : P a 3 (x ::ₘ I) J) : P x 3 (a ::ₘ I) J := by
  classical
  obtain ⟨V,F,v,f,m,n,L,C,i,j,e,g,_,q,_,w,o⟩ := (hP _ _ _ _).mp p
  rw [Multiset.cons_swap a x] at e
  have hx' := Multiset.mem_cons_self x (a ::ₘ I)
  rw [← e] at hx'
  obtain ⟨r,_,er⟩ := Multiset.mem_map.mp hx'
  have lo : ∀ j, (L.map fun r => wt r.2 j).sum ≤ 3 := by
    intro t
    have a : (L.map fun r => wt r.2 t).sum ∈ univ.val.map (fun u => (L.map fun r => wt r.2 u).sum) :=
      Multiset.mem_map.mpr ⟨t,by simp,rfl⟩
    rw [g] at a
    rcases Multiset.mem_cons.mp a with l|l
    · exact le_of_eq l
    exact h _ l
  obtain ⟨s,es,c⟩ := reach @wt @hw @W @hW L C r j w (er.symm ▸ (by omega : 0 < x)) q lo
  exact (hP _ _ _ _).mpr ⟨V,F,v,f,m,n,L,C,r,s,e,g,er,es,c,w,o⟩

include hw hW hO hP hT in
theorem build {x : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = x + I.sum)
    (one : 1 ∈ I) (my : ∀ j ∈ J, j ≤ 3) (l : x ≤ 5) : P x 3 I J := by
  have m := high (x:=x) (y:=3) (by omega) (by decide) sx sy my
  have c : 1 ≤ J.count 3 := by
    have := sumFaces my
    omega
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem one
  obtain ⟨i,hi',u⟩ := m
  have mem := (Multiset.mem_cons.mp hi').resolve_left (by omega)
  have le : ∀ a ∈ x ::ₘ K, 1 ≤ a := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl|e
    · omega
    exact hi a (Multiset.mem_cons_of_mem e)
  simp only [Multiset.card_cons,Multiset.sum_cons] at sx sy ih
  apply remark @wt @hw @W @hW @O P hP hx my
  refine insertSphere @wt @hw @W @hW @O @hO P hP T hT (I:=x ::ₘ K) (J:=J) (by simpa only [Multiset.card_cons] using ih)
    le hj (by simp; omega) (by simp; omega) (tailDisk @wt @hw @W @hW T hT) ?_ ?_ (by decide)
  · exact ⟨by simp, by rw [if_neg (by decide : (1:ℕ) ≠ 0),tsub_zero]; exact ⟨rfl,i,Multiset.mem_cons_of_mem mem,by omega⟩⟩
  · exact ⟨by simp, by rw [if_neg (by decide : (3:ℕ) ≠ 0),tsub_zero]; exact ⟨rfl,3,Multiset.count_pos.mp c,by decide⟩⟩
include hw hW hO hP hT in
theorem solve {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (one : 1 ∈ I ∨ 1 ∈ J) (lx : x ≤ 5)
    (my : ∀ j ∈ y ::ₘ J, j ≤ 3) (h : x=2 ∨ y=3) : P x y I J := by
  have u := my y (Multiset.mem_cons_self _ _)
  have v : ∀ j ∈ J, j ≤ 3 := fun j e => my j (Multiset.mem_cons_of_mem e)
  obtain ⟨i,he,g⟩ := high lx u sx sy v
  by_cases l : y=2
  · obtain rfl : x=2 := by omega
    subst y
    have := sumFaces v
    have many : 2 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (second @wt @hw @W @hW T hT)
      ⟨by simp,by rw [if_neg (by decide),tsub_zero]; exact ⟨rfl,i,he,by omega⟩⟩ (pay (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  obtain rfl : y=3 := by omega
  rcases one with a|b
  · exact build @wt @hw @W @hW @O @hO P hP T hT ih hx hi hj sx sy a v lx
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem he
  have lt : ∀ a ∈ x ::ₘ K, 1 ≤ a := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl|e
    · omega
    exact hi a (Multiset.mem_cons_of_mem e)
  simp only [Multiset.card_cons,Multiset.sum_cons] at sx sy ih
  apply remark @wt @hw @W @hW @O P hP hx v
  refine insertSphere @wt @hw @W @hW @O @hO P hP T hT (I:=x ::ₘ K) (J:=J) (by simpa only [Multiset.card_cons] using ih)
    lt hj (by simp; omega) (by simp; omega) (loopDisk @wt @hw @W @hW T hT) ?_ ?_ (by decide)
  · simpa using (show 2+2 ≤ i by omega)
  · simpa using b

end
end Contact

open Finset
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro x y I J ih hx hy hi hj sx sy one lx my h
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  exact Contact.solve @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    ih hx hy hi hj sx sy one lx my h
