import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-!
# A marked five with maximum twelve through seventeen

Reserve a maximum and a leaf. A two now denotes an extra digon.
H1 provides the disks. Every disk whose cost is covered by the
maximum can be inserted using a triangle and that maximum. The
remaining hypotheses seek direct maps on the resulting inventories.
This uses gp4 and gp11's gluing calculus based on xa1's marked map.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1 OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1

def H1 : Prop :=
  let wt:∀ {V:Type} [DecidableEq V], (Bool→V)→V→ℕ := fun {V} [_] => fun (a:Bool→V) i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
  let W:∀ {V F:Type} [DecidableEq V] [DecidableEq F], List ((Bool→V) × (Bool→F))→(V→F→Prop)→Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z:V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j→C i k→z i j=z i k) ∧
    (∀ z:V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j→C k j→z i j=z k j) ∧
    (∀ z:V→F→Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j→C k l→z i j=z k l)
  let T:ℕ→ℕ→ℕ→ℕ→Multiset ℕ→Multiset ℕ→Prop := fun a b x y A B =>
    ∃ (n m:ℕ) (L:List ((Bool→Option (Fin n)) × (Bool→Option (Fin m))))
      (C:Option (Fin n)→Option (Fin m)→Prop) (i:Option (Fin n)) (j:Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none=a∧t none=b ∧
    univ.val.map (d ∘ some)=(if x=0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some)=(if y=0 then B else y ::ₘ B) ∧
    (if i.isSome then d i=x∧x ≠ 0 else x=0) ∧
    (if j.isSome then t j=y∧y ≠ 0 else y=0) ∧
    C none none∧C i j∧W L C
  let S := fun (a : ℕ) (v : List ℕ) (j k l : ℕ) =>
    T a 1 5 2 v (Multiset.replicate j 1+Multiset.replicate k 2+Multiset.replicate l 3)
  S 6 [1,8] 0 1 5 ∧
  S 14 [1,1,1,8] 0 0 9 ∧
  S 12 [1,1,1,10] 0 0 9 ∧
  S 10 [1,1,1,12] 0 0 9 ∧
  S 7 [1,1,1,15] 0 0 9 ∧
  S 15 [1,1,4,4] 0 0 9 ∧
  S 7 [1,1,4,12] 0 0 9 ∧
  S 6 [1,1,4,13] 0 0 9 ∧
  S 7 [1,1,8,8] 0 0 9 ∧
  S 6 [1,1,11] 0 0 7 ∧
  S 7 [1,4,4,9] 0 0 9 ∧
  S 10 [5,5,5,5,5,5,5,5,5] 0 0 19

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool→V) × (Bool→F))) (C : V→F→Prop) (i : V) (j : F),
    let A := fun (a : Bool→V) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let B := fun (a : Bool→F) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j→C i k→z i j=z i k) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j→C k j→z i j=z k j) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j→C k l→z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X→X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X→Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a→s (b a) ≠ s a
  ∀ S : Multiset ℕ,
    (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ 12) →
    S.sum+12+2*S.count 2=14+6*S.card →
    (∀ z ∈ ([[2,2],[2,4],[2,8],[1,11],[1,1,12],[1,4,12],[1,8,8],[4,4,4],[4,4,5],[4,4,9],[5,5,5,5,5,5,5,5,5]] : List (List ℕ)), ¬ (z : Multiset ℕ) ≤ S) →
    let A := S.filter (· ≠ 2)
    P 5 2 (12 ::ₘ 1 ::ₘ A) (Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*(A.card+3)) 3)

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool→V) × (Bool→F))) (C : V→F→Prop) (i : V) (j : F),
    let A := fun (a : Bool→V) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let B := fun (a : Bool→F) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j→C i k→z i j=z i k) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j→C k j→z i j=z k j) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j→C k l→z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X→X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X→Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a→s (b a) ≠ s a
  ∀ S : Multiset ℕ,
    (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ 13) →
    S.sum+13+2*S.count 2=14+6*S.card →
    (∀ z ∈ ([[2,2],[2,4],[2,8],[1,11],[1,1,12],[1,4,12],[1,4,13],[1,8,8],[4,4,4],[4,4,5],[4,4,9],[5,5,5,5,5,5,5,5,5]] : List (List ℕ)), ¬ (z : Multiset ℕ) ≤ S) →
    let A := S.filter (· ≠ 2)
    P 5 2 (13 ::ₘ 1 ::ₘ A) (Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*(A.card+3)) 3)

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool→V) × (Bool→F))) (C : V→F→Prop) (i : V) (j : F),
    let A := fun (a : Bool→V) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let B := fun (a : Bool→F) i => (if a false=i then 1 else 0) + (if a true=i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j→C i k→z i j=z i k) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j→C k j→z i j=z k j) ∧
    (∀ z : V→F→Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j→C k l→z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X→X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X→Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a→s (b a) ≠ s a
  ∀ (m : ℕ) (S : Multiset ℕ), 14 ≤ m → m ≤ 17 →
    (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ m) →
    S.sum+m+2*S.count 2=14+6*S.card →
    (∀ p ∈ ([(12,[2,2]),(15,[2,1]),(12,[2,4]),(8,[2,8]),(16,[1,1,8]),(14,[1,1,10]),(12,[1,1,12]),(9,[1,1,15]),(17,[1,4,4]),(9,[1,4,12]),(8,[1,4,13]),(9,[1,8,8]),(8,[1,11]),(9,[4,4,4]),(8,[4,4,5]),(9,[4,4,9]),(12,[5,5,5,5,5,5,5,5,5])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let A := S.filter (· ≠ 2)
    P 5 2 (m ::ₘ 1 ::ₘ A) (Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*(A.card+3)) 3)

theorem splitFaces {J : Multiset ℕ} (a : ∀ u ∈ J, 2 ≤ u) (b : ∀ u ∈ J, u ≤ 3) :
    J=Multiset.replicate (J.count 2) 2 + Multiset.replicate (J.count 3) 3 := by
  induction J using Multiset.induction_on with
  | empty => simp
  | @cons n J ih =>
    have := a n (Multiset.mem_cons_self _ _)
    have := b n (Multiset.mem_cons_self _ _)
    have e := ih (fun i q => a i (Multiset.mem_cons_of_mem q)) (fun i q => b i (Multiset.mem_cons_of_mem q))
    interval_cases n <;> simp [Multiset.replicate_succ,← e]

set_option maxHeartbeats 2200000 in
theorem organize {m : ℕ} {I J : Multiset ℕ}
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 5 + I.sum)
    (tip : 1 ∈ I) (no : 1 ∉ J) (lo : ∀ j ∈ J, j ≤ 3) (seven : 7 ∉ I)
    (six : 6 ∉ I) (two : 2 ∉ I) (three : 3 ∉ I)
    (hm : 12 ≤ m) (mm : m ∈ I) (top : ∀ i ∈ I, i ≤ m) :
    ∃ S : Multiset ℕ, (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ m) ∧
      S.sum+m+2*S.count 2=14+6*S.card ∧
      I = m ::ₘ 1 ::ₘ S.filter (· ≠ 2) ∧
      J = Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*((S.filter (· ≠ 2)).card+3)) 3 := by
  obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem mm
  obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp tip).resolve_left (by omega))
  have hh (i) (h : i ∈ A) : i ∈ m ::ₘ 1 ::ₘ A :=
    Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)
  have jv := splitFaces (J:=J) (fun b k => by
    have := hj b k
    have : b ≠ 1 := by rintro rfl; contradiction
    omega) lo
  have t2 : 2 ∉ A := fun h => two (hh 2 h)
  let S := A + Multiset.replicate (J.count 2) 2
  have c : S.count 2 = J.count 2 := by simp [S,Multiset.count_eq_zero_of_notMem t2]
  have v : S.filter (· ≠ 2) = A := by
    have u : A.filter (· ≠ 2) = A := Multiset.filter_eq_self.mpr (by
      intro i h; rintro rfl; contradiction)
    simp [S,u]
    exact fun _ h => Multiset.eq_of_mem_replicate h
  refine ⟨S,?_,?_⟩
  · intro i h
    rcases Multiset.mem_add.mp h with r|r
    · have := hi i (hh i r)
      have := top i (hh i r)
      have : i ≠ 2 := by rintro rfl; contradiction
      have : i ≠ 3 := by rintro rfl; exact three (hh 3 r)
      have : i ≠ 6 := by rintro rfl; exact six (hh 6 r)
      have : i ≠ 7 := by rintro rfl; exact seven (hh 7 r)
      omega
    exact Or.inr (Or.inl (Multiset.eq_of_mem_replicate r))
  have yc := congrArg Multiset.card jv
  have ys := congrArg Multiset.sum jv
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate,
    Multiset.card_cons,Multiset.sum_cons,smul_eq_mul] at yc ys sx sy
  rw [c,v]
  refine ⟨?_,rfl,?_⟩
  · simp only [S,Multiset.card_add,Multiset.card_replicate,Multiset.sum_add,
      Multiset.sum_replicate,smul_eq_mul]
    omega
  rw [← show J.count 3=2*(A.card+3) by omega]
  exact jv

theorem largest (I : Multiset ℕ) (h : ∃ a ∈ I, 12 ≤ a) :
    ∃ m ∈ I, 12 ≤ m ∧ ∀ i ∈ I, i ≤ m := by
  induction I using Multiset.induction_on with
  | empty => simp at h
  | @cons i I ih =>
    by_cases q : ∃ a ∈ I, 12 ≤ a
    · obtain ⟨m,hm,low,t⟩ := ih q
      by_cases e : i ≤ m
      · exact ⟨m,Multiset.mem_cons_of_mem hm,low,fun j r =>
          (Multiset.mem_cons.mp r).elim (by rintro rfl; exact e) (t j)⟩
      exact ⟨i,Multiset.mem_cons_self _ _,by omega,fun j r =>
        (Multiset.mem_cons.mp r).elim (by rintro rfl; exact le_rfl)
          (fun k => le_trans (t j k) (by omega))⟩
    obtain ⟨j,hj,u⟩ := h
    have same : j=i := (Multiset.mem_cons.mp hj).resolve_right (fun r => q ⟨j,r,u⟩)
    subst j
    push Not at q
    exact ⟨i,Multiset.mem_cons_self _ _,u,fun j r =>
      (Multiset.mem_cons.mp r).elim (by rintro rfl; exact le_rfl) (fun k => by have := q j k; omega)⟩


theorem restrict {m : ℕ} {S : Multiset ℕ} {U : List (List ℕ)} {V : List (ℕ × List ℕ)}
    (a : ∀ p ∈ V, p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S)
    (b : ∀ z ∈ U, ∃ p ∈ V, p.1 ≤ m ∧ p.2=z) :
    ∀ z ∈ U, ¬ (z : Multiset ℕ) ≤ S := by
  intro z hz
  obtain ⟨p,hp,le,rfl⟩ := b z hz
  exact a p hp le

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

include hw hW hO hP hT in
theorem applyDisk {a m : ℕ} {S I J U V : Multiset ℕ} {z : List ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 5 + I.sum)
    (iv : I = m ::ₘ 1 ::ₘ S.filter (· ≠ 2))
    (jv : J = Multiset.replicate (S.count 2) 2 +
      Multiset.replicate (2*((S.filter (· ≠ 2)).card+3)) 3)
    (hz : (z : Multiset ℕ) ≤ S) (disk : T a 1 5 2 U V)
    (cost : a+2 ≤ m)
    (left : U ≤ 1 ::ₘ (z : Multiset ℕ).filter (· ≠ 2))
    (right : 3 ::ₘ V ≤ Multiset.replicate ((z : Multiset ℕ).count 2) 2 +
      Multiset.replicate (2*(((z : Multiset ℕ).filter (· ≠ 2)).card+3)) 3)
    (bal : let k := U.card + V.card + 1 + 1
           0 < k ∧ a+5+U.sum = 2*k ∧ 1+2+V.sum = 2*k) : P 5 2 I J := by
  have h := Multiset.filter_le_filter (p := fun n => n ≠ 2) hz
  have u : m ::ₘ U ≤ I := by
    rw [iv]
    exact Multiset.cons_le_cons _ (le_trans left (Multiset.cons_le_cons _ h))
  have v : 3 ::ₘ V ≤ J := by
    rw [jv]
    exact le_trans right (add_le_add
      ((Multiset.replicate_le_replicate _).mpr (Multiset.le_iff_count.mp hz 2))
      ((Multiset.replicate_le_replicate _).mpr (by have := Multiset.card_le_card h; omega)))
  exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy disk
    (pay u cost (by decide)) (pay v (by decide) (by decide)) bal


include hw hW hO hP hT in
set_option maxHeartbeats 4000000 in
theorem reduce
    (diskYI : T 6 1 5 2 (↑([1,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 5 3))
    (diskBBI : T 14 1 5 2 (↑([1,1,1,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBBK : T 12 1 5 2 (↑([1,1,1,10] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBBM : T 10 1 5 2 (↑([1,1,1,12] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBBP : T 7 1 5 2 (↑([1,1,1,15] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBEE : T 15 1 5 2 (↑([1,1,4,4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBEM : T 7 1 5 2 (↑([1,1,4,12] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBEN : T 6 1 5 2 (↑([1,1,4,13] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBII : T 7 1 5 2 (↑([1,1,8,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskBL : T 6 1 5 2 (↑([1,1,11] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3))
    (diskEEJ : T 7 1 5 2 (↑([1,4,4,9] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 9 3))
    (diskFFFFFFFFF : T 10 1 5 2 (↑([5,5,5,5,5,5,5,5,5] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 19 3))
    (q12 : ∀ S : Multiset ℕ,
    (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ 12) →
    S.sum+12+2*S.count 2=14+6*S.card →
    (∀ z ∈ ([[2,2],[2,4],[2,8],[1,11],[1,1,12],[1,4,12],[1,8,8],[4,4,4],[4,4,5],[4,4,9],[5,5,5,5,5,5,5,5,5]] : List (List ℕ)), ¬ (z : Multiset ℕ) ≤ S) →
    let A := S.filter (· ≠ 2)
    P 5 2 (12 ::ₘ 1 ::ₘ A) (Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*(A.card+3)) 3))
    (q13 : ∀ S : Multiset ℕ,
    (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ 13) →
    S.sum+13+2*S.count 2=14+6*S.card →
    (∀ z ∈ ([[2,2],[2,4],[2,8],[1,11],[1,1,12],[1,4,12],[1,4,13],[1,8,8],[4,4,4],[4,4,5],[4,4,9],[5,5,5,5,5,5,5,5,5]] : List (List ℕ)), ¬ (z : Multiset ℕ) ≤ S) →
    let A := S.filter (· ≠ 2)
    P 5 2 (13 ::ₘ 1 ::ₘ A) (Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*(A.card+3)) 3))
    (large : ∀ (m : ℕ) (S : Multiset ℕ), 14 ≤ m → m ≤ 17 →
    (∀ i ∈ S, i=1 ∨ i=2 ∨ i=4 ∨ i=5 ∨ 8 ≤ i ∧ i ≤ m) →
    S.sum+m+2*S.count 2=14+6*S.card →
    (∀ p ∈ ([(12,[2,2]),(15,[2,1]),(12,[2,4]),(8,[2,8]),(16,[1,1,8]),(14,[1,1,10]),(12,[1,1,12]),(9,[1,1,15]),(17,[1,4,4]),(9,[1,4,12]),(8,[1,4,13]),(9,[1,8,8]),(8,[1,11]),(9,[4,4,4]),(8,[4,4,5]),(9,[4,4,9]),(12,[5,5,5,5,5,5,5,5,5])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let A := S.filter (· ≠ 2)
    P 5 2 (m ::ₘ 1 ::ₘ A) (Multiset.replicate (S.count 2) 2 + Multiset.replicate (2*(A.card+3)) 3))
    {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 5 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 5 + I.sum)
    (tip : 1 ∈ I) (no : 1 ∉ J) (lo : ∀ j ∈ J, j ≤ 3) (seven : 7 ∉ I)
    (six : 6 ∉ I) (two : 2 ∉ I) (three : 3 ∉ I)
    (big : ∃ i ∈ I, 12 ≤ i) (bound : ∀ i ∈ I, i ≤ 17) : P 5 2 I J := by
  obtain ⟨m,mm,hm,top⟩ := largest I big
  have max17 := bound m mm
  obtain ⟨S,allowed,eq,iv,jv⟩ := organize hi hj sx sy tip no lo seven six two three hm mm top
  by_cases avoid : ∀ p ∈ ([(12,[2,2]),(15,[2,1]),(12,[2,4]),(8,[2,8]),(16,[1,1,8]),(14,[1,1,10]),(12,[1,1,12]),(9,[1,1,15]),(17,[1,4,4]),(9,[1,4,12]),(8,[1,4,13]),(9,[1,8,8]),(8,[1,11]),(9,[4,4,4]),(8,[4,4,5]),(9,[4,4,9]),(12,[5,5,5,5,5,5,5,5,5])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S
  · rw [iv,jv]
    rcases show m=12 ∨ m=13 ∨ 14≤ m by omega with rfl|rfl|g
    · exact q12 S allowed eq (restrict avoid (by decide +kernel))
    · exact q13 S allowed eq (restrict avoid (by decide +kernel))
    exact large m S g max17 allowed eq avoid
  push Not at avoid
  obtain ⟨p,hp,le,sub⟩ := avoid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact applyDisk (z:=[2,2]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      (digons @wt @hw @W @hW T hT) le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[2,1]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      (twigs @wt @hw @W @hW T hT) le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[2,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      (extraE @wt @hw @W @hW T hT) le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[2,8]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYI le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,1,8]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBBI le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,1,10]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBBK le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,1,12]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBBM le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,1,15]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBBP le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEE le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,4,12]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEM le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,4,13]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEN le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,8,8]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBII le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[1,11]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBL le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[4,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      (threeE @wt @hw @W @hW T hT) le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[4,4,5]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      (twoE @wt @hw @W @hW T hT) le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[4,4,9]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskEEJ le (by decide +kernel) (by decide +kernel) (by decide)
  · exact applyDisk (z:=[5,5,5,5,5,5,5,5,5]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskFFFFFFFFF le (by decide +kernel) (by decide +kernel) (by decide)
end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro spheres h2 h3 h4 I J ih hi hj sx sy tip no lo seven six _ _ two three _ _ big bound
  obtain ⟨diskYI,diskBBI,diskBBK,diskBBM,diskBBP,diskBEE,diskBEM,diskBEN,diskBII,diskBL,diskEEJ,diskFFFFFFFFF⟩ := spheres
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
  exact reduce @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    diskYI diskBBI diskBBK diskBBM diskBBP diskBEE diskBEM diskBEN diskBII diskBL diskEEJ diskFFFFFFFFF
    h2 h3 h4 ih hi hj sx sy tip no lo seven six two three big bound

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
