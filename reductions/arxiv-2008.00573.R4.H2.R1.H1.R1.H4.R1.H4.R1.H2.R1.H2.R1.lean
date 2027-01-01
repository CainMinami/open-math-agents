import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
# A marked four opposite a digon

Reserve a maximum. Three and zero encode extra digons and monogons.
H1 provides disks. Insertion at the maximum and a triangle retains
the marked pair. The three other hypotheses are direct strip
problems for the inventories left over, grouped by maximum degree.
Uses gp4 and gp11's gluing calculus in xa1's marked formulation.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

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
    T a 1 4 2 v (Multiset.replicate j 1+Multiset.replicate k 2+Multiset.replicate l 3)
  S 6 [] 0 2 1 ∧
  S 8 [] 1 1 2 ∧
  S 9 [1] 0 1 3 ∧
  S 6 [4] 0 1 3 ∧
  S 10 [] 2 0 3 ∧
  S 11 [1] 1 0 4 ∧
  S 10 [4,4] 1 0 6 ∧
  S 7 [4,7] 1 0 6 ∧
  S 7 [5] 1 0 4 ∧
  S 6 [6] 1 0 4 ∧
  S 12 [1,1] 0 0 5 ∧
  S 11 [1,4,4] 0 0 7 ∧
  S 7 [1,4,8] 0 0 7 ∧
  S 7 [1,6] 0 0 5 ∧
  S 6 [1,7] 0 0 5 ∧
  S 8 [4,4,4] 0 0 7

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
  ∀ (m : ℕ) (S : Multiset ℕ), 7 ≤ m → m ≤ 9 →
    (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) → (0 ∈ S ∨ 1 ∈ S) →
    S.sum+m+2*S.count 0+S.count 3=10+6*S.card →
    (∀ p ∈ ([(8,[3,3]),(8,[3,4]),(8,[0,6]),(8,[1,7]),(9,[0,5]),(9,[1,6]),(9,[0,4,7]),(9,[1,4,8])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let V := S.filter (fun i => i≠0 ∧ i≠3)
    P 4 2 (m ::ₘ V) (Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*(V.card+2)+S.count 0) 3)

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
  ∀ (m : ℕ) (S : Multiset ℕ), 10 ≤ m → m ≤ 13 →
    (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) → (0 ∈ S ∨ 1 ∈ S) →
    S.sum+m+2*S.count 0+S.count 3=10+6*S.card →
    (∀ p ∈ ([(8,[3,3]),(10,[3,0]),(11,[3,1]),(8,[3,4]),(12,[0,0]),(13,[0,1]),(12,[0,4,4]),(9,[0,4,7]),(9,[0,5]),(8,[0,6]),(13,[1,4,4]),(9,[1,4,8]),(9,[1,6]),(8,[1,7]),(10,[4,4,4])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let V := S.filter (fun i => i≠0 ∧ i≠3)
    P 4 2 (m ::ₘ V) (Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*(V.card+2)+S.count 0) 3)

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
  ∀ (m : ℕ) (S : Multiset ℕ), 14 ≤ m →
    (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) → (0 ∈ S ∨ 1 ∈ S) →
    S.sum+m+2*S.count 0+S.count 3=10+6*S.card →
    (∀ p ∈ ([(10,[3,0]),(11,[3,1]),(12,[0,0]),(13,[0,1]),(14,[1,1]),(12,[0,4,4]),(13,[1,4,4]),(9,[0,5]),(8,[0,6]),(9,[1,6]),(8,[1,7]),(9,[0,4,7])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let V := S.filter (fun i => i≠0 ∧ i≠3)
    P 4 2 (m ::ₘ V) (Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*(V.card+2)+S.count 0) 3)

theorem faceCounts {J : Multiset ℕ} (a : ∀ u ∈ J, 1 ≤ u) (b : ∀ u ∈ J, u ≤ 3) :
    J=Multiset.replicate (J.count 1) 1 + Multiset.replicate (J.count 2) 2 +
      Multiset.replicate (J.count 3) 3 := by
  induction J using Multiset.induction_on with
  | empty => simp
  | @cons n J ih =>
    have := a n (Multiset.mem_cons_self _ _)
    have := b n (Multiset.mem_cons_self _ _)
    have e := ih (fun i q => a i (Multiset.mem_cons_of_mem q)) (fun i q => b i (Multiset.mem_cons_of_mem q))
    interval_cases n <;> simp [Multiset.replicate_succ,← e]

theorem maxEntry (I : Multiset ℕ) (h : ∃ a ∈ I, 7 ≤ a) :
    ∃ m ∈ I, 7 ≤ m ∧ ∀ i ∈ I, i ≤ m := by
  induction I using Multiset.induction_on with
  | empty => simp at h
  | @cons i I ih =>
    by_cases q : ∃ a ∈ I, 7 ≤ a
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

theorem classify {m : ℕ} {I J : Multiset ℕ}
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 4 + I.sum)
    (tip : 1 ∈ I ∨ 1 ∈ J) (lo : ∀ j ∈ J, j ≤ 3)
    (three : 3 ∉ I) (two : (∃ i ∈ I, 8 ≤ i) → 2 ∉ I)
    (hm : 7 ≤ m) (mm : m ∈ I) (top : ∀ i ∈ I, i ≤ m) :
    ∃ S : Multiset ℕ, (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) ∧
      (0 ∈ S ∨ 1 ∈ S) ∧ (0 ∈ S ↔ 1 ∈ J) ∧
      S.sum+m+2*S.count 0+S.count 3=10+6*S.card ∧
      I = m ::ₘ S.filter (fun i => i≠0 ∧ i≠3) ∧
      J = Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
        Multiset.replicate (2*((S.filter (fun i => i≠0 ∧ i≠3)).card+2)+S.count 0) 3 := by
  obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem mm
  have h (i : ℕ) (r : i ∈ A) : i ∈ m ::ₘ A := Multiset.mem_cons_of_mem r
  have n : 0 ∉ A := fun r => by have := hi 0 (h 0 r); omega
  have t : 3 ∉ A := fun r => three (h 3 r)
  let S := A + Multiset.replicate (J.count 1) 0 + Multiset.replicate (J.count 2) 3
  have c : S.count 0 = J.count 1 := by simp [S,Multiset.count_replicate,Multiset.count_eq_zero_of_notMem n]
  have d : S.count 3 = J.count 2 := by simp [S,Multiset.count_replicate,Multiset.count_eq_zero_of_notMem t]
  have u : 0 ∈ S ↔ 1 ∈ J := by rw [← Multiset.count_pos,← Multiset.count_pos,c]
  have v : S.filter (fun i => i≠0 ∧ i≠3) = A := by
    have p : A.filter (fun i => i≠0 ∧ i≠3) = A := Multiset.filter_eq_self.mpr
      (fun i r => ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩)
    have zero (x k : ℕ) (a : x=0 ∨ x=3) :
        (Multiset.replicate k x).filter (fun i => i≠0 ∧ i≠3) = 0 := by
      induction k with
      | zero => simp
      | succ k ih => rcases a with rfl|rfl <;> simp [Multiset.replicate_succ,ih]
    unfold S
    rw [
      Multiset.filter_add,Multiset.filter_add,p,zero 0 _ (.inl rfl),zero 3 _ (.inr rfl),add_zero,add_zero]
  refine ⟨S,?_,?_,u,?_⟩
  · intro i hi
    rcases Multiset.mem_add.mp hi with r|r
    · rcases Multiset.mem_add.mp r with r|r
      · refine ⟨top _ (h i r),?_⟩
        rintro rfl
        by_contra he
        exact two ⟨m,mm,by omega⟩ (h 2 r)
      have := Multiset.eq_of_mem_replicate r
      omega
    have := Multiset.eq_of_mem_replicate r
    omega
  · rcases tip with e|e
    · exact Or.inr (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inl ((Multiset.mem_cons.mp e).resolve_left (by omega))))))
    exact Or.inl (u.mpr e)
  have jv := faceCounts hj lo
  have yc := congrArg Multiset.card jv
  have ys := congrArg Multiset.sum jv
  simp only [Multiset.card_add,Multiset.card_replicate,Multiset.sum_add,Multiset.sum_replicate,
    Multiset.card_cons,Multiset.sum_cons,smul_eq_mul] at yc ys sx sy
  rw [c,d,v]
  refine ⟨?_,rfl,?_⟩
  · simp only [S,Multiset.card_add,Multiset.card_replicate,Multiset.sum_add,Multiset.sum_replicate,
      smul_eq_mul,Nat.mul_zero]
    omega
  rw [← show J.count 3=2*(A.card+2)+J.count 1 by omega]
  exact jv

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
theorem diskStep {a m : ℕ} {S I J U V : Multiset ℕ} {z : List ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 4 + I.sum)
    (iv : I = m ::ₘ S.filter (fun i => i≠0 ∧ i≠3))
    (jv : J = Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*((S.filter (fun i => i≠0 ∧ i≠3)).card+2)+S.count 0) 3)
    (hz : (z : Multiset ℕ) ≤ S) (disk : T a 1 4 2 U V)
    (cost : a+2 ≤ m)
    (left : U ≤ (z : Multiset ℕ).filter (fun i => i≠0 ∧ i≠3))
    (right : let R := (z : Multiset ℕ)
             3 ::ₘ V ≤ Multiset.replicate (R.count 0) 1 + Multiset.replicate (R.count 3) 2 +
              Multiset.replicate (2*((R.filter (fun i => i≠0 ∧ i≠3)).card+2)+R.count 0) 3)
    (bal : let k := U.card + V.card + 1 + 1
           0 < k ∧ a+4+U.sum = 2*k ∧ 1+2+V.sum = 2*k) : P 4 2 I J := by
  have h := Multiset.filter_le_filter (p := fun i => i≠0 ∧ i≠3) hz
  have u : m ::ₘ U ≤ I := by
    rw [iv]
    exact Multiset.cons_le_cons _ (le_trans left h)
  have v : 3 ::ₘ V ≤ J := by
    rw [jv]
    have w := Multiset.le_iff_count.mp hz 0
    dsimp only at right
    exact le_trans right (add_le_add (add_le_add
      ((Multiset.replicate_le_replicate _).mpr w)
      ((Multiset.replicate_le_replicate _).mpr (Multiset.le_iff_count.mp hz 3)))
      ((Multiset.replicate_le_replicate _).mpr (by have := Multiset.card_le_card h; omega)))
  exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy disk
    (pay u cost (by decide)) (pay v (by decide) (by decide)) bal


include hw hW hO hP hT in
set_option maxHeartbeats 3200000 in
theorem band1
    (diskYY : T 6 1 4 2 (↑([] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 2 2+Multiset.replicate 1 3))
    (diskYE : T 6 1 4 2 (↑([4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 3 3))
    (diskAG : T 6 1 4 2 (↑([6] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskBH : T 6 1 4 2 (↑([1,7] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskAF : T 7 1 4 2 (↑([5] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskBG : T 7 1 4 2 (↑([1,6] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskAEH : T 7 1 4 2 (↑([4,7] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 6 3))
    (diskBEI : T 7 1 4 2 (↑([1,4,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3))
    (goal : ∀ (m : ℕ) (S : Multiset ℕ), 7 ≤ m → m ≤ 9 →
    (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) → (0 ∈ S ∨ 1 ∈ S) →
    S.sum+m+2*S.count 0+S.count 3=10+6*S.card →
    (∀ p ∈ ([(8,[3,3]),(8,[3,4]),(8,[0,6]),(8,[1,7]),(9,[0,5]),(9,[1,6]),(9,[0,4,7]),(9,[1,4,8])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let V := S.filter (fun i => i≠0 ∧ i≠3)
    P 4 2 (m ::ₘ V) (Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*(V.card+2)+S.count 0) 3))
    {I J S : Multiset ℕ} {m : ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 4 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 4 + I.sum)
    (iv : I = m ::ₘ S.filter (fun i => i≠0 ∧ i≠3))
    (jv : J = Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*((S.filter (fun i => i≠0 ∧ i≠3)).card+2)+S.count 0) 3)
    (lm : 7 ≤ m) (hm : m ≤ 9)
    (ok : ∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) (tip : 0 ∈ S ∨ 1 ∈ S)
    (eq : S.sum+m+2*S.count 0+S.count 3=10+6*S.card) : P 4 2 I J := by
  by_cases av : ∀ p ∈ ([(8,[3,3]),(8,[3,4]),(8,[0,6]),(8,[1,7]),(9,[0,5]),(9,[1,6]),(9,[0,4,7]),(9,[1,4,8])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S
  · have z := goal m S lm hm ok tip eq av
    rw [iv,jv]
    exact z
  push Not at av
  obtain ⟨p,hp,le,sub⟩ := av
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diskStep (z:=[3,3]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYY
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[3,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYE
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,6]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAG
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,7]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBH
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,5]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAF
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,6]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBG
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,4,7]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAEH
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,4,8]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEI
      le (by decide +kernel) (by decide +kernel) (by decide)

include hw hW hO hP hT in
set_option maxHeartbeats 3200000 in
theorem band2
    (diskYY : T 6 1 4 2 (↑([] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 2 2+Multiset.replicate 1 3))
    (diskYA : T 8 1 4 2 (↑([] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 1 2+Multiset.replicate 2 3))
    (diskYB : T 9 1 4 2 (↑([1] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 3 3))
    (diskYE : T 6 1 4 2 (↑([4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 3 3))
    (diskAA : T 10 1 4 2 (↑([] : List ℕ)) (Multiset.replicate 2 1+Multiset.replicate 0 2+Multiset.replicate 3 3))
    (diskAB : T 11 1 4 2 (↑([1] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskAEE : T 10 1 4 2 (↑([4,4] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 6 3))
    (diskAEH : T 7 1 4 2 (↑([4,7] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 6 3))
    (diskAF : T 7 1 4 2 (↑([5] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskAG : T 6 1 4 2 (↑([6] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskBEE : T 11 1 4 2 (↑([1,4,4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3))
    (diskBEI : T 7 1 4 2 (↑([1,4,8] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3))
    (diskBG : T 7 1 4 2 (↑([1,6] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskBH : T 6 1 4 2 (↑([1,7] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskEEE : T 8 1 4 2 (↑([4,4,4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3))
    (goal : ∀ (m : ℕ) (S : Multiset ℕ), 10 ≤ m → m ≤ 13 →
    (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) → (0 ∈ S ∨ 1 ∈ S) →
    S.sum+m+2*S.count 0+S.count 3=10+6*S.card →
    (∀ p ∈ ([(8,[3,3]),(10,[3,0]),(11,[3,1]),(8,[3,4]),(12,[0,0]),(13,[0,1]),(12,[0,4,4]),(9,[0,4,7]),(9,[0,5]),(8,[0,6]),(13,[1,4,4]),(9,[1,4,8]),(9,[1,6]),(8,[1,7]),(10,[4,4,4])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let V := S.filter (fun i => i≠0 ∧ i≠3)
    P 4 2 (m ::ₘ V) (Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*(V.card+2)+S.count 0) 3))
    {I J S : Multiset ℕ} {m : ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 4 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 4 + I.sum)
    (iv : I = m ::ₘ S.filter (fun i => i≠0 ∧ i≠3))
    (jv : J = Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*((S.filter (fun i => i≠0 ∧ i≠3)).card+2)+S.count 0) 3)
    (lm : 10 ≤ m) (hm : m ≤ 13)
    (ok : ∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) (tip : 0 ∈ S ∨ 1 ∈ S)
    (eq : S.sum+m+2*S.count 0+S.count 3=10+6*S.card) : P 4 2 I J := by
  by_cases av : ∀ p ∈ ([(8,[3,3]),(10,[3,0]),(11,[3,1]),(8,[3,4]),(12,[0,0]),(13,[0,1]),(12,[0,4,4]),(9,[0,4,7]),(9,[0,5]),(8,[0,6]),(13,[1,4,4]),(9,[1,4,8]),(9,[1,6]),(8,[1,7]),(10,[4,4,4])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S
  · have z := goal m S lm hm ok tip eq av
    rw [iv,jv]
    exact z
  push Not at av
  obtain ⟨p,hp,le,sub⟩ := av
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diskStep (z:=[3,3]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYY
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[3,0]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYA
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[3,1]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYB
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[3,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYE
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,0]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAA
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,1]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAB
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAEE
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,4,7]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAEH
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,5]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAF
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,6]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAG
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEE
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,4,8]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEI
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,6]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBG
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,7]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBH
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[4,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskEEE
      le (by decide +kernel) (by decide +kernel) (by decide)

include hw hW hO hP hT in
set_option maxHeartbeats 3200000 in
theorem band4
    (diskYA : T 8 1 4 2 (↑([] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 1 2+Multiset.replicate 2 3))
    (diskYB : T 9 1 4 2 (↑([1] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 1 2+Multiset.replicate 3 3))
    (diskAA : T 10 1 4 2 (↑([] : List ℕ)) (Multiset.replicate 2 1+Multiset.replicate 0 2+Multiset.replicate 3 3))
    (diskAB : T 11 1 4 2 (↑([1] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskBB : T 12 1 4 2 (↑([1,1] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskAEE : T 10 1 4 2 (↑([4,4] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 6 3))
    (diskBEE : T 11 1 4 2 (↑([1,4,4] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 7 3))
    (diskAF : T 7 1 4 2 (↑([5] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskAG : T 6 1 4 2 (↑([6] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 4 3))
    (diskBG : T 7 1 4 2 (↑([1,6] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskBH : T 6 1 4 2 (↑([1,7] : List ℕ)) (Multiset.replicate 0 1+Multiset.replicate 0 2+Multiset.replicate 5 3))
    (diskAEH : T 7 1 4 2 (↑([4,7] : List ℕ)) (Multiset.replicate 1 1+Multiset.replicate 0 2+Multiset.replicate 6 3))
    (goal : ∀ (m : ℕ) (S : Multiset ℕ), 14 ≤ m →
    (∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) → (0 ∈ S ∨ 1 ∈ S) →
    S.sum+m+2*S.count 0+S.count 3=10+6*S.card →
    (∀ p ∈ ([(10,[3,0]),(11,[3,1]),(12,[0,0]),(13,[0,1]),(14,[1,1]),(12,[0,4,4]),(13,[1,4,4]),(9,[0,5]),(8,[0,6]),(9,[1,6]),(8,[1,7]),(9,[0,4,7])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S) →
    let V := S.filter (fun i => i≠0 ∧ i≠3)
    P 4 2 (m ::ₘ V) (Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*(V.card+2)+S.count 0) 3))
    {I J S : Multiset ℕ} {m : ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 4 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 4 + I.sum)
    (iv : I = m ::ₘ S.filter (fun i => i≠0 ∧ i≠3))
    (jv : J = Multiset.replicate (S.count 0) 1 + Multiset.replicate (S.count 3) 2 +
      Multiset.replicate (2*((S.filter (fun i => i≠0 ∧ i≠3)).card+2)+S.count 0) 3)
    (lm : 14 ≤ m) 
    (ok : ∀ i ∈ S, i ≤ m ∧ (i=2 → m=7)) (tip : 0 ∈ S ∨ 1 ∈ S)
    (eq : S.sum+m+2*S.count 0+S.count 3=10+6*S.card) : P 4 2 I J := by
  by_cases av : ∀ p ∈ ([(10,[3,0]),(11,[3,1]),(12,[0,0]),(13,[0,1]),(14,[1,1]),(12,[0,4,4]),(13,[1,4,4]),(9,[0,5]),(8,[0,6]),(9,[1,6]),(8,[1,7]),(9,[0,4,7])] : List (ℕ × List ℕ)), p.1 ≤ m → ¬ (p.2 : Multiset ℕ) ≤ S
  · have z := goal m S lm ok tip eq av
    rw [iv,jv]
    exact z
  push Not at av
  obtain ⟨p,hp,le,sub⟩ := av
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diskStep (z:=[3,0]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYA
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[3,1]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskYB
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,0]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAA
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,1]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAB
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,1]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBB
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAEE
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,4,4]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBEE
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,5]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAF
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,6]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAG
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,6]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBG
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[1,7]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskBH
      le (by decide +kernel) (by decide +kernel) (by decide)
  · exact diskStep (z:=[0,4,7]) @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy iv jv sub
      diskAEH
      le (by decide +kernel) (by decide +kernel) (by decide)
end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro disks c1 c2 c4 I J ih hi hj sx sy tip lo three two
  have high : ∃ i ∈ I, 7 ≤ i := by
    by_contra q
    push Not at q
    have := upper lo
    have := upper (n:=6) (fun i (e : i ∈ I) => Nat.le_of_lt_succ (q i e))
    omega
  obtain ⟨m,mm,hm,top⟩ := maxEntry I high
  obtain ⟨S,ok,u,_,eq,iv,jv⟩ := classify hi hj sx sy tip lo three two hm mm top
  obtain ⟨diskYY,diskYA,diskYB,diskYE,diskAA,diskAB,diskAEE,diskAEH,diskAF,diskAG,diskBB,diskBEE,diskBEI,diskBG,diskBH,diskEEE⟩ := disks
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
  by_cases h : m ≤ 9
  · exact band1 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl)
      diskYY diskYE diskAG diskBH diskAF diskBG diskAEH diskBEI
      c1 ih hi hj sx sy iv jv hm h ok u eq
  by_cases g : 14 ≤ m
  · exact band4 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl)
      diskYA diskYB diskAA diskAB diskBB diskAEE diskBEE diskAF diskAG diskBG diskBH diskAEH
      c4 ih hi hj sx sy iv jv g ok u eq
  exact band2 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    diskYY diskYA diskYB diskYE diskAA diskAB diskAEE diskAEH diskAF diskAG diskBEE diskBEI diskBG diskBH diskEEE
    c2 ih hi hj sx sy iv jv (by omega) (by omega) ok u eq
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
