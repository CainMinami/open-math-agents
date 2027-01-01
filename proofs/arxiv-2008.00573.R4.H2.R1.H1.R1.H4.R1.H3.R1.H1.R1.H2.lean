import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-!
# Trivalent contact with a digon

A monogon and the marked digon force excess above six in the
opposite degrees. Up to degree eight there are either two eights,
a seven with an eight, or three sevens. In each case a sphere
insertion makes both marks fresh, with the help of a monogon or
a leaf. This uses the gp4 and gp11 ancestor gluing theorem and
reader following the formulation of xa1.
-/
namespace Small
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

theorem stock {K I : Multiset ℕ} {a n : ℕ} (h : K ≤ I)
    (u : n ≤ I.count a) (v : K.count a < n) : a ::ₘ K ≤ I := by
  apply Multiset.le_iff_count.mpr
  intro b
  rw [Multiset.count_cons]
  have := Multiset.le_iff_count.mp h b
  by_cases e : b = a
  · subst b
    simp
    omega
  · simpa [e,Ne.symm e] using this

theorem pay {K I : Multiset ℕ} {z a x : ℕ}
    (h : z ::ₘ K ≤ I) (u : a + 2 ≤ z) (v : x ≠ 0) :
    K ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-K, a+2 ≤ i) := by
  have l := Multiset.le_iff_count.mp h z
  simp at l
  rw [if_neg v]
  refine ⟨?_,rfl,z,Multiset.count_pos.mp ?_,u⟩
  · apply Multiset.le_iff_count.mpr
    intro b
    have p := Multiset.le_iff_count.mp h b
    rw [Multiset.count_cons] at p
    omega
  · rw [Multiset.count_sub]
    omega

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

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem lowGDH : T 6 1 3 2 (7 ::ₘ 0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 6
    [2226, 2123, 2134, 2045, 2152, 1050, 1004, 1131] [26, 25, 24, 23, 22, 15, 12, 11, 13, 14, 10, 5, 4, 0]
    [26, 25, 24, 23, 22, 15, 12, 11, 13, 14, 10, 5, 4, 0] [26, 25, 15, 5, 24, 14, 4, 23, 13, 22, 12, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem lowGDBI : T 6 1 3 2 (1 ::ₘ 8 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3223, 3034, 3241, 2040, 2003, 2225, 2155] [36, 34, 33, 32, 31, 15, 25, 24, 21, 22, 23, 20, 4, 3, 0]
    [36, 34, 33, 32, 31, 25, 24, 21, 22, 23, 20, 15, 4, 3, 0] [36, 25, 15, 34, 24, 4, 33, 23, 3, 32, 22, 31, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem lowFDHH : T 5 1 3 2 (7 ::ₘ 7 ::ₘ 0) (1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 8
    [3328, 3123, 3234, 3142, 1245, 1256, 1060, 1007, 1273, 2076, 2251] [38, 34, 33, 32, 27, 26, 21, 25, 24, 23, 17, 13, 12, 14, 15, 16, 10, 7, 6, 0]
    [38, 34, 33, 32, 27, 26, 23, 24, 25, 21, 17, 13, 12, 14, 15, 16, 10, 7, 6, 0] [38, 27, 17, 7, 26, 16, 6, 25, 15, 34, 24, 14, 33, 23, 13, 32, 12, 21, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem excess8 {I : Multiset ℕ} (h : ∀ i ∈ I, i ≤ 8) :
    I.sum ≤ 6*I.card+I.count 7+2*I.count 8 := by
  induction I using Multiset.induction_on with
  | empty => simp
  | @cons i I ih =>
    have u := h i (Multiset.mem_cons_self _ _)
    have := ih (fun i e => h i (Multiset.mem_cons_of_mem e))
    rw [Multiset.sum_cons,Multiset.card_cons,Multiset.count_cons,Multiset.count_cons]
    split <;> split <;> omega

include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem small {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 3 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 3 + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (my : ∀ j ∈ J, j ≤ 3) (mx : ∀ i ∈ I, i ≤ 8) :
    P 3 2 I J := by
  have tip := Multiset.count_pos.mpr one
  have leaf := Multiset.count_pos.mpr two
  have t : J.sum + 2 ≤ 3*J.card := by
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem two
    have := upper (I:=K) (n:=3) (fun i e => my i (Multiset.mem_cons_of_mem e))
    rw [Multiset.sum_cons,Multiset.card_cons]
    omega
  have s := sumFaces my
  have v := excess8 mx
  have u := upper mx
  have many : 7 ≤ J.count 3 := by omega
  by_cases b : 2 ≤ I.count 8
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (lowGDBI @wt @hw @W @hW T hT)
      (pay (stock (a:=8) (stock (a:=1) (stock (a:=8) (Multiset.zero_le _) b (by decide)) tip (by decide)) b (by decide)) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have a : 3 ≤ I.count 7 := by omega
  by_cases c : 1 ≤ I.count 8
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (lowGDH @wt @hw @W @hW T hT)
      (pay (stock (a:=8) (stock (a:=7) (Multiset.zero_le _) a (by decide)) c (by decide)) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=1) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) leaf (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (lowFDHH @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=7) (stock (a:=7) (Multiset.zero_le _) a (by decide)) a (by decide)) a (by decide)) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=1) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) leaf (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
end

end Small

open Finset
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro I J ih hi hj sx sy one two my mx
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
  exact Small.small @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ih hi hj sx sy one two my mx
