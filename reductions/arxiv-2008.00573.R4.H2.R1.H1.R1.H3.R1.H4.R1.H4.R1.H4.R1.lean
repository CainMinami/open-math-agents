import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-!
# Mixed profiles with a three

With four or more twos the marked vertex has degree three, and
a second vertex pays for a pendant or theta configuration.
For up to three twos distinguish the cubic case by the face bound
eight. The fourth branch has a vertex of degree at least four.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
open Finset

def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, b ≤ 5) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    4≤(x ::ₘ I).count 2 → x=3 → (∃ a ∈ x ::ₘ I, 4≤a) → P x y I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, b ≤ 5) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (∀ a∈x ::ₘ I, a≤3) → (∀ b∈y ::ₘ J, b≤8) → P x y I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, b ≤ 5) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (∀ a∈x ::ₘ I, a≤3) → (x ::ₘ I).count 2≤3 → (∃ b∈y ::ₘ J, 9≤b) → P x y I J

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0)+(if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 4 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 4 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    2 ∈ x ::ₘ I → (∃ b ∈ y ::ₘ J, b ≤ 5) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    3∈x ::ₘ I → (x ::ₘ I).count 2≤3 → (∃ a∈x ::ₘ I, 4≤a) → P x y I J

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
  intro a b c d x y I J ih hx hy hi hj sx sy tw lo up th h
  by_cases w : (x ::ₘ I).count 2 ≤ 3
  · by_cases v : ∃ a ∈ x ::ₘ I, 4≤a
    · exact d x y I J ih hx hy hi hj sx sy tw lo up th w v
    have l : ∀ a∈x ::ₘ I, a≤3 := by
      intro i m
      by_contra g
      exact v ⟨i,m,by omega⟩
    by_cases t : ∃ b ∈ y ::ₘ J, 9≤b
    · exact c x y I J ih hx hy hi hj sx sy tw lo up l w t
    refine b x y I J ih hx hy hi hj sx sy tw lo up l ?_
    intro i m
    by_contra g
    exact t ⟨i,m,by omega⟩
  obtain ⟨rfl,v⟩ := h.resolve_left w
  exact a 3 y I J ih hx hy hi hj sx sy tw lo up (by omega) rfl v
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
