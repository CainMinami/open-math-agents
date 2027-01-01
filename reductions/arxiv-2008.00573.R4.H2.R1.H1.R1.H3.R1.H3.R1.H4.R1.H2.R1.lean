import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

/-!
# No trivalent vertices

Four spheres give three sufficient stock bounds by insertion
at the prescribed pair. The only contacts exempt from this test
are on a bivalent vertex and a nontriangle. For those, separate
the number of fours before choosing the starting strip.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1 OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 → 3 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2 ≤ (y ::ₘ J).count 3 → (x ::ₘ I).count 3=0 → (x≠2 ∨ y=3) →
    (let e := (x ::ₘ I).count 4
     let f := (x ::ₘ I).count 5
     let t := (y ::ₘ J).count 3
     (e<2 ∨ t<4) ∧ (e<1 ∨ f<2 ∨ t<7) ∧ (f<4 ∨ t<8)) → P x y I J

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
  ∀ y (I J : Multiset ℕ),
    4 ≤ y → (∀ a ∈ I, 5 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    (∃ a ∈ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2+I.sum = 2*(I.card+J.card+2) → y+J.sum = 2+I.sum →
    P 2 y I J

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
  ∀ y (I J : Multiset ℕ),
    4 ≤ y → (∀ a ∈ I, 4 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    (∃ a ∈ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2+I.sum = 2*(I.card+J.card+2) → y+J.sum = 2+I.sum →
    1 ≤ I.count 4 → I.count 4 ≤ 2 → P 2 y I J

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
  ∀ y (I J : Multiset ℕ),
    4 ≤ y → (∀ a ∈ I, 4 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    (∃ a ∈ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2+I.sum = 2*(I.card+J.card+2) → y+J.sum = 2+I.sum →
    3 ≤ I.count 4 →
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    P 2 y I J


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
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit45BB : T 2 3 2 3 (4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1001, 1332, 2332, 1231, 2102, 2001] [33, 32, 23, 22, 21, 20, 13, 12, 11, 10, 1, 0]
    [33, 32, 23, 22, 21, 20, 13, 12, 11, 10, 1, 0] [33, 23, 13, 32, 22, 12, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit73BD : T 3 2 2 3 (4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [2341, 3242, 2110, 3121, 2003, 1223, 103] [34, 32, 31, 24, 23, 22, 21, 20, 13, 12, 11, 10, 3, 0]
    [34, 32, 31, 24, 22, 23, 21, 20, 13, 12, 11, 10, 3, 0] [34, 24, 23, 13, 3, 32, 22, 12, 31, 21, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit211BB : T 2 3 2 3 (5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 7
    [2412, 3230, 4147, 1343, 1223, 4152, 2361, 2006, 306, 4314, 1575, 5457] [57, 55, 47, 45, 44, 42, 41, 36, 34, 33, 31, 30, 26, 21, 22, 17, 15, 14, 13, 12, 23, 20, 6, 0]
    [57, 55, 47, 45, 44, 42, 41, 36, 31, 34, 33, 30, 26, 21, 22, 23, 20, 17, 15, 14, 13, 12, 6, 0] [57, 47, 17, 36, 26, 6, 55, 45, 15, 44, 34, 14, 33, 23, 13, 42, 22, 12, 41, 31, 21, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit45CB : T 2 3 4 3 (2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [101, 332, 2332, 231, 2002, 2101] [33, 32, 23, 22, 21, 20, 11, 10, 3, 2, 1, 0]
    [33, 32, 23, 22, 21, 20, 11, 10, 3, 2, 1, 0] [33, 23, 3, 32, 22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit73DB : T 3 2 4 3 (2 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [2340, 3241, 2002, 3010, 2123, 213, 1023] [34, 31, 30, 24, 23, 22, 21, 20, 13, 12, 3, 2, 1, 0]
    [34, 31, 30, 24, 21, 23, 22, 20, 13, 12, 3, 2, 1, 0] [34, 24, 23, 13, 3, 22, 12, 2, 31, 21, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit45CA : T 2 3 4 0 (2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [101, 332, 2332, 231, 2002, 2101] [33, 32, 23, 22, 21, 20, 11, 10, 3, 2, 1, 0]
    [33, 32, 23, 22, 21, 20, 11, 10, 3, 2, 1, 0] [33, 23, 3, 32, 22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit161CA : T 4 2 4 0 (2 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 6
    [1301, 2023, 2424, 2313, 456, 4345, 2101, 2340, 4026, 353] [46, 45, 44, 42, 35, 34, 33, 31, 30, 24, 20, 11, 10, 21, 23, 22, 6, 5, 3, 2]
    [46, 45, 44, 42, 35, 34, 33, 31, 30, 24, 22, 23, 21, 20, 11, 10, 6, 5, 3, 2] [46, 6, 45, 35, 5, 44, 34, 24, 33, 23, 3, 42, 22, 2, 31, 21, 11, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit45AD : T 2 3 0 3 (2 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1012, 1330, 2330, 1232, 2110, 2012] [33, 30, 23, 22, 21, 20, 13, 12, 10, 11, 2, 1]
    [33, 30, 23, 22, 21, 20, 13, 12, 11, 10, 2, 1] [33, 23, 13, 22, 12, 2, 21, 11, 1, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit73CB : T 3 2 5 3 (2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [340, 3041, 202, 3210, 123, 2013, 1223] [34, 31, 30, 23, 22, 21, 20, 13, 12, 4, 1, 3, 2, 0]
    [34, 31, 30, 23, 22, 21, 20, 13, 12, 4, 1, 3, 2, 0] [34, 4, 23, 13, 3, 22, 12, 2, 31, 21, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit211DC : T 2 3 5 3 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 7
    [402, 3031, 4247, 2343, 2023, 4252, 360, 116, 1316, 4304, 2575, 5457] [57, 55, 47, 45, 44, 42, 40, 36, 34, 33, 31, 30, 27, 25, 24, 23, 22, 16, 11, 6, 1, 3, 2, 0]
    [57, 55, 47, 45, 44, 42, 40, 36, 31, 33, 34, 30, 27, 25, 24, 23, 22, 16, 11, 6, 1, 3, 2, 0] [57, 47, 27, 36, 16, 6, 55, 45, 25, 44, 34, 24, 33, 23, 3, 42, 22, 2, 31, 11, 1, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit73CA : T 3 2 5 0 (2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [340, 3041, 202, 3210, 123, 2013, 1223] [34, 31, 30, 23, 22, 21, 20, 13, 12, 4, 1, 3, 2, 0]
    [34, 31, 30, 23, 22, 21, 20, 13, 12, 4, 1, 3, 2, 0] [34, 4, 23, 13, 3, 22, 12, 2, 31, 21, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit211FA : T 2 3 5 0 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 7
    [3012, 4330, 247, 2443, 2323, 252, 3461, 3106, 1406, 414, 2575, 5057] [57, 55, 46, 44, 43, 41, 40, 36, 16, 10, 30, 33, 32, 31, 27, 25, 24, 23, 22, 7, 5, 4, 2, 1]
    [57, 55, 46, 41, 44, 43, 40, 36, 31, 32, 33, 30, 27, 25, 24, 23, 22, 16, 10, 7, 5, 4, 2, 1] [57, 27, 7, 46, 36, 16, 55, 25, 5, 44, 24, 4, 43, 33, 23, 32, 22, 2, 41, 31, 1, 40, 30, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit45AA : T 2 3 0 0 (2 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1001, 1332, 2332, 1231, 2102, 2001] [33, 32, 23, 22, 21, 20, 13, 12, 11, 10, 1, 0]
    [33, 32, 23, 22, 21, 20, 13, 12, 11, 10, 1, 0] [33, 23, 13, 32, 22, 12, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit73AB : T 3 2 0 3 (2 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [2340, 3241, 2102, 3110, 2023, 1213, 123] [34, 31, 30, 24, 23, 22, 21, 20, 13, 11, 10, 12, 3, 2]
    [34, 31, 30, 24, 21, 23, 22, 20, 13, 12, 11, 10, 3, 2] [34, 24, 23, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit211AG : T 2 3 0 3 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 7
    [2423, 3241, 4157, 1354, 1234, 4103, 2362, 2016, 316, 4325, 1570, 5407] [57, 50, 47, 45, 43, 42, 40, 36, 35, 34, 32, 31, 26, 22, 23, 17, 15, 14, 10, 13, 24, 21, 6, 1]
    [57, 50, 47, 45, 42, 43, 40, 36, 32, 35, 34, 31, 26, 22, 23, 24, 21, 17, 15, 14, 13, 10, 6, 1] [57, 47, 17, 36, 26, 6, 45, 35, 15, 34, 24, 14, 43, 23, 13, 42, 32, 22, 31, 21, 1, 50, 40, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit73AA : T 3 2 0 0 (2 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [2340, 3241, 2102, 3110, 2023, 1213, 123] [34, 31, 30, 24, 23, 22, 21, 20, 13, 11, 10, 12, 3, 2]
    [34, 31, 30, 24, 21, 23, 22, 20, 13, 12, 11, 10, 3, 2] [34, 24, 23, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem unit211AA : T 2 3 0 0 (2 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 7
    [2412, 3230, 4147, 1343, 1223, 4152, 2361, 2006, 306, 4314, 1575, 5457] [57, 55, 47, 45, 44, 42, 41, 36, 34, 33, 31, 30, 26, 21, 22, 17, 15, 14, 13, 12, 23, 20, 6, 0]
    [57, 55, 47, 45, 44, 42, 41, 36, 31, 34, 33, 30, 26, 21, 22, 23, 20, 17, 15, 14, 13, 12, 6, 0] [57, 47, 17, 36, 26, 6, 55, 45, 15, 44, 34, 14, 33, 23, 13, 42, 22, 12, 41, 31, 21, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
variable {a b s t x y l r : ℕ} {I J A B : Multiset ℕ}
theorem fitX {c d f n : ℕ} (h : c ≤ (x ::ₘ I).count 2 ∧
      d ≤ (x ::ₘ I).count 4 ∧ f ≤ (x ::ₘ I).count 5 ∧ ∃ z ∈ x ::ₘ I, n ≤ z) (hn : 6 ≤ n)
    (low : ∀ z ∈ A, z = 2 ∨ z = 4 ∨ z = 5)
    (twos : A.count 2 + (if 2 = x then 1 else 0) ≤ c ∨ A.count 2 = 0)
    (fours : A.count 4 + (if 4 = x then 1 else 0) ≤ d ∨ A.count 4 = 0)
    (fives : A.count 5 + (if 5 = x then 1 else 0) ≤ f ∨ A.count 5 = 0)
    (pay : if s = 0 then a+l ≤ x ∧ (l = 1 → x < n)
           else x = s ∧ x < n ∧ a+l ≤ n ∧ l ≠ 1) : ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I := by
  obtain ⟨hc,hd,hf,⟨p,hp,hpn⟩⟩ := h
  rw [Multiset.count_cons] at hc hd hf
  have le : A ≤ I := by
    refine Multiset.le_iff_count.mpr ?_
    intro z
    by_cases k : z ∈ A
    · rcases low z k with rfl | rfl | rfl <;> omega
    · rw [Multiset.count_eq_zero_of_notMem k]
      exact Nat.zero_le _
  have eq : A + (I-A) = I := add_tsub_cancel_of_le le
  have spare (hn' : x < n) : p ∈ I-A := by
    have pp := (Multiset.mem_cons.mp hp).resolve_left (by omega)
    have hh : p ∉ A := fun e => by have := low _ e; omega
    apply Multiset.count_pos.mp
    rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem hh,tsub_zero]
    exact Multiset.count_pos.mpr pp
  split at pay
  · rename_i hs
    exact provide x (I-A) pay.1 (by simp [hs]) (by simpa [hs] using eq)
      (fun e => ⟨p,spare (pay.2 e),by omega⟩)
  · rename_i hs
    obtain ⟨K,hK⟩ := Multiset.exists_cons_of_mem (spare pay.2.1)
    rw [hK] at eq
    exact provide p K (pay.2.2.1.trans hpn) (by simpa [hs] using pay.1.symm)
      (by simpa [hs] using eq) (fun e => False.elim (pay.2.2.2 e))

include hw hW hO hP hT in
set_option maxHeartbeats 2500000 in
theorem block0 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum)
    (xx : x=2 ∨ x=4 ∨ x=5 ∨ 6≤x) (hy : 3≤y) (k : x≠2 ∨ y=3)
    (cx : 1 ≤ (x ::ₘ I).count 2 ∧ 2 ≤ (x ::ₘ I).count 4 ∧ 0 ≤ (x ::ₘ I).count 5 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z)
    (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 4 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) : P x y I J := by
  rcases xx with rfl|rfl|rfl|hi
  · obtain rfl : y=3 := k.resolve_left (by simp)
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45BB @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45CB @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (unit45CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45AD @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45AD @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (unit45AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit45AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)

include hw hW hO hP hT in
set_option maxHeartbeats 2500000 in
theorem block1 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum)
    (xx : x=2 ∨ x=4 ∨ x=5 ∨ 6≤x) (hy : 3≤y) (k : x≠2 ∨ y=3)
    (cx : 1 ≤ (x ::ₘ I).count 2 ∧ 1 ≤ (x ::ₘ I).count 4 ∧ 2 ≤ (x ::ₘ I).count 5 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z)
    (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 7 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) : P x y I J := by
  rcases xx with rfl|rfl|rfl|hi
  · obtain rfl : y=3 := k.resolve_left (by simp)
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73BD @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73DB @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit161CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit161CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73CB @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73CA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73AB @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit73AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)

include hw hW hO hP hT in
set_option maxHeartbeats 2500000 in
theorem block2 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum)
    (xx : x=2 ∨ x=4 ∨ x=5 ∨ 6≤x) (hy : 3≤y) (k : x≠2 ∨ y=3)
    (cx : 1 ≤ (x ::ₘ I).count 2 ∧ 0 ≤ (x ::ₘ I).count 4 ∧ 4 ≤ (x ::ₘ I).count 5 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z)
    (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 8 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) (ne : x≠4) : P x y I J := by
  rcases xx with rfl|rfl|rfl|hi
  · obtain rfl : y=3 := k.resolve_left (by simp)
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit211BB @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
  · contradiction
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit211DC @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (unit211FA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit211FA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ 5 ≤ y by omega with rfl|rfl|h
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit211AG @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (unit211AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (unit211AA @wt @hw @W @hW T hT) (by decide)
        (fitX cx (by decide) (by decide) (by rw [if_neg (show 2≠x by omega)]; decide) (by rw [if_neg (show 4≠x by omega)]; decide) (by rw [if_neg (show 5≠x by omega)]; decide) (by simp <;> omega))
        (fit cy (by decide) (by decide) (by rw [if_neg (show 2≠y by omega)]; decide) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp <;> omega))
        (by decide +kernel)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro terminal noFour small many x y I J ih hx hy hi hj sx sy c t mx my mt z
  have nz : ∀ a ∈ x ::ₘ I, a ≠ 3 := by
    intro a ha e
    subst a
    have := Multiset.count_pos.mpr ha
    omega
  by_cases one : x=2 ∧ 4≤y
  · obtain ⟨rfl,hy4⟩ := one
    have lo : ∀ a ∈ I, 4 ≤ a := by
      intro a h
      have := nz a (Multiset.mem_cons_of_mem h)
      have l := hi _ h
      by_cases u : a=2
      · subst a
        have := Multiset.count_pos.mpr h
        rw [Multiset.count_cons_self] at c
        omega
      omega
    obtain ⟨b,hb,lb⟩ := mx
    have m : ∃ i ∈ I, 6 ≤ i := ⟨b,(Multiset.mem_cons.mp hb).resolve_left (by omega),lb⟩
    by_cases e : I.count 4=0
    · refine noFour y I J hy4 ?_ hj m my sx sy
      intro a h
      have := lo a h
      by_cases u : a=4
      · subst a
        have := Multiset.count_pos.mpr h
        omega
      omega
    by_cases v : 2 < I.count 4
    · exact many y I J hy4 lo hj m my sx sy v ih
    exact small y I J hy4 lo hj m my sx sy (by omega) (by omega)
  have k : x≠2 ∨ y=3 := by omega
  have xx : x=2 ∨ x=4 ∨ x=5 ∨ 6≤x := by
    have := nz x (Multiset.mem_cons_self _ _)
    omega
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
  have d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum := by
    refine ⟨?_,hi,hj,sx,sy⟩
    intro u v K L lt hu hv hk hl
    exact ih u v K L lt hu hv
      (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (hk i hi))
      (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (hl j hj))
  by_cases a : 2≤(x ::ₘ I).count 4 ∧ 4≤(y ::ₘ J).count 3
  · exact block0 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) d xx hy k
      ⟨c.ge,a.1,Nat.zero_le _,mx⟩ ⟨Nat.zero_le _,a.2,my⟩
  by_cases b : 1≤(x ::ₘ I).count 4 ∧ 2≤(x ::ₘ I).count 5 ∧ 7≤(y ::ₘ J).count 3
  · exact block1 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) d xx hy k
      ⟨c.ge,b.1,b.2.1,mx⟩ ⟨Nat.zero_le _,b.2.2,my⟩
  by_cases r : 4≤(x ::ₘ I).count 5 ∧ 8≤(y ::ₘ J).count 3
  · have ne : x≠4 := by
      intro e
      apply b
      exact ⟨Multiset.count_pos.mpr (by simp [e]),by omega,by omega⟩
    exact block2 @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) d xx hy k
      ⟨c.ge,Nat.zero_le _,r.1,mx⟩ ⟨Nat.zero_le _,r.2,my⟩ ne
  exact terminal x y I J hx hy hi hj sx sy c t mx my mt z k (by dsimp only; omega)

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
