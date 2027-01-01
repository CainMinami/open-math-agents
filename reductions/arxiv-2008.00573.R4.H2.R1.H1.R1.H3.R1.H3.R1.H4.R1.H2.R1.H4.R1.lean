import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-!
# Bivalent incidence with at least three fours

Use seven placements of six sphere pieces. The wheel with ears
on opposite edges has two bivalents on the same hexagon. Either
that hexagon or one of its adjacent triangles takes the join.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1 OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1 OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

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
  ∀ y (I J : Multiset ℕ),
    4 ≤ y → (∀ a ∈ I, 4 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    (∃ a ∈ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2+I.sum = 2*(I.card+J.card+2) → y+J.sum = 2+I.sum →
    3 ≤ I.count 4 →
    y ≤ 5 → (y=4 → J.count 3 < 4) →
    (y=5 → (I.count 4 < 4 ∨ J.count 3 < 5) ∧ (I.count 5 < 2 ∨ J.count 3 < 6)) → P 2 y I J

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
    4 ≤ y → (∀ a ∈ I, 4 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    (∃ a ∈ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2+I.sum = 2*(I.card+J.card+2) → y+J.sum = 2+I.sum →
    3 ≤ I.count 4 →
    6 ≤ y → J.count 3 ≤ 7 →
    (7 ≤ J.count 3 → 5 ≤ I.count 4 → y=6 ∧ ∀ z ∈ J, z=3) → P 2 y I J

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
    3 ≤ I.count 4 →
    6 ≤ y → I.count 4 ≤ 4 → I.count 5 ≤ 1 → (I.count 5 = 1 → I.count 4 = 3) → P 2 y I J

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
    y=6 → (∀ z ∈ J, z=3) → I.count 5=0 → P 2 y I J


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
set_option maxHeartbeats 3500000 in
theorem patch137 : T 4 2 2 4 (4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 5
    [3451, 1410, 102, 3435, 2334, 1224, 2020, 1314, 2430] [45, 43, 41, 40, 35, 34, 33, 31, 24, 23, 22, 20, 14, 12, 11, 10, 2, 0]
    [45, 43, 41, 40, 35, 33, 34, 31, 24, 23, 22, 20, 14, 12, 11, 10, 2, 0] [45, 35, 34, 24, 14, 43, 33, 23, 22, 12, 2, 41, 31, 11, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem patch193 : T 4 2 2 5 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [4223, 1231, 2001, 1443, 101, 4525, 3454, 1304, 5306, 5220, 3565] [56, 55, 52, 50, 45, 44, 43, 42, 36, 35, 34, 30, 23, 22, 21, 20, 14, 13, 11, 10, 1, 0]
    [56, 55, 52, 50, 45, 44, 43, 42, 36, 35, 34, 30, 23, 22, 21, 20, 14, 13, 11, 10, 1, 0] [56, 36, 55, 45, 35, 44, 34, 14, 43, 23, 13, 52, 42, 22, 21, 11, 1, 50, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem patch233 : T 2 3 2 5 (4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 7
    [2001, 1001, 5362, 2334, 5657, 1241, 4675, 1342, 4363, 5102, 5470, 2430, 5456] [67, 65, 57, 56, 55, 52, 50, 47, 45, 46, 43, 40, 36, 34, 33, 32, 24, 23, 21, 20, 14, 12, 11, 10, 1, 0]
    [67, 65, 57, 55, 56, 52, 50, 47, 45, 46, 43, 40, 36, 33, 34, 32, 24, 23, 21, 20, 14, 12, 11, 10, 1, 0] [67, 57, 47, 56, 46, 36, 65, 55, 45, 34, 24, 14, 43, 33, 23, 52, 32, 12, 21, 11, 1, 50, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem patch246 : T 4 4 2 0 (4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 8
    [3461, 1223, 4540, 1353, 4686, 5127, 6578, 6365, 6157, 4080, 5008, 2524, 2331, 4241] [68, 67, 66, 65, 58, 57, 54, 52, 50, 48, 46, 41, 36, 35, 33, 31, 24, 22, 17, 15, 13, 12, 23, 21, 44, 40, 8, 0]
    [68, 67, 66, 65, 58, 57, 52, 54, 50, 48, 46, 41, 44, 40, 36, 35, 33, 31, 24, 22, 23, 21, 17, 15, 13, 12, 8, 0] [68, 58, 48, 8, 67, 57, 17, 66, 46, 36, 65, 35, 15, 54, 44, 24, 33, 23, 13, 52, 22, 12, 41, 31, 21, 50, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem patch238 : T 3 5 2 0 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 7
    [4617, 5627, 5303, 2532, 2343, 3150, 2441, 6212, 4345, 1475, 5106, 576, 167] [67, 62, 61, 57, 56, 53, 52, 50, 47, 45, 44, 41, 35, 34, 24, 21, 22, 23, 33, 30, 17, 15, 10, 16, 7, 6]
    [67, 62, 61, 57, 56, 52, 53, 50, 47, 45, 44, 41, 35, 34, 33, 30, 24, 23, 22, 21, 17, 16, 15, 10, 7, 6] [67, 57, 47, 17, 7, 56, 16, 6, 45, 35, 15, 44, 34, 24, 53, 33, 23, 62, 52, 22, 61, 41, 21, 50, 30, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem wheelA : T 2 3 2 6 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 6
    [6260, 6160, 1262, 310, 410, 3414, 1525, 2523, 3534, 2330, 4545, 1450] [66, 60, 55, 54, 53, 52, 45, 44, 41, 40, 34, 33, 31, 26, 16, 10, 15, 12, 22, 23, 20, 30, 1, 0]
    [66, 60, 55, 54, 53, 52, 45, 44, 41, 40, 34, 33, 31, 30, 26, 22, 23, 20, 16, 12, 15, 10, 1, 0] [66, 26, 16, 55, 45, 15, 54, 44, 34, 53, 33, 23, 52, 22, 12, 41, 31, 1, 60, 10, 40, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem wheelG : T 2 6 2 0 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 6
    [6206, 6106, 1202, 316, 416, 3414, 1525, 2523, 3534, 2336, 4545, 1456] [66, 60, 55, 54, 53, 52, 46, 45, 44, 41, 36, 26, 20, 16, 15, 12, 10, 22, 23, 33, 34, 31, 6, 1]
    [66, 60, 55, 54, 53, 52, 46, 45, 44, 41, 36, 33, 34, 31, 26, 23, 22, 20, 16, 15, 12, 10, 6, 1] [66, 16, 46, 26, 36, 6, 55, 45, 15, 54, 44, 34, 53, 33, 23, 52, 22, 12, 41, 31, 1, 60, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
variable {a b s t x y l r : ℕ} {I J A B : Multiset ℕ}
theorem fitJ {n : ℕ} (big : A.count 3 + (if l = 1 then 1 else 0) ≤ J.count 3)
    (tri : ∀ z ∈ A, z=3)
    (pay : if s = 0 then a+l ≤ y else y=s ∧ a+l ≤ n ∧ 4 ≤ n ∧ ∃ z ∈ J, n ≤ z) :
    ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = y ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = J := by
  have le : A ≤ J := by
    refine Multiset.le_iff_count.mpr ?_
    intro z
    by_cases k : z ∈ A
    · rw [tri z k]
      omega
    · rw [Multiset.count_eq_zero_of_notMem k]
      exact Nat.zero_le _
  have eq : A + (J-A) = J := add_tsub_cancel_of_le le
  have keep (h : l=1) : 3 ∈ J-A := by
    rw [if_pos h] at big
    apply Multiset.count_pos.mp
    rw [Multiset.count_sub]
    omega
  split at pay
  · rename_i hs
    exact provide y (J-A) pay (by simp [hs]) (by simpa [hs] using eq)
      (fun h => ⟨3,keep h,le_rfl⟩)
  · rename_i hs
    obtain ⟨r,c,b,p,hp,hpn⟩ := pay
    have z : p ∈ J-A := by
      apply Multiset.count_pos.mp
      have nn : p ∉ A := fun e => by have := tri _ e; omega
      rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem nn,tsub_zero]
      exact Multiset.count_pos.mpr hp
    obtain ⟨K,hK⟩ := Multiset.exists_cons_of_mem z
    rw [hK] at eq
    refine provide p K (c.trans hpn) (by simpa [hs] using r.symm)
      (by simpa [hs] using eq) ?_
    intro h
    have t := keep h
    rw [hK] at t
    exact ⟨3,(Multiset.mem_cons.mp t).resolve_left (by omega),le_rfl⟩

theorem parity (hi : ∀ z ∈ I, 4 ≤ z) (h : ∀ z ∈ I, z≤6) :
    ∃ k : ℕ, I.sum = 2*k + I.count 5 := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons z I ih =>
    obtain ⟨k,w⟩ := ih (fun i u => hi _ (Multiset.mem_cons_of_mem u))
      (fun i u => h _ (Multiset.mem_cons_of_mem u))
    have l := hi z (Multiset.mem_cons_self _ _)
    have r := h z (Multiset.mem_cons_self _ _)
    rcases show z=4 ∨ z=5 ∨ z=6 by omega with rfl|rfl|rfl
    · exact ⟨k+2,by simp; omega⟩
    · exact ⟨k+2,by simp; omega⟩
    · exact ⟨k+3,by simp; omega⟩


include hw hW hO hP hT in
set_option maxHeartbeats 5000000 in
theorem doPatches (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum)
    (hy : 4≤y) (hi : ∀ z ∈ I, 4≤z) (mx : ∃ z ∈ I, 6≤z) (my : ∃ z ∈ y ::ₘ J, 6≤z)
    (e : 3 ≤ I.count 4) (cf : y = 4 ∧ 4 ≤ J.count 3 ∨
      y = 5 ∧ 4 ≤ I.count 4 ∧ 5 ≤ J.count 3 ∨
      y = 5 ∧ 2 ≤ I.count 5 ∧ 6 ≤ J.count 3 ∨
      6 ≤ y ∧ 2 ≤ I.count 5 ∧ 8 ≤ J.count 3 ∨
      6 ≤ y ∧ I.count 5 = 1 ∧ 4 ≤ I.count 4 ∧ 8 ≤ J.count 3 ∨
      y = 6 ∧ 5 ≤ I.count 4 ∧ 7 ≤ J.count 3 ∧ (∃ z ∈ J, 4≤z) ∨
      7 ≤ y ∧ 5 ≤ I.count 4 ∧ 7 ≤ J.count 3)
    (hx : x=2) : P x y I J := by
  subst x
  have c : ∀ {k f n : ℕ}, k ≤ I.count 4 → f ≤ I.count 5 → (∃ z ∈ I, n≤z) →
      1 ≤ (2 ::ₘ I).count 2 ∧ k ≤ (2 ::ₘ I).count 4 ∧ f ≤ (2 ::ₘ I).count 5 ∧ ∃ z ∈ 2 ::ₘ I, n≤z := by
    rintro k f n u v ⟨z,h,w⟩
    exact ⟨by simp,by simpa,by simpa,z,Multiset.mem_cons_of_mem h,w⟩
  rcases cf with a|a|a|a|a|a|a
  · have z : ∃ z ∈ J, 6≤z := by
      obtain ⟨z,h,w⟩ := my
      exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),w⟩
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
      (patch137 @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=3) (f:=0) (by omega) (by omega) mx) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=6) (by simp; omega) (by decide) (by rw [if_neg (by decide)]; exact ⟨by omega,by decide,by decide,z⟩))
      (by decide +kernel)
  · have z : ∃ z ∈ J, 6≤z := by
      obtain ⟨z,h,w⟩ := my
      exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),w⟩
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
      (patch193 @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=4) (f:=0) (by omega) (by omega) mx) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=6) (by simp; omega) (by decide) (by rw [if_neg (by decide)]; exact ⟨by omega,by decide,by decide,z⟩))
      (by decide +kernel)
  · have z : ∃ z ∈ J, 6≤z := by
      obtain ⟨z,h,w⟩ := my
      exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),w⟩
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
      (patch233 @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=3) (f:=2) (by omega) (by omega) mx) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=6) (by simp; omega) (by decide) (by rw [if_neg (by decide)]; exact ⟨by omega,by decide,by decide,z⟩))
      (by decide +kernel)
  · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
      (patch246 @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=3) (f:=2) (by omega) (by omega) mx) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=4) (by simp; omega) (by decide) (by simp; omega))
      (by decide +kernel)
  · have high : ∃ z ∈ I, 7 ≤ z := by
      by_contra! m
      obtain ⟨k,w⟩ := parity hi (fun i h => Nat.le_of_lt_succ (m i h))
      have s := d.2.2.2.1
      omega
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
      (patch238 @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=4) (f:=1) (by omega) (by omega) high) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=4) (by simp; omega) (by decide) (by simp; omega))
      (by decide +kernel)
  · have z := a.2.2.2
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
      (wheelA @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=5) (f:=0) (by omega) (by omega) mx) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=4) (by simp; omega) (by decide) (by rw [if_neg (by decide)]; exact ⟨by omega,by decide,by decide,z⟩))
      (by decide +kernel)
  · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
      (wheelG @wt @hw @W @hW T hT) (by decide)
      (fitX (c (k:=5) (f:=0) (by omega) (by omega) mx) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))
      (fitJ (n:=4) (by simp; omega) (by decide) (by simp; omega))
      (by decide +kernel)

end

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro low short small only y I J hy hi hj mx my sx sy e ih
  by_cases h : y = 4 ∧ 4 ≤ J.count 3 ∨
      y = 5 ∧ 4 ≤ I.count 4 ∧ 5 ≤ J.count 3 ∨
      y = 5 ∧ 2 ≤ I.count 5 ∧ 6 ≤ J.count 3 ∨
      6 ≤ y ∧ 2 ≤ I.count 5 ∧ 8 ≤ J.count 3 ∨
      6 ≤ y ∧ I.count 5 = 1 ∧ 4 ≤ I.count 4 ∧ 8 ≤ J.count 3 ∨
      y = 6 ∧ 5 ≤ I.count 4 ∧ 7 ≤ J.count 3 ∧ (∃ z ∈ J, 4≤z) ∨
      7 ≤ y ∧ 5 ≤ I.count 4 ∧ 7 ≤ J.count 3
  swap
  · by_cases b : y ≤ 5
    · exact low y I J hy hi hj mx my sx sy e b (by omega) (by omega)
    have single (ht : 7 ≤ J.count 3) (he : 5 ≤ I.count 4) : y=6 ∧ ∀ z ∈ J, z=3 := by
      have eq : y=6 := by omega
      refine ⟨eq,fun z hz => ?_⟩
      have l := hj _ hz
      by_contra k
      exact h (.inr (.inr (.inr (.inr (.inr (.inl ⟨eq,he,ht,z,hz,by omega⟩))))))
    by_cases t : J.count 3 ≤ 7
    · exact short y I J hy hi hj mx my sx sy e (by omega) t single
    by_cases f : 5 ≤ I.count 4
    · obtain ⟨r,u⟩ := single (by omega) f
      exact only y I J hy hi hj mx my sx sy e r u (by omega)
    exact small y I J hy hi hj mx my sx sy e (by omega) (by omega) (by omega) (by omega)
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
  refine doPatches @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    ⟨?_,fun i l => Nat.le_trans (by decide) (hi i l),hj,sx,sy⟩ hy hi mx my e h rfl
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv (fun i l => Nat.le_trans (by decide) (hk i l))
    (fun i l => Nat.le_trans (by decide) (hl i l))
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
