import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1

/-!
# One or two threes on the side of maximum five

For a sufficiently large supply of fours and opposite threes,
twenty-four placements use spherical insertions with both marks.
The other ranges separate few fours from few opposite threes.
Uses the marked gluing lemma, the stock argument of gp11 and
the tile reader of gp4 and gp11.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    (x ::ₘ I).count 3 = 1 → (x ::ₘ I).count 4 ≤ 4 → P x y I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    (x ::ₘ I).count 3 = 2 → (x ::ₘ I).count 4 ≤ 3 → P x y I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    (x ::ₘ I).count 3 = 1 → 5 ≤ (x ::ₘ I).count 4 → (y ::ₘ J).count 3 ≤ 5 → P x y I J

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d=x ::ₘ I ∧ univ.val.map t=y ::ₘ J ∧ d i=x ∧ t j=y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a)=g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2≤u → 2≤v → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤j) →
      u + K.sum=2*(K.card + L.card + 2) → v + L.sum=u + K.sum → P u v K L) →
    3≤x → 3≤y → (∀ a ∈ I, 3≤a) → (∀ b ∈ J, 3≤b) →
    x + I.sum=2*(I.card + J.card + 2) → y + J.sum=x + I.sum →
    (∀ i ∈ x ::ₘ I, i≤5) → (∃ i ∈ x ::ₘ I, i ≠ 4) → (∃ i ∈ x ::ₘ I, i ≠ 3) →
    (∃ j ∈ y ::ₘ J, 6≤j) →
    (x ::ₘ I).count 3 = 2 → 4 ≤ (x ::ₘ I).count 4 → (y ::ₘ J).count 3 ≤ 3 → P x y I J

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
theorem use133 : T 2 4 3 3 (4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [4160, 4516, 2145, 4321, 235, 4223, 1005, 3516, 2342, 3164, 403] [56, 51, 46, 43, 42, 41, 40, 36, 34, 31, 32, 25, 24, 22, 23, 16, 14, 15, 10, 5, 3, 0]
    [56, 51, 46, 41, 42, 43, 40, 36, 34, 32, 31, 25, 24, 23, 22, 16, 14, 15, 10, 5, 3, 0] [56, 46, 36, 16, 25, 15, 5, 34, 24, 14, 43, 23, 3, 42, 32, 22, 51, 41, 31, 40, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use233 : T 2 4 3 3 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [223, 1234, 2414, 130, 3002, 2321, 1304, 4341] [44, 41, 34, 32, 31, 30, 24, 23, 21, 22, 14, 13, 10, 3, 2, 0]
    [44, 41, 34, 31, 32, 30, 24, 23, 22, 21, 14, 13, 10, 3, 2, 0] [44, 34, 24, 14, 23, 13, 3, 32, 22, 2, 41, 31, 21, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use134 : T 3 3 3 4 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [1242, 5160, 3162, 2413, 5365, 4550, 3212, 243, 4315, 4003, 1040] [56, 55, 50, 45, 43, 41, 40, 36, 35, 32, 31, 24, 23, 21, 22, 16, 12, 14, 10, 4, 3, 0]
    [56, 55, 50, 45, 41, 43, 40, 36, 35, 32, 31, 24, 23, 22, 21, 16, 12, 14, 10, 4, 3, 0] [56, 36, 16, 55, 45, 35, 24, 14, 4, 43, 23, 3, 32, 22, 12, 41, 31, 21, 50, 40, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use234 : T 2 3 3 4 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [2010, 1213, 1323, 4304, 2440, 3243, 3002, 121] [44, 40, 34, 33, 32, 30, 24, 23, 21, 20, 13, 12, 11, 2, 1, 0]
    [44, 40, 34, 33, 32, 30, 24, 23, 21, 20, 13, 12, 11, 2, 1, 0] [44, 34, 24, 33, 23, 13, 32, 12, 2, 21, 11, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use135 : T 2 3 3 5 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 6 7
    [1212, 220, 2306, 5445, 4364, 3547, 5030, 6507, 5153, 3607, 4115, 1023, 2416] [67, 60, 57, 55, 54, 53, 50, 46, 45, 44, 41, 37, 34, 36, 30, 26, 22, 21, 20, 15, 13, 11, 12, 3, 2, 0]
    [67, 60, 57, 54, 55, 53, 50, 46, 44, 45, 41, 37, 34, 36, 30, 26, 21, 22, 20, 15, 13, 12, 11, 3, 2, 0] [67, 57, 37, 46, 36, 26, 55, 45, 15, 54, 44, 34, 53, 13, 3, 22, 12, 2, 41, 21, 11, 60, 50, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use235 : T 2 3 3 5 (3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 5
    [2321, 4550, 2020, 1440, 1334, 1030, 332, 4314, 4215, 2505] [55, 50, 45, 44, 41, 40, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 10, 3, 2, 0]
    [55, 50, 45, 41, 44, 40, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 10, 3, 2, 0] [55, 45, 25, 44, 34, 14, 33, 13, 3, 32, 22, 2, 41, 31, 21, 50, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use136 : T 3 4 3 0 (4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [1202, 2304, 5463, 3414, 1562, 5223, 2434, 351, 416, 3150, 1065] [56, 53, 52, 46, 44, 43, 41, 35, 34, 31, 30, 24, 23, 22, 20, 16, 12, 10, 15, 6, 5, 1]
    [56, 53, 52, 46, 43, 44, 41, 35, 31, 34, 30, 24, 23, 22, 20, 16, 15, 12, 10, 6, 5, 1] [56, 46, 16, 6, 35, 15, 5, 44, 34, 24, 53, 43, 23, 52, 22, 12, 41, 31, 1, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use236 : T 2 4 3 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [1223, 234, 2414, 1030, 3102, 2321, 304, 4341] [44, 41, 34, 32, 31, 30, 24, 23, 21, 22, 13, 12, 10, 4, 3, 0]
    [44, 41, 34, 31, 32, 30, 24, 23, 22, 21, 13, 12, 10, 4, 3, 0] [44, 34, 24, 4, 23, 13, 3, 32, 22, 12, 41, 31, 21, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use143 : T 2 4 4 3 (3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [4060, 4516, 2045, 4321, 1235, 4223, 105, 3516, 2342, 3064, 1403] [56, 51, 46, 43, 42, 41, 40, 36, 34, 31, 32, 25, 24, 22, 23, 15, 13, 10, 6, 4, 5, 0]
    [56, 51, 46, 41, 42, 43, 40, 36, 34, 32, 31, 25, 24, 23, 22, 15, 13, 10, 6, 4, 5, 0] [56, 46, 36, 6, 25, 15, 5, 34, 24, 4, 43, 23, 13, 42, 32, 22, 51, 41, 31, 40, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use243 : T 2 4 4 3 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [1323, 2334, 3414, 1230, 102, 3021, 2004, 4041] [44, 41, 34, 33, 32, 31, 24, 23, 20, 13, 12, 10, 4, 1, 2, 0]
    [44, 41, 34, 33, 32, 31, 24, 23, 20, 13, 12, 10, 4, 1, 2, 0] [44, 34, 24, 4, 33, 23, 13, 32, 12, 2, 41, 31, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use144 : T 2 3 4 4 (3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [1431, 2045, 2114, 3462, 4560, 403, 3005, 4212, 134, 3560, 2325] [56, 50, 46, 43, 42, 41, 40, 36, 35, 32, 30, 25, 24, 22, 21, 14, 11, 13, 5, 4, 3, 0]
    [56, 50, 46, 42, 41, 43, 40, 36, 32, 35, 30, 25, 24, 22, 21, 14, 13, 11, 5, 4, 3, 0] [56, 46, 36, 35, 25, 5, 24, 14, 4, 43, 13, 3, 42, 32, 22, 41, 21, 11, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use244 : T 2 3 4 4 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [110, 2013, 2323, 4304, 440, 3043, 3102, 1221] [44, 40, 34, 33, 32, 30, 23, 22, 21, 12, 11, 10, 4, 3, 1, 0]
    [44, 40, 34, 33, 32, 30, 23, 22, 21, 12, 11, 10, 4, 3, 1, 0] [44, 34, 4, 33, 23, 3, 32, 22, 12, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use145 : T 2 2 4 5 (3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [404, 2123, 5460, 4354, 4250, 121, 2335, 314, 2020, 5460, 1331] [56, 50, 46, 45, 44, 40, 35, 34, 33, 31, 25, 23, 22, 20, 13, 12, 11, 4, 1, 2, 0]
    [56, 50, 46, 45, 44, 40, 35, 34, 33, 31, 25, 23, 22, 20, 13, 12, 11, 4, 1, 2, 0] [56, 46, 45, 35, 25, 44, 34, 4, 33, 23, 13, 22, 12, 2, 31, 11, 1, 50, 40, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use245 : T 2 3 4 5 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 5
    [321, 4550, 120, 2440, 2334, 2130, 1332, 4314, 4015, 505] [55, 50, 45, 44, 41, 40, 34, 33, 32, 31, 24, 23, 20, 13, 12, 10, 5, 1, 2, 0]
    [55, 50, 45, 41, 44, 40, 34, 33, 32, 31, 24, 23, 20, 13, 12, 10, 5, 1, 2, 0] [55, 45, 5, 44, 34, 24, 33, 23, 13, 32, 12, 2, 41, 31, 1, 50, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use146 : T 2 4 4 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [4060, 4516, 2045, 4321, 1235, 4223, 105, 3516, 2342, 3064, 1403] [56, 51, 46, 43, 42, 41, 40, 36, 34, 31, 32, 25, 24, 22, 23, 15, 13, 10, 6, 4, 5, 0]
    [56, 51, 46, 41, 42, 43, 40, 36, 34, 32, 31, 25, 24, 23, 22, 15, 13, 10, 6, 4, 5, 0] [56, 46, 36, 6, 25, 15, 5, 34, 24, 4, 43, 23, 13, 42, 32, 22, 51, 41, 31, 40, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use246 : T 2 4 4 0 (3 ::ₘ 3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [1023, 2034, 414, 1230, 3102, 321, 2304, 4341] [44, 41, 34, 32, 31, 30, 24, 23, 20, 13, 10, 12, 4, 3, 2, 1]
    [44, 41, 34, 31, 32, 30, 24, 23, 20, 13, 12, 10, 4, 3, 2, 1] [44, 34, 24, 4, 23, 13, 3, 32, 12, 2, 41, 31, 1, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use153 : T 2 4 5 3 (3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [260, 516, 3245, 421, 1335, 323, 2105, 4516, 3442, 4264, 1003] [56, 51, 46, 44, 42, 41, 35, 34, 33, 32, 26, 24, 25, 20, 15, 13, 10, 6, 1, 2, 3, 0]
    [56, 51, 46, 44, 42, 41, 35, 34, 33, 32, 26, 24, 25, 20, 15, 13, 10, 6, 1, 2, 3, 0] [56, 46, 26, 6, 35, 25, 15, 44, 34, 24, 33, 13, 3, 42, 32, 2, 51, 41, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use253 : T 2 4 0 3 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [223, 1234, 2404, 131, 3012, 2320, 1314, 4340] [44, 40, 34, 32, 31, 30, 24, 23, 20, 22, 14, 13, 11, 3, 2, 1]
    [44, 40, 34, 31, 32, 30, 24, 23, 22, 20, 14, 13, 11, 3, 2, 1] [44, 34, 24, 14, 23, 13, 3, 32, 22, 2, 31, 11, 1, 40, 30, 20] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use154 : T 2 3 5 4 (3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [1031, 2345, 2114, 4062, 560, 3003, 4305, 212, 3134, 4560, 2425] [56, 50, 46, 45, 42, 40, 35, 34, 33, 30, 25, 24, 22, 21, 14, 13, 11, 6, 2, 1, 3, 0]
    [56, 50, 46, 42, 45, 40, 35, 34, 33, 30, 25, 24, 22, 21, 14, 13, 11, 6, 2, 1, 3, 0] [56, 46, 6, 45, 35, 25, 34, 24, 14, 33, 13, 3, 42, 22, 2, 21, 11, 1, 50, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use254 : T 2 3 0 4 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [2010, 1213, 1323, 4304, 2440, 3243, 3002, 121] [44, 40, 34, 33, 32, 30, 24, 23, 21, 20, 13, 12, 11, 2, 1, 0]
    [44, 40, 34, 33, 32, 30, 24, 23, 21, 20, 13, 12, 11, 2, 1, 0] [44, 34, 24, 33, 23, 13, 32, 12, 2, 21, 11, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use155 : T 2 2 5 5 (3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [2004, 3123, 5060, 454, 350, 2121, 3435, 2414, 3220, 5060, 1431] [56, 50, 45, 44, 43, 41, 35, 33, 32, 30, 24, 21, 13, 12, 11, 22, 20, 6, 5, 4, 0]
    [56, 50, 45, 44, 43, 41, 35, 33, 32, 30, 24, 21, 22, 20, 13, 12, 11, 6, 5, 4, 0] [56, 6, 45, 35, 5, 44, 24, 4, 43, 33, 13, 32, 22, 12, 41, 21, 11, 50, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use255 : T 2 3 0 5 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 5
    [2321, 4550, 2020, 1440, 1334, 1030, 332, 4314, 4215, 2505] [55, 50, 45, 44, 41, 40, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 10, 3, 2, 0]
    [55, 50, 45, 41, 44, 40, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 10, 3, 2, 0] [55, 45, 25, 44, 34, 14, 33, 13, 3, 32, 22, 2, 41, 31, 21, 50, 40, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use156 : T 2 4 5 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [260, 516, 3245, 421, 1335, 323, 2105, 4516, 3442, 4264, 1003] [56, 51, 46, 44, 42, 41, 35, 34, 33, 32, 26, 24, 25, 20, 15, 13, 10, 6, 1, 2, 3, 0]
    [56, 51, 46, 44, 42, 41, 35, 34, 33, 32, 26, 24, 25, 20, 15, 13, 10, 6, 1, 2, 3, 0] [56, 46, 26, 6, 35, 25, 15, 44, 34, 24, 33, 13, 3, 42, 32, 2, 51, 41, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem use256 : T 2 4 0 0 (3 ::ₘ 3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [223, 1234, 2414, 130, 3002, 2321, 1304, 4341] [44, 41, 34, 32, 31, 30, 24, 23, 21, 22, 14, 13, 10, 3, 2, 0]
    [44, 41, 34, 31, 32, 30, 24, 23, 22, 21, 14, 13, 10, 3, 2, 0] [44, 34, 24, 14, 23, 13, 3, 32, 22, 2, 41, 31, 21, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build33 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 3+I.sum)
    (hx : ((3 ::ₘ I).count 3 = 1 ∧ 5 ≤ (3 ::ₘ I).count 4 ∧
      1 ≤ (3 ::ₘ I).count 5 ∧ 6 ≤ (3 ::ₘ J).count 3) ∨
      ((3 ::ₘ I).count 3 = 2 ∧ 4 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ J).count 3))
    (g : ∃ i ∈ 3 ::ₘ J, 6 ≤ i) : P 3 3 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use133 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (Multiset.zero_le _) (show 1 ≤ I.count 5 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use233 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build34 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 3+I.sum)
    (hx : ((3 ::ₘ I).count 3 = 1 ∧ 5 ≤ (3 ::ₘ I).count 4 ∧
      1 ≤ (3 ::ₘ I).count 5 ∧ 6 ≤ (4 ::ₘ J).count 3) ∨
      ((3 ::ₘ I).count 3 = 2 ∧ 4 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ J).count 3))
    (g : ∃ i ∈ 4 ::ₘ J, 6 ≤ i) : P 3 4 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use134 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 5 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use234 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build35 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 3+I.sum)
    (hx : ((3 ::ₘ I).count 3 = 1 ∧ 5 ≤ (3 ::ₘ I).count 4 ∧
      1 ≤ (3 ::ₘ I).count 5 ∧ 6 ≤ (5 ::ₘ J).count 3) ∨
      ((3 ::ₘ I).count 3 = 2 ∧ 4 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ J).count 3))
    (g : ∃ i ∈ 5 ::ₘ J, 6 ≤ i) : P 3 5 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use135 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (Multiset.zero_le _) (show 1 ≤ I.count 5 by omega) (by decide)) (show 5 ≤ I.count 4 by omega) (by decide)) (show 5 ≤ I.count 4 by omega) (by decide)) (show 5 ≤ I.count 4 by omega) (by decide)) (show 5 ≤ I.count 4 by omega) (by decide)) (show 5 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use235 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build36 {I J : Multiset ℕ} {y : ℕ} (hy : 6 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 3+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 3+I.sum)
    (hx : ((3 ::ₘ I).count 3 = 1 ∧ 5 ≤ (3 ::ₘ I).count 4 ∧
      1 ≤ (3 ::ₘ I).count 5 ∧ 6 ≤ (y ::ₘ J).count 3) ∨
      ((3 ::ₘ I).count 3 = 2 ∧ 4 ≤ (3 ::ₘ I).count 4 ∧ 4 ≤ (y ::ₘ J).count 3))
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i) : P 3 y I J := by
  have ne : 3 ≠ y := by omega
  simp [ne] at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use136 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 5 by omega) (by decide)) (by decide) (by decide))
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)),by change 4+2 ≤ y; omega⟩ (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use236 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)),by change 4+2 ≤ y; omega⟩ (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build43 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 4+I.sum)
    (hx : ((4 ::ₘ I).count 3 = 1 ∧ 5 ≤ (4 ::ₘ I).count 4 ∧
      1 ≤ (4 ::ₘ I).count 5 ∧ 6 ≤ (3 ::ₘ J).count 3) ∨
      ((4 ::ₘ I).count 3 = 2 ∧ 4 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ J).count 3))
    (g : ∃ i ∈ 3 ::ₘ J, 6 ≤ i) : P 4 3 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use143 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (Multiset.zero_le _) (show 1 ≤ I.count 5 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use243 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build44 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 4+I.sum)
    (hx : ((4 ::ₘ I).count 3 = 1 ∧ 5 ≤ (4 ::ₘ I).count 4 ∧
      1 ≤ (4 ::ₘ I).count 5 ∧ 6 ≤ (4 ::ₘ J).count 3) ∨
      ((4 ::ₘ I).count 3 = 2 ∧ 4 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ J).count 3))
    (g : ∃ i ∈ 4 ::ₘ J, 6 ≤ i) : P 4 4 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use144 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (Multiset.zero_le _) (show 1 ≤ I.count 5 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use244 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build45 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 4+I.sum)
    (hx : ((4 ::ₘ I).count 3 = 1 ∧ 5 ≤ (4 ::ₘ I).count 4 ∧
      1 ≤ (4 ::ₘ I).count 5 ∧ 6 ≤ (5 ::ₘ J).count 3) ∨
      ((4 ::ₘ I).count 3 = 2 ∧ 4 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ J).count 3))
    (g : ∃ i ∈ 5 ::ₘ J, 6 ≤ i) : P 4 5 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use145 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (Multiset.zero_le _) (show 1 ≤ I.count 5 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use245 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build46 {I J : Multiset ℕ} {y : ℕ} (hy : 6 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 4+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 4+I.sum)
    (hx : ((4 ::ₘ I).count 3 = 1 ∧ 5 ≤ (4 ::ₘ I).count 4 ∧
      1 ≤ (4 ::ₘ I).count 5 ∧ 6 ≤ (y ::ₘ J).count 3) ∨
      ((4 ::ₘ I).count 3 = 2 ∧ 4 ≤ (4 ::ₘ I).count 4 ∧ 4 ≤ (y ::ₘ J).count 3))
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i) : P 4 y I J := by
  have ne : 3 ≠ y := by omega
  simp [ne] at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use146 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=5) (Multiset.zero_le _) (show 1 ≤ I.count 5 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)),by change 4+2 ≤ y; omega⟩ (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use246 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)),by change 4+2 ≤ y; omega⟩ (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build53 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : 3+J.sum = 5+I.sum)
    (hx : ((5 ::ₘ I).count 3 = 1 ∧ 5 ≤ (5 ::ₘ I).count 4 ∧
      1 ≤ (5 ::ₘ I).count 5 ∧ 6 ≤ (3 ::ₘ J).count 3) ∨
      ((5 ::ₘ I).count 3 = 2 ∧ 4 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (3 ::ₘ J).count 3))
    (g : ∃ i ∈ 3 ::ₘ J, 6 ≤ i) : P 5 3 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use153 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use253 @wt @hw @W @hW T hT)
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)),by change 2+2 ≤ 5; decide⟩
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build54 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : 4+J.sum = 5+I.sum)
    (hx : ((5 ::ₘ I).count 3 = 1 ∧ 5 ≤ (5 ::ₘ I).count 4 ∧
      1 ≤ (5 ::ₘ I).count 5 ∧ 6 ≤ (4 ::ₘ J).count 3) ∨
      ((5 ::ₘ I).count 3 = 2 ∧ 4 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (4 ::ₘ J).count 3))
    (g : ∃ i ∈ 4 ::ₘ J, 6 ≤ i) : P 5 4 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use154 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use254 @wt @hw @W @hW T hT)
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)),by change 2+2 ≤ 5; decide⟩
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (show 3 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build55 {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : 5+J.sum = 5+I.sum)
    (hx : ((5 ::ₘ I).count 3 = 1 ∧ 5 ≤ (5 ::ₘ I).count 4 ∧
      1 ≤ (5 ::ₘ I).count 5 ∧ 6 ≤ (5 ::ₘ J).count 3) ∨
      ((5 ::ₘ I).count 3 = 2 ∧ 4 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (5 ::ₘ J).count 3))
    (g : ∃ i ∈ 5 ::ₘ J, 6 ≤ i) : P 5 5 I J := by
  have high : ∃ z ∈ J, 6 ≤ z := by
    obtain ⟨z,h,k⟩ := g
    exact ⟨z,(Multiset.mem_cons.mp h).resolve_left (by omega),k⟩
  simp at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use155 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (show 5 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use255 @wt @hw @W @hW T hT)
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 3 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)),by change 2+2 ≤ 5; decide⟩
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.fit high (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (by simp) (by decide) (by decide)) (by decide)
include hw hW hO hP hT in
set_option maxHeartbeats 1800000 in
theorem build56 {I J : Multiset ℕ} {y : ℕ} (hy : 6 ≤ y)
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : 5+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = 5+I.sum)
    (hx : ((5 ::ₘ I).count 3 = 1 ∧ 5 ≤ (5 ::ₘ I).count 4 ∧
      1 ≤ (5 ::ₘ I).count 5 ∧ 6 ≤ (y ::ₘ J).count 3) ∨
      ((5 ::ₘ I).count 3 = 2 ∧ 4 ≤ (5 ::ₘ I).count 4 ∧ 4 ≤ (y ::ₘ J).count 3))
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i) : P 5 y I J := by
  have ne : 3 ≠ y := by omega
  simp [ne] at hx
  rcases hx with h|h
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use156 @wt @hw @W @hW T hT)
      (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.pay (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (show 1 ≤ I.count 3 by omega) (by decide)) (show 4 ≤ I.count 4 by omega) (by decide)) (by decide) (by decide))
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)) (show 6 ≤ J.count 3 by omega) (by decide)),by change 4+2 ≤ y; omega⟩ (by decide)
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (use256 @wt @hw @W @hW T hT)
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=4) (Multiset.zero_le _) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 4 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)) (show 2 ≤ I.count 3 by omega) (by decide)),by change 2+2 ≤ 5; decide⟩
      ⟨(OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.stock (a:=3) (Multiset.zero_le _) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)) (show 4 ≤ J.count 3 by omega) (by decide)),by change 4+2 ≤ y; omega⟩ (by decide)
include hw hW hO hP hT in
theorem assemble {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, 1 ≤ i) (hj : ∀ j ∈ J, 1 ≤ j)
    (sx : x+I.sum = 2*(I.card + J.card + 2)) (sy : y+J.sum = x+I.sum)
    (hx : ((x ::ₘ I).count 3 = 1 ∧ 5 ≤ (x ::ₘ I).count 4 ∧
      1 ≤ (x ::ₘ I).count 5 ∧ 6 ≤ (y ::ₘ J).count 3) ∨
      ((x ::ₘ I).count 3 = 2 ∧ 4 ≤ (x ::ₘ I).count 4 ∧ 4 ≤ (y ::ₘ J).count 3))
    (g : ∃ i ∈ y ::ₘ J, 6 ≤ i)
    (q : 3≤x ∧ x≤5) (r : 3≤y) : P x y I J := by
  rcases show x=3 ∨ x=4 ∨ x=5 by omega with rfl|rfl|rfl <;>
    rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6≤y by omega with rfl|rfl|rfl|u
  · exact build33 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build34 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build35 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build36 @wt @hw @W @hW @O @hO P hP T hT u ih hi hj sx sy hx g
  · exact build43 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build44 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build45 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build46 @wt @hw @W @hW @O @hO P hP T hT u ih hi hj sx sy hx g
  · exact build53 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build54 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build55 @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy hx g
  · exact build56 @wt @hw @W @hW @O @hO P hP T hT u ih hi hj sx sy hx g
end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro a b c d x y I J ih hx hy hi hj sx sy bx nx mx g lo up
  have h : ∀ i ∈ x ::ₘ I, 3 ≤ i ∧ i ≤ 5 := by
    intro i l
    exact ⟨(Multiset.mem_cons.mp l).elim (fun e => e.symm ▸ hx) (hi i),bx i l⟩
  have s : (x ::ₘ I).sum = 2*((x ::ₘ I).card + (y ::ₘ J).card) := by
    simp only [Multiset.card_cons,Multiset.sum_cons]
    omega
  have f := (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1.totals h).2
  by_cases u : (x ::ₘ I).count 3=1 ∧ (x ::ₘ I).count 4 ≤ 4
  · exact a x y I J ih hx hy hi hj sx sy bx nx mx g u.1 u.2
  by_cases v : (x ::ₘ I).count 3=2 ∧ (x ::ₘ I).count 4 ≤ 3
  · exact b x y I J ih hx hy hi hj sx sy bx nx mx g v.1 v.2
  by_cases q : (x ::ₘ I).count 3=1 ∧ (y ::ₘ J).count 3 ≤ 5
  · exact c x y I J ih hx hy hi hj sx sy bx nx mx g q.1 (by omega) q.2
  by_cases r : (x ::ₘ I).count 3=2 ∧ (y ::ₘ J).count 3 ≤ 3
  · exact d x y I J ih hx hy hi hj sx sy bx nx mx g r.1 (by omega) r.2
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
  exact assemble @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ih
    (fun i l => Nat.le_trans (by decide) (hi i l)) (fun j l => Nat.le_trans (by decide) (hj j l))
    sx sy (by omega) g (h x (Multiset.mem_cons_self _ _)) hy

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
