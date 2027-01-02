import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

/-!
# The unique triangle

With one two, at least four threes, and a four or two fives on the
other side, three spheres cover the ordinary contacts. A two on a
large face and a high vertex on the unique triangle need separate
treatment, as do sparse lists. The sparse steps need no induction.

Uses the marked gluing formulation of xa1, gp4 and gp11's insertion
and tile reader, and the sphere bank from the marked induction.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
    (x ::ₘ I).count 2 = 1 →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (y ::ₘ J).count 3=1 → 2 ≤ (x ::ₘ I).count 3 →
    (x ::ₘ I).count 3 ≤ 3 → P x y I J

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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (y ::ₘ J).count 3=1 → 4 ≤ (x ::ₘ I).count 3 →
    (y ::ₘ J).count 4 = 0 → (y ::ₘ J).count 5 ≤ 1 → P x y I J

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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (y ::ₘ J).count 3=1 → 4 ≤ (x ::ₘ I).count 3 →
    x = 2 → 6 ≤ y → P x y I J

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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (y ::ₘ J).count 3=1 → 4 ≤ (x ::ₘ I).count 3 →
    4 ≤ x → y = 3 → P x y I J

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
theorem put20BB : T 2 3 2 3 (3 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1312, 2102, 3221, 2001, 1001] [32, 31, 22, 21, 20, 12, 11, 10, 1, 0]
    [32, 31, 22, 21, 20, 12, 11, 10, 1, 0] [32, 22, 12, 31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100BD : T 2 3 2 3 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [2321, 3401, 2123, 5113, 3002, 4121, 5213, 4002] [53, 51, 42, 41, 40, 32, 23, 13, 11, 12, 22, 21, 31, 30, 2, 0]
    [53, 51, 42, 41, 40, 32, 31, 30, 23, 22, 21, 13, 12, 11, 2, 0] [53, 23, 13, 42, 12, 22, 32, 2, 51, 21, 31, 41, 11, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put20BC : T 2 3 2 4 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1302, 2112, 3220, 2010, 1010] [32, 30, 22, 21, 20, 12, 11, 10, 1, 0]
    [32, 30, 22, 21, 20, 12, 11, 10, 1, 0] [32, 22, 12, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put72CD : T 3 2 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 3
    [1220, 4123, 201, 1430, 3010, 3212, 3420] [43, 42, 40, 32, 31, 30, 22, 21, 13, 12, 10, 20, 1, 0]
    [43, 42, 40, 32, 31, 30, 22, 21, 20, 13, 12, 10, 1, 0] [43, 13, 42, 32, 22, 12, 31, 21, 1, 40, 30, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100BC : T 2 3 2 5 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [2302, 3412, 2103, 5123, 3010, 4102, 5223, 4010] [53, 52, 42, 41, 40, 32, 31, 23, 22, 13, 12, 10, 20, 30, 1, 0]
    [53, 52, 42, 41, 40, 32, 31, 30, 23, 22, 20, 13, 12, 10, 1, 0] [53, 23, 13, 52, 22, 32, 42, 12, 41, 31, 1, 40, 10, 20, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put20DB : T 2 3 3 3 (2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [2312, 202, 3021, 101, 2101] [32, 31, 22, 21, 20, 11, 10, 2, 1, 0]
    [32, 31, 22, 21, 20, 11, 10, 2, 1, 0] [32, 22, 2, 31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100ED : T 2 3 3 3 (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [3021, 401, 3223, 5213, 102, 4221, 5313, 4102] [53, 51, 42, 41, 40, 33, 23, 21, 22, 32, 31, 12, 10, 2, 1, 0]
    [53, 51, 42, 41, 40, 33, 32, 31, 23, 22, 21, 12, 10, 2, 1, 0] [53, 33, 23, 42, 22, 32, 12, 2, 51, 21, 41, 31, 1, 40, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put20CC : T 2 3 3 4 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [302, 2012, 3220, 2110, 110] [32, 30, 22, 21, 20, 11, 10, 2, 1, 0]
    [32, 30, 22, 21, 20, 11, 10, 2, 1, 0] [32, 22, 2, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put20CA : T 2 3 3 0 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [312, 2002, 3221, 2101, 101] [32, 31, 22, 21, 20, 11, 10, 2, 1, 0]
    [32, 31, 22, 21, 20, 11, 10, 2, 1, 0] [32, 22, 2, 31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100DC : T 2 3 3 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [302, 3412, 203, 5223, 3110, 4202, 5023, 4110] [53, 52, 42, 41, 40, 32, 31, 11, 10, 30, 23, 22, 20, 3, 2, 0]
    [53, 52, 42, 41, 40, 32, 31, 30, 23, 22, 20, 11, 10, 3, 2, 0] [53, 23, 3, 52, 22, 42, 32, 2, 41, 31, 11, 40, 10, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100DA : T 2 3 3 0 (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [321, 3401, 223, 5213, 3102, 4221, 5013, 4102] [53, 51, 42, 41, 40, 32, 12, 10, 30, 31, 23, 21, 22, 3, 2, 1]
    [53, 51, 42, 41, 40, 32, 31, 30, 23, 22, 21, 12, 10, 3, 2, 1] [53, 23, 3, 42, 12, 32, 22, 2, 51, 21, 41, 31, 1, 40, 30, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put20AC : T 2 3 0 4 (2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1302, 2112, 3220, 2010, 1010] [32, 30, 22, 21, 20, 12, 11, 10, 1, 0]
    [32, 30, 22, 21, 20, 12, 11, 10, 1, 0] [32, 22, 12, 21, 11, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put20AA : T 2 3 0 0 (2 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1312, 2102, 3221, 2001, 1001] [32, 31, 22, 21, 20, 12, 11, 10, 1, 0]
    [32, 31, 22, 21, 20, 12, 11, 10, 1, 0] [32, 22, 12, 31, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100AB : T 2 3 0 5 (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [2320, 3410, 2123, 5103, 3012, 4120, 5203, 4012] [53, 50, 42, 41, 40, 32, 23, 13, 10, 12, 22, 20, 30, 31, 2, 1]
    [53, 50, 42, 41, 40, 32, 31, 30, 23, 22, 20, 13, 12, 10, 2, 1] [53, 23, 13, 42, 12, 22, 32, 2, 41, 31, 1, 50, 20, 30, 40, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem put100AA : T 2 3 0 0 (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [2321, 3401, 2123, 5113, 3002, 4121, 5213, 4002] [53, 51, 42, 41, 40, 32, 23, 13, 11, 12, 22, 21, 31, 30, 2, 0]
    [53, 51, 42, 41, 40, 32, 31, 30, 23, 22, 21, 13, 12, 11, 2, 0] [53, 23, 13, 42, 12, 22, 32, 2, 51, 21, 31, 41, 11, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
variable {a b s t x y l r : ℕ} {I J A B : Multiset ℕ}
theorem fitY (h : 1 ≤ (x ::ₘ I).count 3 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z)
    (low : ∀ z ∈ A, z = 3 ∨ z = 4 ∨ z = 5)
    (cnt : A.count 3 ≤ I.count 3 ∧ A.count 4 ≤ I.count 4 ∧ A.count 5 ≤ I.count 5)
    (pay : if s = 0 then a+l ≤ x ∧ l ≠ 1
           else x = s ∧ x < 6 ∧ a+l ≤ 6 ∧ l ≠ 1) : ∃ u : ℕ, ∃ K : Multiset ℕ, l ≤ u ∧ (l = 1 → ∃ z ∈ K, 3 ≤ z) ∧
    (if s = 0 then u+a else s) = x ∧
    (if s = 0 then A + K else A + ((u+a) ::ₘ K)) = I := by
  obtain ⟨_,p,hp,hpn⟩ := h
  obtain ⟨c,e,f⟩ := cnt
  have le : A ≤ I := by
    refine Multiset.le_iff_count.mpr ?_
    intro z
    by_cases k : z ∈ A
    · rcases low z k with rfl | rfl | rfl <;> assumption
    rw [Multiset.count_eq_zero_of_notMem k]
    exact Nat.zero_le _
  have eq : A + (I-A) = I := add_tsub_cancel_of_le le
  split at pay
  · rename_i hs
    exact provide x (I-A) pay.1 (by simp [hs]) (by simpa [hs] using eq)
      (fun e => False.elim (pay.2 e))
  · rename_i hs
    have pp := (Multiset.mem_cons.mp hp).resolve_left (by omega)
    have hh : p ∉ A := fun e => by have := low _ e; omega
    have spare : p ∈ I-A := by
      apply Multiset.count_pos.mp
      rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem hh,tsub_zero]
      exact Multiset.count_pos.mpr pp
    obtain ⟨K,hK⟩ := Multiset.exists_cons_of_mem spare
    rw [hK] at eq
    exact provide p K (pay.2.2.1.trans hpn) (by simpa [hs] using pay.1.symm)
      (by simpa [hs] using eq) (fun e => False.elim (pay.2.2.2 e))
include hw hW hO hP hT in
set_option maxHeartbeats 4500000 in
theorem ordinary (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (cx : 1 ≤ (x ::ₘ I).count 2 ∧ 4 ≤ (x ::ₘ I).count 3 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z)
    (cy : 1 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z)
    (stock : 1 ≤ (y ::ₘ J).count 4 ∨ 2 ≤ (y ::ₘ J).count 5)
    (h1 : ¬ (x=2 ∧ 6 ≤ y)) (h2 : ¬ (4 ≤ x ∧ y=3)) : P x y I J := by
  have tri := cy.1
  rw [Multiset.count_cons] at tri
  simp only [Multiset.count_cons] at stock
  rcases show x=2 ∨ x=3 ∨ 4 ≤ x from by omega with rfl|rfl|hx4
  · rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6 ≤ y from by omega with rfl|rfl|rfl|hy6
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put20BB @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100BD @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (put20BC @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
          (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
        (fitY cy (by decide) (by simp <;> simp at tri stock <;> omega)
          (by simp <;> omega)) (by decide +kernel)
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put72CD @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100BC @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)
    · omega
  · rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6 ≤ y from by omega with rfl|rfl|rfl|hy6
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put20DB @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100ED @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (put20CC @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
          (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
        (fitY cy (by decide) (by simp <;> simp at tri stock <;> omega)
          (by simp <;> omega)) (by decide +kernel)
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put20CA @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100DC @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put20CA @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> split_ifs at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100DA @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> split_ifs at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6 ≤ y from by omega with rfl|rfl|rfl|hy6
    · omega
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (put20AC @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
          (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
        (fitY cy (by decide) (by simp <;> simp at tri stock <;> omega)
          (by simp <;> omega)) (by decide +kernel)
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put20AA @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100AB @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> simp at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)
    · rcases stock with eq | ef
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put20AA @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> split_ifs at tri eq <;> omega)
            (by simp <;> omega)) (by decide +kernel)
      · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
          (put100AA @wt @hw @W @hW T hT) (by decide)
          (fit cx (by decide) (by decide) (by simp <;> (try split_ifs) <;> omega)
            (by simp <;> (try split_ifs) <;> omega) (by simp <;> omega))
          (fitY cy (by decide) (by simp <;> split_ifs at tri ef <;> omega)
            (by simp <;> omega)) (by decide +kernel)

end
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro low thin big face x y I J ih hx hy hi hj sx sy c t mx my nt u
  by_cases l : (x ::ₘ I).count 3 ≤ 3
  · exact low x y I J hx hy hi hj sx sy c mx my nt u l
  by_cases z : (y ::ₘ J).count 4 = 0 ∧ (y ::ₘ J).count 5 ≤ 1
  · exact thin x y I J hx hy hi hj sx sy c mx my nt (by omega) z.1 z.2
  by_cases k : x=2 ∧ 6 ≤ y
  · exact big x y I J ih hx hy hi hj sx sy c mx my nt (by omega) k.1 k.2
  by_cases w : 4 ≤ x ∧ y=3
  · exact face x y I J ih hx hy hi hj sx sy c mx my nt (by omega) w.1 w.2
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
  refine ordinary @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ⟨?_,hi,hj,sx,sy⟩ hx hy
    ⟨c.ge,by omega,mx⟩ ⟨nt.ge,my⟩ (by omega) k w
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv
    (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (hk i hi))
    (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (hl j hj))

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
