import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
# A marked five and a high vertex

Use sphere insertions to exclude sixes and most fours, and after
the maximum reaches twelve exclude unmarked twos and threes.
From eighteen on, even three leaves or two with an extra digon
permit induction. The residual unbounded case has at most two
leaves and asks for direct existence.

This uses xa1's marked formulation and the gluing and sphere
lemmas of gp4 and gp11.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1 OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
  ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    (∃ i ∈ I, 10 ≤ i) → (∀ i ∈ I, i ≤ 11) → P 5 2 I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
  ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → J.count 2 ≤ 1 → (2 ∈ J → 4 ∉ I) →
    (∃ i ∈ I, 12 ≤ i) → (∀ i ∈ I, i ≤ 17) → P 5 2 I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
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
  ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → J.count 2 ≤ 1 → (2 ∈ J → 4 ∉ I) →
    I.count 1 ≤ 2 → (2 ≤ I.count 1 → 2 ∉ J) → (∃ i ∈ I, 18 ≤ i) → P 5 2 I J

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
theorem sixB : T 6 1 5 2 (1 ::ₘ 6 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3010, 3002, 3223, 3031, 234, 242, 2245, 2155] [36, 33, 32, 31, 30, 15, 25, 24, 23, 22, 4, 3, 2, 1, 0]
    [36, 33, 32, 31, 30, 25, 24, 23, 22, 15, 4, 3, 2, 1, 0] [36, 25, 15, 24, 4, 33, 23, 3, 32, 22, 2, 31, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem threeE : T 7 1 5 2 (4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 8
    [4418, 4112, 4023, 4234, 4345, 4151, 1356, 1062, 367, 270, 203, 2374] [48, 45, 44, 43, 42, 41, 37, 36, 35, 34, 27, 24, 23, 20, 16, 15, 11, 12, 7, 6, 2, 3, 0]
    [48, 45, 44, 43, 42, 41, 37, 36, 35, 34, 27, 24, 23, 20, 16, 15, 12, 11, 7, 6, 2, 3, 0] [48, 37, 27, 7, 36, 16, 6, 45, 35, 15, 44, 34, 24, 43, 23, 3, 42, 12, 2, 41, 11, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twoE : T 6 1 5 2 (4 ::ₘ 4 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 8
    [4418, 4312, 4123, 4034, 4341, 3045, 3256, 3162, 1267, 1073, 270, 205] [48, 44, 43, 42, 41, 36, 35, 34, 31, 32, 27, 26, 25, 20, 17, 16, 12, 13, 7, 3, 4, 5, 0]
    [48, 44, 43, 42, 41, 36, 35, 34, 32, 31, 27, 26, 25, 20, 17, 16, 13, 12, 7, 3, 4, 5, 0] [48, 27, 17, 7, 36, 26, 16, 35, 25, 5, 44, 34, 4, 43, 13, 3, 42, 32, 12, 41, 31, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem lowB : T 10 1 5 2 (1 ::ₘ 2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3012, 3323, 3133, 3020, 3004, 3245, 3051, 254] [36, 35, 34, 13, 33, 32, 31, 30, 25, 24, 5, 4, 1, 2, 0]
    [36, 35, 34, 33, 31, 32, 30, 25, 24, 13, 5, 4, 1, 2, 0] [36, 35, 25, 5, 34, 24, 4, 33, 13, 32, 2, 31, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem midB : T 9 1 5 2 (1 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3012, 3323, 3133, 3024, 3245, 3051, 250, 204] [36, 35, 34, 13, 33, 32, 31, 25, 24, 20, 5, 1, 2, 4, 0]
    [36, 35, 34, 33, 32, 31, 25, 24, 20, 13, 5, 1, 2, 4, 0] [36, 35, 25, 5, 34, 24, 4, 33, 13, 32, 2, 31, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem digons : T 10 1 5 2 (1 ::ₘ 0) (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 6
    [2001, 205, 2012, 2023, 2035, 2234, 2144, 2256] [26, 25, 14, 24, 23, 22, 21, 20, 5, 3, 2, 1, 0]
    [26, 25, 24, 23, 22, 21, 20, 14, 5, 3, 2, 1, 0] [26, 25, 5, 24, 14, 23, 3, 22, 2, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem twigs : T 13 1 5 2 (1 ::ₘ 1 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 7
    [3001, 306, 3012, 3024, 3323, 3133, 3046, 3345, 3255, 3367] [37, 36, 25, 35, 34, 13, 33, 32, 31, 30, 6, 4, 2, 1, 0]
    [37, 36, 35, 34, 33, 32, 31, 30, 25, 13, 6, 4, 2, 1, 0] [37, 36, 6, 35, 25, 34, 4, 33, 13, 32, 2, 31, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem extraE : T 10 1 5 2 (1 ::ₘ 4 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 7
    [3002, 306, 3223, 2021, 3235, 3334, 3144, 2015, 3056, 3367] [37, 36, 35, 14, 34, 33, 32, 30, 25, 23, 22, 21, 6, 5, 1, 2, 0]
    [37, 36, 35, 34, 33, 32, 30, 25, 23, 22, 21, 14, 6, 5, 1, 2, 0] [37, 36, 6, 35, 25, 5, 34, 14, 33, 23, 32, 22, 2, 21, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem triple : T 16 1 5 2 (1 ::ₘ 1 ::ₘ 1 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 8
    [4001, 407, 4013, 4412, 4122, 4035, 4434, 4244, 4057, 4456, 4366, 4478] [48, 47, 36, 46, 45, 24, 44, 43, 12, 42, 41, 40, 7, 5, 3, 1, 0]
    [48, 47, 46, 45, 44, 43, 42, 41, 40, 36, 24, 12, 7, 5, 3, 1, 0] [48, 47, 7, 46, 36, 45, 5, 44, 24, 43, 3, 42, 12, 41, 1, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 4200000 in
theorem build
    (c1 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    (∃ i ∈ I, 10 ≤ i) → (∀ i ∈ I, i ≤ 11) → P 5 2 I J)
    (c2 : ∀ (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → J.count 2 ≤ 1 → (2 ∈ J → 4 ∉ I) →
    (∃ i ∈ I, 12 ≤ i) → (∀ i ∈ I, i ≤ 17) → P 5 2 I J)
    (c3 : ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → J.count 2 ≤ 1 → (2 ∈ J → 4 ∉ I) →
    I.count 1 ≤ 2 → (2 ≤ I.count 1 → 2 ∉ J) → (∃ i ∈ I, 18 ≤ i) → P 5 2 I J)
    {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 5 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 5 + I.sum)
    (tip : 1 ∈ I) (no : 1 ∉ J) (lo : ∀ j ∈ J, j ≤ 3) (seven : 7 ∉ I)
    (hi10 : ∃ i ∈ I, 10 ≤ i) : P 5 2 I J := by
  have s := sumFaces lo
  have b1 := Multiset.count_pos.mpr tip
  by_cases h6 : 6 ∈ I
  · have b6 := Multiset.count_pos.mpr h6
    have a : (1 ::ₘ 6 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=6) (Multiset.zero_le _) b6 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (sixB @wt @hw @W @hW T hT) (fit hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases e : 3 ≤ I.count 4
  · have b4 := e
    have a : (4 ::ₘ 4 ::ₘ 4 ::ₘ 0) ≤ I := (stock (a:=4) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) b4 (by decide)) b4 (by decide)) b4 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 8 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (threeE @wt @hw @W @hW T hT) (fit hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases q : 2 ≤ I.count 4 ∧ 5 ∈ I
  · have b4 := q.1
    have b5 := Multiset.count_pos.mpr q.2
    have a : (4 ::ₘ 4 ::ₘ 5 ::ₘ 0) ≤ I := (stock (a:=4) (stock (a:=4) (stock (a:=5) (Multiset.zero_le _) b5 (by decide)) b4 (by decide)) b4 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 8 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (twoE @wt @hw @W @hW T hT) (fit hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have v : 2 ≤ I.count 4 → 5 ∉ I := fun p r => q ⟨p,r⟩
  by_cases l : ∀ i ∈ I, i ≤ 11
  · exact c1 I J ih hi hj sx sy tip no lo seven h6 (by omega) v hi10 l
  push Not at l
  by_cases hc : 2 ∈ I
  · have b2 := Multiset.count_pos.mpr hc
    have a : (1 ::ₘ 2 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=2) (Multiset.zero_le _) b2 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (lowB @wt @hw @W @hW T hT) (fit l a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases hd : 3 ∈ I
  · have b3 := Multiset.count_pos.mpr hd
    have a : (1 ::ₘ 3 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=3) (Multiset.zero_le _) b3 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (midB @wt @hw @W @hW T hT) (fit l a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases rd : 2 ≤ J.count 2
  · have a : (1 ::ₘ 0) ≤ I := (stock (a:=1) (Multiset.zero_le _) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 4 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (digons @wt @hw @W @hW T hT) (fit l a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases ue : 2 ∈ J ∧ 4 ∈ I
  · have rd := Multiset.count_pos.mpr ue.1
    have b4 := Multiset.count_pos.mpr ue.2
    have a : (1 ::ₘ 4 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) b4 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (extraE @wt @hw @W @hW T hT) (fit l a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have w : 2 ∈ J → 4 ∉ I := fun p r => ue ⟨p,r⟩
  by_cases m : ∀ i ∈ I, i ≤ 17
  · exact c2 I J ih hi hj sx sy tip no lo seven h6 (by omega) v hc hd (by omega) w l m
  push Not at m
  by_cases br : 2 ≤ I.count 1 ∧ 2 ∈ J
  · have rd := Multiset.count_pos.mpr br.2
    have b1 := br.1
    have a : (1 ::ₘ 1 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=1) (Multiset.zero_le _) b1 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (twigs @wt @hw @W @hW T hT) (fit m a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases b : 3 ≤ I.count 1
  · have b1 := b
    have a : (1 ::ₘ 1 ::ₘ 1 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=1) (stock (a:=1) (Multiset.zero_le _) b1 (by decide)) b1 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 8 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (triple @wt @hw @W @hW T hT) (fit m a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  exact c3 I J hi hj sx sy tip no lo seven h6 (by omega) v hc hd (by omega) w
    (by omega) (fun p r => br ⟨p,r⟩) m

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro c1 c2 c3 I J ih hi hj sx sy tip no lo seven hi10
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
  exact build @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    c1 c2 c3 ih hi hj sx sy tip no lo seven hi10
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
