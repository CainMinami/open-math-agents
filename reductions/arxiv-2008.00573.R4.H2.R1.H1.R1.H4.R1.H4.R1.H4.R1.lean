import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

/-!
# A marked digon with a one-sided leaf

A nested loop and a leaf supply the digon and a triangle if the
vertex mark is at least seven. A degree-three vertex can instead
be used with a parallel pair. When the maximum face degree is small,
use the degree sums to find another face and move it onto the sphere.
What remains is split by the mark and the smallest non-leaf degree.

The insertion argument uses gp4's sphere gluing and tile reader
in xa1's marked formulation.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1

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
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I →
    x ≤ 6 → (3 ∈ I → ∀ j ∈ J, j ≤ 5) → P x 2 I J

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
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I →
    7 ≤ x → 3 ∉ I → 3 ∉ J → (∃ i ∈ x ::ₘ I, 4 ≤ i ∧ i ≤ 10) → P x 2 I J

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
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I →
    11 ≤ x → (∀ i ∈ I, i=1 ∨ 11 ≤ i) → 3 ∉ J → P x 2 I J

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
theorem putpair : T 2 4 0 2 (1 ::ₘ 3 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [111, 2101, 2110] [21, 20, 10, 11, 1]
    [21, 20, 11, 10, 1] [21, 11, 1, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem putdouble : T 3 2 0 2 (3 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [1020, 1001, 1012] [12, 11, 10, 2, 1, 0]
    [12, 11, 10, 2, 1, 0] [12, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem putsquare : T 4 2 0 2 (1 ::ₘ 3 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [211, 1221, 1210, 1202] [22, 20, 12, 11, 10, 21, 1]
    [22, 21, 20, 12, 11, 10, 1] [22, 12, 11, 21, 1, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem putpent : T 4 1 0 2 (1 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [111, 1210, 1201, 2212] [22, 21, 20, 10, 11, 1]
    [22, 21, 20, 11, 10, 1] [22, 21, 11, 1, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hO hP hT in
set_option maxHeartbeats 2200000 in
theorem assemble
    (c1 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I →
    x ≤ 6 → (3 ∈ I → ∀ j ∈ J, j ≤ 5) → P x 2 I J)
    (c2 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I →
    7 ≤ x → 3 ∉ I → 3 ∉ J → (∃ i ∈ x ::ₘ I, 4 ≤ i ∧ i ≤ 10) → P x 2 I J)
    (c3 : ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I →
    11 ≤ x → (∀ i ∈ I, i=1 ∨ 11 ≤ i) → 3 ∉ J → P x 2 I J) :
  ∀ x (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = x + I.sum →
    1 ∈ I → (∃ a ∈ x ::ₘ I, 4 ≤ a) → (∃ b ∈ 2 ::ₘ J, 4 ≤ b) →
    4 ≤ x → 2 ∉ I → P x 2 I J := by
  intro x I J ih hx hi hj sx sy one mx my l no
  have hj' : ∀ j ∈ J, 1 ≤ j := fun j h => le_trans (by decide : 1 ≤ 2) (hj j h)
  have pair (three : 3 ∈ I) : 1 ::ₘ 3 ::ₘ 0 ≤ I :=
    stock (a:=1) (n:=1) (stock (a:=3) (n:=1) (Multiset.zero_le _)
      (Multiset.count_pos.mpr three) (by decide)) (Multiset.count_pos.mpr one) (by decide)
  have large (three : 3 ∈ I) (z : ℕ) (m : z ∈ J) (k : 6 ≤ z) : P x 2 I J := by
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj' sx sy
      (putpair @wt @hw @W @hW T hT) ⟨pair three,by rw [if_pos rfl]; omega⟩
      (pay (z:=z) (by simpa using m) k (by decide)) (by decide)
  by_cases small : x ≤ 6
  · by_cases h : 3 ∈ I → ∀ j ∈ J, j ≤ 5
    · exact c1 x I J ih hx hi hj sx sy one mx my l no small h
    push Not at h
    obtain ⟨three,j,m,q⟩ := h
    exact large three j m q
  obtain ⟨z,hz,k⟩ := my
  have mem := (Multiset.mem_cons.mp hz).resolve_left (by omega)
  have distinct (a : ℕ) (ha : a ∈ J) (v : z ≠ a) : z ::ₘ a ::ₘ 0 ≤ J :=
    stock (a:=z) (n:=1) (stock (a:=a) (n:=1) (Multiset.zero_le _)
      (Multiset.count_pos.mpr ha) (by simp)) (Multiset.count_pos.mpr mem)
      (by simp [v,Ne.symm v])
  by_cases t : 3 ∈ J
  · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj' sx sy
      (seven @wt @hw @W @hW T hT) ⟨by simpa using one,by rw [if_pos rfl]; omega⟩
      (pay (distinct 3 t (by omega)) (by omega) (by decide)) (by decide)
  by_cases d : 3 ∈ I
  · by_cases q : 6 ≤ z
    · exact large d z mem q
    by_cases a : 2 ∈ J
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj' sx sy
        (putdouble @wt @hw @W @hW T hT) ⟨by simpa using d,by rw [if_pos rfl]; omega⟩
        (pay (distinct 2 a (by omega)) k (by decide)) (by decide)
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem mem
    have nz : K ≠ 0 := by
      intro e
      rw [e,Multiset.sum_cons,Multiset.sum_zero] at sy
      have := Multiset.card_pos_iff_exists_mem.mpr ⟨1,one⟩
      rw [e,Multiset.card_cons,Multiset.card_zero] at sx
      omega
    obtain ⟨w,hw'⟩ := Multiset.exists_mem_of_ne_zero nz
    have h4 : 4 ≤ w := by
      have h : w ∈ z ::ₘ K := Multiset.mem_cons_of_mem hw'
      have := hj _ h
      have : w ≠ 2 := by rintro rfl; contradiction
      have : w ≠ 3 := by rintro rfl; contradiction
      omega
    have stk : w ::ₘ z ::ₘ 0 ≤ z ::ₘ K := by
      rw [Multiset.cons_swap]
      exact Multiset.cons_le_cons _ (by simpa using hw')
    rcases show z=4 ∨ z=5 by omega with rfl|rfl
    · exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj' sx sy
        (putsquare @wt @hw @W @hW T hT) ⟨pair d,by rw [if_pos rfl]; omega⟩
        (pay stk h4 (by decide)) (by decide)
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj' sx sy
      (putpent @wt @hw @W @hW T hT) ⟨pair d,by rw [if_pos rfl]; omega⟩
      (pay stk (by omega) (by decide)) (by decide)
  by_cases mid : ∃ i ∈ x ::ₘ I, 4 ≤ i ∧ i ≤ 10
  · exact c2 x I J ih hx hi hj sx sy one mx ⟨z,hz,k⟩ l no (by omega) d t mid
  push Not at mid
  refine c3 x I J ih hx hi hj sx sy one mx ⟨z,hz,k⟩ l no (mid x (Multiset.mem_cons_self _ _) l) ?_ t
  intro i h
  have := hi i h
  have : i ≠ 3 := by rintro rfl; contradiction
  have : i ≠ 2 := by rintro rfl; contradiction
  by_cases u : 4 ≤ i
  · exact Or.inr (mid i (Multiset.mem_cons_of_mem h) u)
  omega

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro c1 c2 c3 x I J ih hx hi hj sx sy one mx my l no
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
    P (by intros; rfl) T (by intros; rfl)
    c1 c2 c3 x I J ih hx hi hj sx sy one mx my l no
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
