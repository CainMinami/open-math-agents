import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-!
# Maximum ten or eleven

If a spare two or three occurs, remove simultaneous fours, fives
and spare digons by sphere insertions. Otherwise separate the two
possible maxima after bounding the digon count and certain
coexistences involving small labels. The resulting problems
require direct existence at the marked contact.

Uses xa1's marked predicate and sphere lemmas by gp4 and gp11.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1 OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1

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
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    (∀ i ∈ I, i ≤ 11) → 4 ∉ I → 5 ∉ I → 2 ∉ J →
    I.count 3 ≤ 1 → (3 ∈ I → 2 ∉ I ∧ 11 ∉ I) → P 5 2 I J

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
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → (∀ i ∈ I, i ≤ 10) → 10 ∈ I →
    J.count 2 ≤ 2 → (2 ∈ J → 8 ∉ I ∧ I.count 4 ≤ 1 ∧ (4 ∈ I → I.count 5 ≤ 1)) →
    (2 ≤ J.count 2 → 4 ∉ I ∧ 5 ∉ I) → P 5 2 I J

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
    2 ∉ I → 3 ∉ I → (∀ i ∈ I, i ≤ 11) → 11 ∈ I →
    J.count 2 ≤ 2 → (2 ∈ J → 8 ∉ I ∧ I.count 4 ≤ 1 ∧ (4 ∈ I → I.count 5 ≤ 1)) →
    (2 ≤ J.count 2 → 4 ∉ I ∧ 5 ∉ I) → P 5 2 I J

theorem spare {I A : Multiset ℕ} {n a x : ℕ}
    (m : ∃ z ∈ I, n ≤ z) (l : A ≤ I) (u : ∀ i ∈ A, i ≤ 8)
    (t : a+2 ≤ n ∧ 9 ≤ n) (g : x ≠ 0) :
    A ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-A, a+2 ≤ i) := by
  obtain ⟨i,hi,h⟩ := m
  rw [if_neg g]
  refine ⟨l,rfl,i,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=A) (a:=i)
    (by intro e; have := u i e; omega)]
  simpa using Multiset.count_pos.mpr hi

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
theorem cd : T 8 1 5 2 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3020, 3003, 3134, 3045, 3251, 2052, 143] [36, 35, 34, 33, 32, 31, 30, 25, 21, 22, 14, 13, 5, 4, 3, 2, 0]
    [36, 35, 34, 33, 31, 32, 30, 25, 22, 21, 14, 13, 5, 4, 3, 2, 0] [36, 35, 25, 5, 34, 14, 4, 33, 13, 3, 32, 22, 2, 31, 21, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ce : T 7 1 5 2 (2 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3023, 3134, 3045, 3251, 2050, 2002, 143] [36, 35, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 5, 4, 3, 2, 0]
    [36, 35, 34, 33, 32, 31, 25, 21, 22, 20, 14, 13, 5, 4, 3, 2, 0] [36, 35, 25, 5, 34, 14, 4, 33, 13, 3, 32, 22, 2, 31, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem cf : T 6 1 5 2 (2 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3020, 3003, 3231, 2034, 2145, 2052, 154] [36, 33, 32, 31, 30, 25, 24, 23, 21, 22, 15, 14, 5, 4, 3, 2, 0]
    [36, 33, 31, 32, 30, 25, 24, 23, 22, 21, 15, 14, 5, 4, 3, 2, 0] [36, 25, 15, 5, 24, 14, 4, 33, 23, 3, 32, 22, 2, 31, 21, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem dd : T 7 1 5 2 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3010, 3002, 3123, 3234, 3041, 245, 152, 1253] [36, 34, 33, 32, 31, 30, 25, 24, 23, 15, 13, 12, 5, 4, 2, 1, 0]
    [36, 34, 33, 32, 31, 30, 25, 24, 23, 15, 13, 12, 5, 4, 2, 1, 0] [36, 25, 15, 5, 34, 24, 4, 33, 23, 13, 32, 12, 2, 31, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem de : T 6 1 5 2 (3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3012, 3123, 3234, 3041, 240, 205, 152, 1253] [36, 34, 33, 32, 31, 25, 24, 23, 20, 15, 13, 12, 5, 2, 1, 4, 0]
    [36, 34, 33, 32, 31, 25, 23, 24, 20, 15, 13, 12, 5, 2, 1, 4, 0] [36, 25, 15, 5, 34, 24, 4, 33, 23, 13, 32, 12, 2, 31, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem df : T 5 1 5 2 (3 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 6
    [3316, 3212, 3023, 3231, 2034, 2145, 2052, 150, 104] [36, 33, 32, 31, 25, 24, 23, 21, 22, 15, 14, 10, 5, 2, 3, 4, 0]
    [36, 33, 32, 31, 25, 24, 23, 22, 21, 15, 14, 10, 5, 2, 3, 4, 0] [36, 25, 15, 5, 24, 14, 4, 33, 23, 3, 32, 22, 2, 31, 21, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem extraDigon : T 6 1 5 2 (3 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 5
    [2002, 204, 2123, 1021, 1013, 2034, 2245] [25, 24, 23, 22, 20, 13, 12, 11, 4, 3, 1, 2, 0]
    [25, 24, 23, 22, 20, 13, 12, 11, 4, 3, 1, 2, 0] [25, 24, 4, 23, 13, 3, 22, 12, 2, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem rrr : T 7 1 5 2 (0) (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 5
    [1001, 104, 1012, 1023, 1034, 1145] [15, 14, 13, 12, 11, 10, 4, 3, 2, 1, 0]
    [15, 14, 13, 12, 11, 10, 4, 3, 2, 1, 0] [15, 14, 4, 13, 3, 12, 2, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem rre : T 7 1 5 2 (4 ::ₘ 0) (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 6
    [2003, 205, 2131, 1032, 2114, 1024, 2045, 2256] [26, 25, 24, 23, 21, 20, 14, 11, 13, 12, 5, 4, 2, 3, 0]
    [26, 25, 24, 21, 23, 20, 14, 12, 13, 11, 5, 4, 2, 3, 0] [26, 25, 5, 24, 14, 4, 23, 13, 3, 12, 2, 21, 11, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem rrf : T 6 1 5 2 (5 ::ₘ 0) (2 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 6
    [2003, 204, 2135, 1031, 1012, 1024, 1245, 2256] [26, 25, 24, 23, 20, 15, 14, 13, 12, 11, 4, 2, 1, 3, 0]
    [26, 25, 24, 23, 20, 15, 14, 13, 12, 11, 4, 2, 1, 3, 0] [26, 25, 15, 24, 14, 4, 23, 13, 3, 12, 2, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ri : T 6 1 5 2 (1 ::ₘ 8 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 7
    [3002, 305, 3226, 2021, 2013, 2035, 2234, 2144, 2356, 3367] [37, 36, 35, 32, 30, 26, 25, 14, 24, 23, 22, 21, 5, 3, 1, 2, 0]
    [37, 36, 35, 32, 30, 26, 25, 24, 23, 22, 21, 14, 5, 3, 1, 2, 0] [37, 36, 26, 35, 25, 5, 24, 14, 23, 3, 32, 22, 2, 21, 1, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem ree : T 7 1 5 2 (4 ::ₘ 4 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 7
    [3002, 306, 3123, 1024, 3235, 2131, 2114, 2045, 3056, 3367] [37, 36, 35, 33, 32, 30, 25, 24, 23, 21, 14, 11, 13, 12, 6, 5, 4, 2, 0]
    [37, 36, 35, 33, 32, 30, 25, 24, 23, 21, 14, 12, 13, 11, 6, 5, 4, 2, 0] [37, 36, 6, 35, 25, 5, 24, 14, 4, 33, 23, 13, 32, 12, 2, 21, 11, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem reff : T 7 1 5 2 (4 ::ₘ 5 ::ₘ 5 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 9
    [4002, 407, 4223, 2025, 4338, 3234, 3146, 1241, 1215, 1056, 3067, 3478, 4489] [49, 48, 47, 43, 42, 40, 38, 37, 36, 34, 33, 25, 24, 23, 22, 21, 16, 14, 11, 15, 7, 6, 5, 2, 0]
    [49, 48, 47, 43, 42, 40, 38, 37, 36, 34, 33, 25, 22, 23, 24, 21, 16, 15, 14, 11, 7, 6, 5, 2, 0] [49, 48, 38, 47, 37, 7, 36, 16, 6, 25, 15, 5, 34, 24, 14, 43, 33, 23, 42, 22, 2, 21, 11, 40, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem rc : T 7 1 5 2 (2 ::ₘ 0) (2 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 5
    [2002, 241, 2021, 134, 203, 1234, 2252] [25, 24, 23, 22, 21, 20, 14, 13, 4, 3, 1, 2, 0]
    [25, 24, 23, 21, 22, 20, 14, 13, 4, 3, 1, 2, 0] [25, 24, 14, 4, 23, 13, 3, 22, 2, 21, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 4500000 in
theorem splitCases
    (c1 : ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    (∀ i ∈ I, i ≤ 11) → 4 ∉ I → 5 ∉ I → 2 ∉ J →
    I.count 3 ≤ 1 → (3 ∈ I → 2 ∉ I ∧ 11 ∉ I) → P 5 2 I J)
    (c2 : ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → (∀ i ∈ I, i ≤ 10) → 10 ∈ I →
    J.count 2 ≤ 2 → (2 ∈ J → 8 ∉ I ∧ I.count 4 ≤ 1 ∧ (4 ∈ I → I.count 5 ≤ 1)) →
    (2 ≤ J.count 2 → 4 ∉ I ∧ 5 ∉ I) → P 5 2 I J)
    (c3 : ∀ (I J : Multiset ℕ),
    (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    5 + I.sum = 2*(I.card + J.card + 2) → 2 + J.sum = 5 + I.sum →
    1 ∈ I → 1 ∉ J → (∀ j ∈ J, j ≤ 3) → 7 ∉ I → 6 ∉ I →
    I.count 4 ≤ 2 → (2 ≤ I.count 4 → 5 ∉ I) →
    2 ∉ I → 3 ∉ I → (∀ i ∈ I, i ≤ 11) → 11 ∈ I →
    J.count 2 ≤ 2 → (2 ∈ J → 8 ∉ I ∧ I.count 4 ≤ 1 ∧ (4 ∈ I → I.count 5 ≤ 1)) →
    (2 ≤ J.count 2 → 4 ∉ I ∧ 5 ∉ I) → P 5 2 I J)
    {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 5 + I.sum = 2*(I.card + J.card + 2)) (sy : 2 + J.sum = 5 + I.sum)
    (tip : 1 ∈ I) (no : 1 ∉ J) (lo : ∀ j ∈ J, j ≤ 3) (seven : 7 ∉ I)
    (six0 : 6 ∉ I) (ec : I.count 4 ≤ 2) (ef : 2 ≤ I.count 4 → 5 ∉ I)
    (hi10 : ∃ i ∈ I, 10 ≤ i) (mx : ∀ i ∈ I, i ≤ 11) : P 5 2 I J := by
  have s := sumFaces lo
  have b1 := Multiset.count_pos.mpr tip
  by_cases u : 3 ∈ I
  · have b3 := Multiset.count_pos.mpr u
    by_cases b2 : 2 ≤ I.count 3
    · have b3 := b2
      have a : (3 ::ₘ 3 ::ₘ 0) ≤ I := (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) b3 (by decide)) b3 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (dd @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases i : 11 ∈ I
    · have l : ∃ i ∈ I, 11 ≤ i := ⟨11,i,le_rfl⟩
      have a : (1 ::ₘ 3 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=3) (Multiset.zero_le _) b3 (by decide)) b1 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (midB @wt @hw @W @hW T hT) (spare l a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases c : 2 ∈ I
    · have b2 := Multiset.count_pos.mpr c
      have a : (2 ::ₘ 3 ::ₘ 0) ≤ I := (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) b3 (by decide)) b2 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (cd @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases e : 4 ∈ I
    · have b4 := Multiset.count_pos.mpr e
      have a : (3 ::ₘ 4 ::ₘ 0) ≤ I := (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) b4 (by decide)) b3 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (de @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases f : 5 ∈ I
    · have b5 := Multiset.count_pos.mpr f
      have a : (3 ::ₘ 5 ::ₘ 0) ≤ I := (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) b5 (by decide)) b3 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (df @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases r : 2 ∈ J
    · have rd := Multiset.count_pos.mpr r
      have a : (3 ::ₘ 0) ≤ I := (stock (a:=3) (Multiset.zero_le _) b3 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 4 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (extraDigon @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact c1 I J hi hj sx sy tip no lo seven six0 ec ef mx e f r (by omega) (fun _ => ⟨c,i⟩)
  by_cases c : 2 ∈ I
  · have b2 := Multiset.count_pos.mpr c
    by_cases e : 4 ∈ I
    · have b4 := Multiset.count_pos.mpr e
      have a : (2 ::ₘ 4 ::ₘ 0) ≤ I := (stock (a:=2) (stock (a:=4) (Multiset.zero_le _) b4 (by decide)) b2 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (ce @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases f : 5 ∈ I
    · have b5 := Multiset.count_pos.mpr f
      have a : (2 ::ₘ 5 ::ₘ 0) ≤ I := (stock (a:=2) (stock (a:=5) (Multiset.zero_le _) b5 (by decide)) b2 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 6 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (cf @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    by_cases r : 2 ∈ J
    · have rd := Multiset.count_pos.mpr r
      have a : (2 ::ₘ 0) ≤ I := (stock (a:=2) (Multiset.zero_le _) b2 (by decide))
      have k := Multiset.card_le_card a
      simp only [Multiset.card_cons, Multiset.card_zero] at k
      have many : 4 ≤ J.count 3 := by omega
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
        (rc @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
        (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
    exact c1 I J hi hj sx sy tip no lo seven six0 ec ef mx e f r
      (by rw [Multiset.count_eq_zero_of_notMem u]; decide) (fun p => (u p).elim)
  by_cases rd : 3 ≤ J.count 2
  ·
    have many : 2 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (rrr @wt @hw @W @hW T hT) (spare hi10 (Multiset.zero_le _) (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=2) (stock (a:=2) (stock (a:=3) (Multiset.zero_le _) many (by decide)) rd (by decide)) rd (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have fin (v : 2 ∈ J → 8 ∉ I ∧ I.count 4 ≤ 1 ∧ (4 ∈ I → I.count 5 ≤ 1))
      (w : 2 ≤ J.count 2 → 4 ∉ I ∧ 5 ∉ I) : P 5 2 I J := by
    by_cases el : 11 ∈ I
    · exact c3 I J hi hj sx sy tip no lo seven six0 ec ef c u mx el (by omega) v w
    have q : ∀ i ∈ I, i ≤ 10 := by
      intro i a
      have := mx i a
      have : i≠11 := by rintro rfl; contradiction
      omega
    obtain ⟨i,a,h⟩ := hi10
    have := q i a
    obtain rfl : i=10 := by omega
    exact c2 I J hi hj sx sy tip no lo seven six0 ec ef c u q a (by omega) v w
  by_cases r : 2 ∈ J
  case neg => exact fin (fun p => (r p).elim) (fun p => (r (Multiset.count_pos.mp (by omega))).elim)
  have rd := Multiset.count_pos.mpr r
  by_cases i : 8 ∈ I
  · have b8 := Multiset.count_pos.mpr i
    have a : (1 ::ₘ 8 ::ₘ 0) ≤ I := (stock (a:=1) (stock (a:=8) (Multiset.zero_le _) b8 (by decide)) b1 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (ri @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases b4 : 2 ≤ I.count 4
  ·
    have a : (4 ::ₘ 4 ::ₘ 0) ≤ I := (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) b4 (by decide)) b4 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 6 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (ree @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases z : 4 ∈ I ∧ 2 ≤ I.count 5
  · have b4 := Multiset.count_pos.mpr z.1
    have b5 := z.2
    have a : (4 ::ₘ 5 ::ₘ 5 ::ₘ 0) ≤ I := (stock (a:=4) (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) b5 (by decide)) b5 (by decide)) b4 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 8 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (reff @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  have v := fun (_ : 2 ∈ J) => And.intro i (And.intro (show I.count 4 ≤ 1 by omega)
    (fun p : 4 ∈ I => show I.count 5 ≤ 1 by by_contra t; exact z ⟨p,by omega⟩))
  by_cases rd : 2 ≤ J.count 2
  case neg => exact fin v (fun p => (rd p).elim)
  by_cases e : 4 ∈ I
  · have b4 := Multiset.count_pos.mpr e
    have a : (4 ::ₘ 0) ≤ I := (stock (a:=4) (Multiset.zero_le _) b4 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 4 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (rre @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  by_cases f : 5 ∈ I
  · have b5 := Multiset.count_pos.mpr f
    have a : (5 ::ₘ 0) ≤ I := (stock (a:=5) (Multiset.zero_le _) b5 (by decide))
    have k := Multiset.card_le_card a
    simp only [Multiset.card_cons, Multiset.card_zero] at k
    have many : 4 ≤ J.count 3 := by omega
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (rrf @wt @hw @W @hW T hT) (spare hi10 a (by simp) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=2) (stock (a:=2) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) many (by decide)) many (by decide)) many (by decide)) rd (by decide)) rd (by decide)) many (by decide)) (by decide) (by decide)) (by decide)
  exact fin v (fun _ => ⟨e,f⟩)

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro c1 c2 c3 I J ih hi hj sx sy tip no lo seven six0 ec ef high mx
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
  exact splitCases @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    c1 c2 c3 ih hi hj sx sy tip no lo seven six0 ec ef high mx
end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
