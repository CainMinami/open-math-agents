import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# A unique bivalent vertex with both maxima at least six

If there is one triangle there must be at least two vertices of
degree three. Otherwise, when exactly one vertex has degree three,
three insertions suffice except for a bivalent mark facing a
nontriangle. Each insertion only uses degrees on hand in this case.

Uses the ancestor contact and gluing lemmas by gp4 and gp11 and
the triangular insertion from the preceding reduction, in xa1's
marked formulation.
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
    (∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L) →
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 → 3 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    (y ::ₘ J).count 3=1 → 2 ≤ (x ::ₘ I).count 3 → P x y I J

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
    2 ≤ x → 3 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x+I.sum = 2*(I.card+J.card+2) → y+J.sum = x+I.sum →
    (x ::ₘ I).count 2 = 1 → 3 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2 ≤ (y ::ₘ J).count 3 → (x ::ₘ I).count 3=0 → P x y I J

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
    (x ::ₘ I).count 2 = 1 → 3 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∃ b ∈ y ::ₘ J, 6 ≤ b) →
    2 ≤ (y ::ₘ J).count 3 → (x ::ₘ I).count 3=1 → x=2 → 4≤y → P x y I J

theorem weight (K : Multiset ℕ) (lo : ∀ a ∈ K, 2 ≤ a) :
    4*K.card ≤ K.sum + 2*K.count 2 + K.count 3 := by
  induction K using Multiset.induction_on with
  | empty => simp
  | @cons z K ih =>
    have h := lo z (Multiset.mem_cons_self _ _)
    specialize ih (fun a ha => lo a (Multiset.mem_cons_of_mem ha))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    split_ifs <;> omega

theorem high (K : Multiset ℕ) (lo : ∀ a ∈ K, 2 ≤ a) (h : ∃ z ∈ K, 6 ≤ z) :
    4*K.card+2 ≤ K.sum + 2*K.count 2 + K.count 3 := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨L,rfl⟩ := Multiset.exists_cons_of_mem hz
  have s := weight L (fun a ha => lo a (Multiset.mem_cons_of_mem ha))
  simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
  split_ifs <;> omega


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
theorem meetFour : T 3 2 4 4 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [2310, 1220, 1002, 3031, 2021, 330] [33, 31, 30, 22, 21, 20, 12, 10, 3, 1, 2, 0]
    [33, 31, 30, 22, 21, 20, 12, 10, 3, 1, 2, 0] [33, 3, 22, 12, 2, 31, 21, 1, 30, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem meetFive : T 1 4 4 0 (2 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1201, 322, 2021, 101, 202] [32, 22, 21, 20, 11, 10, 2, 1, 0]
    [32, 22, 21, 20, 11, 10, 2, 1, 0] [32, 22, 2, 21, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
variable {a b s t x y l r : ℕ} {I J A B : Multiset ℕ}
include hw hW hO hP hT in
set_option maxHeartbeats 2500000 in
theorem pin (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card + L.card + 2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    x+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=x+I.sum) (hx : 2 ≤ x) (hy : 3 ≤ y)
    (cx : 1 ≤ (x ::ₘ I).count 2 ∧ 1 ≤ (x ::ₘ I).count 3 ∧ ∃ z ∈ x ::ₘ I, 6 ≤ z) (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 2 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) (k : ¬(x=2 ∧ 4≤y)) : P x y I J := by
  rcases show x=2 ∨ x=3 ∨ x=4 ∨ 5 ≤ x from by omega with rfl|rfl|rfl|h
  · obtain rfl : y=3 := by omega
    exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddBB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
  · rcases show y=3 ∨ 4 ≤ y from by omega with rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddCB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddCA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)
  · rcases show y=3 ∨ y=4 ∨ y=5 ∨ 6 ≤ y from by omega with rfl|rfl|rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=1) (r:=4)
        (ddAB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (meetFour @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=4) (r:=1)
        (meetFive @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=1) (r:=4)
        (ddAA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)
  · rcases show y=3 ∨ 4 ≤ y from by omega with rfl|h1
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddAB @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp; omega)
          (by simp [show 3 ≠ x by omega]) (by simp; omega))
        (fit cy (by decide) (by simp) (by simp)
          (by simp) (by simp))
        (by decide +kernel)
    · exact applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
        (ddAA @wt @hw @W @hW T hT) (by decide)
        (fit cx (by decide) (by simp) (by simp; omega)
          (by simp [show 3 ≠ x by omega]) (by simp; omega))
        (fit cy (by decide) (by simp) (by simp)
          (by simp; omega) (by simp; omega))
        (by decide +kernel)


end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro one absent last x y I J ih hx hy hi hj sx sy c t mx my lim
  have nt := Multiset.count_pos.mpr t
  by_cases low : (y ::ₘ J).count 3=1
  · apply one x y I J ih hx hy hi hj sx sy c t mx my low
    have a := high (x ::ₘ I) (by simpa using And.intro hx hi) mx
    have b : ∀ z ∈ y ::ₘ J, 3 ≤ z := by simpa using And.intro hy hj
    have z : 2 ∉ y ::ₘ J := by intro e; have := b 2 e; omega
    have r := high (y ::ₘ J) (fun i h => Nat.le_trans (by decide) (b i h)) my
    rw [c] at a
    rw [low,Multiset.count_eq_zero_of_notMem z] at r
    simp only [Multiset.card_cons,Multiset.sum_cons] at a r
    omega
  by_cases z : (x ::ₘ I).count 3=0
  · exact absent x y I J ih hx hy hi hj sx sy c t mx my (by omega) z
  by_cases k : x=2 ∧ 4≤y
  · exact last x y I J ih hx hy hi hj sx sy c t mx my (by omega) (by omega) k.1 k.2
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
  refine pin @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ⟨?_,hi,hj,sx,sy⟩ hx hy
    ⟨c.ge,by omega,mx⟩ ⟨Nat.zero_le _,by omega,my⟩ k
  intro u v K L lt hu hv hk hl
  exact ih u v K L lt hu hv
    (fun i hi => Nat.le_trans (by decide : 1 ≤ 2) (hk i hi))
    (fun j hj => Nat.le_trans (by decide : 1 ≤ 2) (hl j hj))

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
