import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1

/-!
# A sphere for mixed quadrangles and pentagons

Joining at a trivalent vertex and triangle creates three twos and
one three, a quadrangle and a pentagon. Each requested contact
is present on the inserted sphere. Four as a marked vertex degree
is left separate because a payment of three would leave only one.

Uses the ancestor insertion and certificate lemmas of gp4 and gp11
extending xa1's marked formulation (#400782).
-/
namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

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
    2 ∈ x ::ₘ I → 3 ∈ x ::ₘ I →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∀ b ∈ y ::ₘ J, b = 5) → P x y I J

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
    2 ∈ x ::ₘ I → 3 ∉ x ::ₘ I → 5 ∈ y ::ₘ J →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∀ b ∈ y ::ₘ J, b ≤ 5) → P x y I J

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
    2 ∈ x ::ₘ I → 3 ∈ x ::ₘ I → 4 ∈ y ::ₘ J → 5 ∈ y ::ₘ J →
    ((x ::ₘ I).count 2 ≤ 2 ∨ x = 4) →
    (∃ a ∈ x ::ₘ I, 6 ≤ a) → (∀ b ∈ y ::ₘ J, b ≤ 5) → P x y I J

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
theorem shellDC : T 3 3 2 4 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [310, 1321, 201, 4201, 4320, 4121] [42, 41, 40, 32, 12, 11, 31, 30, 21, 20, 1, 0]
    [42, 41, 40, 32, 31, 30, 21, 20, 12, 11, 1, 0] [42, 32, 12, 41, 11, 31, 21, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem shellAC : T 3 3 3 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [1010, 2021, 1301, 4301, 4020, 4221] [42, 41, 40, 31, 30, 22, 21, 11, 10, 2, 1, 0]
    [42, 41, 40, 31, 30, 22, 21, 11, 10, 2, 1, 0] [42, 22, 2, 41, 31, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem shellBC : T 3 3 0 4 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [310, 1321, 201, 4201, 4320, 4121] [42, 41, 40, 32, 12, 11, 31, 30, 21, 20, 1, 0]
    [42, 41, 40, 32, 31, 30, 21, 20, 12, 11, 1, 0] [42, 32, 12, 41, 11, 31, 21, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem shellDB : T 3 3 2 0 (2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [1310, 321, 1201, 4201, 4320, 4021] [42, 41, 40, 32, 30, 21, 20, 11, 10, 31, 2, 1]
    [42, 41, 40, 32, 31, 30, 21, 20, 11, 10, 2, 1] [42, 32, 2, 41, 21, 11, 31, 1, 40, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem shellAB : T 3 3 3 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [1010, 2021, 1301, 4301, 4020, 4221] [42, 41, 40, 31, 30, 22, 21, 11, 10, 2, 1, 0]
    [42, 41, 40, 31, 30, 22, 21, 11, 10, 2, 1, 0] [42, 22, 2, 41, 31, 21, 11, 1, 40, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem shellBB : T 3 3 0 0 (2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 0) (4 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 4 2
    [310, 1321, 201, 4201, 4320, 4121] [42, 41, 40, 32, 12, 11, 31, 30, 21, 20, 1, 0]
    [42, 41, 40, 32, 31, 30, 21, 20, 12, 11, 1, 0] [42, 32, 12, 41, 11, 31, 21, 1, 40, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem sum45 (J : Multiset ℕ) (h : ∀ z ∈ J, 4 ≤ z ∧ z ≤ 5) :
    J.sum = 4*J.card + J.count 5 := by
  induction J using Multiset.induction_on with
  | empty => simp
  | @cons j L ih =>
    have a := h _ (Multiset.mem_cons_self j L)
    specialize ih (fun v hv => h v (Multiset.mem_cons_of_mem hv))
    simp only [Multiset.sum_cons,Multiset.card_cons,Multiset.count_cons]
    split <;> omega

theorem lowPair {I : Multiset ℕ} {n m : ℕ} (hc : n ≤ I.count 2) (hd : m ≤ I.count 3) :
    Multiset.replicate n 2 + Multiset.replicate m 3 ≤ I := by
  refine Multiset.le_iff_count.mpr ?_
  intro z
  by_cases h : z = 2
  · subst z; simpa [Multiset.count_replicate] using hc
  by_cases k : z = 3
  · subst z; simpa [Multiset.count_replicate] using hd
  simp [Multiset.count_replicate,Ne.symm h,Ne.symm k]

theorem outer {x : ℕ} {I A : Multiset ℕ} (mx : ∃ a ∈ x ::ₘ I, 6 ≤ a)
    (sm : x ≤ 3) (p : ∀ a ∈ A, a ≤ 3) : ∃ z ∈ I-A, 3+2 ≤ z := by
  obtain ⟨a,h,k⟩ := mx
  have hi := (Multiset.mem_cons.mp h).resolve_left (by omega)
  refine ⟨a,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=A) (a:=a)
    (by intro e; have := p _ e; omega)]
  simpa using Multiset.count_pos.mpr hi

include hw hW hO hP hT in
theorem patch {x y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card+L.card < I.card+J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u+K.sum = 2*(K.card+L.card+2) → v+L.sum = u+K.sum → P u v K L)
    (hx : 2 ≤ x) (hy : 4 ≤ y) (hi : ∀ i ∈ I, 2 ≤ i) (hj : ∀ j ∈ J, 4 ≤ j)
    (sx : x+I.sum = 2*(I.card+J.card+2)) (sy : y+J.sum = x+I.sum)
    (mx : ∃ a ∈ x ::ₘ I, 6 ≤ a) (my : ∀ b ∈ y ::ₘ J, b ≤ 5)
    (hc : 3 ≤ (x ::ₘ I).count 2) (hd : 3 ∈ x ::ₘ I)
    (hq : 4 ∈ y ::ₘ J) (hf : 5 ∈ y ::ₘ J) (mark : x ≠ 4) : P x y I J := by
  have f := Multiset.count_pos.mpr hf
  have e := sum45 (y ::ₘ J) (fun z hz =>
    ⟨(Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ hy) (hj z),my z hz⟩)
  have dy := my y (Multiset.mem_cons_self _ _)
  have t := Multiset.count_pos.mpr hd
  have q := Multiset.count_pos.mpr hq
  simp only [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons] at hc t q f e
  have k : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have l : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  have u : (y=4 ∧ 2 ≤ J.count 5) ∨ (y=5 ∧ 1 ≤ J.count 5 ∧ 1 ≤ J.count 4) := by
    split_ifs at e f q <;> omega
  have v : (x=2 ∧ 2 ≤ I.count 2 ∧ 1 ≤ I.count 3) ∨
      (x=3 ∧ 3 ≤ I.count 2) ∨ (5 ≤ x ∧ 3 ≤ I.count 2 ∧ 1 ≤ I.count 3) := by
    split_ifs at hc t <;> omega
  rcases u with ⟨rfl,f'⟩|⟨rfl,f',q'⟩
  · have hv : (5 ::ₘ (0 : Multiset ℕ)) ≤ J ∧ ∃ z ∈ J-(5 ::ₘ 0), 3+2 ≤ z := by
      refine ⟨by simpa using Multiset.count_pos.mp (show 0 < J.count 5 by omega),5,Multiset.count_pos.mp ?_,le_rfl⟩
      rw [Multiset.count_sub]; simp; omega
    rcases v with ⟨rfl,c,d⟩|⟨rfl,c⟩|⟨p,c,d⟩
    · have g := lowPair (n:=2) (m:=1) c (d)
      simp [Multiset.replicate_succ] at g
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy
        (shellDC @wt @hw @W @hW T hT)
        ⟨g,rfl,outer mx (by decide) (by simp)⟩
        ⟨hv.1,rfl,hv.2⟩ (by decide)
    · have g := lowPair (n:=3) (m:=0) c (by omega)
      simp [Multiset.replicate_succ] at g
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy
        (shellAC @wt @hw @W @hW T hT)
        ⟨g,rfl,outer mx (by decide) (by simp)⟩
        ⟨hv.1,rfl,hv.2⟩ (by decide)
    · have g := lowPair (n:=3) (m:=1) c (d)
      simp [Multiset.replicate_succ] at g
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy
        (shellBC @wt @hw @W @hW T hT)
        ⟨g,p⟩
        ⟨hv.1,rfl,hv.2⟩ (by decide)
  · have hv : (4 ::ₘ 5 ::ₘ (0 : Multiset ℕ)) ≤ J := by
      refine Multiset.le_iff_count.mpr ?_
      intro z
      by_cases h : z = 4
      · subst z; simpa using q'
      by_cases h' : z = 5
      · subst z; simpa
      simp [h,h']
    rcases v with ⟨rfl,c,d⟩|⟨rfl,c⟩|⟨p,c,d⟩
    · have g := lowPair (n:=2) (m:=1) c (d)
      simp [Multiset.replicate_succ] at g
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy
        (shellDB @wt @hw @W @hW T hT)
        ⟨g,rfl,outer mx (by decide) (by simp)⟩
        ⟨hv,le_rfl⟩ (by decide)
    · have g := lowPair (n:=3) (m:=0) c (by omega)
      simp [Multiset.replicate_succ] at g
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy
        (shellAB @wt @hw @W @hW T hT)
        ⟨g,rfl,outer mx (by decide) (by simp)⟩
        ⟨hv,le_rfl⟩ (by decide)
    · have g := lowPair (n:=3) (m:=1) c (d)
      simp [Multiset.replicate_succ] at g
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih k l sx sy
        (shellBB @wt @hw @W @hW T hT)
        ⟨g,p⟩
        ⟨hv,le_rfl⟩ (by decide)

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro pent nod small x y I J ih hx hy hi hj sx sy cx ⟨b,hb,lb⟩ mx my
  have f : 5 ∈ y ::ₘ J := (Nat.le_antisymm (my b hb) lb) ▸ hb
  by_cases d : 3 ∈ x ::ₘ I
  case neg => exact nod x y I J ih hx hy hi hj sx sy cx d f mx my
  by_cases q : 4 ∈ y ::ₘ J
  case neg =>
    refine pent x y I J ih hx hy hi hj sx sy cx d mx ?_
    intro z hz
    have v := my _ hz
    have r : 4 ≤ z := (Multiset.mem_cons.mp hz).elim (fun h => h.symm ▸ hy) (hj z)
    by_contra hn
    have e : z = 4 := by omega
    exact q (e ▸ hz)
  have c := Multiset.count_pos.mpr cx
  by_cases h' : (x ::ₘ I).count 2 ≤ 2 ∨ x = 4
  · exact small x y I J ih hx hy hi hj sx sy cx d q f h' mx my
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
  exact patch @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ih hx hy hi hj sx sy mx my (by omega) d q f (by omega)

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
