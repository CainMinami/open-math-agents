import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

/-!
# A marked two on a nontriangle with a single trivalent vertex

Six sphere insertions reduce the problem to sparse lists with a
marked quadrangle or with a larger marked face. A third case isolates the two largest
sphere placements.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
  ∀ y (I J : Multiset ℕ), (∀ i ∈ I, 3≤ i) → (∀ j ∈ J, 3≤ j) →
    2+I.sum=2*(I.card+J.card+2) → y+J.sum=2+I.sum →
    I.count 3=1 → (∃ a ∈ I, 6≤ a) → (∃ b ∈ y ::ₘ J, 6≤ b) →
    2≤J.count 3 → y=4 → I.count 4=0 → (I.count 5<2 ∨ J.count 3<4) → P 2 y I J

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
  ∀ y (I J : Multiset ℕ), (∀ i ∈ I, 3≤ i) → (∀ j ∈ J, 3≤ j) →
    2+I.sum=2*(I.card+J.card+2) → y+J.sum=2+I.sum →
    I.count 3=1 → (∃ a ∈ I, 6≤ a) → (∃ b ∈ y ::ₘ J, 6≤ b) →
    2≤J.count 3 → 5≤ y →
    let e:=I.count 4
    let f:=I.count 5
    let t:=J.count 3
    (y=5 → (e<2 ∨ t<3) ∧ (e=0 ∨ f<2 ∨ t<5) ∧ (f<5 ∨ t<8)) →
    (6≤ y → (e<2 ∨ t<4) ∧ (e=0 ∨ f<2 ∨ t<6) ∧ (f<5 ∨ t<10)) → P 2 y I J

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
    (∀ a b (K L : Multiset ℕ), K.card+L.card<I.card+J.card →
      2≤ a → 2≤ b → (∀ i ∈ K, 1≤ i) → (∀ j ∈ L, 1≤ j) →
      a+K.sum=2*(K.card+L.card+2) → b+L.sum=a+K.sum → P a b K L) →
    (∀ i ∈ I, 2≤ i) → (∀ j ∈ J, 3≤ j) →
    2+I.sum=2*(I.card+J.card+2) → y+J.sum=2+I.sum →
    I.count 3=1 → (∃ a ∈ I, 6≤ a) → (∃ b ∈ y ::ₘ J, 6≤ b) →
    5≤I.count 5 → ((y=5 ∧ 8≤(y ::ₘ J).count 3) ∨ (6≤ y ∧ 10≤(y ::ₘ J).count 3)) →
    P 2 y I J

namespace Shapes
open OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue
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
theorem readLarge (a b x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (edges c s r : List ℕ)
    (check :
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/16), v (a%16))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/256%16 else a/4096)),
       (fun k : Bool => v (if k then a%16 else a/16%16)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u (if x = 0 then n else 0)
    let j := v (if y = 0 then m else 0)
    let d := fun u => (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    (none,none) ∈ C ∧ (i,j) ∈ C ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0)) * ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) : T a b x y A B := by
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/16), v (a%16))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/256%16 else a/4096)),
       (fun k : Bool => v (if k then a%16 else a/16%16)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u (if x = 0 then n else 0)
    let j := v (if y = 0 then m else 0)
    exact cert @wt @hw @W @hW T hT a b x y A B n m L i j C S R check

include hw hW hT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
theorem part0 : T 3 2 2 4 (3 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readLarge @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [4880, 288, 514, 12849, 4641, 9008] [51, 49, 48, 35, 34, 33, 32, 18, 17, 16, 2, 0]
    [51, 49, 48, 35, 33, 34, 32, 18, 17, 16, 2, 0] [51, 35, 34, 18, 2, 49, 33, 17, 48, 32, 16, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
theorem part1 : T 3 2 2 4 (3 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readLarge @wt @hw @W @hW T hT _ _ _ _ _ _ 4 5
    [13393, 8483, 12576, 12864, 8978, 9236, 4099, 560, 13381] [69, 68, 65, 53, 52, 50, 49, 48, 36, 35, 33, 34, 32, 19, 18, 16, 3, 0]
    [69, 68, 65, 53, 52, 49, 50, 48, 36, 33, 34, 35, 32, 19, 18, 16, 3, 0] [69, 53, 68, 52, 36, 35, 19, 3, 50, 34, 18, 65, 49, 33, 48, 32, 16, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
theorem part2 : T 3 2 2 5 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readLarge @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [4609, 800, 12577, 16960, 4128, 8979, 13360, 16963] [68, 67, 64, 51, 50, 49, 48, 36, 35, 33, 32, 18, 17, 16, 2, 0]
    [68, 67, 64, 51, 49, 50, 48, 36, 35, 33, 32, 18, 17, 16, 2, 0] [68, 36, 67, 51, 35, 50, 18, 2, 49, 33, 17, 64, 48, 32, 16, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
theorem part3 : T 3 2 2 5 (3 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readLarge @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [13330, 4913, 13666, 16965, 8500, 8272, 16464, 17696, 5185, 12803, 21344] [86, 82, 80, 69, 68, 66, 65, 64, 54, 51, 50, 49, 48, 37, 36, 20, 17, 19, 35, 32, 5, 0]
    [86, 82, 80, 69, 68, 65, 66, 64, 54, 50, 49, 51, 48, 37, 36, 35, 32, 20, 19, 17, 5, 0] [86, 54, 69, 37, 5, 68, 36, 20, 51, 35, 19, 82, 66, 50, 65, 49, 17, 80, 64, 48, 32, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
theorem part5 : T 3 4 2 0 (3 ::ₘ 4 ::ₘ 4 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readLarge @wt @hw @W @hW T hT _ _ _ _ _ _ 4 4
    [576, 9236, 8962, 8466, 12292, 17204, 5169, 4899] [68, 67, 65, 52, 51, 50, 48, 36, 33, 19, 18, 17, 34, 32, 4, 0]
    [68, 67, 65, 52, 51, 50, 48, 36, 33, 34, 32, 19, 18, 17, 4, 0] [68, 52, 36, 4, 67, 51, 19, 50, 34, 18, 65, 33, 17, 48, 32, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
theorem part6 : T 3 4 2 0 (3 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readLarge @wt @hw @W @hW T hT _ _ _ _ _ _ 5 6
    [9490, 9251, 1120, 12865, 4660, 774, 16693, 21345, 17702, 4948, 13317] [86, 82, 81, 70, 69, 67, 66, 64, 54, 52, 49, 36, 33, 34, 35, 21, 19, 20, 53, 48, 6, 0]
    [86, 82, 81, 70, 66, 67, 69, 64, 54, 49, 52, 53, 48, 36, 35, 34, 33, 21, 20, 19, 6, 0] [86, 70, 54, 6, 69, 53, 21, 52, 36, 20, 67, 35, 19, 82, 66, 34, 81, 49, 33, 64, 48, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

end
end Shapes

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
variable {y : ℕ} {I J : Multiset ℕ}
theorem reserve {e f a : ℕ} {A : Multiset ℕ} (h : 1 ≤ I.count 3 ∧ e ≤ I.count 4 ∧
    f ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z) (w : a≤4) (low : ∀ z ∈ A, z=3 ∨ z=4 ∨ z=5)
    (need : A.count 3 ≤ 1 ∧ A.count 4 ≤ e ∧ A.count 5 ≤ f) :
    ∃ u : ℕ, ∃ K : Multiset ℕ, 2 ≤ u ∧ ((2 : ℕ) = 1 → ∃ z ∈ K, 3 ≤ z) ∧
      (if (2 : ℕ) = 0 then u+a else 2) = 2 ∧
      (if (2 : ℕ) = 0 then A + K else A + ((u+a) ::ₘ K)) = I := by
  obtain ⟨c,d,f0,p,hp,b⟩ := h
  have le : A ≤ I := by
    apply Multiset.le_iff_count.mpr
    intro z
    by_cases k : z ∈ A
    · rcases low z k with rfl|rfl|rfl <;> omega
    rw [Multiset.count_eq_zero_of_notMem k]
    exact Nat.zero_le _
  have eq : A + (I-A) = I := add_tsub_cancel_of_le le
  have haveP : p ∈ I-A := by
    have hh : p ∉ A := fun e => by have := low _ e; omega
    apply Multiset.count_pos.mp
    rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem hh,tsub_zero]
    exact Multiset.count_pos.mpr hp
  obtain ⟨K,hK⟩ := Multiset.exists_cons_of_mem haveP
  rw [hK] at eq
  exact ⟨p-a,K,by omega,by intro h; omega,by simp,by simpa [show p-a+a=p by omega] using eq⟩

include hw hW hO hP hT in
theorem part0 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ 4+J.sum=2+I.sum)
    (cx : 1 ≤ I.count 3 ∧ 1 ≤ I.count 4 ∧ 0 ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z)
    (cy : 0 ≤ (4 ::ₘ J).count 2 ∧ 2 ≤ (4 ::ₘ J).count 3 ∧ ∃ z ∈ 4 ::ₘ J, 6 ≤ z) :
    P 2 4 I J :=
  OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
    (Shapes.part0 @wt @hw @W @hW T hT) (by decide)
    (reserve cx (by decide) (by decide) (by decide))
    (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.fit cy (by decide) (by decide) (by decide) (by decide) (by simp))
    (by decide +kernel)

include hw hW hO hP hT in
theorem part1 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ 4+J.sum=2+I.sum)
    (cx : 1 ≤ I.count 3 ∧ 0 ≤ I.count 4 ∧ 2 ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z)
    (cy : 0 ≤ (4 ::ₘ J).count 2 ∧ 4 ≤ (4 ::ₘ J).count 3 ∧ ∃ z ∈ 4 ::ₘ J, 6 ≤ z) :
    P 2 4 I J :=
  OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
    (Shapes.part1 @wt @hw @W @hW T hT) (by decide)
    (reserve cx (by decide) (by decide) (by decide))
    (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.fit cy (by decide) (by decide) (by decide) (by decide) (by simp))
    (by decide +kernel)

include hw hW hO hP hT in
theorem part2 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ 5+J.sum=2+I.sum)
    (cx : 1 ≤ I.count 3 ∧ 2 ≤ I.count 4 ∧ 0 ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z)
    (cy : 0 ≤ (5 ::ₘ J).count 2 ∧ 3 ≤ (5 ::ₘ J).count 3 ∧ ∃ z ∈ 5 ::ₘ J, 6 ≤ z) :
    P 2 5 I J :=
  OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
    (Shapes.part2 @wt @hw @W @hW T hT) (by decide)
    (reserve cx (by decide) (by decide) (by decide))
    (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.fit cy (by decide) (by decide) (by decide) (by decide) (by simp))
    (by decide +kernel)

include hw hW hO hP hT in
theorem part3 (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ 5+J.sum=2+I.sum)
    (cx : 1 ≤ I.count 3 ∧ 1 ≤ I.count 4 ∧ 2 ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z)
    (cy : 0 ≤ (5 ::ₘ J).count 2 ∧ 5 ≤ (5 ::ₘ J).count 3 ∧ ∃ z ∈ 5 ::ₘ J, 6 ≤ z) :
    P 2 5 I J :=
  OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
    (Shapes.part3 @wt @hw @W @hW T hT) (by decide)
    (reserve cx (by decide) (by decide) (by decide))
    (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.fit cy (by decide) (by decide) (by decide) (by decide) (by simp))
    (by decide +kernel)

include hw hW hO hP hT in
theorem part5 (h : 6 ≤ y) (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=2+I.sum)
    (cx : 1 ≤ I.count 3 ∧ 2 ≤ I.count 4 ∧ 0 ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z)
    (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 4 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) :
    P 2 y I J :=
  OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
    (Shapes.part5 @wt @hw @W @hW T hT) (by decide)
    (reserve cx (by decide) (by decide) (by decide))
    (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.fit cy (by decide) (by decide) (Or.inr (by decide)) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp; omega))
    (by decide +kernel)

include hw hW hO hP hT in
theorem part6 (h : 6 ≤ y) (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=2+I.sum)
    (cx : 1 ≤ I.count 3 ∧ 1 ≤ I.count 4 ∧ 2 ≤ I.count 5 ∧ ∃ z ∈ I, 6 ≤ z)
    (cy : 0 ≤ (y ::ₘ J).count 2 ∧ 6 ≤ (y ::ₘ J).count 3 ∧ ∃ z ∈ y ::ₘ J, 6 ≤ z) :
    P 2 y I J :=
  OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.applyPiece @wt @hw @W @hW @O @hO P hP T hT d (l:=2) (r:=2)
    (Shapes.part6 @wt @hw @W @hW T hT) (by decide)
    (reserve cx (by decide) (by decide) (by decide))
    (OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1.fit cy (by decide) (by decide) (Or.inr (by decide)) (by rw [if_neg (show 3≠y by omega)]; decide) (by simp; omega))
    (by decide +kernel)

include hw hW hO hP hT in
theorem insertAll (d : (∀ (x y : ℕ) (K L : Multiset ℕ), K.card + L.card < I.card+J.card →
    2 ≤ x → 2 ≤ y → (∀ a ∈ K, 2 ≤ a) → (∀ b ∈ L, 2 ≤ b) →
    x + K.sum = 2*(K.card+L.card+2) → y + L.sum = x + K.sum → P x y K L) ∧
    (∀ i ∈ I, 2 ≤ i) ∧ (∀ j ∈ J, 3 ≤ j) ∧
    2+I.sum=2*(I.card+J.card+2) ∧ y+J.sum=2+I.sum)
    (hy : 4≤ y) (x3 : I.count 3=1) (y3 : 2≤(y ::ₘ J).count 3)
    (h : ∃ z ∈ I, 6 ≤ z) (v : ∃ z ∈ y ::ₘ J, 6 ≤ z)
    (skip : ¬ (5≤I.count 5 ∧ ((y=5 ∧ 8≤(y ::ₘ J).count 3) ∨ (6≤ y ∧ 10≤(y ::ₘ J).count 3))))
    (ex : ¬ ((y=4 → I.count 4=0 ∧ (I.count 5<2 ∨ (y ::ₘ J).count 3<4)) ∧
  (y=5 → (I.count 4<2 ∨ (y ::ₘ J).count 3<3) ∧ (I.count 4=0 ∨ I.count 5<2 ∨ (y ::ₘ J).count 3<5) ∧ (I.count 5<5 ∨ (y ::ₘ J).count 3<8)) ∧
  (6≤ y → (I.count 4<2 ∨ (y ::ₘ J).count 3<4) ∧ (I.count 4=0 ∨ I.count 5<2 ∨ (y ::ₘ J).count 3<6) ∧ (I.count 5<5 ∨ (y ::ₘ J).count 3<10)))) : P 2 y I J := by
  let e := I.count 4
  let f := I.count 5
  let t := (y ::ₘ J).count 3
  have x3 : 1 ≤ I.count 3 := by omega
  rcases show y=4 ∨ y=5 ∨ 6≤ y by omega with rfl|rfl|h6
  · by_cases e1 : 1≤ e
    · exact part0 @wt @hw @W @hW @O @hO P hP T hT d ⟨x3,by omega,by omega,h⟩ ⟨Nat.zero_le _,by omega,v⟩
    exact part1 @wt @hw @W @hW @O @hO P hP T hT d ⟨x3,by omega,by omega,h⟩ ⟨Nat.zero_le _,by omega,v⟩
  · by_cases a : 2≤ e ∧ 3≤ t
    · exact part2 @wt @hw @W @hW @O @hO P hP T hT d ⟨x3,by omega,by omega,h⟩ ⟨Nat.zero_le _,by omega,v⟩
    by_cases b : 1≤ e ∧ 2≤ f ∧ 5≤ t
    · exact part3 @wt @hw @W @hW @O @hO P hP T hT d ⟨x3,by omega,by omega,h⟩ ⟨Nat.zero_le _,by omega,v⟩
    omega
  by_cases a : 2≤ e ∧ 4≤ t
  · exact part5 @wt @hw @W @hW @O @hO P hP T hT h6 d ⟨x3,by omega,by omega,h⟩ ⟨Nat.zero_le _,by omega,v⟩
  by_cases b : 1≤ e ∧ 2≤ f ∧ 6≤ t
  · exact part6 @wt @hw @W @hW @O @hO P hP T hT h6 d ⟨x3,by omega,by omega,h⟩ ⟨Nat.zero_le _,by omega,v⟩
  omega

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro a b heavy x y I J ih hx hy hi hj sx sy c _ mx my t u eq h
  subst x
  have i3 : ∀ z ∈ I, 3 ≤ z := by
    intro z hz
    have := hi z hz
    have k := Multiset.count_pos.mpr hz
    by_cases a : z=2
    · subst z; rw [Multiset.count_cons_self] at c; omega
    omega
  obtain ⟨z,hz,k⟩ := mx
  have m : ∃ z ∈ I, 6 ≤ z := ⟨z,(Multiset.mem_cons.mp hz).resolve_left (by omega),k⟩
  simp at u
  have j3 : 2 ≤ J.count 3 := by
    rw [Multiset.count_cons_of_ne (by omega : 3 ≠ y)] at t
    exact t
  by_cases paid : 5≤I.count 5 ∧ ((y=5 ∧ 8≤(y ::ₘ J).count 3) ∨ (6≤ y ∧ 10≤(y ::ₘ J).count 3))
  · exact heavy y I J ih hi hj sx sy u m my paid.1 paid.2
  by_cases ex : (y=4 → I.count 4=0 ∧ (I.count 5<2 ∨ (y ::ₘ J).count 3<4)) ∧
      (y=5 → (I.count 4<2 ∨ (y ::ₘ J).count 3<3) ∧ (I.count 4=0 ∨ I.count 5<2 ∨ (y ::ₘ J).count 3<5) ∧ (I.count 5<5 ∨ (y ::ₘ J).count 3<8)) ∧
      (6≤ y → (I.count 4<2 ∨ (y ::ₘ J).count 3<4) ∧ (I.count 4=0 ∨ I.count 5<2 ∨ (y ::ₘ J).count 3<6) ∧ (I.count 5<5 ∨ (y ::ₘ J).count 3<10))
  · rw [Multiset.count_cons_of_ne (by omega : 3 ≠ y)] at ex
    by_cases q : y=4
    · exact a y I J i3 hj sx sy u m my j3 q (ex.1 q).1 (ex.1 q).2
    exact b y I J i3 hj sx sy u m my j3 (by omega) ex.2.1 ex.2.2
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
  refine insertAll @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl) ⟨?_,hi,hj,sx,sy⟩ h u t m my paid ex
  intro a b K L lt ha hb hk hl
  exact ih a b K L lt ha hb
    (fun i e => Nat.le_trans (by decide : 1 ≤ 2) (hk i e))
    (fun j e => Nat.le_trans (by decide : 1 ≤ 2) (hl j e))

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
