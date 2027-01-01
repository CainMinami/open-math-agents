import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1

/-!
# A three opposite a two or a five

The smaller profiles have positive degrees and marks at least two.
The face sum provides an extra label for the joining corner, even
after setting aside a specified five and two. This lets us use
an additional pendant when a five pays for a digon.

Uses xa1's marked formulation and the insertion theorem and reader
from gp4 and gp11.
-/
namespace DigonFive
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1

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
theorem digThree : T 1 4 3 2 (2 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2011, 1001, 1010] [21, 11, 10, 1, 0]
    [21, 11, 10, 1, 0] [21, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem withFive : T 3 1 3 5 (2 ::ₘ 0) (2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1010, 1001, 200, 2202] [22, 20, 11, 10, 1, 0]
    [22, 20, 11, 10, 1, 0] [22, 11, 1, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem resid : T 3 1 3 2 (2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [2011, 1001, 1010, 2221] [22, 21, 11, 10, 1, 0]
    [22, 21, 11, 10, 1, 0] [22, 21, 11, 1, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem spare {K : Multiset ℕ} (h : 2*K.card < K.sum) :
    ∃ j ∈ K, 3 ≤ j := by
  by_contra hn
  have u : ∀ j ∈ K, j ≤ 2 := by
    intro j hj
    by_contra g
    exact hn ⟨j,hj,by omega⟩
  have := OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1.upperSum u
  omega

include hw hW hO hP hT in
theorem solve {y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hy : 2 ≤ y) (hi : ∀ a ∈ I, 2 ≤ a) (hj : ∀ b ∈ J, 2 ≤ b)
    (sx : 3 + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = 3 + I.sum)
    (cx : 2 ∈ I) (cy : 2 ∈ y ::ₘ J) (h : y=2 ∨ y=5)
    (mx : ∃ i ∈ I, 5 ≤ i) (my : ∃ j ∈ y ::ₘ J, 5 ≤ j) : P 3 y I J := by
  have i1 : ∀ i ∈ I, 1 ≤ i := fun i h => Nat.le_trans (by decide) (hi i h)
  have j1 : ∀ j ∈ J, 1 ≤ j := fun j h => Nat.le_trans (by decide) (hj j h)
  have s := Multiset.card_pos_iff_exists_mem.mpr ⟨2,cx⟩
  rcases h with rfl|rfl
  · obtain ⟨j,hj',l⟩ := my
    have mem := (Multiset.mem_cons.mp hj').resolve_left (by omega)
    by_cases p : 6 ≤ j
    · exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (digThree @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
        ⟨by simp,by rw [if_neg (by decide : (2:ℕ) ≠ 0),tsub_zero]; exact ⟨rfl,j,mem,p⟩⟩ (by decide)
    obtain rfl : j=5 := by omega
    obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem mem
    have u := spare (K:=K) (by simp only [Multiset.sum_cons,Multiset.card_cons] at sx sy; omega)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (resid @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      ⟨by simp,by rw [if_neg (by decide : (2:ℕ) ≠ 0)]; simpa using u⟩ (by decide)
  · obtain ⟨K,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp cy).resolve_left (by decide))
    have u := spare (K:=K) (by simp only [Multiset.sum_cons,Multiset.card_cons] at sx sy; omega)
    exact (insertSphere @wt @hw @W @hW @O @hO P hP T hT ih i1 j1 sx sy
      (withFive @wt @hw @W @hW T hT)) (smallSide mx cx (by decide) (by decide))
      ⟨by simp,by rw [if_neg (by decide : (5:ℕ) ≠ 0)]; simpa using u⟩ (by decide)

end
end DigonFive

open Finset
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro y I J ih hy hi hj sx sy cx cy h mx my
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
  exact DigonFive.solve @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
    P (by intros; rfl) T (by intros; rfl)
    ih hy hi hj sx sy cx cy h mx my
