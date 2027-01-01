import OMAReductions.R_oeis_a084617_R1
import Mathlib

/-!
# A one-dimensional chain test for the packing bound

This continues the integer rounding reduction by @para1lel.
For sides two and three the scale 60 works. Dividing each coordinate
by 41 gives at most n choices and a cell has squared diameter at most
3200, strictly below the required 3364.

For larger sides, sort the putative excess points by height. Reflect
horizontally if necessary and translate left until some point is on
the boundary (H1). Between two points in this order a lower bound w
on the rise can be checked using the two horizontal coordinates alone.
Indeed, for positive w the next smaller integer rise must be too small
to allow the separation. A zero rise bound is always available, so one
can join disjoint parts of a chain. The rises telescope (H2).

The open problem H3 concerns horizontal words only. For each word
one needs an increasing path with total rise greater than the side.
For a fixed scale and word, each edge can use the least nonnegative
rise satisfying separation. A longest path can then be computed in
index order without a search over the vertical coordinates.
-/

namespace OMA.R_oeis_a084617_R1_H2_R1

open OMA.S_oeis_a084617 Finset

private theorem smallSide (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 3) :
    ∃ m : ℤ, 3 ≤ m ∧ ∀ T : Finset (ℤ × ℤ),
      (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ m * (n - 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ m * (n - 1)) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (m-2)^2 ≤ (p.1-q.1)^2 + (p.2-q.2)^2) →
      T.card ≤ data.getD (n-1) 0 := by
  refine ⟨60,by decide,?_⟩
  intro T box sep
  let I := Icc (0:ℤ) ((n:ℤ)-1)
  have hc : I.card = n := by simp [I,Int.card_Icc]
  have ht : (I ×ˢ I).card = data.getD (n-1) 0 := by
    rw [card_product,hc]
    interval_cases n <;> decide
  rw [← ht]
  apply card_le_card_of_injOn (fun p => (p.1 / 41,p.2 / 41))
  · intro p hp
    obtain ⟨a,b,c,d⟩ := box p hp
    exact mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),mem_Icc.mpr (by dsimp; omega)⟩
  intro p hp q hq eq
  by_contra ne
  have sq (x y : ℤ) (e : x/41 = y/41) : (x-y)^2 ≤ 1600 := by
    have h := mul_nonneg (show 0 ≤ 40-(x-y) by omega) (show 0 ≤ 40+(x-y) by omega)
    nlinarith only [h]
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  have h := sep p hp q hq ne
  have a := sq p.1 q.1 ex
  have b := sq p.2 q.2 ey
  norm_num at h
  omega

def H1 : Prop :=
  ∀ (L r : ℤ) (N : ℕ) (T : Finset (ℤ × ℤ)), N < T.card →
    (∀ p ∈ T, 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ L) →
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → r^2 ≤ (p.1-q.1)^2 + (p.2-q.2)^2) →
    ∃ x y : Fin (N+1) → ℤ, Monotone y ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ L ∧ 0 ≤ y i ∧ y i ≤ L) ∧
      (∀ i j, i < j → r^2 ≤ (x i-x j)^2 + (y i-y j)^2) ∧
      2*x 0 ≤ L ∧ ∃ i, x i = 0

def H2 : Prop :=
  ∀ (L r : ℤ) (N : ℕ) (x y : Fin (N+1) → ℤ), Monotone y →
    (∀ i, 0 ≤ y i ∧ y i ≤ L) →
    (∀ i j, i < j → r^2 ≤ (x i-x j)^2 + (y i-y j)^2) →
    ∀ (k : ℕ) (f : ℕ → Fin (N+1)) (w : ℕ → ℤ),
      (∀ j < k, f j < f (j+1) ∧ (w j = 0 ∨
        (x (f j)-x (f (j+1)))^2 + (w j-1)^2 < r^2)) →
      ∑ j ∈ range k, w j ≤ L

def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 16 →
    let N := data.getD (n-1) 0
    ∃ m : ℤ, 3 ≤ m ∧
    let L : ℤ := m*(n-1)
    ∀ x : Fin (N+1) → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ L) →
      2*x 0 ≤ L → (∃ i, x i = 0) →
      ∃ (k : ℕ) (f : ℕ → Fin (N+1)) (w : ℕ → ℤ),
        (∀ j < k, f j < f (j+1) ∧ (w j = 0 ∨
          (x (f j)-x (f (j+1)))^2 + (w j-1)^2 < (m-2)^2)) ∧
        L < ∑ j ∈ range k, w j

theorem main : H1 → H2 → H3 → OMA.R_oeis_a084617_R1.H2 := by
  intro order rise obstruct n lo hi
  by_cases early : n ≤ 3
  · exact smallSide n lo early
  let N := data.getD (n-1) 0
  obtain ⟨m,hm,paths⟩ := obstruct n (by omega) hi
  let L : ℤ := m*(n-1)
  refine ⟨m,hm,?_⟩
  intro T box sep
  by_contra! big
  obtain ⟨x,y,mono,inside,distance,start,touch⟩ := order L (m-2) N T big box sep
  obtain ⟨k,f,w,edges,total⟩ := paths x
    (fun i => ⟨(inside i).1,(inside i).2.1⟩) start touch
  exact total.not_ge (rise L (m-2) N x y mono (fun i => (inside i).2.2)
    distance k f w edges)

end OMA.R_oeis_a084617_R1_H2_R1

