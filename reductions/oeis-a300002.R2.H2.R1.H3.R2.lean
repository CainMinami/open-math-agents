import OMAReductions.R_oeis_a300002_R2_H2_R1
import Mathlib

open Filter Finset OMA.S_oeis_a300002

/-!
# Integral divisor conditions for higher interpolation blocks

At a blocked position n, each distance n-i divides a fixed integer
depending only on the nodes and their heights relative to y. The
quotients satisfy one linear relation with signed integer weights.
This replaces polynomial interpolation in a moving window by a
prefix count of simultaneous divisors satisfying a balance equation.
-/

namespace OMA.R_oeis_a300002_R2_H2_R1_H3_R2

def H1 : Prop := by
  classical
  exact ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a → (∀ n, a n ≤ 2^n) →
    ∀ y : ℕ, 10 ≤ y → (∀ t, 1 ≤ t → t < y → ∃ i, a i = t) →
    (∀ i, a i ≠ y) → ∀ᶠ L : ℕ in atTop,
    5 * ((range L).filter fun n => ∃ S : Finset ℕ, S ⊆ range n ∧
      3 ≤ S.card ∧
      let d := fun i : ℕ => ∏ j ∈ S.erase i, ((i:ℤ)-j)
      let D := S.lcm d
      let w := fun i => D / d i
      let v := fun i => D * ((a i:ℤ)-y)
      (∀ i ∈ S, ((n:ℤ)-i) ∣ v i) ∧
      ∑ i ∈ S, w i * (v i / ((n:ℤ)-i)) = 0).card ≤ L

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (y n : ℕ) (S : Finset ℕ), S.Nonempty →
    (Lagrange.interpolate S (fun i => (i:ℚ)) (fun i => (a i:ℚ))).eval (n:ℚ) = (y:ℚ) →
    let d := fun i : ℕ => ∏ j ∈ S.erase i, ((i:ℤ)-j)
    let D := S.lcm d
    let w := fun i => D / d i
    ∑ i ∈ S, w i * ((a i:ℤ)-y) * ∏ j ∈ S.erase i, ((n:ℤ)-j) = 0

def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (y n : ℕ) (S : Finset ℕ), n ∉ S →
    let d := fun i : ℕ => ∏ j ∈ S.erase i, ((i:ℤ)-j)
    let D := S.lcm d
    let w := fun i => D / d i
    ∑ i ∈ S, w i * ((a i:ℤ)-y) * ∏ j ∈ S.erase i, ((n:ℤ)-j) = 0 →
    let v := fun i => D * ((a i:ℤ)-y)
    (∀ i ∈ S, ((n:ℤ)-i) ∣ v i) ∧
    ∑ i ∈ S, w i * (v i / ((n:ℤ)-i)) = 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a300002_R2_H2_R1.H3 := by
  classical
  intro count clear sieve a lex inj growth y hy prev miss
  obtain ⟨N,hN⟩ := eventually_atTop.mp (count a lex inj growth y hy prev miss)
  filter_upwards [eventually_ge_atTop N] with M hm
  let B := (M+1)*2^M
  let L := M+4*B
  have hcount := hN L (by unfold L; omega)
  let C := (range L).filter fun n => ∃ S : Finset ℕ, S ⊆ range n ∧
      3 ≤ S.card ∧
      let d := fun i : ℕ => ∏ j ∈ S.erase i, ((i:ℤ)-j)
      let D := S.lcm d
      let w := fun i => D / d i
      let v := fun i => D * ((a i:ℤ)-y)
      (∀ i ∈ S, ((n:ℤ)-i) ∣ v i) ∧
      ∑ i ∈ S, w i * (v i / ((n:ℤ)-i)) = 0
  have hsize : 5*C.card ≤ L := hcount
  have le : M ≤ B := (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have lbound : L ≤ 5*B := by unfold L; omega
  refine le_trans (b := C.card) (card_le_card ?_) (show C.card ≤ B by omega)
  intro n hn
  obtain ⟨mem,S,sub,_,sz,hit⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp mem).2,S,sub,sz,?_⟩
  exact sieve a y n S (fun hn => (lt_irrefl n) (mem_range.mp (sub hn)))
    (clear a y n S (card_pos.mp (by omega)) hit)

end OMA.R_oeis_a300002_R2_H2_R1_H3_R2
