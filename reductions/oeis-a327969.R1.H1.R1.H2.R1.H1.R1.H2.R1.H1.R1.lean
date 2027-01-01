import OMAReductions.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Two possible predecessors of the exceptional sum

The only all-ones primorial sum between 151 and 300 is 249.
The two moves admit very different inverse calculations. Splitting
at the last step reduces the reachability question to two individual
starting values for that last step.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a327969

def H1 : Prop := ∀ n : ℕ, ad n = 249 → n = 198

def H2 : Prop := ∀ n : ℕ, expf n = 249 → n = 3217644767340672907899084554132

def H3 : Prop := ¬ Relation.ReflTransGen Move 128 198

def H4 : Prop := ¬ Relation.ReflTransGen Move 128 3217644767340672907899084554132

private noncomputable def partialSum (k : ℕ) : ℕ :=
  ∑ i ∈ range k, ∏ j ∈ range i, Nat.nth Nat.Prime j

private lemma increasing : Monotone partialSum := by
  intro i j h
  exact sum_le_sum_of_subset (range_mono h)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro invA invE ha he u l r _ reach k _ eq
  change u = partialSum k at eq
  have p0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [show 0 = Nat.count Nat.Prime 2 by decide +kernel]
    exact Nat.nth_count (by decide : Nat.Prime 2)
  have p1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [show 1 = Nat.count Nat.Prime 3 by decide +kernel]
    exact Nat.nth_count (by decide : Nat.Prime 3)
  have p2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [show 2 = Nat.count Nat.Prime 5 by decide +kernel]
    exact Nat.nth_count (by decide : Nat.Prime 5)
  have p3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [show 3 = Nat.count Nat.Prime 7 by decide +kernel]
    exact Nat.nth_count (by decide : Nat.Prime 7)
  have p4 : Nat.nth Nat.Prime 4 = 11 := by
    rw [show 4 = Nat.count Nat.Prime 11 by decide +kernel]
    exact Nat.nth_count (by decide : Nat.Prime 11)
  have val : u = 249 := by
    rcases lt_trichotomy k 5 with h|h|h
    · have b : partialSum 4 = 39 := by
        norm_num [partialSum,sum_range_succ,prod_range_succ,p0,p1,p2]
      have := increasing (show k ≤ 4 by omega)
      omega
    · rw [eq,h]
      norm_num [partialSum,sum_range_succ,prod_range_succ,p0,p1,p2,p3]
    · have b : partialSum 6 = 2559 := by
        norm_num [partialSum,sum_range_succ,prod_range_succ,p0,p1,p2,p3,p4]
      have := increasing (show 6 ≤ k by omega)
      omega
  rw [val] at reach
  rcases Relation.ReflTransGen.cases_tail reach with e|⟨y,hy,step⟩
  · omega
  rcases step with e|e
  · exact ha ((invA y (by omega)) ▸ hy)
  exact he ((invE y (by omega)) ▸ hy)

end OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
