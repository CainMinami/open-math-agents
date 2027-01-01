import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R2
import Mathlib

/-!
# The four residue classes for the totient certificates

Each class covers 6250 inputs. Separate files keep the kernel checks
of all 25000 pairs of factorizations within the memory limit.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R2_H1_R1

def H1 : Prop := ∀ i : ℕ, i < 6250 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=25001+4*i ∧
      3 * Nat.totient k + Nat.totient m ∈ ([24012,24360,24372,27312,124344] : List ℕ)

def H2 : Prop := ∀ i : ℕ, i < 6250 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=25002+4*i ∧
      3 * Nat.totient k + Nat.totient m ∈ ([24012,24360,24372,27312,124344] : List ℕ)

def H3 : Prop := ∀ i : ℕ, i < 6250 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=25003+4*i ∧
      3 * Nat.totient k + Nat.totient m ∈ ([24012,24360,24372,27312,124344] : List ℕ)

def H4 : Prop := ∀ i : ℕ, i < 6250 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=25004+4*i ∧
      3 * Nat.totient k + Nat.totient m ∈ ([24012,24360,24372,27312,124344] : List ℕ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 n lo hi
  let j := (n-25001)/4
  have hj : j < 6250 := by omega
  have hr : n=25001+4*j ∨ n=25002+4*j ∨ n=25003+4*j ∨ n=25004+4*j := by omega
  rcases hr with e|e|e|e
  · rw [e]; exact h1 j hj
  · rw [e]; exact h2 j hj
  · rw [e]; exact h3 j hj
  · rw [e]; exact h4 j hj

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R2_H1_R1
