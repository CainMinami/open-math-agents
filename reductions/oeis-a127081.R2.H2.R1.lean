import OMAReductions.R_oeis_a127081_R2
import Mathlib

open OMA.S_oeis_a127081
open scoped RealInnerProductSpace
namespace OMA.R_oeis_a127081_R2_H2_R1

/-- Choose a supporting hyperplane containing at least n points,
by increasing the number of boundary contacts at each step. -/
def H1 : Prop :=
  ∀ n k : ℕ, n ≤ k →
    ∀ v : Fin k → EuclideanSpace ℝ (Fin (n+1)),
      (∃ u, u ≠ 0 ∧ ∀ i, 0 ≤ ⟪u, v i⟫) →
      ∃ u, ‖u‖ = 1 ∧ (∀ i, 0 ≤ ⟪u, v i⟫) ∧
        n ≤ (Finset.univ.filter fun i => ⟪u, v i⟫ = 0).card

/-- Project the contact directions into the supporting hyperplane.
The lost coordinates are nonnegative, so both the sign and square
of the separation constraint survive the projection. -/
def H2 : Prop :=
  ∀ n k : ℕ, ∀ (v : Fin k → EuclideanSpace ℝ (Fin (n+1))) (u : EuclideanSpace ℝ (Fin (n+1))),
    (∀ i, ‖v i‖ = 2) → (∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ 2) →
    ‖u‖ = 1 → (∀ i, 0 ≤ ⟪u,v i⟫) →
    n ≤ (Finset.univ.filter fun i => ⟪u,v i⟫ = 0).card →
    ∃ P : Matrix (Fin k) (Fin k) ℝ, P.PosSemidef ∧ P.rank ≤ n ∧
      (∀ i, P i i ≤ 4) ∧ n ≤ (Finset.univ.filter fun i => P i i = 4).card ∧
      ∀ i j, i ≠ j → P i j ≤ 2 ∧ (4-P i i)*(4-P j j) ≤ (2-P i j)^2

/-- A single forbidden size in vector coordinates controls the supremum. -/
def H3 : Prop :=
  ∀ n b : ℕ,
    (∀ v : Fin (b+1) → EuclideanSpace ℝ (Fin (n+1)),
      (∀ i, ‖v i‖ = 2) → (∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ 2) →
      (∃ u, u ≠ 0 ∧ ∀ i, 0 ≤ ⟪u,v i⟫) → False) →
    B n ≤ b

/-- Two fixed-order semialgebraic feasibility tests. At least n
diagonal entries must attain the maximum, and rank is at most n. -/
def H4 : Prop :=
  ∀ n k : ℕ, (n=4 ∧ k=33 ∨ n=23 ∧ k=144856) →
    ∀ P : Matrix (Fin k) (Fin k) ℝ, P.PosSemidef → P.rank ≤ n →
      (∀ i, P i i ≤ 4) → n ≤ (Finset.univ.filter fun i => P i i = 4).card →
      (∀ i j, i ≠ j → P i j ≤ 2 ∧ (4-P i i)*(4-P j j) ≤ (2-P i j)^2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a127081_R2.H2 := by
  intro support project size excludeGram
  have bound (n b : ℕ) (cases' : n=4 ∧ b+1=33 ∨ n=23 ∧ b+1=144856) : B n ≤ b := by
    apply size
    intro v norm sep hemi
    obtain ⟨u,hu,nn,many⟩ := support n (b+1) (by omega) v hemi
    obtain ⟨P,ps,rk,d,m,h⟩ := project n (b+1) v u norm sep hu nn many
    exact excludeGram n (b+1) cases' P ps rk d m h
  exact ⟨bound 4 32 (Or.inl ⟨rfl,rfl⟩),bound 23 144855 (Or.inr ⟨rfl,rfl⟩)⟩

end OMA.R_oeis_a127081_R2_H2_R1

