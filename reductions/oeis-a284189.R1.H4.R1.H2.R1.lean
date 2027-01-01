import OMAReductions.R_oeis_a284189_R1_H4_R1
import Mathlib

namespace OMA.R_oeis_a284189_R1_H4_R1_H2_R1
open OMA.S_oeis_a284189
open Finset hiding val
open scoped Classical

private noncomputable def rows (u v k p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).2+u < (pos i).1+v ∧ (pos i).1+k = z

private noncomputable def cols (u v n p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).1+v ≤ (pos i).2+u ∧ (pos i).2+n = z

private noncomputable def sums (u v d p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).2+u < (pos i).1+v ∧ (pos i).1+(pos i).2+d = 2*z

/-- Two separate intersection counts charge repetitions in the union.
A triple hit contributes twice. -/
def H1 : Prop := ∀ n k p : ℕ, p.Prime → ∀ M m : ℕ, m ≤ M →
  let x := fun i => (pos i).1+k
  let y := fun i => (pos i).2+n
  let S := (range ((2*M)^2)).filter fun i => x i+y i ≤ 2*M ∧ p ∣ val i
  let T := S.filter fun i => y i < x i ∧ (x i+y i)%2 = 0
  let a := fun i => max (x i) (y i)
  let b := fun i => (x i+y i)/2
  let A := S.filter fun i => a i ≤ m
  let B := T.filter fun i => b i ≤ m
  let L := rows n k k p m
  let R := cols n k n p m
  let D := sums n k (n+k) p m
  B.card = D.card ∧
    (A.image a ∪ B.image b).card + (L ∩ D).card + (R ∩ D).card ≤ A.card + B.card

/-- The unshifted partition into the two half planes changes every
relevant cardinality by a bounded amount. -/
def H2 : Prop := ∀ n k p : ℕ, p.Prime → ∃ C : ℕ, ∀ m : ℕ,
  let D := sums n k (n+k) p m
  let E := sums 0 0 (n+k) p m
  D.card ≤ E.card+C ∧
    (rows 0 0 k p m ∩ E).card ≤ (rows n k k p m ∩ D).card+C ∧
    (cols 0 0 n p m ∩ E).card ≤ (cols n k n p m ∩ D).card+C

/-- Correlation of the fixed lower half-plane antidiagonals with the
row indices of the same half-plane, at any fixed translation. -/
def H3 : Prop := ∀ n k p : ℕ, p.Prime → ∃ C : ℕ, ∀ m : ℕ,
  let E := sums 0 0 (n+k) p m
  E.card ≤ 6*(rows 0 0 k p m ∩ E).card+C

/-- Correlation with the column indices of the opposite half-plane. -/
def H4 : Prop := ∀ n k p : ℕ, p.Prime → ∃ C : ℕ, ∀ m : ℕ,
  let E := sums 0 0 (n+k) p m
  E.card ≤ 6*(cols 0 0 n p m ∩ E).card+C

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a284189_R1_H4_R1.H2 := by
  intro geom strip lower upper n k _ _ p hp
  obtain ⟨c,hc⟩ := strip n k p hp
  obtain ⟨d,hd⟩ := lower n k p hp
  obtain ⟨e,he⟩ := upper n k p hp
  refine ⟨7*c+d+e,fun M m hm => ?_⟩
  have h₁ := geom n k p hp M m hm
  have h₂ := hc m
  have h₃ := hd m
  have h₄ := he m
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  omega

end OMA.R_oeis_a284189_R1_H4_R1_H2_R1

