import OMAReductions.R_oeis_a226607_R1

/-!
Encode each orbit by a finite list of parities, first step first.
For a word w the affine expression for the final value y and the
starting value x is 2^length * y = slope * x + weight * k.
A primitive periodic point x corresponds exactly to a fraction
weight / gap whose reduced numerator and denominator are x and k.
-/

namespace OMA.R_oeis_a226607_R1_H2_R1
open OMA.S_oeis_a226607

/-- Exact characterization by parity words, including sufficiency. -/
def H1 : Prop :=
  let code := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (3*v.1, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
  let weight := fun w : List Bool => (code w).2
  let gap := fun w : List Bool => 2^w.length - (code w).1
  let common := fun w : List Bool => Nat.gcd (weight w) (gap w)
  ∀ k : ℕ, k % 2 ≠ 0 → 0 < k → Nat.Coprime k 6 → ∀ x : ℕ,
    PrimPeriodic k x ↔ ∃ w : List Bool, 0 < weight w ∧
      gap w = k * common w ∧ weight w = x * common w

/-- Every required denominator occurs after cancellation. -/
def H2 : Prop :=
  let code := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (3*v.1, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
  let weight := fun w : List Bool => (code w).2
  let gap := fun w : List Bool => 2^w.length - (code w).1
  let common := fun w : List Bool => Nat.gcd (weight w) (gap w)
  ∀ k : ℕ, k % 2 ≠ 0 → 0 < k → Nat.Coprime k 6 →
    ∃ w : List Bool, 0 < weight w ∧ gap w = k * common w

/-- At a fixed reduced denominator, bound the numerator independently of word length. -/
def H3 : Prop :=
  let code := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (3*v.1, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
  let weight := fun w : List Bool => (code w).2
  let gap := fun w : List Bool => 2^w.length - (code w).1
  let common := fun w : List Bool => Nat.gcd (weight w) (gap w)
  ∀ k : ℕ, k % 2 ≠ 0 → 0 < k → Nat.Coprime k 6 →
    ∃ B : ℕ, ∀ w : List Bool, 0 < weight w → gap w = k * common w →
      weight w ≤ B * common w

theorem main : H1 → H2 → H3 → OMA.R_oeis_a226607_R1.H2 := by
  intro char existsWord bound k ho hk hc
  let code := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
    if b then (3*v.1, v.1+2*v.2) else (v.1, 2*v.2)) (1,0)
  let weight := fun w : List Bool => (code w).2
  let gap := fun w : List Bool => 2^w.length - (code w).1
  let common := fun w : List Bool => Nat.gcd (weight w) (gap w)
  constructor
  · obtain ⟨w,hw,hd⟩ := existsWord k ho hk hc
    refine ⟨weight w / common w, (char k ho hk hc _).mpr ⟨w,hw,hd,?_⟩⟩
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  · obtain ⟨B,hB⟩ := bound k ho hk hc
    refine (Set.finite_Iic B).subset ?_
    intro x hx
    obtain ⟨w,hw,hd,he⟩ := (char k ho hk hc _).mp hx
    have hpos : 0 < common w := Nat.gcd_pos_of_pos_left _ hw
    exact Nat.le_of_mul_le_mul_right (he.ge.trans (hB w hw hd)) hpos

end OMA.R_oeis_a226607_R1_H2_R1
