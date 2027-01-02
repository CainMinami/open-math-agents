import OMAReductions.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1

/-!
Use powers of 100000 as place values for the ternary forms on a
common box. The box contains 68921 triples, so there is no carry.
The second step checks both pairs of tables. Only 40 squarefree
radicands require the exclusion of points on the cubic.
-/

namespace OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a383047

/-- Digit extraction with an explicit bound on the coordinates. -/
def H1 : Prop :=
  let I := Icc (-20:ℤ) 20
  let code := fun (q : ℤ → ℤ → ℤ → ℤ) (v : ℕ) =>
    (∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I, 100000^(q x y z).toNat) / 100000^v % 100000
  ∀ q : ℤ → ℤ → ℤ → ℤ, (∀ x y z, 0 ≤ q x y z ∧
    (q x y z ≤ 302 → x ∈ I ∧ y ∈ I ∧ z ∈ I)) →
    ∀ v : ℕ, v ≤ 302 → representations q v = code q v

/-- Equality of the coefficient tables outside the exceptional list. -/
def H2 : Prop :=
  let I := Icc (-20:ℤ) 20
  let code := fun (q : ℤ → ℤ → ℤ → ℤ) (v : ℕ) =>
    (∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I, 100000^(q x y z).toNat) / 100000^v % 100000
  ∀ d : ℕ, 152 < d → d ≤ 302 → Squarefree d →
    d ∉ ([154, 157, 163, 165, 166, 174, 178, 181, 183, 187, 190, 193, 199, 201, 205, 210, 211, 214, 217, 219, 226, 237, 238, 241, 246, 247, 255, 259, 262, 265, 271, 273, 274, 277, 282, 283, 286, 291, 298, 301] : List ℕ) →
  if 3 ∣ d then
    code (fun x y z => x ^ 2 + 3 * y ^ 2 + 27 * z ^ 2) (d / 3) =
      code (fun x y z => 3 * x ^ 2 + 4 * y ^ 2 + 7 * z ^ 2 - 2 * y * z) (d / 3)
  else
    code (fun x y z => x ^ 2 + y ^ 2 + 7 * z ^ 2 + x * z) d =
      code (fun x y z => x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + x * y + y * z) d

/-- The residual arithmetic problem has no representation counts. -/
def H3 : Prop :=
  ∀ d ∈ ([154, 157, 163, 165, 166, 174, 178, 181, 183, 187, 190, 193, 199, 201, 205, 210, 211, 214, 217, 219, 226, 237, 238, 241, 246, 247, 255, 259, 262, 265, 271, 273, 274, 277, 282, 283, 286, 291, 298, 301] : List ℕ),
    ¬ ∃ X Y : quadraticField d, Y^2 = X^3 - 432 ∧ X ≠ 12

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro digit table exclude d lo _ hi sf hit
  have off : d ∉ ([154, 157, 163, 165, 166, 174, 178, 181, 183, 187, 190, 193, 199, 201, 205, 210, 211, 214, 217, 219, 226, 237, 238, 241, 246, 247, 255, 259, 262, 265, 271, 273, 274, 277, 282, 283, 286, 291, 298, 301] : List ℕ) := fun h => exclude d h hit
  have e := table d lo hi sf off
  have small (x y z t : ℤ)
      (hx : 3*x^2 ≤ 4*t) (hy : 3*y^2 ≤ 4*t) (hz : 3*z^2 ≤ 4*t) :
      0 ≤ t ∧ (t ≤ 302 → x ∈ Icc (-20:ℤ) 20 ∧ y ∈ Icc (-20:ℤ) 20 ∧ z ∈ Icc (-20:ℤ) 20) := by
    have box (w : ℤ) (h : 3*w^2 ≤ 4*t) (ht : t ≤ 302) : w ∈ Icc (-20:ℤ) 20 := by
      rw [mem_Icc]
      constructor <;> by_contra! bad
      · nlinarith only [h,ht,show w ≤ -21 by omega]
      · nlinarith only [h,ht,show 21 ≤ w by omega]
    exact ⟨by nlinarith only [hx,sq_nonneg x],fun h => ⟨box x hx h,box y hy h,box z hz h⟩⟩
  have q1 := digit (fun x y z => x^2+3*y^2+27*z^2)
    (by intro x y z; apply small <;> nlinarith only [sq_nonneg x,sq_nonneg y,sq_nonneg z])
    (d/3) (by omega)
  have q2 := digit (fun x y z => 3*x^2+4*y^2+7*z^2-2*y*z)
    (by intro x y z; apply small <;> nlinarith only [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg (y-z)])
    (d/3) (by omega)
  have q3 := digit (fun x y z => x^2+y^2+7*z^2+x*z)
    (by intro x y z; apply small <;> nlinarith only [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg (x+2*z)])
    d hi
  have q4 := digit (fun x y z => x^2+2*y^2+4*z^2+x*y+y*z)
    (by intro x y z; apply small <;> nlinarith only
      [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg (x+2*y),sq_nonneg (y+2*z)])
    d hi
  unfold CountsAgree
  simp only [q1,q2,q3,q4]
  exact e

end OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1_H1_R1
