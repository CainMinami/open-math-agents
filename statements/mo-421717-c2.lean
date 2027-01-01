-- corrects: mo-421717
import Mathlib

/-!
For positive degree n the leading bit is forced. Each subset of range n
specifies exactly one choice of the remaining coefficients.
The right side counts by a finite sieve of integer polynomial remainders.
Source https://mathoverflow.net/questions/421717
-/
namespace OMA.S_mo_421717_c2
open Polynomial Finset

noncomputable def binary (n : ℕ) (s : Finset ℕ) : ℤ[X] := X ^ n + ∑ i ∈ s, X ^ i

noncomputable def bound (p : ℤ[X]) : ℕ :=
  2 ^ (p.natDegree / 2) * ∑ i ∈ range (p.natDegree + 1), (p.coeff i).natAbs

noncomputable def box (d b : ℕ) : Finset ℤ[X] :=
  (univ : Finset (Fin (d + 1) → ↥(Finset.Icc (-(b : ℤ)) (b : ℤ)))).image
    fun a => ∑ i ∈ range (d + 1),
      C (if h : i < d + 1 then (a ⟨i, h⟩).val else 0) * X ^ i

noncomputable def tests (p : ℤ[X]) : Finset ℤ[X] :=
  (box (p.natDegree / 2) (bound p)).filter fun q =>
    q.leadingCoeff = 1 ∧ q.natDegree ∈ Finset.Ioc 0 (p.natDegree / 2)

open scoped Classical in
theorem main : ∀ n : ℕ, 0 < n →
    ((range n).powerset.filter fun s =>
      Irreducible ((binary n s).map (Int.castRingHom ℚ))).card =
    ∑ s ∈ (range n).powerset, ∏ q ∈ tests (binary n s),
      if binary n s %ₘ q = 0 then (0 : ℕ) else 1 := by sorry

end OMA.S_mo_421717_c2
