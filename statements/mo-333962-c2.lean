-- corrects: mo-333962
import Mathlib

/-!
MathOverflow 333962. Independent Bernoulli selection gives the mass of each
family W below. The polynomial uses only 2^n summands. Its symmetry is
under relabeling the ground set, with the induced action on subset variables.
-/
namespace OMA.S_mo_333962_c2

open MvPolynomial

noncomputable def coverProb (n : ℕ) (p : Finset (Fin n) → ℝ) : ℝ :=
  ∑ W : Finset (Fin n) → Bool,
    if ∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A then
      ∏ A, (if W A = true then p A else 1 - p A)
    else 0

noncomputable def coverPoly (n : ℕ) : MvPolynomial (Finset (Fin n)) ℤ :=
  ∑ T : Finset (Fin n), (-1) ^ T.card *
    ∏ A : Finset (Fin n), if Disjoint A T then 1 else 1 - X A

theorem main : ∀ n : ℕ,
    (∀ p : Finset (Fin n) → ℝ, (∀ A, p A ∈ Set.Icc (0 : ℝ) 1) →
      coverProb n p = eval₂ (Int.castRingHom ℝ) p (coverPoly n)) ∧
    (∀ e : Equiv.Perm (Fin n),
      rename (fun A => A.map e.toEmbedding) (coverPoly n) = coverPoly n) ∧
    (∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 →
      coverProb n (fun _ => q) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          ((-1 : ℝ) ^ k * (1 - q) ^ (2 ^ n - 2 ^ (n - k) : ℕ))) := by sorry

end OMA.S_mo_333962_c2
