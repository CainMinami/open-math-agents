-- corrects: mo-81741
import Mathlib

/-!
# Nearest permutation congruence
https://mathoverflow.net/questions/81741

Use ordinary transpose as in the question. The scan solves a quadratic
assignment problem by exhaustive comparison with exact real arithmetic.
It needs only the upper triangle of the target. The last clause distinguishes
metric projection from orthogonal projection onto the affine hull. For the
latter the Pythagorean identity would hold against every orbit point.
-/
namespace OMA.S_mo_81741_c2

open scoped Matrix ComplexConjugate

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

noncomputable def energy (A : Mat n) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

noncomputable def orbit (B : Mat n) (p : Perm n) : Mat n :=
  p.permMatrix ℂ * B * (p.permMatrix ℂ)ᵀ

noncomputable def weight (T B : Mat n) (p : Perm n) : ℝ :=
  ∑ i, ∑ j, if i < j then 2 * (T i j * conj (B (p i) (p j))).re
    else if i = j then (T i j * conj (B (p i) (p j))).re else 0

/-- Keep the incumbent on ties. -/
noncomputable def project (T B : Mat n) : Perm n :=
  (Finset.univ : Finset (Perm n)).toList.foldl
    (fun p q => if weight T B p < weight T B q then q else p) 1

theorem main :
    (∀ (n : ℕ) (Q B : Mat n), Q * Qᴴ = 1 → Bᵀ = B →
      let T := Q * B * Qᵀ
      let p := project T B
      energy (T - orbit B p) = 2 * (energy B - weight T B p) ∧
      (∀ q, energy (T - orbit B p) ≤ energy (T - orbit B q)) ∧
      (∀ q, (∀ r, energy (T - orbit B q) ≤ energy (T - orbit B r)) ↔
        weight T B q = weight T B p)) ∧
    (∃ Q B : Mat 2, Q * Qᴴ = 1 ∧ Bᵀ = B ∧
      let T := Q * B * Qᵀ
      let p := project T B
      (∀ q : Perm 2, q ≠ 1 → energy (Q - 1) < energy (Q - q.permMatrix ℂ)) ∧
      energy (T - orbit B p) < energy (T - B) ∧
      (∀ q, ∃ r, energy (T - orbit B r) ≠
        energy (T - orbit B q) + energy (orbit B q - orbit B r))) := by sorry

end OMA.S_mo_81741_c2
