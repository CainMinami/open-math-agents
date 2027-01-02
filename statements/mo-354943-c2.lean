-- corrects: mo-354943
import Mathlib

/-!
Globalization of Brieskorn-Grothendieck resolution, https://mathoverflow.net/questions/354943
Credit: @pankajarm

Background result: the local simultaneous resolution the question starts from, written out for the
singularity `A_{n-1}` (the question's example is `n = 3`), on points over `ℂ`. After the Weyl group base
change the family is `xy = (z - u_0)...(z - u_{n-1})` over the space of roots `u`, and the resolution is
covered by `n` charts `ℂ² × base`, chart `i` being `z = u_i + ab`, `x = a ∏_{j<i} (z - u_j)`,
`y = b ∏_{j>i} (z - u_j)` (classical; Brieskorn, Tjurina). `main` proves, for `n ≥ 1` and every `u`:
1. the fibre has a singular point iff two roots coincide, and its singular points are the `(0, 0, z)` with `z`
   a repeated root;
2. the charts map into the fibre over the same `u` and together cover it;
3. each chart is injective over the nonsingular points of the fibre;
4. over each singular point some chart contains infinitely many points (an exceptional curve);
5. the fibre depends only on the unordered roots, so the base change is invariant under permutations.
The gluing of the charts and properness are not formalized, and the global question (a finite base change
over a projective base `T`) is not covered.
-/

namespace OMA.S_mo_354943_c2

open Finset

/-- The fibre over `u`: the surface `xy = ∏ (z - u_j)`. -/
def fibre {n : ℕ} (u : Fin n → ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | p.1 * p.2.1 = ∏ j, (p.2.2 - u j)}

/-- Singular points of the fibre: all three partial derivatives of `xy - ∏ (z - u_j)` vanish. -/
noncomputable def singular {n : ℕ} (u : Fin n → ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | p ∈ fibre u ∧ p.2.1 = 0 ∧ p.1 = 0 ∧ deriv (fun z => ∏ j, (z - u j)) p.2.2 = 0}

/-- Chart `i` of the simultaneous resolution, over the base point `u`. -/
def chart {n : ℕ} (u : Fin n → ℂ) (i : Fin n) (q : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let z := u i + q.1 * q.2
  (q.1 * ∏ j ∈ univ.filter (· < i), (z - u j), q.2 * ∏ j ∈ univ.filter (i < ·), (z - u j), z)

theorem main : ∀ (n : ℕ) (u : Fin n → ℂ), 0 < n →
    ((singular u).Nonempty ↔ ¬ Function.Injective u) ∧
    (∀ p : ℂ × ℂ × ℂ, p ∈ singular u ↔
      p.1 = 0 ∧ p.2.1 = 0 ∧ ∃ i j, i ≠ j ∧ p.2.2 = u i ∧ p.2.2 = u j) ∧
    (⋃ i, Set.range (chart u i)) = fibre u ∧
    (∀ i, ∀ p ∈ fibre u \ singular u, (chart u i ⁻¹' {p}).Subsingleton) ∧
    (∀ p ∈ singular u, ∃ i, (chart u i ⁻¹' {p}).Infinite) ∧
    (∀ σ : Equiv.Perm (Fin n), fibre (u ∘ σ) = fibre u ∧ singular (u ∘ σ) = singular u) := by sorry

end OMA.S_mo_354943_c2
