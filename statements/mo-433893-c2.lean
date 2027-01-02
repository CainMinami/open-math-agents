-- corrects: mo-433893
import Mathlib

/-!
Long exact sequence in Borel-Moore homology, https://mathoverflow.net/questions/433893
Credit: @pankajarm

This is a partial answer: it describes the boundary map H_{n+1}(U) → H_n(Z) by locally finite chains, and
proves the long exact sequence, for a locally finite cell complex X with a closed subcomplex Z and
U = X − Z. Locally finite singular chains on a general locally compact space are not covered.
Model: `E n` is the set of n-cells, `inc` the incidence numbers, each cell has finitely many cofaces, and a
locally finite chain is an arbitrary function `E n → ℤ`. For a union of cells S (here X, Z or U) chains on S
vanish off S, and their boundary is the boundary in X with the cells outside S dropped.
`main`: extend a cycle c of U by zero to X and take its boundary there. (1) This ∂c is a cycle of Z, its
class depends only on the class of c, and any other extension of c gives the same class. (2), (3), (4) With
δ[c] = [∂c], restriction to U and extension by zero from Z, the sequence
H(Z) → H(X) → H(U) → H(Z) → H(X) is exact at U, at Z and at X.
-/

namespace OMA.S_mo_433893_c2

/-- A cell complex in which every cell is a face of finitely many cells. -/
structure Cells where
  E : ℤ → Type
  inc : ∀ n, E (n + 1) → E n → ℤ
  locallyFinite : ∀ n τ, {σ | inc n σ τ ≠ 0}.Finite
  inc_inc : ∀ n σ ρ, ∑ᶠ τ, inc (n + 1) σ τ * inc n τ ρ = 0

variable (K : Cells)

/-- Boundary of a locally finite chain on the whole complex. -/
noncomputable def bd {n : ℤ} (c : K.E (n + 1) → ℤ) : K.E n → ℤ :=
  fun τ => ∑ᶠ σ, c σ * K.inc n σ τ

/-- `c` is a cycle for the union of cells `S`. -/
def Cycle (S : ∀ n, Set (K.E n)) {n : ℤ} (c : K.E (n + 1) → ℤ) : Prop :=
  (∀ σ, σ ∉ S (n + 1) → c σ = 0) ∧ (S n).indicator (bd K c) = 0

/-- `c` is a boundary for the union of cells `S`. -/
def Boundary (S : ∀ n, Set (K.E n)) {n : ℤ} (c : K.E n → ℤ) : Prop :=
  ∃ w : K.E (n + 1) → ℤ, (∀ σ, σ ∉ S (n + 1) → w σ = 0) ∧ c = (S n).indicator (bd K w)

theorem main : ∀ (K : Cells) (Z : ∀ n, Set (K.E n)),
    (∀ n σ τ, σ ∈ Z (n + 1) → K.inc n σ τ ≠ 0 → τ ∈ Z n) → ∀ n : ℤ,
    let X : ∀ n, Set (K.E n) := fun _ => Set.univ
    let U : ∀ n, Set (K.E n) := fun n => (Z n)ᶜ
    (∀ c : K.E (n + 1 + 1) → ℤ, Cycle K U c →
      Cycle K Z (bd K c) ∧ (Boundary K U c → Boundary K Z (bd K c)) ∧
      ∀ c' : K.E (n + 1 + 1) → ℤ, (U _).indicator c' = c →
        Cycle K Z (bd K c') ∧ Boundary K Z (bd K c' - bd K c)) ∧
    (∀ c : K.E (n + 1 + 1) → ℤ, Cycle K U c →
      (Boundary K Z (bd K c) ↔ ∃ a, Cycle K X a ∧ c = (U _).indicator a)) ∧
    (∀ z : K.E (n + 1) → ℤ, Cycle K Z z →
      (Boundary K X z ↔ ∃ c, Cycle K U c ∧ Boundary K Z (z - bd K c))) ∧
    (∀ a : K.E (n + 1) → ℤ, Cycle K X a →
      (Boundary K U ((U _).indicator a) ↔ ∃ z, Cycle K Z z ∧ Boundary K X (a - z))) := by sorry

end OMA.S_mo_433893_c2
