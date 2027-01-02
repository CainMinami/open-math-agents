-- corrects: mo-157527
import Mathlib

/-!
# Connectivity of arbitrary Grassmannians Gr(k, n) by chains of Schubert lines (pencils)

Source: https://mathoverflow.net/questions/157527
("When are Hilbert schemes connected by piecewise smooth curves?")
Credit: @yhay81

MathOverflow 157527 asks when Hilbert schemes (including Grassmannians, which are Hilbert schemes
of linear subspaces in projective space) are connected by chains of smooth rational curves.

The parent statement `mo-157527` restricted the Grassmannian pencil-connectivity theorem to the
single hardcoded case `Gr(2, 4)` over `ℂ` (`Fin 4 → ℂ`, `finrank = 2`).

This corrected statement generalizes the theorem to arbitrary Grassmannians `Gr(k, n)` over any
field `K` (`0 < k < n`): two `k`-dimensional subspaces `U, W ≤ (Fin n → K)` lie on a common
Schubert line (pencil) `OnPencil U W` if there exist subspaces `A ≤ B` of dimensions `k - 1` and
`k + 1` with `A ≤ U ≤ B` and `A ≤ W ≤ B`. For any two points `U, W ∈ Gr(k, n)`, there exists a
chain of `m ≤ k - finrank K (U ⊓ W)` (in particular `m ≤ min k (n - k)`) Schubert lines
connecting `U` to `W`.

Not covered: Hilbert schemes of nonlinear projective subschemes (such as twisted cubics or
higher-degree curves) are not formalized here.
-/

namespace OMA.S_mo_157527_c2

/-- The Grassmannian `Gr(k, n)` of `k`-dimensional subspaces of `Fin n → K`. -/
abbrev Gr (K : Type*) [Field K] (k n : ℕ) : Type _ :=
  {U : Submodule K (Fin n → K) // Module.finrank K U = k}

/-- Two `k`-dimensional subspaces `U, W` lie on a common Schubert line (pencil) if they are
sandwiched between a `(k - 1)`-dimensional subspace `A` and a `(k + 1)`-dimensional subspace `B`. -/
def OnPencil {K : Type*} [Field K] {k n : ℕ} (U W : Gr K k n) : Prop :=
  ∃ A B : Submodule K (Fin n → K),
    Module.finrank K A = k - 1 ∧ Module.finrank K B = k + 1 ∧
    A ≤ U.val ∧ U.val ≤ B ∧ A ≤ W.val ∧ W.val ≤ B

/-- Every two points `U, W ∈ Gr(k, n)` (`0 < k < n`) over any field `K` are connected by a chain
of at most `k - finrank K (U ⊓ W)` (and hence at most `min k (n - k)`) Schubert lines. -/
theorem main :
    ∀ (K : Type*) [Field K] (k n : ℕ), 0 < k → k < n →
      ∀ U W : Gr K k n,
        ∃ (m : ℕ) (P : Fin (m + 1) → Gr K k n),
          m ≤ k - Module.finrank K (U.val ⊓ W.val : Submodule K (Fin n → K)) ∧
          m ≤ min k (n - k) ∧
          P 0 = U ∧ P (Fin.last m) = W ∧
          ∀ i : Fin m, OnPencil (P i.castSucc) (P i.succ) := by
  sorry

end OMA.S_mo_157527_c2
