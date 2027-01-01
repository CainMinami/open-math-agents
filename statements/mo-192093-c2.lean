-- corrects: mo-192093
import Mathlib

/-!
# Cesàro means of products of converging transition matrices

Eilon's deterministic question at https://mathoverflow.net/questions/192093
asks for sufficient conditions for general limiting transitions. We give a
criterion involving only the individual transitions and finite matrices.
The columns of U are eventually subharmonic for every step. Together with
the range of I - M they span the state functions, as witnessed by V and W.

For example, with M = I on two states, take each step to move from the
first to the absorbing second state with probability 1/(n+1), staying put
otherwise. The constant one and the indicator of the second state give
an invertible U, even though the perturbations are not summable and the
limit has two absorbing states. The criterion also permits periodic limits.
-/

namespace OMA.S_mo_192093_c2

open Filter Topology

def IsTransition {S : Type} [Fintype S] (A : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

def prodUpTo {S : Type} [Fintype S] [DecidableEq S] (A : ℕ → Matrix S S ℝ) (n : ℕ) :
    Matrix S S ℝ :=
  ((List.range n).map fun i => A (i + 1)).prod

noncomputable def cesaro {S : Type} [Fintype S] [DecidableEq S] (A : ℕ → Matrix S S ℝ)
    (N : ℕ) : Matrix S S ℝ :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, prodUpTo A (n + 1)

theorem main :
    ∀ {S : Type} [Fintype S] [DecidableEq S] (A : ℕ → Matrix S S ℝ) (M : Matrix S S ℝ),
      (∀ n, IsTransition (A n)) → IsTransition M → Tendsto A atTop (𝓝 M) →
      (∃ U V W : Matrix S S ℝ, (1 : Matrix S S ℝ) = U * V + (1 - M) * W ∧
        ∀ᶠ n in atTop, ∀ i j, U i j ≤ (A n * U) i j) →
      ∃ L, Tendsto (cesaro A) atTop (𝓝 L) := by sorry

end OMA.S_mo_192093_c2
