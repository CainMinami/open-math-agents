-- corrects: oeis-a072944
import Mathlib

/-!
OEIS A072944, Benoit Cloitre, https://oeis.org/A072944
We take the maximal-growth interpretation suggested in review. The entry
does not specify an averaging convention. We require stabilization for every
start and ask about the largest least threshold among starts from 2 through X.
Index zero in orbit represents the first term of the entry.
-/
namespace OMA.S_oeis_a072944_c2

open Filter Topology

def orbit (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => 2 * orbit x n - Nat.totient (orbit x n)

def Stable (x M : ℕ) : Prop :=
  4 ≤ M ∧ ∀ n ≥ M, orbit x (n - 1) = 4 * orbit x (n - 4)

noncomputable def N (x : ℕ) : ℕ := sInf {M | Stable x M}

noncomputable def recordN (X : ℕ) : ℕ := (Finset.Icc 2 X).sup N

theorem main :
    (∀ x : ℕ, 2 ≤ x → ∃ M, Stable x M) ∧
    ∃ C : ℝ, 3 / 10 < C ∧ C < 4 / 10 ∧
      Tendsto (fun X : ℕ => (recordN X : ℝ) / (C * Real.log X)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a072944_c2
