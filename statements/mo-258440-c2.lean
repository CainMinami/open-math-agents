-- corrects: mo-258440
import Mathlib

/-!
# Non-uniform Ray–Chaudhuri–Wilson inequality

H. A. Helfgott, https://mathoverflow.net/questions/258440

Under the suggested two-thirds cap, the number of blocks has the
Ray–Chaudhuri–Wilson lower bound up to a factor depending only on s.
The factor is uniform in the strength t ≥ 2s, the number of points,
and the positive index. Only t-subsets are required to have equal coverage.
-/

namespace OMA.S_mo_258440_c2

theorem main :
    ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (𝓑 : Finset (Finset V)) (t l : ℕ),
        2 * s ≤ t → t ≤ Fintype.card V → 0 < l →
        (∀ B ∈ 𝓑, 3 * B.card ≤ 2 * Fintype.card V) →
        (∀ T : Finset V, T.card = t → (𝓑.filter (fun B => T ⊆ B)).card = l) →
        ((Fintype.card V).choose s : ℝ) ≤ C * 𝓑.card := by
  sorry

end OMA.S_mo_258440_c2
