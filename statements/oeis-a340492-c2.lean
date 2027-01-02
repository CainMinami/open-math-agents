-- corrects: oeis-a340492
import Mathlib

/-!
OEIS A340492. Use the A176206 ordering of the first n rows of A336811:
each integer n-k occurs once for each partition of k, for 0 ≤ k < n.
Zero denotes a blank. Row multiplicities specify the parts, and each
positive divisor occurs exactly once in its column.
-/
namespace OMA.S_oeis_a340492_c2

abbrev Col (n : ℕ) := Σ k : Fin n, Nat.Partition k.val

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ T : Nat.Partition n → Col n → ℕ,
      Fintype.card (Nat.Partition n × Col n) =
        Fintype.card (Nat.Partition n) *
          ∑ k ∈ Finset.range n, Fintype.card (Nat.Partition k) ∧
      (∀ r d, 0 < d → (Finset.univ.filter (fun c => T r c = d)).card =
        r.parts.count d) ∧
      (∀ c d, 0 < d → ((∃ r, T r c = d) ↔ d ∣ n - c.1.val)) ∧
      (∀ c d, 0 < d → ∀ r s, T r c = d → T s c = d → r = s) ∧
      (∑ r, (Finset.univ.filter (fun c => 0 < T r c)).card) =
        ∑ r : Nat.Partition n, r.parts.card := by
  sorry

end OMA.S_oeis_a340492_c2
