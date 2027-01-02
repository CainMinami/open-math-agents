-- corrects: mo-388726
import Mathlib

/-!
For a uniform decision problem the input i describes a pair of total functions.
In particular one can take ι to be a product of two independent description types.
Equality is decidable exactly when a computable choice of a single test input
detects every unequal pair. Even primitive recursive evaluation need not suffice.
Source: https://mathoverflow.net/questions/388726
-/
namespace OMA.S_mo_388726_c2

theorem main :
    (∀ (ι : Type) [Primcodable ι] (F G : ι → ℕ → ℕ),
      Computable₂ F → Computable₂ G →
      (ComputablePred (fun i => F i = G i) ↔
        ∃ t : ι → ℕ, Computable t ∧
          ∀ i, F i (t i) = G i (t i) → F i = G i)) ∧
    (∃ F : Nat.Partrec.Code → ℕ → ℕ, Primrec₂ F ∧
      ¬ ComputablePred (fun i => F i = fun _ => 0)) := by
  sorry

end OMA.S_mo_388726_c2
