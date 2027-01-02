-- corrects: mo-450037
import Mathlib

/-!
Two sufficient conditions for Lchencz's questions
https://mathoverflow.net/questions/450037 (CC BY-SA 4.0).
The first uses the ideal obstruction in Luc Guyot's answer.
For the second, every deletion must leave independent coefficient vectors.
This includes a basis together with its sum, even though the forms are dependent.
-/

namespace OMA.S_mo_450037_c2

open MvPolynomial

abbrev Subsets (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def form {K : Type} [Field K] {m : ℕ} (u : Fin m → K) :
    MvPolynomial (Fin m) K := ∑ j, C (u j) * X j

theorem main :
    (∀ (K : Type) [Field K] (m n k d : ℕ) (F : Fin n → MvPolynomial (Fin m) K),
      1 < d → 1 < k → k < n → (∀ i, (F i).IsHomogeneous d) →
      LinearIndependent K F →
      (∀ s : Subsets n k, (∏ i ∈ s.val, F i) ∉
        Ideal.span (F '' {i | i ∉ s.val})) →
      LinearIndependent K (fun s : Subsets n k => ∏ i ∈ s.val, F i)) ∧
    (∀ (K : Type) [Field K] (m n : ℕ) (u : Fin n → Fin m → K),
      2 < n → LinearIndependent K (fun i => form (u i) ^ 2) →
      (∀ j, LinearIndependent K (fun i : {i : Fin n // i ≠ j} => u i.val)) →
      LinearIndependent K (fun s : Subsets n 2 => ∏ i ∈ s.val, form (u i) ^ 2)) := by
  sorry

end OMA.S_mo_450037_c2
