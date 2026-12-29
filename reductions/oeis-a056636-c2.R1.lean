import OMAStatements.S_oeis_a056636_c2
import Mathlib

/-!
# Reduction R1 for oeis-a056636-c2

Credit: @svengeboers

Separates the elementary ordered-vs-unordered Goldbach representation bound
`r_ord m ≤ 2 * r m` (`H1`) from the parity-eliminated ordered-pair finiteness
core on `m = 2 * k` (`H2`).
-/

namespace OMA.R_oeis_a056636_c2_R1

open OMA.S_oeis_a056636_c2

def H1 : Prop :=
  ∀ m : ℕ, ((Finset.range (m + 1)).filter fun p => p.Prime ∧ (m - p).Prime).card ≤ 2 * r m

def H2 : Prop :=
  ∀ n : ℕ, {k : ℕ | ((Finset.range (2 * k + 1)).filter fun p => p.Prime ∧ (2 * k - p).Prime).card ≤ n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a056636_c2.main := by
  intro h1 h2 n
  have hfin : ((fun k : ℕ => 2 * k) ''
      {k : ℕ | ((Finset.range (2 * k + 1)).filter fun p => p.Prime ∧ (2 * k - p).Prime).card ≤ 2 * n}).Finite :=
    (h2 (2 * n)).image (fun k => 2 * k)
  refine hfin.subset ?_
  rintro m ⟨⟨k, rfl⟩, hrm⟩
  refine ⟨k, ?_, by ring⟩
  have hle := h1 (k + k)
  have h2k : k + k = 2 * k := by ring
  rw [h2k] at hle hrm
  simp only [Set.mem_ofPred_eq]
  omega

end OMA.R_oeis_a056636_c2_R1
