-- corrects: mo-438560
import Mathlib

/-!
MathOverflow 438560, Questions A and B. Use basis coordinates in A and additive
exponent coordinates in B. For each subset of positions count the common kernel
of their projections (reduced modulo p in B). The alternating sum of these sizes
gives a numerical criterion for every subspace or subgroup in the question.
-/

namespace OMA.S_mo_438560_c2

noncomputable def kernelSum {n : ℕ} {G : Type} (K : Fin n → G → Prop) : ℤ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ s.card * (Nat.card {x : G // ∀ i ∈ s, K i x} : ℤ)

theorem main :
    (∀ (p n : ℕ) [hp : Fact p.Prime] (U : Submodule (ZMod p) (Fin n → ZMod p)),
      (∀ i c, ∃ x ∈ U, x i = c) →
      ((∃ x ∈ U, ∀ i, x i ≠ 0) ↔
        0 < kernelSum (fun i (x : U) => x.val i = 0))) ∧
    (∀ (p n : ℕ) [hp : Fact p.Prime] (h : Fin n → ℕ)
      (Y : AddSubgroup (∀ i, ZMod (p ^ h i))),
      (∀ i c, ∃ x ∈ Y, x i = c) →
      ((∃ x ∈ Y, ∀ i, 0 < (x i).val ∧ (x i).val < p ^ h i ∧ Nat.Coprime (x i).val p) ↔
        0 < kernelSum (fun i (x : Y) => p ∣ (x.val i).val))) := by
  sorry

end OMA.S_mo_438560_c2
