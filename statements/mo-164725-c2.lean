-- corrects: mo-164725
import Mathlib

namespace OMA.S_mo_164725_c2

open Finset

/-! 对每个 n，给出限制乘积集的显式界，并刻画其全部可取基数。
因此最优上下界均与无三项等差数列的自然数集合的限制和集完全相同。 -/

open Classical in
noncomputable def products {K : Type} [Field K] (F : Finset (Polynomial K)) :
    Finset (Polynomial K) :=
  F.offDiag.image fun p => p.1 * p.2

def sums (A : Finset ℕ) : Finset ℕ :=
  A.offDiag.image fun p => p.1 + p.2

theorem main :
    ∀ (K : Type) [Field K] (n m : ℕ),
      ((∃ F : Finset (Polynomial K), F.card = n ∧ (∀ f ∈ F, f.Monic) ∧
          (∀ f ∈ F, f ^ 2 ∉ products F) ∧ (products F).card = m) ↔
        (∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, a + a ∉ sums A) ∧
          (sums A).card = m)) ∧
      (∀ F : Finset (Polynomial K), F.card = n → (∀ f ∈ F, f.Monic) →
        (∀ f ∈ F, f ^ 2 ∉ products F) →
        2 * n - 3 ≤ (products F).card ∧ (products F).card ≤ n.choose 2) := by sorry

end OMA.S_mo_164725_c2
