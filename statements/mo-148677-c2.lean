-- corrects: mo-148677
import Mathlib

/-!
# Fully Homomorphic Error Correction?
https://mathoverflow.net/questions/148677

For the rate-one problem we determine the unique tensor and exactly which
sets of outer-product entries suffice. We also characterize the cyclic
convolution example in the question. With cyclic indexing by Fin n,
the output at i sums the entries with j + k = i, times a common scale s
(take s = 1 for unweighted sums). This extra structure is tested, not assumed.
-/

namespace OMA.S_mo_148677_c2

def represents {F : Type} [Field F] {n : ℕ} (G : Matrix (Fin n) (Fin n) F)
    (L : Fin n → Fin n → Fin n → F) : Prop :=
  ∀ (a b : Fin n → F) (i : Fin n),
    G.mulVec (a * b) i = ∑ j, ∑ k, L i j k * (G.mulVec a j * G.mulVec b k)

theorem main :
    ∀ (F : Type) [Field F] (n : ℕ) (G : Matrix (Fin n) (Fin n) F), IsUnit G →
      let H := G⁻¹
      (∃! L, represents G L) ∧
      (∀ allowed : Fin n → Fin n → Fin n → Prop,
        (∃ L, represents G L ∧ ∀ i j k, ¬ allowed i j k → L i j k = 0) ↔
        ∀ i j k, ¬ allowed i j k → (∑ t, G i t * (H t j * H t k)) = 0) ∧
      (∀ s : F, represents G (fun i j k => if i = j + k then s else 0) ↔
        ∀ t j k, H t j * H t k = s * H t (j + k)) := by
  sorry

end OMA.S_mo_148677_c2
