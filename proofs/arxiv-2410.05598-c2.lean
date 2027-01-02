import OMAStatements.S_arxiv_2410_05598_c2
import Mathlib

/-!
Proof for `arxiv-2410.05598-c2`: the fundamental theorem of symmetric polynomials (Mathlib's
`esymmAlgHom`), `e_n = 0` in fewer than `n` variables, and Vieta's formula.
-/

namespace Arxiv241005598C2

open MvPolynomial OMA.S_arxiv_2410_05598_c2

lemma split_eq (n m : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    split n m p = (esymmAlgHom (Fin m) ℤ n p).val := by
  rw [esymmAlgHom_apply]; rfl

lemma esymm_big (m k : ℕ) (h : m < k) : esymm (Fin m) ℤ k = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]

end Arxiv241005598C2

open Arxiv241005598C2 MvPolynomial OMA.S_arxiv_2410_05598_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598_c2.main := by
  intro n
  refine ⟨fun m => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h0 : split n m (X ⟨n - 1, by omega⟩) = split n m 0 := by
      rw [map_zero, split, aeval_X]
      exact esymm_big m _ (by simp; omega)
    exact X_ne_zero _ (h h0)
  · intro p q hpq
    rw [split_eq, split_eq] at hpq
    exact esymmAlgHom_injective ℤ (by simpa using h) (Subtype.ext hpq)
  · ext p
    constructor
    · rintro ⟨q, rfl⟩
      rw [split_eq]
      exact (esymmAlgHom (Fin n) ℤ n q).2
    · intro hp
      obtain ⟨q, hq⟩ := esymmAlgHom_surjective ℤ (σ := Fin n) (n := n) (by simp) ⟨p, hp⟩
      exact ⟨q, by rw [split_eq, hq]⟩
  · have := MvPolynomial.prod_C_add_X_eq_sum_esymm ℤ (Fin n)
    simpa using this
