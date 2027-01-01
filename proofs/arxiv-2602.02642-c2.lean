import OMAStatements.S_arxiv_2602_02642_c2
import Mathlib

namespace Grid2602

open OMA.S_arxiv_2602_02642_c2

lemma marks : ∀ i : Fin 5, (1 : Equiv.Perm (Fin 5)) i ≠ (finRotate 5 ^ 2) i := by
  decide

lemma cyc : ∀ k : Fin 5, 0 < k.val → ∀ i : Fin 5, ((finRotate 5 ^ 2) ^ k.val) i ≠ i := by
  decide

lemma top : alex4 1 (finRotate 5 ^ 2) (finRotate 5 ^ 2) = 4 := by
  decide +kernel

lemma unique : ∀ s : Equiv.Perm (Fin 5), s ≠ finRotate 5 ^ 2 →
    alex4 1 (finRotate 5 ^ 2) s < 4 := by
  decide +kernel

end Grid2602

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_02642_c2.main := by
  refine ⟨Grid2602.marks, fun k hk hk5 i => Grid2602.cyc ⟨k, hk5⟩ hk i, Grid2602.top, ?_⟩
  intro s hs
  rw [Grid2602.top]
  exact Grid2602.unique s hs
