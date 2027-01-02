import OMAStatements.S_arxiv_2003_10911_c2
import Mathlib

namespace W03c

open OMA.S_arxiv_2003_10911_c2

lemma push {V : Type} [Fintype V] {n : ℕ} (A : V → V → ℝ) (σ : V → V → Equiv.Perm (Fin n))
    (F : V × Fin n → ℝ) : fibreSum (coverOp A σ F) = baseOp A (fibreSum F) := by
  funext u
  simp only [fibreSum, coverOp, baseOp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (σ u v) (fun j => F (v, j))

end W03c

open OMA.S_arxiv_2003_10911_c2 W03c in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911_c2.main := by
  intro V _ n A σ
  refine ⟨?_, ?_, fun F => push A σ F, ?_⟩
  · intro f c hf
    funext p
    have := congrFun hf p.1
    simp only [baseOp, Pi.smul_apply, smul_eq_mul] at this
    simp only [coverOp, Pi.smul_apply, smul_eq_mul]
    exact this
  · intro hn f g hfg
    funext u
    exact congrFun hfg (u, ⟨0, hn⟩)
  · intro F hF
    rw [push, hF]
    funext u
    simp [baseOp]
