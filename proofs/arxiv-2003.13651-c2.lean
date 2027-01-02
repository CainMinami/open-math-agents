import OMAStatements.S_arxiv_2003_13651_c2
import Mathlib

namespace W03f

open OMA.S_arxiv_2003_13651_c2

lemma lift_update {W D C : Type} {S : ℕ → Type} (M : Model W D C S) {w v : W}
    (hwv : M.access w v) (g : ℕ → M.dom w) (x : ℕ) (d : M.dom w) :
    (fun y => (⟨(Function.update g x d y : D), M.included hwv (Function.update g x d y).2⟩ :
        M.dom v)) =
      Function.update (fun y => (⟨(g y : D), M.included hwv (g y).2⟩ : M.dom v)) x
        ⟨(d : D), M.included hwv d.2⟩ := by
  funext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [Function.update_of_ne hy]

end W03f

open OMA.S_arxiv_2003_13651_c2 W03f in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651_c2.main := by
  intro W D C S M φ ψ x
  refine ⟨?_, ?_, ?_⟩
  · intro w g hg
    simp only [Model.holds] at hg ⊢
    obtain ⟨v, hwv, u, hvu, hu⟩ := hg
    exact ⟨u, M.transitive hwv hvu, hu⟩
  · intro w g hg
    simp only [Model.holds] at hg ⊢
    obtain ⟨v, hwv, hv⟩ := hg
    intro d
    refine ⟨v, hwv, ?_⟩
    rw [lift_update M hwv g x d]
    exact hv _
  · intro himp w g hg
    simp only [Model.holds] at hg ⊢
    obtain ⟨v, hwv, hv⟩ := hg
    exact ⟨v, hwv, himp v _ hv⟩
