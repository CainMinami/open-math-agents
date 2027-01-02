import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1
import Mathlib

/-! Isomorphism invariance of the canonical graph hash in the R(3, 8) reduction. -/
-- Credit: @Ocin12345

open SimpleGraph Finset
open scoped Classical

private lemma cn_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (a b : Fin 27) :
    (univ.filter fun w => G.Adj a w ∧ G.Adj b w).card =
      (univ.filter fun w => J.Adj (e a) w ∧ J.Adj (e b) w).card :=
  card_equiv e.toEquiv (by simp [e.map_adj_iff])

private lemma sum_nonadj_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27)
    (f₁ f₂ : Fin 27 → ℕ) (hf : ∀ u, f₁ u = f₂ (e u)) :
    (∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), f₁ u) =
      ∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u), f₂ u :=
  sum_equiv e.toEquiv (by simp [e.map_adj_iff]) fun u _ => hf u

private lemma sum_adj_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27)
    (f₁ f₂ : Fin 27 → ℕ) (hf : ∀ u, f₁ u = f₂ (e u)) :
    (∑ u ∈ univ.filter (fun u => G.Adj v u), f₁ u) =
      ∑ u ∈ univ.filter (fun u => J.Adj (e v) u), f₂ u :=
  sum_equiv e.toEquiv (by simp [e.map_adj_iff]) fun u _ => hf u

private lemma inner_iso {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (u : Fin 27) :
    (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
        2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) =
      ∑ t ∈ univ.filter (fun t => t ≠ e u ∧ ¬ J.Adj (e u) t),
        2 ^ (5 * (univ.filter fun w => J.Adj (e u) w ∧ J.Adj t w).card) :=
  sum_nonadj_iso e u _ _ fun t => by rw [cn_iso e u t]

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 := by
  rintro F rfl G J ⟨e⟩
  refine Fintype.sum_equiv e.toEquiv _ _ fun v => ?_
  dsimp only [RelIso.coe_fn_toEquiv]
  congr 1
  · congr 1
    · congr 1
      exact sum_nonadj_iso e v _ _ fun u => by rw [cn_iso e v u]
    · congr 1
      exact sum_adj_iso e v _ _ fun u => congrArg (· ^ 2) (inner_iso e u)
  · congr 1
    refine sum_nonadj_iso e v _ _ fun u => ?_
    rw [inner_iso e u, cn_iso e v u]
