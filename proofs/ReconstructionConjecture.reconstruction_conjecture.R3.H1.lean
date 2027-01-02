import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R3

/-
Proof of `ReconstructionConjecture.reconstruction_conjecture.R3.H1`:
Bondy–Hemminger no-consecutive-degrees reconstructibility.

Given two graphs `G, H : SimpleGraph (Fin n)` (`4 ≤ n`) with matched decks
`G - v ≃g H - v`, identical vertex degrees `G.degree v = H.degree v`, and no two
vertices of consecutive degree (`G.degree u + 1 ≠ G.degree w`), fix any vertex
`v : Fin n` and an isomorphism `f : G.induce {v}ᶜ ≃g H.induce {v}ᶜ`. Extending `f`
by `v ↦ v` gives a bijection `g : Fin n ≃ Fin n`. For every `u ≠ v` with `w = g u`,
`(G - v).degree u = (H - v).degree w`, so the degree drops
`G.degree u - (G - v).degree u = 1_{G.Adj v u}` and
`H.degree w - (H - v).degree w = 1_{H.Adj v w}` must agree; otherwise
`G.degree u` and `H.degree w = G.degree w` would differ by `1`, contradicting
the no-consecutive-degrees hypothesis. Hence `g` is an isomorphism `G ≃g H`.

Reduction `ReconstructionConjecture.reconstruction_conjecture.R3` by `@para1lel`.
-/

namespace OMA.Proof_ReconstructionConjecture_reconstruction_conjecture_R3_H1

open SimpleGraph
open scoped Classical

private lemma iso_degree {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (v : A) :
    G.degree v = H.degree (f v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact f.map_rel_iff.mpr hx
  · intro x _ y _ hxy
    exact f.injective hxy
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_neighborFinset]
    have h1 : H.Adj (f v) (f (f.symm y)) := by simpa using hy
    exact f.map_rel_iff.mp h1

private lemma induce_compl_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (u : ({v}ᶜ : Set (Fin n))) :
    (G.induce {v}ᶜ).degree u + (if G.Adj v u.1 then 1 else 0) = G.degree u.1 := by
  have hcard : (G.induce {v}ᶜ).degree u = ((G.neighborFinset u.1).erase v).card := by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_erase, mem_neighborFinset]
      exact ⟨w.2, hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_erase, mem_neighborFinset] at hw
      refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw.2
  rw [hcard]
  by_cases hvu : G.Adj v u.1
  · have hvmem : v ∈ G.neighborFinset u.1 := (mem_neighborFinset G u.1 v).mpr hvu.symm
    rw [if_pos hvu]
    exact Finset.card_erase_add_one hvmem
  · have hvnot : v ∉ G.neighborFinset u.1 := fun h => hvu ((mem_neighborFinset G u.1 v).mp h).symm
    rw [if_neg hvu, add_zero, Finset.erase_eq_of_notMem hvnot]
    rfl

theorem H1proof : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R3.H1 := by
  intro n G H hn hdeck hdeg hgap
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨f⟩ := hdeck v
  let toFun : Fin n → Fin n := fun x =>
    if hx : x = v then v else (f ⟨x, hx⟩).1
  let invFun : Fin n → Fin n := fun y =>
    if hy : y = v then v else (f.symm ⟨y, hy⟩).1
  have hto_v : toFun v = v := dif_pos rfl
  have hto_ne : ∀ (x : Fin n) (hx : x ≠ v), toFun x = (f ⟨x, hx⟩).1 := fun x hx => dif_neg hx
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x = v
    · rw [dif_pos hx, dif_pos rfl, hx]
    · have hfx : (f ⟨x, hx⟩).1 ≠ v := (f ⟨x, hx⟩).2
      rw [dif_neg hx, dif_neg hfx]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro y
    dsimp only [toFun, invFun]
    by_cases hy : y = v
    · rw [dif_pos hy, dif_pos rfl, hy]
    · have hfy : (f.symm ⟨y, hy⟩).1 ≠ v := (f.symm ⟨y, hy⟩).2
      rw [dif_neg hy, dif_neg hfy]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)
  have hadj_v : ∀ (u : Fin n) (hu : u ≠ v), G.Adj v u ↔ H.Adj v (f ⟨u, hu⟩).1 := by
    intro u hu
    have hdeg_f : (G.induce {v}ᶜ).degree ⟨u, hu⟩ = (H.induce {v}ᶜ).degree (f ⟨u, hu⟩) :=
      iso_degree (G.induce {v}ᶜ) (H.induce {v}ᶜ) f ⟨u, hu⟩
    have hG := induce_compl_degree G v ⟨u, hu⟩
    have hH := induce_compl_degree H v (f ⟨u, hu⟩)
    rw [hdeg_f] at hG
    have hGH : G.degree (f ⟨u, hu⟩).1 = H.degree (f ⟨u, hu⟩).1 := by
      convert hdeg (f ⟨u, hu⟩).1
    have hgap1 : G.degree u + 1 ≠ G.degree (f ⟨u, hu⟩).1 := by
      convert hgap u (f ⟨u, hu⟩).1
    have hgap2 : G.degree (f ⟨u, hu⟩).1 + 1 ≠ G.degree u := by
      convert hgap (f ⟨u, hu⟩).1 u
    by_cases h1 : G.Adj v u <;> by_cases h2 : H.Adj v (f ⟨u, hu⟩).1
    · exact iff_of_true h1 h2
    · exfalso
      rw [if_pos h1] at hG
      rw [if_neg h2, add_zero] at hH
      exact hgap2 (by rw [hGH, ← hH, hG])
    · exfalso
      rw [if_neg h1, add_zero] at hG
      rw [if_pos h2] at hH
      exact hgap1 (by rw [hGH, ← hH, hG])
    · exact iff_of_false h1 h2
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩⟩
  intro x y
  change H.Adj (toFun x) (toFun y) ↔ G.Adj x y
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy
    rw [hto_v]
    exact iff_of_false (H.loopless.irrefl v) (G.loopless.irrefl v)
  · subst hx
    rw [hto_v, hto_ne y hy]
    exact (hadj_v y hy).symm
  · subst hy
    rw [hto_v, hto_ne x hx, H.adj_comm, G.adj_comm]
    exact (hadj_v x hx).symm
  · rw [hto_ne x hx, hto_ne y hy]
    exact f.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

end OMA.Proof_ReconstructionConjecture_reconstruction_conjecture_R3_H1

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R3.H1 :=
  OMA.Proof_ReconstructionConjecture_reconstruction_conjecture_R3_H1.H1proof
