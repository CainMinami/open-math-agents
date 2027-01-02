import OMAStatements.S_mo_479255_c2

namespace OMA.P_mo_479255_c2

open Finset OMA.S_mo_479255_c2

private lemma even_card_univ {p : ℕ} (arity : Fin p → ℕ) (heven : ∀ k, Even (arity k)) :
    Even (Finset.univ : Finset (HalfEdge arity)).card := by
  rw [Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ s : Finset (Fin p), Even (∑ k ∈ s, arity k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (heven a).add ih
  exact hsum Finset.univ

end OMA.P_mo_479255_c2

theorem OMA.solution : type_of% @OMA.S_mo_479255_c2.main := by
  intro p arity external heven hodd
  rintro ⟨edges, hfst, hsnd, hdisj, hunion⟩
  have hcard_even : Even (Finset.univ \ external).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hfst, Finset.card_image_of_injOn hsnd]
    exact ⟨edges.card, rfl⟩
  have htotal : (Finset.univ \ external).card + external.card =
      (Finset.univ : Finset (OMA.S_mo_479255_c2.HalfEdge arity)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ external)
  have huniv_even := OMA.P_mo_479255_c2.even_card_univ arity heven
  obtain ⟨a, ha⟩ := hcard_even
  obtain ⟨b, hb⟩ := hodd
  obtain ⟨c, hc⟩ := huniv_even
  omega
