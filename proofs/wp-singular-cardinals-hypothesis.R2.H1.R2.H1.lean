import OMAReductions.R_wp_singular_cardinals_hypothesis_R2_H1_R2

open Cardinal Ordinal Set Order

private lemma card_Iio_le {c : Cardinal.{0}} (α : (succ c).ord.ToType) :
    #(Set.Iio α) ≤ c := by
  have hcard : #((succ c).ord.ToType) = succ c := Cardinal.mk_ord_toType (succ c)
  have hlt : #(Set.Iio α) < succ c :=
    (Cardinal.mk_Iio_lt α (by rw [hcard]; exact (Ordinal.type_toType _).symm)).trans_eq hcard
  exact Order.lt_succ_iff.mp hlt

private lemma card_Iic_le {c : Cardinal.{0}} (hc : ℵ₀ ≤ c) (α : (succ c).ord.ToType) :
    #(Set.Iic α) ≤ c := by
  have hsub : Set.Iic α = insert α (Set.Iio α) := by
    ext x
    simp [le_iff_eq_or_lt]
  rw [hsub]
  calc
    #(insert α (Set.Iio α) : Set (succ c).ord.ToType)
        ≤ #(Set.Iio α) + 1 := Cardinal.mk_insert_le
    _ ≤ c + 1 := add_le_add (card_Iio_le α) le_rfl
    _ = c := Cardinal.add_one_eq hc

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R2.H1 := by
  classical
  intro P _ c hc hcof
  let I := (succ c).ord.ToType
  have hI : #I = succ c := Cardinal.mk_ord_toType (succ c)
  obtain ⟨S, hS_cof, hS_card⟩ := Order.exists_cof_eq P
  obtain ⟨e⟩ := Cardinal.eq.mp (show #I = #S from hI.trans (hS_card.trans hcof).symm)
  let g : I → P := fun i => (e i).1
  have hdiag : ∀ α : I, ∃ x : P, ∀ β < α, ¬ (x ≤ g β) := by
    intro α
    by_contra! h
    have hcof' : IsCofinal (g '' Set.Iio α) := by
      intro x
      obtain ⟨β, hβ, hx⟩ := h x
      exact ⟨g β, ⟨β, hβ, rfl⟩, hx⟩
    have hle : Order.cof P ≤ c :=
      (Order.cof_le hcof').trans (Cardinal.mk_image_le.trans (card_Iio_le α))
    rw [hcof] at hle
    exact (Order.lt_succ c).not_ge hle
  choose f hf using hdiag
  refine ⟨f, fun p => ?_⟩
  obtain ⟨q, hq, hpq⟩ := hS_cof p
  obtain ⟨β₀, hβ₀⟩ := e.surjective ⟨q, hq⟩
  have hpg : p ≤ g β₀ := by
    show p ≤ (e β₀).1
    rw [hβ₀]
    exact hpq
  have hsub : {i : I | f i ≤ p} ⊆ Set.Iic β₀ := by
    intro i hi
    exact le_of_not_gt fun hlt => hf i β₀ hlt (le_trans hi hpg)
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (card_Iic_le hc β₀)
