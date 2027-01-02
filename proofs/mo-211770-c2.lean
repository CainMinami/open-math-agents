import OMAStatements.S_mo_211770_c2

namespace OMA.S_mo_211770_c2

open scoped unitInterval

private lemma lift_of_free
    (G X : Type) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [AddAction G X] [ContinuousVAdd G X]
    (htrans : ∀ x y : X, ∃ g : G, g +ᵥ x = y)
    (hfree : ∀ g h : G, ∀ x : X, g +ᵥ x = h +ᵥ x → g = h)
    (x₀ : X) (Y : Type) [TopologicalSpace Y] (a : C(Y, G)) (H : C(Y × I, X))
    (h0 : ∀ y, a y +ᵥ x₀ = H (y, 0)) :
    ∃ L : C(Y × I, G), (∀ y, L (y, 0) = a y) ∧
      ∀ y t, L (y, t) +ᵥ x₀ = H (y, t) := by
  have hbij : Function.Bijective (fun g : G => g +ᵥ x₀) :=
    ⟨fun g h hgh => hfree g h x₀ hgh, fun x => htrans x₀ x⟩
  let e : G ≃ X := Equiv.ofBijective (fun g : G => g +ᵥ x₀) hbij
  have hcont : Continuous e := continuous_id.vadd continuous_const
  let he : G ≃ₜ X := hcont.homeoOfEquivCompactToT2
  refine ⟨⟨fun p => he.symm (H p), he.symm.continuous.comp H.continuous⟩, ?_, ?_⟩
  · intro y
    change he.symm (H (y, 0)) = a y
    rw [← h0 y]
    exact he.symm_apply_apply (a y)
  · intro y t
    change he (he.symm (H (y, t))) = H (y, t)
    exact he.apply_symm_apply (H (y, t))

private lemma lift_of_comm_effective
    (G X : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [AddAction G X] [ContinuousVAdd G X]
    (htrans : ∀ x y : X, ∃ g : G, g +ᵥ x = y)
    (heff : ∀ g h : G, (∀ x : X, g +ᵥ x = h +ᵥ x) → g = h)
    (x₀ : X) (Y : Type) [TopologicalSpace Y] (a : C(Y, G)) (H : C(Y × I, X))
    (h0 : ∀ y, a y +ᵥ x₀ = H (y, 0)) :
    ∃ L : C(Y × I, G), (∀ y, L (y, 0) = a y) ∧
      ∀ y t, L (y, t) +ᵥ x₀ = H (y, t) := by
  refine lift_of_free G X htrans ?_ x₀ Y a H h0
  intro g h x hgx
  apply heff g h
  intro y
  obtain ⟨k, rfl⟩ := htrans x y
  rw [← add_vadd, add_comm g k, add_vadd, hgx, ← add_vadd, add_comm k h, add_vadd]

end OMA.S_mo_211770_c2

theorem OMA.solution : type_of% @OMA.S_mo_211770_c2.main :=
  ⟨OMA.S_mo_211770_c2.lift_of_free, OMA.S_mo_211770_c2.lift_of_comm_effective⟩
