import OMAStatements.S_mo_346910_c2

open OMA.S_mo_346910_c2 Multiplicative

theorem OMA.solution : type_of% @OMA.S_mo_346910_c2.main := by
  intro n r D A _ _ j hj G _ _ ρ χ h
  let K : AddSubgroup (Lattice n) := {
    carrier := {m | ∀ g, χ g (ofAdd m) = 1}
    zero_mem' := by intro g; exact map_one (χ g)
    add_mem' := by
      intro a b ha hb g
      rw [ofAdd_add, map_mul, ha g, hb g, one_mul]
    neg_mem' := by
      intro a ha g
      rw [ofAdd_neg, map_inv, ha g, inv_one] }
  refine ⟨K, ?_, hj.1.comp Subtype.val_injective, ?_⟩
  · intro m g
    rw [ofAdd_nsmul, map_pow, ← MonoidHom.pow_apply, ← map_pow,
      pow_card_eq_one, map_one]
    rfl
  intro p
  constructor
  · rintro ⟨a, rfl⟩ m hm
    change (j a.val).coeff m ≠ 0 at hm
    refine ⟨?_, ((hj.2 _).mp ⟨a.val, rfl⟩ m hm).2⟩
    intro g
    have e := h g a.val m
    rw [show ρ g a.val = a.val from a.property g] at e
    apply Units.ext
    exact mul_right_cancel₀ hm (e.symm.trans (one_mul _).symm)
  · intro hp
    obtain ⟨a, rfl⟩ := (hj.2 p).mpr fun m hm => ⟨trivial, (hp m hm).2⟩
    refine ⟨⟨a, ?_⟩, rfl⟩
    intro g
    apply hj.1
    apply AddMonoidAlgebra.coeff_injective
    ext m
    rw [h]
    by_cases hm : (j a).coeff m = 0
    · rw [hm, mul_zero]
    · rw [show χ g (ofAdd m) = 1 from (hp m hm).1 g, Units.val_one, one_mul]
