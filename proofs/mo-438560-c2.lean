import OMAStatements.S_mo_438560_c2

open Finset OMA.S_mo_438560_c2

private theorem avoidance {n : ℕ} {G : Type} [Finite G] (K : Fin n → G → Prop) :
    (∃ x : G, ∀ i, ¬ K i x) ↔ 0 < kernelSum K := by
  classical
  let := Fintype.ofFinite G
  have count : kernelSum K = ∑ x : G, if ∀ i, ¬ K i x then (1 : ℤ) else 0 := by
    have point (x : G) :
        (if ∀ i, ¬ K i x then (1 : ℤ) else 0) =
        ∑ s ∈ (univ : Finset (Fin n)).powerset,
          (-1 : ℤ) ^ s.card * (if ∀ i ∈ s, K i x then 1 else 0) := by
      calc
        _ = ∏ i : Fin n, (if ¬ K i x then (1 : ℤ) else 0) := by
          rw [prod_boole]
          simp
        _ = ∏ i : Fin n, ((if K i x then (-1 : ℤ) else 0) + 1) := by
          apply prod_congr rfl
          intro i _
          by_cases hi : K i x <;> simp [hi]
        _ = _ := by
          rw [prod_add]
          apply sum_congr rfl
          intro s _
          rw [prod_ite_zero, prod_const, prod_const_one, mul_one]
          split <;> simp
    simp_rw [point]
    rw [sum_comm]
    unfold kernelSum
    apply sum_congr rfl
    intro s _
    rw [← mul_sum, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [count, sum_boole, Int.natCast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

theorem OMA.solution : type_of% @OMA.S_mo_438560_c2.main := by
  constructor
  · intro p n hp U _
    rw [← avoidance]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x.val, x.property, h⟩⟩
  · intro p n hp h Y _
    rw [← avoidance]
    constructor
    · rintro ⟨x, hx, hgood⟩
      exact ⟨⟨x, hx⟩, fun i => hp.out.coprime_iff_not_dvd.mp (hgood i).2.2.symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.property, fun i => ⟨?_, ZMod.val_lt _, ?_⟩⟩
      · exact Nat.pos_of_ne_zero (fun e => hx i (e.symm ▸ dvd_zero p))
      · exact (hp.out.coprime_iff_not_dvd.mpr (hx i)).symm
