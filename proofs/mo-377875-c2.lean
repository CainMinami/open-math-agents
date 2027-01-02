import OMAStatements.S_mo_377875_c2
import Mathlib

namespace OMAProofO377875

theorem count (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (MulAction.orbitRel.Quotient Fˣ (Fin n → F)) : ℤ) * ((Fintype.card F : ℤ) - 1) =
        (Fintype.card F : ℤ) ^ n + Fintype.card F - 2 := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Fˣ (Fin n → F)
  have hfix : ∀ g : Fˣ, g ≠ 1 →
      Fintype.card (MulAction.fixedBy (Fin n → F) g) = 1 := by
    intro g hg
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp [MulAction.mem_fixedBy]⟩, ?_⟩
    rintro ⟨v, hv⟩
    ext i
    simp only [MulAction.mem_fixedBy] at hv
    have h1 : (g : F) * v i = v i := by
      have := congrFun hv i
      simpa [Units.smul_def] using this
    have h2 : ((g : F) - 1) * v i = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    have h3 : (g : F) - 1 ≠ 0 := by
      intro h
      apply hg
      ext
      simpa [sub_eq_zero] using h
    simpa using (mul_eq_zero.mp h2).resolve_left h3
  have h1 : Fintype.card (MulAction.fixedBy (Fin n → F) (1 : Fˣ)) = Fintype.card F ^ n := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => by simp)),
      Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fˣ)), h1] at hB
  rw [Finset.sum_congr rfl (fun g hg => hfix g (Finset.ne_of_mem_erase hg))] at hB
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_units] at hB
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [Nat.card_eq_fintype_card]
  have : ((Fintype.card F ^ n + (Fintype.card F - 1 - 1) : ℕ) : ℤ) =
      ((Fintype.card (MulAction.orbitRel.Quotient Fˣ (Fin n → F)) * (Fintype.card F - 1) : ℕ) : ℤ) := by
    rw [hB]
  push_cast [Nat.sub_sub, show 1 + 1 ≤ Fintype.card F from hq, show 1 ≤ Fintype.card F by omega] at this
  linarith

end OMAProofO377875

theorem OMA.solution : type_of% @OMA.S_mo_377875_c2.main := by
  intro F _ _ n
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨OMAProofO377875.count F n, ?_, ?_⟩
  · have h := OMAProofO377875.count F 2
    have hq' : ((Fintype.card F : ℤ) - 1) ≠ 0 := by
      have : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
      linarith
    have : (Nat.card (OMA.S_mo_377875_c2.ScalingOrbits F 2) : ℤ) = Fintype.card F + 2 := by
      apply mul_right_cancel₀ hq'
      rw [h]; ring
    exact_mod_cast this
  · intro h3 heq
    have h := OMAProofO377875.count F n
    have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by
      have : (3 : ℚ) ≤ Fintype.card F := by exact_mod_cast h3
      linarith
    have h' : (Nat.card (OMA.S_mo_377875_c2.ScalingOrbits F n) : ℚ) * ((Fintype.card F : ℚ) - 1) =
        (Fintype.card F : ℚ) ^ n + Fintype.card F - 2 := by exact_mod_cast h
    rw [heq, div_mul_cancel₀ _ hq1] at h'
    have : (3 : ℚ) ≤ Fintype.card F := by exact_mod_cast h3
    linarith
