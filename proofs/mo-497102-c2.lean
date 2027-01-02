import OMAStatements.S_mo_497102_c2
import Mathlib

open CategoryTheory OMA.S_mo_497102_c2

theorem OMA.solution : type_of% @OMA.S_mo_497102_c2.main := by
  intro k _ _ M
  constructor
  · intro hM
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
    have hne : ¬ Subsingleton (Abelian.Ext M (regularModule k) 0) := by
      intro hs
      have hs' : Subsingleton (M ⟶ regularModule k) :=
        (Abelian.Ext.homEquiv₀ (X := M) (Y := regularModule k)).symm.injective.subsingleton
      have h0 : (ModuleCat.ofHom φ : M ⟶ regularModule k) = 0 := @Subsingleton.elim _ hs' _ _
      apply hφ
      have := congrArg (fun f : M ⟶ regularModule k => f.hom v) h0
      exact this
    refine le_antisymm ?_ (zero_le)
    apply sInf_le
    exact ⟨0, rfl, hne⟩
  · intro hM
    have hz : Limits.IsZero M := ModuleCat.isZero_of_subsingleton M
    unfold OMA.S_mo_497102_c2.grade
    rw [sInf_eq_top]
    rintro n ⟨i, -, hi⟩
    exfalso
    apply hi
    refine ⟨fun a b => ?_⟩
    have key : ∀ c : Abelian.Ext M (regularModule k) i, c = 0 := by
      intro c
      rw [← Abelian.Ext.mk₀_id_comp c, hz.eq_of_src (𝟙 M) 0, Abelian.Ext.mk₀_zero,
        Abelian.Ext.zero_comp]
    rw [key a, key b]
