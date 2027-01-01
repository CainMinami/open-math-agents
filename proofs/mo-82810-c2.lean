import OMAStatements.S_mo_82810_c2
import Mathlib

namespace LieProdW3b

variable {R L₁ L₂ : Type} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- First projection of a Lie ideal of a product, as a Lie ideal. -/
def proj1 (J : LieIdeal R (L₁ × L₂)) : LieIdeal R L₁ where
  carrier := {a | ∃ b, (a, b) ∈ J}
  add_mem' := by
    rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨b + b', by simpa using J.add_mem hb hb'⟩
  zero_mem' := ⟨0, J.zero_mem⟩
  smul_mem' := by
    rintro c a ⟨b, hb⟩
    exact ⟨c • b, by simpa using J.smul_mem c hb⟩
  lie_mem := by
    rintro y a ⟨b, hb⟩
    refine ⟨0, ?_⟩
    have := J.lie_mem (x := ((y, 0) : L₁ × L₂)) hb
    simpa [LieAlgebra.Prod.bracket_apply] using this

def proj2 (J : LieIdeal R (L₁ × L₂)) : LieIdeal R L₂ where
  carrier := {b | ∃ a, (a, b) ∈ J}
  add_mem' := by
    rintro b b' ⟨a, ha⟩ ⟨a', ha'⟩
    exact ⟨a + a', by simpa using J.add_mem ha ha'⟩
  zero_mem' := ⟨0, J.zero_mem⟩
  smul_mem' := by
    rintro c b ⟨a, ha⟩
    exact ⟨c • a, by simpa using J.smul_mem c ha⟩
  lie_mem := by
    rintro y b ⟨a, ha⟩
    refine ⟨0, ?_⟩
    have := J.lie_mem (x := ((0, y) : L₁ × L₂)) ha
    simpa [LieAlgebra.Prod.bracket_apply] using this

theorem fst_mem (J : LieIdeal R (L₁ × L₂)) (h1 : LieAlgebra.derivedSeries R L₁ 1 = ⊤)
    (hp : proj1 J = ⊤) (a : L₁) : ((a, 0) : L₁ × L₂) ∈ J := by
  have hle : ⁅(⊤ : LieIdeal R L₁), (⊤ : LieIdeal R L₁)⁆ ≤ LieIdeal.comap (LieHom.inl R L₁ L₂) J := by
    rw [LieSubmodule.lie_le_iff]
    intro y _ m hm
    rw [← hp] at hm
    obtain ⟨b, hb⟩ := hm
    rw [LieIdeal.mem_comap]
    have := J.lie_mem (x := ((y, 0) : L₁ × L₂)) hb
    simpa [LieAlgebra.Prod.bracket_apply] using this
  have ha : a ∈ ⁅(⊤ : LieIdeal R L₁), (⊤ : LieIdeal R L₁)⁆ := by
    have : a ∈ LieAlgebra.derivedSeries R L₁ 1 := h1 ▸ LieSubmodule.mem_top a
    simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] using this
  have := hle ha
  rw [LieIdeal.mem_comap] at this
  simpa using this

theorem snd_mem (J : LieIdeal R (L₁ × L₂)) (h2 : LieAlgebra.derivedSeries R L₂ 1 = ⊤)
    (hp : proj2 J = ⊤) (b : L₂) : ((0, b) : L₁ × L₂) ∈ J := by
  have hle : ⁅(⊤ : LieIdeal R L₂), (⊤ : LieIdeal R L₂)⁆ ≤ LieIdeal.comap (LieHom.inr R L₁ L₂) J := by
    rw [LieSubmodule.lie_le_iff]
    intro y _ m hm
    rw [← hp] at hm
    obtain ⟨a, ha⟩ := hm
    rw [LieIdeal.mem_comap]
    have := J.lie_mem (x := ((0, y) : L₁ × L₂)) ha
    simpa [LieAlgebra.Prod.bracket_apply] using this
  have hb : b ∈ ⁅(⊤ : LieIdeal R L₂), (⊤ : LieIdeal R L₂)⁆ := by
    have : b ∈ LieAlgebra.derivedSeries R L₂ 1 := h2 ▸ LieSubmodule.mem_top b
    simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] using this
  have := hle hb
  rw [LieIdeal.mem_comap] at this
  simpa using this

end LieProdW3b

theorem OMA.solution : type_of% @OMA.S_mo_82810_c2.main := by
  intro R L₁ L₂ _ _ _ _ _ x₁ x₂ h1 h2 g1 g2
  set J := LieSubmodule.lieSpan R (L₁ × L₂) ({(x₁, x₂)} : Set (L₁ × L₂))
  have hx : ((x₁, x₂) : L₁ × L₂) ∈ J := LieSubmodule.subset_lieSpan rfl
  have p1 : LieProdW3b.proj1 J = ⊤ := by
    rw [eq_top_iff, ← g1, LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact ⟨x₂, hx⟩
  have p2 : LieProdW3b.proj2 J = ⊤ := by
    rw [eq_top_iff, ← g2, LieSubmodule.lieSpan_le]
    rintro _ rfl
    exact ⟨x₁, hx⟩
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have := J.add_mem (LieProdW3b.fst_mem J h1 p1 a) (LieProdW3b.snd_mem J h2 p2 b)
  simpa using this
