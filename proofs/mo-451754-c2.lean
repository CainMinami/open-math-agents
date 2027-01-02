import OMAStatements.S_mo_451754_c2
open OMA.S_mo_451754_c2

theorem OMA.solution : type_of% @OMA.S_mo_451754_c2.main := by
  intro p hp K hK hzero hA hF ρ k hρ hpur α c hc _hZ
  constructor
  · intro hm
    let τ : G →* GLtwo K := {
      toFun := twist ρ c
      map_one' := by simp [twist]
      map_mul' := hm }
    refine ⟨τ, (hc.inv.mul hρ).mul hc, fun _ => rfl, ?_⟩
    obtain ⟨S, hS⟩ := hpur
    refine ⟨S, ?_⟩
    intro l hl hgood r
    obtain ⟨hi, hf⟩ := hS l hgood r
    constructor
    · intro g hg
      change twist ρ c g = 1
      simp [twist, hi g hg]
    · intro g hg
      have he : (τ g).val.charpoly = (ρ g).val.charpoly := by
        change (twist ρ c g).val.charpoly = _
        have conjPoly (C : GLtwo K) :
            (C⁻¹ * ρ g * C).val.charpoly = (ρ g).val.charpoly := by
          simp
        exact conjPoly (Matrix.SpecialLinearGroup.toGL (c g))
      unfold Weil
      rw [he]
      exact hf g hg
  · rintro ⟨τ, _, ht, _⟩ g h
    rw [← ht, ← ht, ← ht, map_mul]
