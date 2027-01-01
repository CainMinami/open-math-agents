import OMAStatements.S_mo_186726_c2

open OMA.S_mo_186726_c2

namespace CubicExample

private def p : Cubic := ⟨1, 0, 0, 1, -1, -1, 1⟩

private theorem irr : irreducibleCubic p := by
  intro a b c d e h
  by_cases hd : d = 0
  · subst d
    by_cases he : e = 0
    · subst e
      by_cases ha : a = 0
      · subst a
        exact ⟨1, 0, 0, 1, 0, by simp, by norm_num [equation, quad, p]⟩
      · exact ⟨-c/a, 0, 1, 0, 0, by field_simp; ring, by norm_num [equation, quad, p]⟩
    · exact ⟨1, 0, 0, 1, -a/e, by field_simp; ring, by norm_num [equation, quad, p]⟩
  · exact ⟨0, 1, 0, -(b+e)/d, 1, by field_simp; ring, by norm_num [equation, quad, p]⟩

private theorem regular (x y z s t r : ℂ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hb : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) : nonRadial p x y z s t r := by
  by_contra h
  unfold nonRadial at h
  push Not at h
  obtain ⟨hx, hy, hz, hu, hv⟩ := h
  norm_num [p] at hx hy hz hu hv
  have h1 : x^2 = z^2 := by linear_combination hu
  have h2 : y^2 = z^2 := by linear_combination hv
  have nz : z ≠ 0 := by
    intro ez
    subst z
    simp at h1 h2
    simp [h1, h2] at hn
  have nx : x ≠ 0 := fun ex => pow_ne_zero 2 nz (h1.symm.trans (by simp [ex]))
  have ny : y ≠ 0 := fun ey => pow_ne_zero 2 nz (h2.symm.trans (by simp [ey]))
  have es : s = 0 := by simpa [nx] using hx
  have et : t = 0 := by simpa [ny] using hy
  subst s t
  have er : r = 0 := by simpa [nz] using hz
  simp [er] at hb

private theorem locus : singularLine p := by
  intro x y z s t _
  constructor
  · rintro ⟨_, h⟩
    by_contra hc
    push Not at hc
    apply h
    apply regular x y z s t 1 _ (Or.inl one_ne_zero)
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact Or.inr (Or.inr (hc hx hy))
      · exact Or.inr (Or.inl hy)
    · exact Or.inl hx
  · rintro ⟨rfl, rfl, rfl⟩
    simp [equation, quad, nonRadial]

end CubicExample

open CubicExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186726_c2.main) := by
  intro h
  have ho : orderTwo p := by
    intro s t hs
    simp [p]
    tauto
  have hr : resolvedTransverse p := by
    intro x y z s t r hn hb _
    exact Or.inl (regular x y z s t r hn hb)
  have bad := (h p irr locus ho).mpr hr 1 0 0 0 1 (by simp) (by simp) (by norm_num [quad, p])
  norm_num [p] at bad
