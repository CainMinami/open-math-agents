import OMAStatements.S_mo_289888_c2

open OMA.S_mo_289888_c2

theorem OMA.solution : type_of% @OMA.S_mo_289888_c2.main := by
  have general : ∀ (X E : Type) [Nonempty X] [AddCommGroup E] [Module ℝ E]
      (u : X → E) (g : X → E →ₗ[ℝ] ℝ) (D : X → X → ℝ),
      (Geometry u g D ↔ ∃ F : X → ℝ,
        (∀ p q, p ≠ q → F q + g q (u p - u q) < F p) ∧
        ∀ p q, D p q = F p - F q - g q (u p - u q)) ∧
      (Geometry u g D → ∀ p q r,
        (D q r + D p q = D p r ↔ pairing u g p q r = 0)) := by
    intro X E hX _ _ u g D
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨hd, law⟩
      obtain ⟨o⟩ := hX
      let F := fun x => D x o + g o (u x)
      have rep : ∀ p q, D p q = F p - F q - g q (u p - u q) := by
        intro p q
        have h := law p q o
        simp only [pairing, LinearMap.sub_apply, map_sub] at h
        simp only [F, map_sub]
        linarith
      refine ⟨F, ?_, rep⟩
      intro p q hp
      linarith [rep p q, hd.2 p q hp]
    · rintro ⟨F, hs, rep⟩
      refine ⟨⟨fun x => by simp [rep], ?_⟩, ?_⟩
      · intro p q hp
        rw [rep]
        linarith [hs p q hp]
      · intro p q r
        simp only [rep, pairing, LinearMap.sub_apply, map_sub]
        ring
    · intro h p q r
      rw [h.2 p q r]
      constructor <;> intro he <;> linarith
  refine ⟨general, ?_⟩
  let F := fun p : ℝ × ℝ => p.1 ^ 4 + p.2 ^ 2
  let g := fun p : ℝ × ℝ =>
    (4 * p.1 ^ 3) • LinearMap.fst ℝ ℝ ℝ + (2 * p.2) • LinearMap.snd ℝ ℝ ℝ
  let D := fun p q => F p - F q - g q (p - q)
  have geom : Geometry id g D := by
    apply (general _ _ id g D).1.mpr
    refine ⟨F, ?_, fun _ _ => rfl⟩
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simp [F, g]
    by_cases hx : x = a
    · subst x
      have hy : y ≠ b := by intro e; exact h (by rw [e])
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hy)]
    · have hp : 0 < (x+a)^2 + 2*a^2 := by
        by_cases ha : a = 0
        · subst a
          simpa using sq_pos_of_ne_zero hx
        · positivity
      linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) hp, sq_nonneg (y-b)]
  refine ⟨g, D, geom, ?_, ?_⟩
  · refine ⟨(1,0), (0,0), (0,1), ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [D, F, g, pairing]
  · refine ⟨(0,0), (1,0), (2,0), ?_, ?_, ?_⟩ <;> norm_num [D, F, g]
    have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
    have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 48 by norm_num)
    have ha : Real.sqrt 3 < 2 := by nlinarith
    have hb : Real.sqrt 17 < 9/2 := by nlinarith
    have hc : 13/2 < Real.sqrt 48 := by nlinarith [Real.sqrt_nonneg 48]
    linarith
