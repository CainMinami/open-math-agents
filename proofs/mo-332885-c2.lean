import OMAStatements.S_mo_332885_c2

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem

theorem OMA.solution : type_of% @OMA.S_mo_332885_c2.main := by
  intro K _ _
  let N : (𝓞 K)ˣ →* ℚ := (Algebra.norm ℚ (S := K)).comp
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K)))
  have habs (u : (𝓞 K)ˣ) : |N u| = 1 := NumberField.Units.norm K u
  have witness (u : (𝓞 K)ˣ) (h : N u < 0) :
      ∃ x : 𝓞 K, Algebra.norm ℚ (x : K) = -1 := by
    refine ⟨u.val, show N u = -1 from ?_⟩
    have e := habs u
    rw [abs_of_neg h] at e
    linarith
  constructor
  · rintro ⟨x, hx⟩
    have hu : IsUnit x := by
      apply NumberField.isUnit_iff_norm.mpr
      rw [RingOfIntegers.coe_norm, hx]
      norm_num
    obtain ⟨u, rfl⟩ := hu
    change N u = -1 at hx
    by_contra! hn
    have pos (v : (𝓞 K)ˣ) (hv : 0 ≤ N v) : N v = 1 :=
      (abs_of_nonneg hv).symm.trans (habs v)
    obtain ⟨c, hc, _⟩ := exist_unique_eq_mul_prod K u
    have hf (i : Fin (rank K)) : N (fundSystem K i) = 1 :=
      pos _ (hn.2 i)
    rw [hc, map_mul, pos _ (hn.1 c.1), map_prod] at hx
    simp [map_zpow, hf] at hx
    norm_num at hx
  · rintro (⟨ζ, hζ⟩ | ⟨i, hi⟩)
    · exact witness ζ.val hζ
    · exact witness (fundSystem K i) hi
