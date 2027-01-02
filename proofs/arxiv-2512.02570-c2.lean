import OMAStatements.S_arxiv_2512_02570_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570_c2.main := by
  intro p hp m₁ m₂ n₁ n₂
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hiff : (∃ u₁ u₂ : ℤ,
      (m₁, m₂) = (n₁, n₂) + u₁ • ((-1, p) : ℤ × ℤ) + u₂ • ((1, -1) : ℤ × ℤ)) ↔
        (p - 1) ∣ ((m₁ + m₂) - (n₁ + n₂)) := by
    constructor
    · rintro ⟨u₁, u₂, h⟩
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at h
      refine ⟨u₁, ?_⟩
      linarith [h.1, h.2]
    · rintro ⟨u₁, hu₁⟩
      refine ⟨u₁, (m₁ - n₁) + u₁, ?_⟩
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> linarith
  refine ⟨hiff, ?_⟩
  rintro ⟨u₁, hu₁⟩
  refine ⟨(u₁, (m₁ - n₁) + u₁), ?_, ?_⟩
  · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> linarith
  · rintro ⟨v₁, v₂⟩ hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hv
    have hmul : (p - 1) * v₁ = (p - 1) * u₁ := by linarith [hv.1, hv.2, hu₁]
    have hv1 : v₁ = u₁ := mul_left_cancel₀ hp1 hmul
    have hv2 : v₂ = (m₁ - n₁) + u₁ := by linarith [hv.1, hv1]
    exact Prod.ext hv1 hv2
