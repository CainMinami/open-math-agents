import OMAStatements.S_mo_414413_c2

open OMA.S_mo_414413_c2

theorem OMA.solution : type_of% @OMA.S_mo_414413_c2.main := by
  intro G inst H K hH hK
  let covers := fun g : G => ∀ x : G, x ∈ H ∨ ∃ u ∈ K, ∃ v ∈ K, x = u * g * v
  have forward : (∀ g : G, g ∉ H → covers g) → TwoByBlockTransitive hK.le := by
    intro star a b c d
    induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
    induction c using QuotientGroup.induction_on with | _ c =>
    induction d using QuotientGroup.induction_on with | _ d =>
    intro hab hcd
    have hx : a⁻¹ * b ∉ H := fun e => hab (QuotientGroup.eq.mpr e)
    obtain e | ⟨u, hu, v, hv, e⟩ := star _ hx (c⁻¹ * d)
    · exact (hcd (QuotientGroup.eq.mpr e)).elim
    refine ⟨c * u * a⁻¹, Eq.symm (QuotientGroup.eq.mpr ?_), QuotientGroup.eq.mpr ?_⟩
    · change c⁻¹ * (c * u * a⁻¹ * a) ∈ K
      simpa [mul_assoc] using hu
    · change (c * u * a⁻¹ * b)⁻¹ * d ∈ K
      rw [show (c * u * a⁻¹ * b)⁻¹ * d = (u * (a⁻¹ * b))⁻¹ * (c⁻¹ * d) by group,
        e, inv_mul_cancel_left]
      exact hv
  have backward : TwoByBlockTransitive hK.le → ∀ g : G, g ∉ H → covers g := by
    intro trans g hg x
    by_cases h : x ∈ H
    · exact Or.inl h
    have distant (y : G) (hy : y ∉ H) :
        block hK.le (1 : G) ≠ block hK.le y := by
      change ((1 : G) : G ⧸ H) ≠ (y : G ⧸ H)
      simpa [QuotientGroup.eq] using hy
    obtain ⟨t, ht, he⟩ := trans _ _ _ _ (distant g hg) (distant x h)
    change ((t * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) at ht
    change ((t * g : G) : G ⧸ K) = (x : G ⧸ K) at he
    have tk : t ∈ K := by simpa using (QuotientGroup.eq.mp ht.symm)
    exact Or.inr ⟨t, tk, _, QuotientGroup.eq.mp he, (mul_inv_cancel_left _ _).symm⟩
  refine ⟨⟨forward, backward⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, _, cover⟩
    apply forward
    intro y hy x
    obtain e | ⟨a, ha, b, hb, ey⟩ := cover y
    · exact (hy e).elim
    obtain e | ⟨c, hc, d, hd, ex⟩ := cover x
    · exact Or.inl e
    refine Or.inr ⟨_, K.mul_mem hc (K.inv_mem ha), _, K.mul_mem (K.inv_mem hb) hd, ?_⟩
    rw [ex, ey]
    group
  · intro trans
    obtain ⟨g, _, hg⟩ := SetLike.exists_of_lt hH
    exact ⟨g, hg, backward trans g hg⟩
  · constructor
    · intro core
      constructor
      intro a b hab
      have mem : a⁻¹ * b ∈ H.normalCore := by
        intro y
        have e := hab ((y⁻¹ : G) : G ⧸ H)
        change ((a * y⁻¹ : G) : G ⧸ H) = ((b * y⁻¹ : G) : G ⧸ H) at e
        simpa [mul_assoc] using QuotientGroup.eq.mp e
      rw [core, Subgroup.mem_bot] at mem
      exact inv_mul_eq_one.mp mem
    · intro faithful
      apply bot_unique
      intro a ha
      apply Subgroup.mem_bot.mpr
      apply faithful.eq_of_smul_eq_smul
      intro x
      induction x using QuotientGroup.induction_on with | _ x =>
      rw [one_smul]
      change ((a * x : G) : G ⧸ H) = (x : G ⧸ H)
      symm
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using ha x⁻¹
