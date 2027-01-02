import OMAStatements.S_mo_90912_c2

open OMA.S_mo_90912_c2

private theorem conjugate_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G}
    (ha : a ∈ H) : a * b * a⁻¹ ∈ H ↔ b ∈ H := by
  constructor
  · intro h
    have hh := H.mul_mem (H.mul_mem (H.inv_mem ha) h) ha
    convert hh using 1 <;> group
  · intro h
    exact H.mul_mem (H.mul_mem ha h) (H.inv_mem ha)

private theorem conjugate_ne_one {G : Type*} [Group G] (a b : G) :
    a * b * a⁻¹ ≠ 1 ↔ b ≠ 1 := by
  apply not_congr
  constructor
  · intro h
    calc
      b = a⁻¹ * (a * b * a⁻¹) * a := by group
      _ = 1 := by rw [h]; simp
  · rintro rfl
    simp

private theorem closure_same {G : Type*} [Group G] {s t : Set G}
    (h : ∀ H : Subgroup G, s ⊆ H ↔ t ⊆ H) :
    Subgroup.closure s = Subgroup.closure t := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).mpr ((h _).mpr Subgroup.subset_closure)
  · exact (Subgroup.closure_le _).mpr ((h _).mp Subgroup.subset_closure)

theorem OMA.solution : type_of% @OMA.S_mo_90912_c2.main := by
  constructor
  · intro n
    refine ⟨Set.toFinite _, ?_, ?_, ?_, ?_⟩
    · let inv : Tup n → Tup n := fun ⟨a,b,c,d⟩ => (b, b⁻¹ * a * b, c, d)
      have hl : Function.LeftInverse inv σ₁ := by
        rintro ⟨a,b,c,d⟩
        dsimp [inv, σ₁]
        congr 1
        congr 1
        group
      have hr : Function.RightInverse inv σ₁ := by
        rintro ⟨a,b,c,d⟩
        dsimp [inv, σ₁]
        congr 1
        group
      exact ⟨hl.injective, hr.surjective⟩
    · let inv : Tup n → Tup n := fun ⟨a,b,c,d⟩ => (a, c, c⁻¹ * b * c, d)
      have hl : Function.LeftInverse inv σ₂ := by
        rintro ⟨a,b,c,d⟩
        dsimp [inv, σ₂]
        congr 1
        congr 1
        congr 1
        group
      have hr : Function.RightInverse inv σ₂ := by
        rintro ⟨a,b,c,d⟩
        dsimp [inv, σ₂]
        congr 1
        congr 1
        group
      exact ⟨hl.injective, hr.surjective⟩
    · let inv : Tup n → Tup n := fun ⟨a,b,c,d⟩ => (a, b, d, d⁻¹ * c * d)
      have hl : Function.LeftInverse inv σ₃ := by
        rintro ⟨a,b,c,d⟩
        dsimp [inv, σ₃]
        congr 1
        congr 1
        congr 1
        group
      have hr : Function.RightInverse inv σ₃ := by
        rintro ⟨a,b,c,d⟩
        dsimp [inv, σ₃]
        congr 1
        congr 1
        congr 1
        group
      exact ⟨hl.injective, hr.surjective⟩
    · rintro ⟨a,b,c,d⟩
      have hc₁ : Subgroup.closure (gens (σ₁ (a,b,c,d))) =
          Subgroup.closure (gens (a,b,c,d)) := by
        apply closure_same
        intro H
        simp only [gens, σ₁, Set.insert_subset_iff, Set.singleton_subset_iff]
        constructor
        · rintro ⟨hb,ha,hc,hd⟩
          exact ⟨ha, (conjugate_mem H ha).mp hb, hc, hd⟩
        · rintro ⟨ha,hb,hc,hd⟩
          exact ⟨(conjugate_mem H ha).mpr hb, ha, hc, hd⟩
      have hc₂ : Subgroup.closure (gens (σ₂ (a,b,c,d))) =
          Subgroup.closure (gens (a,b,c,d)) := by
        apply closure_same
        intro H
        simp only [gens, σ₂, Set.insert_subset_iff, Set.singleton_subset_iff]
        constructor
        · rintro ⟨ha,hc,hb,hd⟩
          exact ⟨ha, hb, (conjugate_mem H hb).mp hc, hd⟩
        · rintro ⟨ha,hb,hc,hd⟩
          exact ⟨ha, (conjugate_mem H hb).mpr hc, hb, hd⟩
      have hc₃ : Subgroup.closure (gens (σ₃ (a,b,c,d))) =
          Subgroup.closure (gens (a,b,c,d)) := by
        apply closure_same
        intro H
        simp only [gens, σ₃, Set.insert_subset_iff, Set.singleton_subset_iff]
        constructor
        · rintro ⟨ha,hb,hd,hc⟩
          exact ⟨ha, hb, hc, (conjugate_mem H hc).mp hd⟩
        · rintro ⟨ha,hb,hc,hd⟩
          exact ⟨ha, hb, (conjugate_mem H hc).mpr hd, hc⟩
      have hp₁ : a * b * a⁻¹ * a * c * d = a * b * c * d := by group
      have hp₂ : a * (b * c * b⁻¹) * b * d = a * b * c * d := by group
      have hp₃ : a * b * (c * d * c⁻¹) * c = a * b * c * d := by group
      refine ⟨?_, ?_, ?_⟩
      · unfold IsNielsen
        rw [hc₁]
        simp only [σ₁, hp₁, conjugate_ne_one]
        tauto
      · unfold IsNielsen
        rw [hc₂]
        simp only [σ₂, hp₂, conjugate_ne_one]
        tauto
      · unfold IsNielsen
        rw [hc₃]
        simp only [σ₃, hp₃, conjugate_ne_one]
        tauto
  · let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hs : s ≠ 1 := by decide
    refine ⟨(s,s,s,s), ?_, ⟨hs, hs, hs, hs⟩, ?_⟩
    · change s * s * s * s = 1
      decide
    · intro x y
      have hm : s ∈ Subgroup.closure (gens (s,s,s,s)) :=
        Subgroup.subset_closure (by simp [gens])
      by_cases h : x = y
      · exact ⟨1, Subgroup.one_mem _, h⟩
      · refine ⟨s, hm, ?_⟩
        fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | decide
