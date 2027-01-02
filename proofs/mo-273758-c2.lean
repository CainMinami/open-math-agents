import OMAStatements.S_mo_273758_c2

open OMA.S_mo_273758_c2

theorem OMA.solution : type_of% @OMA.S_mo_273758_c2.main := by
  intro A H _ _ _ _ π
  let ρ := π.toAlgHom
  change (∃ ξ : H, ξ ≠ 0 ∧ CyclicSeparating ρ ξ ∧
    ∀ η : H, η ≠ 0 → CyclicSeparating ρ η → ∃ c : ℂ, c ≠ 0 ∧ η = c • ξ) ↔
    Function.Injective ρ ∧ ∃ v : H, v ≠ 0 ∧ ∀ w : H, ∃ c : ℂ, w = c • v
  constructor
  · rintro ⟨ξ, hx, ⟨hd, hs⟩, hu⟩
    refine ⟨(injective_iff_map_eq_zero ρ).mpr ?_, ξ, hx, ?_⟩
    · intro a ha
      exact hs a (by rw [ha]; rfl)
    let L := Submodule.span ℂ ({ξ} : Set H)
    have hξ : ξ ∈ L := Submodule.subset_span (Set.mem_singleton ξ)
    -- Right multiplication by a unit preserves the orbit and separation.
    have unit_mem (u : Aˣ) : ρ (u : A) ξ ∈ L := by
      have hn : ρ (u : A) ξ ≠ 0 := by
        intro he
        apply hx
        calc
          ξ = ρ ((↑u⁻¹ : A) * ↑u) ξ := by simp
          _ = 0 := by rw [map_mul, mul_apply_eq_comp, he, map_zero]
      have hc : CyclicSeparating ρ (ρ (u : A) ξ) := by
        constructor
        · apply hd.mono
          rintro _ ⟨a, rfl⟩
          refine ⟨a * ↑u⁻¹, ?_⟩
          change (ρ (a * ↑u⁻¹) * ρ (u : A)) ξ = ρ a ξ
          rw [← map_mul, mul_assoc]
          simp
        · intro a ha
          apply u.isUnit.mul_left_inj.mp
          rw [zero_mul]
          apply hs
          rw [map_mul, mul_apply_eq_comp, ha]
      obtain ⟨c, _, he⟩ := hu _ hn hc
      rw [he]
      exact L.smul_mem c hξ
    -- Every direction through the identity meets the open unit group.
    have horbit : Set.range (fun a : A => ρ a ξ) ⊆ (L : Set H) := by
      rintro _ ⟨a, rfl⟩
      have ho : IsOpen {z : ℂ | IsUnit ((1 : A) + z • a)} :=
        Units.isOpen.preimage (show Continuous (fun z : ℂ => (1 : A) + z • a) by fun_prop)
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho 0 (by simp)
      obtain ⟨z, hz, hzr⟩ := NormedField.exists_norm_lt ℂ hr
      have hz0 := norm_pos_iff.mp hz
      have hi : IsUnit ((1 : A) + z • a) := hb (by simpa using hzr : z ∈ Metric.ball (0 : ℂ) r)
      obtain ⟨u, hu'⟩ := hi
      have hm := unit_mem u
      rw [hu', map_add, map_one, map_smul, add_apply,
        one_apply_eq_self, smul_apply] at hm
      have ht := L.smul_mem z⁻¹ (L.sub_mem hm hξ)
      simpa [inv_smul_smul₀ hz0] using ht
    intro w
    have hw : w ∈ L := closure_minimal horbit L.closed_of_finiteDimensional (hd w)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c, hc.symm⟩
  · rintro ⟨hinj, v, hv, hspan⟩
    refine ⟨v, hv, ⟨?_, ?_⟩, ?_⟩
    · have he : Function.Surjective (fun a : A => ρ a v) := by
        intro w
        obtain ⟨c, rfl⟩ := hspan w
        exact ⟨c • (1 : A), by simp⟩
      rw [Set.range_eq_univ.mpr he]
      exact dense_univ
    · intro a ha
      apply hinj
      rw [map_zero]
      ext w
      obtain ⟨c, rfl⟩ := hspan w
      simp [ha]
    · intro η hn _
      obtain ⟨c, hc⟩ := hspan η
      exact ⟨c, fun he => hn (by rw [hc, he, zero_smul]), hc⟩
