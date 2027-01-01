import OMAStatements.S_mo_272374_c2

open OMA.S_mo_272374_c2 Filter Set

private theorem avoid (r : ℕ) (hr : 1 < r) :
    Dense {x : Fin r → ℝ | ∀ z : Fin r → ℤ,
      x ∉ Submodule.span ℝ ({fun i => (z i : ℝ)} : Set (Fin r → ℝ))} := by
  apply dense_of_mem_residual
  apply eventually_countable_forall.mpr
  intro z
  let S := Submodule.span ℝ ({fun i => (z i : ℝ)} : Set (Fin r → ℝ))
  have hdim : Module.finrank ℝ S ≤ 1 := finrank_span_le_card _
  have hint : interior (S : Set (Fin r → ℝ)) = ∅ := by
    by_contra h
    have ht := S.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h)
    rw [ht] at hdim
    simp at hdim
    omega
  apply residual_of_dense_open (s := (S : Set (Fin r → ℝ))ᶜ) S.closed_of_finiteDimensional.isOpen_compl
  rw [dense_iff_closure_eq, closure_compl, hint, compl_empty]

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  (exp : E → G)

private theorem good_iff (h0 : exp 0 = 1)
    (hadd : ∀ v (s t : ℝ), exp ((s + t) • v) = exp (s • v) * exp (t • v))
    (v : E) : Good exp v ↔ ∀ t : ℝ, t ≠ 0 → exp (t • v) ≠ 1 := by
  constructor
  · intro h t ht he
    exact ht (h (show exp (t • v) = exp ((0 : ℝ) • v) by rw [he, zero_smul, h0]))
  · intro h s t he
    change exp (s • v) = exp (t • v) at he
    by_contra hne
    apply h (s - t) (sub_ne_zero.mpr hne)
    apply mul_right_cancel (b := exp (t • v))
    rw [← hadd, sub_add_cancel, he, one_mul]

private theorem denseGood (h0 : exp 0 = 1)
    (hadd : ∀ v (s t : ℝ), exp ((s + t) • v) = exp (s • v) * exp (t • v))
    {r : ℕ} (hr : 1 < r) (hc : TorusCover exp r) :
    Dense {v | Good exp v} := by
  intro v
  obtain ⟨L, _, ⟨x, rfl⟩, _, hp⟩ := hc v
  refine map_mem_closure L.continuous (avoid r hr x) ?_
  intro y hy
  apply (good_iff exp h0 hadd _).mpr
  intro t ht he
  rw [← map_smul] at he
  obtain ⟨z, hz⟩ := (hp _).mp he
  apply hy z
  exact Submodule.mem_span_singleton.mpr ⟨t⁻¹, by rw [← hz, inv_smul_smul₀ ht]⟩

private theorem upgrade [TopologicalSpace G] [T2Space G]
    (hcont : Continuous exp) (h0 : exp 0 = 1)
    (hadd : ∀ v (s t : ℝ), exp ((s + t) • v) = exp (s • v) * exp (t • v))
    (hd : Dense {v | Good exp v}) : ∀ᶠ v in residual E, Good exp v := by
  let K := fun n : ℕ => Metric.closedBall (0 : ℝ) n ∩ {t : ℝ | 1 ≤ (n : ℝ) * ‖t‖}
  have hK (n : ℕ) : IsCompact (K n) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have h : ∀ᶠ v in residual E, ∀ n : ℕ, ∀ t : K n, exp ((t.val : ℝ) • v) ≠ 1 := by
    apply eventually_countable_forall.mpr
    intro n
    let _ : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK n)
    let C : Set (E × K n) := {p | exp ((p.2.val : ℝ) • p.1) = 1}
    have hC : IsClosed C := by
      apply isClosed_eq _ continuous_const
      exact hcont.comp (show Continuous (fun p : E × K n => p.2.val • p.1) by fun_prop)
    have ho := (isClosedMap_fst_of_compactSpace C hC).isOpen_compl
    have hd' : Dense (Prod.fst '' C)ᶜ := by
      apply hd.mono
      rintro _ hv ⟨⟨w,t⟩, hw, rfl⟩
      have ht : t.val ≠ 0 := by
        intro he
        have hle : 1 ≤ (n : ℝ) * ‖t.val‖ := t.property.2
        simp [he] at hle
        exact (not_le_of_gt zero_lt_one) hle
      exact (good_iff exp h0 hadd w).mp hv _ ht hw
    filter_upwards [residual_of_dense_open ho hd'] with v hv t he
    exact hv ⟨(v,t), he, rfl⟩
  filter_upwards [h] with v hv
  apply (good_iff exp h0 hadd v).mpr
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖t‖ (1 / ‖t‖))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn
  exact hv n ⟨t, by simpa [Metric.mem_closedBall] using h₁.le,
    (div_le_iff₀ (norm_pos_iff.mpr ht)).mp h₂.le⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_272374_c2.main := by
  intro E G _ _ _ _ _ _ _ _ _ _ exp hcont h0 hadd _ r hr hc
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have necessary : (∃ v, Good exp v) → 1 < r := by
    rintro ⟨v, hv⟩
    by_contra h
    have : r = 1 := by omega
    subst r
    obtain ⟨L, _, ⟨x, rfl⟩, _, hp⟩ := hc v
    have hn := (good_iff exp h0 hadd _).mp hv
    by_cases hx : x 0 = 0
    · apply hn 1 one_ne_zero
      rw [one_smul]
      apply (hp _).mpr
      refine ⟨0, ?_⟩
      ext i
      fin_cases i
      simpa using hx
    · apply hn (x 0)⁻¹ (inv_ne_zero hx)
      rw [← map_smul]
      apply (hp _).mpr
      refine ⟨fun _ => 1, ?_⟩
      ext i
      fin_cases i
      simp [hx]
  have sufficient := fun h : 1 < r => denseGood exp h0 hadd h hc
  exact ⟨⟨fun h => (dense_of_mem_residual (s := {v | Good exp v}) h).nonempty, fun h => upgrade exp hcont h0 hadd (sufficient (necessary h))⟩,
    necessary, fun h => (sufficient h).nonempty⟩
