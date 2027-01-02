import OMAStatements.S_mo_413429_c2

open MeasureTheory Set

private theorem four_translates {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (h : 3 / 4 < μ.real {x : G | x ^ 2 = 1}) (a b : G) :
    ∃ x : G, x ^ 2 = 1 ∧ (a * x) ^ 2 = 1 ∧ (b * x) ^ 2 = 1 ∧
      (a * b * x) ^ 2 = 1 := by
  let S := {x : G | x ^ 2 = 1}
  have hs : MeasurableSet S :=
    (isClosed_eq (continuous_id.pow 2) continuous_const).measurableSet
  have hu : μ.real univ = 1 := by simp [Measure.real]
  have small : μ.real Sᶜ < 1 / 4 := by
    rw [measureReal_compl hs, hu]
    change 3 / 4 < μ.real S at h
    linarith
  let B := fun g : G => (fun x => g * x) ⁻¹' Sᶜ
  have bound (g : G) : μ.real (B g) < 1 / 4 := by
    unfold B Measure.real
    rw [measure_preimage_mul]
    exact small
  by_contra hn
  have cover : univ ⊆ (Sᶜ ∪ B a) ∪ (B b ∪ B (a * b)) := by
    intro x _
    by_contra hx
    simp only [B, S, mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq,
      not_or, not_not] at hx
    exact hn ⟨x, hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  have le := (measureReal_mono (μ := μ) cover).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)))
  linarith [bound a, bound b, bound (a * b)]

private theorem invert {G : Type} [Group G] {x g : G}
    (hx : x ^ 2 = 1) (hg : (g * x) ^ 2 = 1) : x * g = g⁻¹ * x := by
  rw [sq] at hx hg
  apply mul_left_cancel (a := g)
  rw [mul_inv_cancel_left, ← mul_assoc]
  apply mul_right_cancel (b := x)
  rw [mul_assoc (g * x), hg, hx]

theorem OMA.solution : type_of% @OMA.S_mo_413429_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ _ μ _ _ h
    have comm (a b : G) : a * b = b * a := by
      obtain ⟨x, hx, ha, hb, hab⟩ := four_translates μ h a b
      apply inv_injective
      apply mul_right_cancel (b := x)
      rw [← invert hx hab, ← mul_assoc, invert hx ha, mul_assoc, invert hx hb,
        mul_inv_rev, mul_assoc]
    refine ⟨comm, fun a => ?_⟩
    obtain ⟨x, hx, ha, _, _⟩ := four_translates μ h a a
    rw [sq, mul_assoc, ← mul_assoc x, comm x a, mul_assoc, ← sq x, hx, mul_one, ← sq] at ha
    exact ha
  · intro G _ _ _ _ _ _ _ μ _ _ p _
    have iffpos : (∃ x : G, orderOf x = p) ↔ 0 < μ {x : G | orderOf x = p} := by
      constructor
      · exact fun h => (isOpen_discrete _).measure_pos μ h
      · intro h
        change Set.Nonempty {x : G | orderOf x = p}
        exact nonempty_iff_ne_empty.mpr (fun e => by simp [e] at h)
    refine ⟨⟨fun hd => iffpos.mp (exists_prime_orderOf_dvd_card p hd), ?_⟩, iffpos⟩
    intro h
    obtain ⟨x, rfl⟩ := iffpos.mpr h
    exact orderOf_dvd_card
  · let : MeasurableSpace Circle := borel Circle
    let : BorelSpace Circle := ⟨rfl⟩
    have ne : (-1 : Circle) ≠ 1 := by
      intro e
      have t := congrArg (fun z : Circle => (z : ℂ)) e
      norm_num at t
    have : Infinite Circle := by
      constructor
      intro hf
      exact ne (isPreconnected_univ.subsingleton (mem_univ _) (mem_univ _))
    let K : TopologicalSpace.PositiveCompacts Circle :=
      ⟨⟨univ, isCompact_univ⟩, by change (interior (univ : Set Circle)).Nonempty
                                  simp⟩
    let μ := Measure.haarMeasure K
    refine ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, μ, inferInstance, ⟨Measure.haarMeasure_self⟩,
      ⟨-1, orderOf_eq_prime ?_ ne⟩, ?_⟩
    · apply Circle.ext
      simp
    · apply measure_mono_null _ (measure_singleton (μ := μ) (-1 : Circle))
      intro z hz
      change orderOf z = 2 at hz
      have e := pow_orderOf_eq_one z
      rw [hz] at e
      have t := congrArg (fun w : Circle => (w : ℂ)) e
      simp only [Circle.coe_pow, Circle.coe_one] at t
      rcases sq_eq_one_iff.mp t with he | he
      · have ez : z = 1 := Circle.ext (by simpa using he)
        simp [ez] at hz
      · exact Circle.ext (by simpa using he)
