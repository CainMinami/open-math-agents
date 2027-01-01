import OMAStatements.S_mo_236203_c2
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_236203_c2
open scoped ENNReal Fin.CommRing

private def event (d n : ℕ) : Set (Row n) :=
  {r | r.2.1 = r.1 + (d : Fin (n+2))}

private theorem mass (d n : ℕ) :
    (PMF.uniformOfFintype (Row n)).toMeasure (event d n) =
      ((↑(n+2 : ℕ) : ℝ≥0∞))⁻¹ := by
  classical
  let e : (event d n) ≃ Fin (n+2) × (Fin n → Fin (n+2)) :=
    { toFun := fun r => (r.val.1, r.val.2.2)
      invFun := fun p => ⟨(p.1, p.1 + (d : Fin (n+2)), p.2), rfl⟩
      left_inv := by
        rintro ⟨⟨a,b,c⟩,h⟩
        change b = a + (d : Fin (n+2)) at h
        subst b
        rfl
      right_inv := fun _ => rfl }
  rw [PMF.toMeasure_uniformOfFintype_apply _ (Set.to_countable _ |>.measurableSet),
      Fintype.card_congr e]
  simp only [Row, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [mul_comm (↑(n+2 : ℕ) : ℝ≥0∞) (_ * _), ← one_div]
  simpa only [mul_one] using ENNReal.mul_div_mul_left 1 (↑(n+2 : ℕ) : ℝ≥0∞) (c := (↑(n+2 : ℕ) : ℝ≥0∞) * Fintype.card (Fin n → Fin (n+2))) (by positivity) (by finiteness)

private theorem recur {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → Row n} (hm : ∀ n, Measurable (X n))
    (hl : ∀ n, HasLaw (X n) (PMF.uniformOfFintype (Row n)).toMeasure P)
    (hi : iIndepFun X P) (d : ℕ) :
    ∀ᵐ w ∂P, ∃ᶠ n in atTop, X n w ∈ event d n := by
  let s := fun n => X n ⁻¹' event d n
  have he : ∀ n, MeasurableSet (event d n) := fun _ => (Set.to_countable _).measurableSet
  have hs : ∀ n, MeasurableSet (s n) := fun n => hm n (he n)
  have hind : iIndepSet s P := (iIndepSet_iff_meas_biInter hs).2 fun t =>
    hi.measure_inter_preimage_eq_mul t (sets := event d) (fun i _ => he i)
  have hp (n : ℕ) : P (s n) = (↑(n+2 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← mass d n, ← (hl n).map_eq, Measure.map_apply (hm n) (he n)]
  have hd : ∑' n, P (s n) = ∞ := by
    by_contra h
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff 2).mp
    simpa only [hp, ENNReal.toReal_inv, ENNReal.toReal_natCast] using ENNReal.summable_toReal h
  have hh : ∀ᵐ w ∂P, w ∈ limsup s atTop := by
    rw [ae_iff]
    change P (limsup s atTop)ᶜ = 0
    rw [prob_compl_eq_one_sub (MeasurableSet.measurableSet_limsup hs), measure_limsup_eq_one hs hind hd,
      tsub_self]
  exact hh.mono fun _ h => mem_limsup_iff_frequently_mem.mp h

private theorem second (f : ℕ → ℕ) :
    (Pos (Pos f) 2 : ℝ) = if f 1 = f 2 then 1 else 2 := by
  have h : Finset.Icc (1 : ℕ) 2 = {1,2} := by decide
  have first : Pos f 1 = 1 := by
    unfold Pos
    rw [show Finset.Icc (1 : ℕ) 1 = insert 1 ∅ by decide, Finset.filter_insert]
    simp
  have two (u : ℕ → ℕ) : Pos u 2 = if u 1 = u 2 then 2 else 1 := by
    unfold Pos
    rw [h, Finset.filter_insert, show ({2} : Finset ℕ) = insert 2 ∅ by rfl,
      Finset.filter_insert]
    split <;> simp_all
  rw [two, first, two]
  split <;> norm_num

private theorem pin {f : ℕ → ℝ} {a b : ℝ} (ht : Tendsto f atTop (𝓝 a))
    (hf : ∃ᶠ n in atTop, f n = b) : a = b := by
  by_contra h
  exact hf (ht.eventually (eventually_ne_nhds h))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236203_c2.main) := by
  intro H
  obtain ⟨Ω, m, P, X, hm, hl, hi, hp⟩ :=
    exists_hasLaw_indepFun Row (fun n => (PMF.uniformOfFintype (Row n)).toMeasure)
  obtain ⟨g, _, hg⟩ := H Ω P X hm hl
  obtain ⟨w, hw, h₀, h₁⟩ := (hg.and ((recur hm hl hi 0).and (recur hm hl hi 1))).exists
  have ht := hw 2 (by decide)
  have ha : g 2 = 1 := by
    apply pin ht
    apply h₀.mono
    intro n hn
    change (X n w).2.1 = (X n w).1 + (↑(0 : ℕ) : Fin (n+2)) at hn
    simp only [Nat.cast_zero, add_zero] at hn
    simp [second, word, hn]
  have hb : g 2 = 2 := by
    apply pin ht
    apply h₁.mono
    intro n hn
    change (X n w).2.1 = (X n w).1 + (↑(1 : ℕ) : Fin (n+2)) at hn
    rw [Nat.cast_one] at hn
    have hne : (X n w).1.val ≠ (X n w).2.1.val := by
      intro e
      have h := (Fin.ext e).trans hn
      exact one_ne_zero (add_left_cancel ((h.symm).trans (add_zero _).symm))
    simp [second, word, hne]
  linarith
