import OMAStatements.S_mo_67675_c2

open MeasureTheory Set OMA.S_mo_67675_c2
open scoped ENNReal

private abbrev BitTest := {f : CantorSpace → Bool // Measurable f}

private def boxes (S : Set BitTest) : Set (Set CantorSpace) :=
  sInter '' (𝒫 ((fun p : BitTest × Set Bool => p.1.val ⁻¹' p.2) '' (S ×ˢ univ)))

private lemma nextBit {C : Set (Measure CantorSpace)} (h : SimultaneousBisection C)
    (S : Set BitTest) (hS : S.Finite) :
    ∃ b : BitTest, ∀ μ ∈ C, ∀ A ∈ boxes S, ∀ t : Set Bool,
      μ (A ∩ b.val ⁻¹' t) = μ A * fairCoin t := by
  classical
  have hf := (hS.prod (finite_univ (α := Set Bool))).image
    (fun p : BitTest × Set Bool => p.1.val ⁻¹' p.2)
  have hm : ∀ A ∈ boxes S, MeasurableSet A := by
    rintro _ ⟨U, hU, rfl⟩
    refine MeasurableSet.sInter (hf.subset hU).countable ?_
    intro V hV
    obtain ⟨p, _, rfl⟩ := hU hV
    exact p.1.property (Set.to_countable _).measurableSet
  obtain ⟨B, hB, hs⟩ := h _ (hf.powerset.image sInter) hm
  let b : CantorSpace → Bool := fun x => if x ∈ B then true else false
  refine ⟨⟨b, Measurable.ite hB measurable_const measurable_const⟩, ?_⟩
  intro μ hμ A hA t
  change μ (A ∩ b ⁻¹' t) = _
  obtain ⟨hp, hn⟩ := hs μ hμ A hA
  have ht : t = univ ∨ t = {true} ∨ t = {false} ∨ t = ∅ := by
    by_cases h₁ : true ∈ t <;> by_cases h₂ : false ∈ t
    · left; ext x; cases x <;> simp [h₁, h₂]
    · right; left; ext x; cases x <;> simp [h₁, h₂]
    · right; right; left; ext x; cases x <;> simp [h₁, h₂]
    · right; right; right; ext x; cases x <;> simp [h₁, h₂]
  rcases ht with rfl | rfl | rfl | rfl
  · rw [preimage_univ, inter_univ, measure_univ, mul_one]
  · have e : b ⁻¹' {true} = B := by ext x; simp [b]
    rw [e, hp]
    simp [fairCoin, div_eq_mul_inv]
  · have e : b ⁻¹' {false} = Bᶜ := by ext x; simp [b]
    rw [e, hn]
    simp [fairCoin, div_eq_mul_inv]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_67675_c2.main := by
  intro C hprob h
  obtain ⟨u, hu⟩ := Set.seq_of_forall_finite_exists
    (P := fun b : BitTest => fun S => ∀ μ ∈ C, ∀ A ∈ boxes S, ∀ t : Set Bool,
      μ (A ∩ b.val ⁻¹' t) = μ A * fairCoin t) (nextBit h)
  let F : CantorSpace → CantorSpace := fun x i => (u i).val x
  have hF : Measurable F := measurable_pi_lambda _ fun i => (u i).property
  refine ⟨F, hF, ?_⟩
  intro μ hμ
  have : IsProbabilityMeasure μ := hprob μ hμ
  refine Measure.eq_infinitePi (fun _ : ℕ => fairCoin) ?_
  intro s t ht
  rw [Measure.map_apply hF (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert n s hn ih =>
    let A := F ⁻¹' (Set.pi (↑s : Set ℕ) t)
    have ha : A ∈ boxes (u '' Iio n) := by
      refine ⟨(fun i => (u i).val ⁻¹' t i) '' (↑s : Set ℕ), ?_, ?_⟩
      · apply Set.mem_powerset
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨(u i, t i), ⟨⟨i, hn i hi, rfl⟩, mem_univ _⟩, rfl⟩
      · ext x
        simp [A, Set.mem_pi, F]
    have e : F ⁻¹' Set.pi (↑(insert n s) : Set ℕ) t = A ∩ (u n).val ⁻¹' t n := by
      ext x
      simp [A, Set.mem_pi, F, and_comm]
    have hns : n ∉ s := fun hn' => (lt_irrefl n) (hn n hn')
    rw [e, hu n μ hμ A ha (t n), Finset.prod_insert hns, mul_comm]
    exact congrArg (fun z => fairCoin (t n) * z) ih
