import OMAStatements.S_mo_372385_c2

open OMA.S_mo_372385_c2

theorem OMA.solution : type_of% @OMA.S_mo_372385_c2.main := by
  intro R inst I J
  have left : I ≤ I ⊔ J := le_sup_left
  have right : J ≤ I ⊔ J := le_sup_right
  have splitSum : ∀ i ∈ I, ∀ j ∈ J, SeparablePair I J i j →
      ∃ a : R, a * (i + j) ∈ I ∧ (1 - a) * (i + j) ∈ J := by
    rintro i hi j hj ⟨a, ha, hb⟩
    refine ⟨a, ?_, ?_⟩
    · rw [mul_add]
      exact I.add_mem (I.mul_mem_left _ hi) ha
    · rw [mul_add]
      exact J.add_mem hb (J.mul_mem_left _ hj)
  have primeTest : I.IsPrime → J.IsPrime →
      ((I ⊔ J).IsPrime ↔ (I ⊔ J) ≠ ⊤ ∧
        ∀ i ∈ I, ∀ j ∈ J, ¬ SeparablePair I J i j →
          ∀ x y : R, x * y = i + j → x ∈ I ⊔ J ∨ y ∈ I ⊔ J) := by
    intro hI hJ
    constructor
    · intro h
      refine ⟨h.ne_top, ?_⟩
      intro i hi j hj _ x y e
      apply h.mem_or_mem
      rw [e]
      exact (I ⊔ J).add_mem (left hi) (right hj)
    rintro ⟨proper, test⟩
    refine ⟨proper, ?_⟩
    intro x y hxy
    obtain ⟨i, hi, j, hj, e⟩ := Submodule.mem_sup.mp hxy
    by_cases hs : SeparablePair I J i j
    · obtain ⟨a, ha, hb⟩ := splitSum i hi j hj hs
      rw [e] at ha hb
      rcases hI.mem_or_mem ha with ha' | h
      · rcases hJ.mem_or_mem hb with hb' | h
        · exfalso
          apply proper
          apply (Ideal.eq_top_iff_one _).mpr
          simpa using (I ⊔ J).add_mem (right hb') (left ha')
        · exact (hJ.mem_or_mem h).imp (fun hx => right hx) (fun hy => right hy)
      · exact (hI.mem_or_mem h).imp (fun hx => left hx) (fun hy => left hy)
    · exact test i hi j hj hs x y e.symm
  have squareTest : I.IsRadical → J.IsRadical →
      ((I ⊔ J).IsRadical ↔
        ∀ i ∈ I, ∀ j ∈ J, ¬ SeparablePair I J i j →
          ∀ x : R, x ^ 2 = i + j → x ∈ I ⊔ J) := by
    simp only [Ideal.isRadical_iff_pow_one_lt 2 (by decide)]
    intro hI hJ
    constructor
    · intro h i hi j hj _ x e
      apply h x
      rw [e]
      exact (I ⊔ J).add_mem (left hi) (right hj)
    intro test x hx
    obtain ⟨i, hi, j, hj, e⟩ := Submodule.mem_sup.mp hx
    by_cases hs : SeparablePair I J i j
    · obtain ⟨a, ha, hb⟩ := splitSum i hi j hj hs
      rw [e] at ha hb
      have u : a * x ∈ I := by
        apply hI
        rw [mul_pow, sq a, mul_assoc]
        exact I.mul_mem_left _ ha
      have v : (1 - a) * x ∈ J := by
        apply hJ
        rw [mul_pow, sq (1 - a), mul_assoc]
        exact J.mul_mem_left _ hb
      simpa only [← add_mul, sub_add_cancel, one_mul] using
        (I ⊔ J).add_mem (right v) (left u)
    · exact test i hi j hj hs x e.symm
  refine ⟨primeTest, squareTest, ?_⟩
  intro sep
  constructor
  · intro hI hJ proper
    exact (primeTest hI hJ).mpr ⟨proper, fun i hi j hj hn => (hn (sep i hi j hj)).elim⟩
  · intro hI hJ
    exact (squareTest hI hJ).mpr fun i hi j hj hn => (hn (sep i hi j hj)).elim
