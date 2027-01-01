import OMAStatements.S_mo_350645_c2

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_350645_c2.main := by
  intro p q _ _ f
  constructor
  · intro hs y
    obtain ⟨x, hx⟩ := hs y
    have hle : Ideal.span (Set.range (fun i => f i - C (y i))) ≤
        RingHom.ker (eval x) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      change eval x (f i - C (y i)) = 0
      rw [map_sub, eval_C, sub_eq_zero]
      exact congrFun hx i
    intro h
    have he := RingHom.mem_ker.mp (hle h)
    simp at he
  · intro h y
    let I := Ideal.span (Set.range (fun i => f i - C (y i)))
    have hp : I ≠ ⊤ := fun e => h y (show (1 : MvPolynomial (Fin p) ℂ) ∈ I by
      rw [e]
      trivial)
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hp
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
    refine ⟨x, funext fun i => ?_⟩
    have hmemb : f i - C (y i) ∈ I := Ideal.subset_span (Set.mem_range_self i)
    have hz := (hle hmemb) x (Set.mem_singleton x)
    simpa [aeval_eq_eval, sub_eq_zero] using hz
