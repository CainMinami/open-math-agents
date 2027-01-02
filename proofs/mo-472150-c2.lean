import OMAStatements.S_mo_472150_c2
open OMA.S_mo_472150_c2 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472150_c2.main) := by
  intro h
  let a : D 2 := ⟨1, by decide⟩
  let b : D 2 := ⟨2, by decide⟩
  have ab : a ≠ b := by decide
  have cases2 (d : D 2) : d = a ∨ d = b := by
    have hd := d.property
    simp only [show Nat.divisors 2 = {1, 2} by decide] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact hd.imp Subtype.ext Subtype.ext
  have un : (Finset.univ : Finset (D 2)) = {a,b} := by
    ext d
    simp [cases2 d]
  have wa : w 2 a = 1 := by norm_num [w, a]
  have wb : w 2 b = Real.sqrt 3 := by
    norm_num [w, b, Nat.prime_two.primeFactors]
  have sk : Real.sqrt 3 ∈ K 2 := by
    exact IntermediateField.subset_adjoin ℚ _ (show Real.sqrt 3 ∈ Set.range (w 2) from ⟨b, wb⟩)
  have si : IsIntegral ℤ (Real.sqrt 3) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    simpa using (isIntegral_natCast 3 : IsIntegral ℤ ((3 : ℕ) : ℝ))
  let r := 2 - Real.sqrt 3
  have rk : r ∈ K 2 := sub_mem (by norm_num) sk
  have ri : IsIntegral ℤ r := by
    have two : IsIntegral ℤ (2 : ℝ) := by
      simpa using (isIntegral_natCast 2 : IsIntegral ℤ ((2 : ℕ) : ℝ))
    exact two.sub si
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have pos : 0 < r := by unfold r; nlinarith
  have lt : r < 1 := by unfold r; nlinarith [Real.sqrt_nonneg 3]
  let v : V 2 := fun d => if d = a then -Real.sqrt 3 else 1
  have mem (t : ℝ) (tk : t ∈ K 2) (ti : IsIntegral ℤ t) : t • v ∈ projected 2 := by
    have orth : dot 2 (t • v) = 0 := by
      unfold dot
      rw [un, Finset.sum_pair ab, wa, wb]
      simp [v, Ne.symm ab]
      ring
    refine ⟨t • v, ⟨?_, 0, by simp [orth]⟩, ?_⟩
    · intro d
      change t * v d ∈ K 2 ∧ IsIntegral ℤ (t * v d)
      refine ⟨mul_mem tk ?_, ti.mul ?_⟩
      · unfold v
        split
        · exact neg_mem sk
        · exact one_mem _
      · unfold v
        split
        · exact si.neg
        · exact isIntegral_one
    · simp [project, orth]
  have zero : (0 : V 2) ∈ projected 2 := by
    simpa using mem 0 (zero_mem _) isIntegral_zero
  obtain ⟨u, hu, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (h 2 (by decide)).1 0 zero
  have zu : (0 : V 2) ∈ u := by
    have hz : (0 : V 2) ∈ u ∩ projected 2 := by rw [he]; simp
    exact hz.1
  have lim : Tendsto (fun m : ℕ => r ^ m • v) atTop (𝓝 (0 : V 2)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).smul
      (tendsto_const_nhds (x := v))
  obtain ⟨m, hm⟩ := (lim.eventually (hu.mem_nhds zu)).exists
  have hz : r ^ m • v ∈ u ∩ projected 2 := ⟨hm, mem _ (pow_mem rk m) (ri.pow m)⟩
  rw [he, Set.mem_singleton_iff] at hz
  have hb := congrFun hz b
  simp [v, Ne.symm ab, pos.ne'] at hb
