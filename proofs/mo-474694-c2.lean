import OMAStatements.S_mo_474694_c2
open CliffordAlgebra

variable {K V : Type} [Field K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}

private theorem twisted (x : (CliffordAlgebra Q)ˣ) (hx : x ∈ lipschitzGroup Q) :
    ∃ T : Module.End K V, involute (x : CliffordAlgebra Q) = T.det • (x : CliffordAlgebra Q) ∧
      ∀ v, ι Q (T v) = involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ := by
  have gen (a : V) [Invertible (Q a)] (y : (CliffordAlgebra Q)ˣ)
      (hs : involute (y : CliffordAlgebra Q) = -(y : CliffordAlgebra Q))
      (hc : ∀ b, (y : CliffordAlgebra Q) * ι Q b * ↑y⁻¹ =
        ι Q ((⅟(Q a) * QuadraticMap.polar Q a b) • a - b)) :
      ∃ T : Module.End K V, involute (y : CliffordAlgebra Q) = T.det • (y : CliffordAlgebra Q) ∧
        ∀ v, ι Q (T v) = involute (y : CliffordAlgebra Q) * ι Q v * ↑y⁻¹ := by
    let f := ⅟(Q a) • Q.polarBilin a
    have hf : f a = 2 := by
      change ⅟(Q a) * QuadraticMap.polar Q a a = 2
      rw [QuadraticMap.polar_self, two_smul, mul_add, invOf_mul_self, one_add_one_eq_two]
    refine ⟨LinearMap.transvection f (-a), ?_, fun v => ?_⟩
    · rw [LinearMap.transvection.det, map_neg, hf, hs, show (1 : K) + -2 = -1 by ring,
        neg_one_smul]
    · rw [hs, neg_mul, neg_mul, hc, ← map_neg, neg_sub, LinearMap.transvection.apply,
        smul_neg, ← sub_eq_add_neg]
      rfl
  unfold lipschitzGroup at hx
  induction hx using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨a, ha⟩ := hx
    let := x.invertible
    let : Invertible (ι Q a) := by rwa [ha]
    let : Invertible (Q a) := invertibleOfInvertibleι Q a
    apply gen a
    · rw [← ha, involute_ι]
    · intro b
      simp_rw [← invOf_units x, ← ha, ι_mul_ι_mul_invOf_ι]
  | inv_mem x hx =>
    obtain ⟨a, ha⟩ := hx
    let := x.invertible
    let : Invertible (ι Q a) := by rwa [ha]
    let : Invertible (Q a) := invertibleOfInvertibleι Q a
    let := invertibleNeg (ι Q a)
    let := Invertible.map involute (ι Q a)
    apply gen a
    · simp_rw [← invOf_units x, ← ha, map_invOf, involute_ι, invOf_neg]
    · intro b
      simp_rw [inv_inv, ← invOf_units x, ← ha, invOf_ι_mul_ι_mul_ι]
  | one => exact ⟨1, by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨S, hs, hS⟩ := hx
    obtain ⟨T, ht, hT⟩ := hy
    refine ⟨S * T, ?_, fun v => ?_⟩
    · rw [Units.val_mul, map_mul, hs, ht, map_mul, smul_mul_assoc,
        mul_smul_comm, mul_smul]
    · change ι Q (S (T v)) = _
      simp only [hS, hT, mul_inv_rev, Units.val_mul, map_mul, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_474694_c2.main := by
  intro K _ _ V _ _ _ Q hQ
  have inj : Function.Injective (ι Q) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hQ.1
    intro w
    apply (algebraMap K (CliffordAlgebra Q)).injective
    change algebraMap K _ (QuadraticMap.polar Q (a - b) w) = _
    rw [← ι_mul_ι_add_swap, map_sub, hab, sub_self, zero_mul, mul_zero, add_zero, map_zero]
  let u := spinGroup.toUnits (Q := Q)
  have ex (g : spinGroup Q) : ∃ T : Module.End K V, T.det = 1 ∧
      ∀ v, ι Q (T v) = ↑(u g) * ι Q v * ↑(u g)⁻¹ := by
    obtain ⟨T, hd, ht⟩ := twisted (u g) (spinGroup.units_mem_lipschitzGroup g.property)
    have he : involute (↑(u g) : CliffordAlgebra Q) = ↑(u g) :=
      spinGroup.involute_eq g.property
    rw [he] at hd ht
    refine ⟨T, ?_, ht⟩
    apply smul_left_injective K (u g).ne_zero
    exact hd.symm.trans (one_smul K _).symm
  choose T hd ht using ex
  let ρ : spinGroup Q →* Module.End K V :=
    { toFun := T
      map_one' := by
        ext v
        apply inj
        simp [ht]
      map_mul' := by
        intro g h
        ext v
        apply inj
        change ι Q (T (g * h) v) = ι Q (T g (T h v))
        simp only [ht, map_mul, mul_inv_rev, Units.val_mul, mul_assoc] }
  have iso (g : spinGroup Q) (v : V) : Q (ρ g v) = Q v := by
    apply (algebraMap K (CliffordAlgebra Q)).injective
    change algebraMap K _ (Q (T g v)) = _
    rw [← ι_sq_scalar, ht, mul_assoc, mul_assoc, ← mul_assoc (↑(u g)⁻¹ : CliffordAlgebra Q),
        ← mul_assoc (↑(u g)⁻¹ : CliffordAlgebra Q), Units.inv_mul, one_mul,
        ← mul_assoc (ι Q v), ι_sq_scalar, ← mul_assoc, ← Algebra.commutes, mul_assoc,
        Units.mul_inv, mul_one]
  refine ⟨ρ, ht, iso, hd, ?_, ?_⟩
  · intro g hg
    have h : (ρ (g ^ 2)).det = 1 := hd _
    rw [hg, ← neg_one_smul K (1 : Module.End K V), LinearMap.det_smul, map_one, mul_one] at h
    by_contra hn
    rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at h
    exact (Invertible.ne_zero (2 : K)) (by calc
      (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = 0 := by nth_rw 1 [← h]; exact neg_add_cancel _)
  · intro g hg a x hx he
    have sq (v : V) : ρ g (ρ g v) = -v := by
      rw [map_pow, pow_two] at hg
      exact DFunLike.congr_fun hg v
    have ha : a ^ 2 = -1 := by
      apply smul_left_injective K hx
      change a ^ 2 • x = (-1 : K) • x
      rw [neg_one_smul, pow_two, ← smul_smul, ← he, ← map_smul, ← he, sq]
    obtain ⟨y, hy⟩ : ∃ y, Q.polarBilin x y ≠ 0 := by
      by_contra! h
      exact hx (hQ.1 x h)
    have hb : Q.polarBilin (ρ g x) (ρ g y) = Q.polarBilin x y := by
      change QuadraticMap.polar Q _ _ = QuadraticMap.polar Q _ _
      simp only [QuadraticMap.polar, ← map_add, iso]
    rw [he, map_smul, LinearMap.smul_apply] at hb
    refine ⟨ha, y + a • ρ g y, ?_, ?_⟩
    · rw [map_add, map_smul, sq, smul_add, smul_smul, neg_mul, ← pow_two, ha,
        neg_neg, one_smul, smul_neg, neg_smul, add_comm]
    · rw [map_add, map_smul, hb, ← two_smul K]
      exact smul_ne_zero (Invertible.ne_zero _) hy
