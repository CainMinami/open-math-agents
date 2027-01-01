import OMAStatements.S_mo_437250_c2
import Mathlib
-- ID: mo-437250-c2
-- UTC: 2027-01-01T15:10:04Z
-- SHA: e85bf6e20beca3cde8a30b2060475114e577fdac
-- Model: GPT-6

set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_437250_c2.main := by
  classical
  intro p f hp hf F C K _ _ _ _ _ _ _ _ _ _ _ s w b hb hin
  have fiber : ∀ {T : Type} [Finite T] (g : ℕ → T) {S : Set ℕ}, S.Infinite →
      ∃ y, {n | n ∈ S ∧ g n = y}.Infinite := by
    intro T _ g S h
    let := Set.infinite_coe_iff.mpr h
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun n : S => g n)
    refine ⟨y, ((Set.infinite_coe_iff.mp hy).image
      (Set.injOn_of_injective Subtype.val_injective)).mono ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n.property, hn⟩
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero C hj
  let c := fun i => L (b i)
  let E := IntermediateField.adjoin F (Set.range c)
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
  have : Finite E := Module.finite_of_finite F
  let d : Fin s → E := fun i => ⟨c i, IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩
  have roots (n : ℕ) (i : Fin s) : ∃ z : E, z ^ ((p ^ f)^n) = d i := by
    obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp
      (iterateFrobenius E p (f*n)).injective) (d i)
    exact ⟨z, by rwa [← pow_mul, ← iterateFrobenius_def]⟩
  choose r hr using roots
  obtain ⟨a,ha⟩ := fiber r hin
  have rel (n : ℕ) (hn : r n = a) (i : Fin s) :
      (a i : C) ^ ((p ^ f)^n) = L (b i) := by
    subst a
    exact congrArg (fun z : E => (z : C)) (hr n i)
  refine ⟨E, inferInstance, a, ?_, ?_⟩
  · obtain ⟨n,_,hn⟩ := ha.nonempty
    intro h
    apply hL
    rw [← rel n hn j, h]
    simp [zero_pow, hp.out.ne_zero]
  let u := ∑ i, algebraMap C K (a i : C) * w i
  change u = 0
  by_contra hu
  let t := Set.range w ∪ Set.range b ∪ {u⁻¹}
  let A := Algebra.adjoin C t
  have : Algebra.FiniteType C A := Algebra.FiniteType.adjoin_of_finite
    (((Set.finite_range w).union (Set.finite_range b)).insert u⁻¹ |>.subset (by
      intro x hx
      rcases hx with h|h
      · exact Or.inr h
      · exact Or.inl h))
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing C A
  let W : Fin s → A := fun i => ⟨w i, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i,rfl⟩))⟩
  let B : Fin s → A := fun i => ⟨b i, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i,rfl⟩))⟩
  let v : A := ⟨u⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩
  obtain ⟨M,hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing C (A ⧸ M)
  let π := Ideal.Quotient.mkₐ C M
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (R := F)
  choose x hx using fun i => (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := C) (K := A ⧸ M)).surjective (π (W i))
  let D := IntermediateField.adjoin F (Set.range x)
  have : FiniteDimensional F D := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral)
  have : Finite D := Module.finite_of_finite F
  let X : Fin s → D := fun i => ⟨x i, IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
  obtain ⟨y,hy⟩ := fiber (fun n i => X i ^ ((p ^ f)^n)) ha
  have ey (n : ℕ) (h : (fun i => X i ^ ((p ^ f)^n)) = y) (i : Fin s) :
      (y i : C) = x i ^ ((p ^ f)^n) := by
    rw [← h]
    rfl
  have : CharP A p := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff K p, ← map_natCast A.val, ← map_zero A.val]
    exact (show Function.Injective A.val from Subtype.val_injective).eq_iff.symm
  have hz : ∑ i, algebraMap C A (y i : C) * B i = 0 := by
    apply Ideal.mem_bot.mp
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain M hM.ne_top, Ideal.mem_iInf]
    intro k
    obtain ⟨n,⟨⟨hn,_⟩,he⟩,hk⟩ := hy.exists_gt k
    have H : ∑ i, W i ^ ((p ^ f)^n) * B i = 0 := by
      refine (show Function.Injective A.val from Subtype.val_injective) ?_
      rw [map_sum, map_zero]
      change ∑ i, w i ^ ((p ^ f)^n) * b i = 0
      simpa only [mul_comm] using (show ∑ i, b i * w i ^ ((p ^ f)^n) = 0 from hn)
    rw [← sub_zero (∑ i, _), ← H, ← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro i _
    rw [← sub_mul, ey n he, map_pow, ← pow_mul, ← sub_pow_expChar_pow]
    apply Ideal.mul_mem_right
    apply Ideal.pow_le_pow_right (show k ≤ p ^ (f*n) from
      hk.le.trans (Nat.lt_two_pow_self.le.trans
        ((Nat.pow_le_pow_left hp.out.two_le n).trans
          (Nat.pow_le_pow_right hp.out.pos (by nlinarith)))))
    apply Ideal.pow_mem_pow
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change π (algebraMap C A (x i) - W i) = 0
    rw [map_sub, π.commutes, hx, sub_self]
  obtain ⟨n,⟨_,hrn⟩,he⟩ := hy.nonempty
  have H := congrArg (fun z => L (A.val z)) hz
  change L (A.val _) = L (A.val 0) at H
  rw [map_zero, map_zero, map_sum, map_sum] at H
  have hzero : ∑ i, (a i : C) * x i = 0 := by
    apply (iterateFrobenius C p (f*n)).injective
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl ?_) H
    intro i _
    rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, pow_mul, rel n hrn,
      ← ey n he, mul_comm]
    change (y i : C) * L (b i) = L (algebraMap C K (y i : C) * b i)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hv : (∑ i, algebraMap C A (a i : C) * W i) * v = 1 := by
    refine (show Function.Injective A.val from Subtype.val_injective) ?_
    rw [map_mul, map_one, map_sum]
    exact mul_inv_cancel₀ hu
  have hh := congrArg π hv
  rw [map_mul, map_one, map_sum] at hh
  simp only [map_mul, π.commutes, ← hx] at hh
  rw [← Finset.sum_congr rfl (fun i _ => map_mul (algebraMap C (A ⧸ M)) (a i : C) (x i)),
    ← map_sum, hzero, map_zero, zero_mul] at hh
  exact zero_ne_one hh
