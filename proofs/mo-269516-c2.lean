import OMAStatements.S_mo_269516_c2

open Polynomial OMA.S_mo_269516_c2

namespace Curve


private theorem dimBound {f : (ℂ[X])[X]} (hf : f ≠ 0) : Ring.KrullDimLE 1 (AdjoinRoot f) := by
  have h := ringKrullDim_succ_le_of_surjective (AdjoinRoot.mk f)
    AdjoinRoot.mk_surjective (mem_nonZeroDivisors_of_ne_zero hf) AdjoinRoot.mk_self
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at h
  rw [Ring.krullDimLE_iff, Nat.cast_one]
  generalize ringKrullDim (AdjoinRoot f) = d at *
  cases d with
  | bot => exact bot_le
  | coe d =>
    have hd : d + 1 ≤ (1 : ENat) + 1 := by
      exact WithBot.coe_le_coe.mp h
    exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hd)

private theorem constants {K : Type} [Field K] (q : (ℂ[X])[X] →+* K)
    (hq : Function.Surjective q) : Function.Surjective (q.comp (C.comp C)) := by
  have h₁ : (C : ℂ →+* ℂ[X]).FiniteType :=
    (RingHom.finiteType_algebraMap (A := ℂ) (B := ℂ[X])).mpr inferInstance
  have h₂ : (C : ℂ[X] →+* (ℂ[X])[X]).FiniteType :=
    (RingHom.finiteType_algebraMap (A := ℂ[X]) (B := (ℂ[X])[X])).mpr inferInstance
  have ht := (h₂.comp h₁).comp_surjective hq
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr ht).to_isIntegral).2

private theorem atPoint {K : Type} [CommRing K] (q : (ℂ[X])[X] →+* K) {a b : ℂ}
    (ha : q (C X) = q (C (C a))) (hb : q X = q (C (C b))) (p : (ℂ[X])[X]) :
    q p = q (C (C (p.eval₂ (evalRingHom a) b))) := by
  let i := q.comp (C.comp C)
  have e : q.comp C = i.comp (evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · intro c
      change q (C (C c)) = i (eval a (C c))
      rw [eval_C]
      rfl
    · change q (C X) = i (eval a X)
      rw [eval_X]
      exact ha
  have E : q = i.comp (eval₂RingHom (evalRingHom a) b) := by
    apply Polynomial.ringHom_ext
    · intro c
      change q (C c) = i (eval₂ (evalRingHom a) b (C c))
      rw [eval₂_C]
      exact DFunLike.congr_fun e c
    · change q X = i (eval₂ (evalRingHom a) b X)
      rw [eval₂_X]
      exact hb
  exact DFunLike.congr_fun E p

variable {f : (ℂ[X])[X]}

private theorem relation (g p r : (ℂ[X])[X]) :
    let q := (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk f g})).comp (AdjoinRoot.mk f)
    q p = q r ↔ ∃ u : (ℂ[X])[X], f ∣ p - r - g * u := by
  dsimp only [RingHom.comp_apply]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨u, AdjoinRoot.mk_eq_mk.mp (by rw [map_sub, map_mul, hz])⟩
  · rintro ⟨u, hu⟩
    refine ⟨AdjoinRoot.mk f u, ?_⟩
    rw [← map_sub, ← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hu


private theorem fromPrime (hf : Irreducible f) (g : (ℂ[X])[X])
    (hp : Prime (AdjoinRoot.mk f g)) : pointCertificate f := by
  let := AdjoinRoot.isDomain_of_prime hf.prime
  let := dimBound hf.ne_zero
  let I := Ideal.span {AdjoinRoot.mk f g}
  have hi : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hm : I.IsMaximal :=
    hi.isMaximal_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)
  let := Ideal.Quotient.field I
  let q := (Ideal.Quotient.mk I).comp (AdjoinRoot.mk f)
  have hs := constants q (Ideal.Quotient.mk_surjective.comp AdjoinRoot.mk_surjective)
  obtain ⟨a, ha⟩ := hs (q (C X))
  obtain ⟨b, hb⟩ := hs (q X)
  obtain ⟨u, hu⟩ := (relation (f := f) g (C X) (C (C a))).mp ha.symm
  obtain ⟨v, hv⟩ := (relation (f := f) g X (C (C b))).mp hb.symm
  have van (p : (ℂ[X])[X]) (h : q p = 0) : p.eval₂ (evalRingHom a) b = 0 := by
    apply (q.comp (C.comp C)).injective
    rw [map_zero]
    exact (atPoint q (a := a) (b := b) ha.symm hb.symm p).symm.trans h
  refine ⟨a, b, g, u, v, van f ?_, van g ?_, hu, hv⟩
  · simp only [q, RingHom.comp_apply, AdjoinRoot.mk_self, map_zero]
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem toPrime (hd : 0 < f.natDegree) (hc : pointCertificate f) :
    ∃ p : AdjoinRoot f, Prime p := by
  obtain ⟨a, b, g, u, v, hf, hg, hu, hv⟩ := hc
  let I := Ideal.span {AdjoinRoot.mk f g}
  let q := (Ideal.Quotient.mk I).comp (AdjoinRoot.mk f)
  have ha : q (C X) = q (C (C a)) := (relation (f := f) g _ _).mpr ⟨u, hu⟩
  have hb : q X = q (C (C b)) := (relation (f := f) g _ _).mpr ⟨v, hv⟩
  let e := AdjoinRoot.lift (evalRingHom a) b hf
  have he : I = RingHom.ker e := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      apply RingHom.mem_ker.mpr
      exact (AdjoinRoot.lift_mk hf g).trans hg
    · intro z hz
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      have hp : p.eval₂ (evalRingHom a) b = 0 :=
        (AdjoinRoot.lift_mk hf p).symm.trans (RingHom.mem_ker.mp hz)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q p = 0
      rw [atPoint q ha hb p, hp, map_zero, map_zero, map_zero]
  have hn : AdjoinRoot.mk f g ≠ 0 := by
    intro h
    have hdeg : f.degree ≠ 0 := by
      intro h0
      exact hd.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
    have hx := AdjoinRoot.mk_eq_mk.mpr hu
    rw [map_mul, h, zero_mul, map_sub, sub_eq_zero] at hx
    exact X_sub_C_ne_zero a (sub_eq_zero.mpr (AdjoinRoot.of.injective_of_degree_ne_zero hdeg hx))
  refine ⟨_, (Ideal.span_singleton_prime hn).mp ?_⟩
  change I.IsPrime
  rw [he]
  exact RingHom.ker_isPrime e

end Curve

theorem OMA.solution : type_of% @OMA.S_mo_269516_c2.main := by
  intro f hf hd
  constructor
  · intro h hc
    obtain ⟨p, hp⟩ := Curve.toPrime hd hc
    exact h p hp
  · intro h p hp
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective p
    exact h (Curve.fromPrime hf g hp)
