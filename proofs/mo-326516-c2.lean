import OMAStatements.S_mo_326516_c2

open OMA.S_mo_326516_c2 PowerSeries

private theorem splitPoly (f : SignedCoefficients) :
    ∃ a b, f = signed a - signed b := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    refine ⟨MvPolynomial.C z.toNat, MvPolynomial.C (-z).toNat, ?_⟩
    unfold signed
    rw [MvPolynomial.map_C, MvPolynomial.map_C, ← map_sub]
    congr 1
    change z = (z.toNat : ℤ) - ((-z).toNat : ℤ)
    omega
  | add f g hf hg =>
    obtain ⟨a,b,rfl⟩ := hf
    obtain ⟨c,d,rfl⟩ := hg
    exact ⟨a+c,b+d, by rw [map_add, map_add]; ring⟩
  | mul_X f i hf =>
    obtain ⟨a,b,rfl⟩ := hf
    refine ⟨a * MvPolynomial.X i, b * MvPolynomial.X i, ?_⟩
    rw [sub_mul, map_mul, map_mul]
    simp [signed]

private theorem splitSeries (f : PowerSeries SignedCoefficients) :
    ∃ a b, f = map signed a - map signed b := by
  choose a b h using fun n => splitPoly (coeff n f)
  refine ⟨mk a, mk b, ?_⟩
  ext n : 1
  simp only [map_sub, coeff_map, coeff_mk, h]

private theorem balance {R : Type*} [CommRing R] (a b x p u v : R) :
    a - b = (x - p) * (v - u) ↔ a + x*u + p*v = b + x*v + p*u := by
  constructor <;> intro h <;> linear_combination h

private theorem carries (p : OrdinalCoefficients) (a b : PowerSeries OrdinalCoefficients) :
    specialize p a = specialize p b ↔
      ∃ u v : PowerSeries OrdinalCoefficients,
        a + X * u + C p * v = b + X * v + C p * u := by
  have inj : Function.Injective (map signed) :=
    map_injective signed (MvPolynomial.map_injective _ (by
      intro x y h
      exact Nat.cast_injective (R := ℤ) h))
  simp only [specialize, RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨v,u,rfl⟩ := splitSeries f
    refine ⟨u,v,inj ?_⟩
    simp only [map_add, map_mul, map_X, map_C]
    exact (balance _ _ _ _ _ _).mp h
  · rintro ⟨u,v,h⟩
    refine ⟨map signed v - map signed u, (balance _ _ _ _ _ _).mpr ?_⟩
    simpa only [map_add, map_mul, map_X, map_C] using congrArg (map signed) h

private theorem finitePart (p : OrdinalCoefficients) (hp : 0 < MvPolynomial.constantCoeff p) :
    ∃ q, p = 1 + q := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    simp at hp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨MvPolynomial.C k, by rw [Nat.succ_eq_add_one, map_add, map_one, add_comm]⟩
  | add a b ha hb =>
    rw [map_add] at hp
    rcases Nat.add_pos_iff_pos_or_pos.mp hp with h|h
    · obtain ⟨q,rfl⟩ := ha h
      exact ⟨q+b, add_assoc ..⟩
    · obtain ⟨q,rfl⟩ := hb h
      exact ⟨a+q, by ac_rfl⟩
  | mul_X a i _ => simp at hp

private theorem geometric :
    ∃ g : PowerSeries OrdinalCoefficients, 1 + X*g = g := by
  refine ⟨mk (fun _ => 1), ?_⟩
  ext n : 1
  cases n with
  | zero => rw [map_add, coeff_mk, coeff_zero_eq_constantCoeff]; simp
  | succ n => simp [coeff_succ_X_mul]

private theorem necessary (p : OrdinalCoefficients)
    (h : ∀ a : OrdinalQuotient p, ∃ b, a + b = 0) :
    0 < MvPolynomial.constantCoeff p := by
  obtain ⟨⟨_,s,rfl⟩,hs⟩ := h 1
  replace hs := congrArg Subtype.val hs
  change (1 : SignedQuotient p) + specialize p s = 0 at hs
  have e : specialize p (1+s) = specialize p 0 := by
    rw [map_add, map_one, map_zero, hs]
  obtain ⟨u,v,hu⟩ := (carries p _ _).mp e
  by_contra! hp
  have hz := Nat.eq_zero_of_le_zero hp
  have he := congrArg (fun f => MvPolynomial.constantCoeff (constantCoeff f)) hu
  simp [hz] at he

private theorem sufficient (p : OrdinalCoefficients) (hp : 0 < MvPolynomial.constantCoeff p) :
    Nonempty (OrdinalQuotient p ≃+* SignedQuotient p) := by
  obtain ⟨q,hq⟩ := finitePart p hp
  obtain ⟨g,hg⟩ := geometric
  have negOne : specialize p (C q * g) = -1 := by
    have e : specialize p (1 + C q * g) = specialize p 0 := by
      apply (carries p _ _).mpr
      refine ⟨g,0,?_⟩
      simp only [hq, map_add, map_one, add_mul, one_mul, mul_zero, add_zero, zero_add]
      rw [add_right_comm, hg]
    rw [map_add, map_one, map_zero] at e
    exact eq_neg_of_add_eq_zero_right e
  refine ⟨RingEquiv.ofBijective (OrdinalQuotient p).subtype ⟨Subtype.val_injective, ?_⟩⟩
  intro y
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a,b,rfl⟩ := splitSeries f
  refine ⟨⟨_, a + C q * g * b, rfl⟩, ?_⟩
  change specialize p (a + C q * g * b) = Ideal.Quotient.mk _ _
  rw [map_add, map_mul, negOne, map_sub]
  have identity {R : Type 1} [CommRing R] (x y : R) : x + (-1) * y = x - y := by ring
  exact identity (specialize p a) (specialize p b)

theorem OMA.solution : type_of% @OMA.S_mo_326516_c2.main := by
  intro p
  have transfer : Nonempty (OrdinalQuotient p ≃+* SignedQuotient p) →
      ∀ a : OrdinalQuotient p, ∃ b, a + b = 0 := by
    rintro ⟨e⟩ a
    refine ⟨e.symm (-e a), e.injective ?_⟩
    rw [map_add, e.apply_symm_apply, add_neg_cancel, map_zero]
  exact ⟨carries p, ⟨necessary p, fun h => transfer (sufficient p h)⟩,
    ⟨fun h => necessary p (transfer h), sufficient p⟩⟩
