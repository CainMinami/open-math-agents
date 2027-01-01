import OMAStatements.S_mo_450037_c2

open MvPolynomial OMA.S_mo_450037_c2

namespace ProductProof

variable {K : Type} [Field K] {m n k : ℕ}

private theorem criterion (F : Fin n → MvPolynomial (Fin m) K)
    (h : ∀ s : Subsets n k, (∏ i ∈ s.val, F i) ∉
      Ideal.span (F '' {i | i ∉ s.val})) :
    LinearIndependent K (fun s : Subsets n k => ∏ i ∈ s.val, F i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc s
  let I := Ideal.span (F '' {i | i ∉ s.val})
  let q := Ideal.Quotient.mk I
  have e := congrArg q hc
  simp only [map_sum, map_zero, ← MvPolynomial.C_mul', map_mul] at e
  rw [Finset.sum_eq_single s] at e
  · by_contra hn
    apply h s
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change q _ = 0
    simpa [← mul_assoc, ← map_mul, hn] using congrArg (fun z => q (C (c s)⁻¹) * z) e
  · intro t _ ht
    have ns : ¬ t.val ⊆ s.val := fun sub =>
      ht (Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [s.property, t.property])))
    obtain ⟨i, hit, his⟩ := Finset.not_subset.mp ns
    have hz : q (F i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, his, rfl⟩)
    rw [map_prod, Finset.prod_eq_zero hit hz, mul_zero]
  · simp

private theorem separate (u : Fin n → Fin m → K)
    (hd : ∀ j, LinearIndependent K (fun i : {i : Fin n // i ≠ j} => u i.val))
    (a b : Fin n) (hab : a ≠ b) :
    ∃ f : (Fin m → K) →ₗ[K] K, f (u a) = 1 ∧
      ∀ i, i ≠ a → i ≠ b → f (u i) = 0 := by
  classical
  let D := {i : Fin n // i ≠ b}
  let v : D → Fin m → K := fun i => u i.val
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp (hd b))
  have ev (i : D) : g (u i.val) = Finsupp.single i 1 := by
    simpa [LinearMap.comp_apply, Finsupp.linearCombination_single, v] using
      DFunLike.congr_fun hg (Finsupp.single i 1)
  let A : D := ⟨a, hab⟩
  refine ⟨(Finsupp.lapply A).comp g, ?_, ?_⟩
  · change g (u A.val) A = 1
    rw [ev, Finsupp.single_eq_same]
  · intro i hi hj
    let B : D := ⟨i, hj⟩
    change g (u B.val) A = 0
    rw [ev, Finsupp.single_eq_of_ne (show A ≠ B from fun e => hi (congrArg Subtype.val e.symm))]

private theorem witness (u : Fin n → Fin m → K)
    (hd : ∀ j, LinearIndependent K (fun i : {i : Fin n // i ≠ j} => u i.val))
    (s : Subsets n 2) :
    ∃ f : (Fin m → K) →ₗ[K] K, ∀ i, f (u i) ≠ 0 ↔ i ∈ s.val := by
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp s.property
  obtain ⟨f,fa,hf⟩ := separate u hd a b hab
  obtain ⟨g,gb,hg⟩ := separate u hd b a hab.symm
  rw [hs]
  by_cases fb : f (u b) = 0
  · by_cases ga : g (u a) = 0
    · refine ⟨f + g, fun i => ?_⟩
      by_cases ia : i = a
      · subst i; simp [fa, ga]
      by_cases ib : i = b
      · subst i; simp [fb, gb]
      simp [ia, ib, hf i ia ib, hg i ib ia]
    · refine ⟨g, fun i => ?_⟩
      by_cases ia : i = a
      · subst i; simp [ga]
      by_cases ib : i = b
      · subst i; simp [gb]
      simp [ia, ib, hg i ib ia]
  · refine ⟨f, fun i => ?_⟩
    by_cases ia : i = a
    · subst i; simp [fa]
    by_cases ib : i = b
    · subst i; simp [fb]
    simp [ia, ib, hf i ia ib]

private theorem squares (u : Fin n → Fin m → K)
    (hd : ∀ j, LinearIndependent K (fun i : {i : Fin n // i ≠ j} => u i.val)) :
    LinearIndependent K (fun s : Subsets n 2 => ∏ i ∈ s.val, form (u i) ^ 2) := by
  apply criterion (fun i => form (u i) ^ 2)
  intro s
  obtain ⟨f,hf⟩ := witness u hd s
  let x := fun j => f (Pi.basisFun K (Fin m) j)
  have ev (i : Fin n) : eval x (form (u i)) = f (u i) := by
    simpa [form, x, map_sum, Pi.basisFun_repr] using
      congrArg f ((Pi.basisFun K (Fin m)).sum_repr (u i))
  have le : Ideal.span ((fun i => form (u i) ^ 2) '' {i | i ∉ s.val}) ≤
      RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hz : f (u i) = 0 := by_contra fun hn => hi ((hf i).mp hn)
    simp [RingHom.mem_ker, ev, hz]
  intro h
  have z := RingHom.mem_ker.mp (le h)
  rw [map_prod] at z
  exact Finset.prod_ne_zero_iff.mpr (fun i hi => by
    rw [map_pow, ev]; exact pow_ne_zero _ ((hf i).mpr hi)) z

end ProductProof

theorem OMA.solution : type_of% @OMA.S_mo_450037_c2.main := by
  constructor
  · intro K inst m n k d F _ _ _ _ _ h
    exact ProductProof.criterion F h
  · intro K inst m n u _ _ h
    exact ProductProof.squares u h
