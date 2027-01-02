import OMAStatements.S_mo_480839_c2
import Mathlib

open MvPolynomial

namespace TwistedCone

open OMA.S_mo_480839_c2

/-- Krull dimension is invariant under injective integral extensions of domains. -/
theorem dim_integral (B S : Type) [CommRing B] [CommRing S] [IsDomain S] [Algebra B S]
    [Algebra.IsIntegral B S] (hinj : Function.Injective (algebraMap B S)) :
    ringKrullDim B = ringKrullDim S := by
  apply le_antisymm
  · refine iSup_le fun l => ?_
    obtain ⟨Q, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S)
      l.head.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
    have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B S))
      fun P Q h => Ideal.IsIntegral.comap_lt_comap h

variable {k : Type} [Field k] {m : ℕ}

/-- The variable `xᵢ`. -/
noncomputable abbrev x (i : Fin 4) : R k m := X (Sum.inl i)

theorem param_x (i : Fin 4) : param k m (x i) = X (Sum.inl 0) ^ (3 - (i : ℕ)) * X (Sum.inl 1) ^ (i : ℕ) := by
  simp [param]

theorem param_z (j : Fin m) : param k m (X (Sum.inr j)) = X (Sum.inr j) := by simp [param]

theorem dim_eq : ringKrullDim (R k m ⧸ I k m) = m + 2 := by
  let φ : (R k m ⧸ I k m) →ₐ[k] MvPolynomial (Fin 2 ⊕ Fin m) k := Ideal.kerLiftAlg (param k m)
  have hφ : Function.Injective φ := Ideal.kerLiftAlg_injective _
  have hmk : ∀ f, φ (Ideal.Quotient.mk _ f) = param k m f := fun f => rfl
  let _ : Algebra (R k m ⧸ I k m) (MvPolynomial (Fin 2 ⊕ Fin m) k) := φ.toRingHom.toAlgebra
  have hal : ∀ a, algebraMap (R k m ⧸ I k m) (MvPolynomial (Fin 2 ⊕ Fin m) k) a = φ a := fun _ => rfl
  have himg : ∀ f, IsIntegral (R k m ⧸ I k m) (param k m f) := fun f => by
    rw [← hmk, ← hal]; exact isIntegral_algebraMap
  have hint : Algebra.IsIntegral (R k m ⧸ I k m) (MvPolynomial (Fin 2 ⊕ Fin m) k) := by
    refine ⟨fun f => ?_⟩
    induction f using MvPolynomial.induction_on with
    | C a =>
      have := himg (C a)
      rwa [show param k m (C a) = C a by simp [param]] at this
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      refine hp.mul ?_
      rcases i with i | j
      · refine IsIntegral.of_pow (n := 3) (by norm_num) ?_
        fin_cases i
        · simpa [param_x] using himg (x 0)
        · simpa [param_x] using himg (x 3)
      · simpa [param_z] using himg (X (Sum.inr j))
  rw [dim_integral _ _ hφ, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp [add_comm]

/-! ### Homogeneity -/

open Polynomial in
/-- Rescaled parametrisation. -/
noncomputable def psi (k : Type) [Field k] (m : ℕ) : R k m →ₐ[k] (MvPolynomial (Fin 2 ⊕ Fin m) k)[X] :=
  MvPolynomial.aeval fun i => Polynomial.X ^ 3 * Polynomial.C (param k m (MvPolynomial.X i))

theorem psi_homog {d : ℕ} {g : R k m} (hg : g.IsHomogeneous d) :
    psi k m g = Polynomial.X ^ (3 * d) * Polynomial.C (param k m g) := by
  have h1 : psi k m g = ∑ e ∈ g.support, Polynomial.X ^ (3 * d) *
      Polynomial.C (param k m (monomial e (coeff e g))) := by
    conv_lhs => rw [g.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hdeg : ∑ i ∈ e.support, e i = d := by
      have := hg (mem_support_iff.1 he)
      have h2 : e.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
      exact h2
    rw [psi, aeval_monomial, monomial_eq, map_mul, map_mul]
    simp only [Finsupp.prod, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    rw [show (∏ i ∈ e.support, ((Polynomial.X : Polynomial (MvPolynomial (Fin 2 ⊕ Fin m) k)) ^ 3) ^ e i) =
      Polynomial.X ^ (3 * d) by
        rw [Finset.prod_pow_eq_pow_sum, hdeg, pow_mul]]
    have : param k m (C (coeff e g)) = C (coeff e g) := by simp [param]
    rw [this]
    have h3 : algebraMap k (Polynomial (MvPolynomial (Fin 2 ⊕ Fin m) k)) (coeff e g) =
      Polynomial.C (C (coeff e g)) := rfl
    rw [h3]
    ring
  rw [h1, ← Finset.mul_sum, ← map_sum, ← map_sum, ← g.as_sum]

theorem psi_ker {f : R k m} (hf : f ∈ I k m) : psi k m f = 0 := by
  let τ : MvPolynomial (Fin 2 ⊕ Fin m) k →ₐ[k] Polynomial (MvPolynomial (Fin 2 ⊕ Fin m) k) :=
    aeval (Sum.elim (fun i => Polynomial.X * Polynomial.C (X (Sum.inl i)))
      (fun j => Polynomial.X ^ 3 * Polynomial.C (X (Sum.inr j))))
  have h : τ.comp (param k m) = psi k m := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rcases i with i | j
    · rw [AlgHom.comp_apply, psi, aeval_X, param_x]
      fin_cases i <;> simp [τ] <;> ring
    · rw [AlgHom.comp_apply, psi, aeval_X, param_z]
      simp [τ]
  have h0 : param k m f = 0 := hf
  rw [← h, AlgHom.comp_apply, h0, map_zero]

theorem homog_mem {f : R k m} (hf : f ∈ I k m) (d : ℕ) : homogeneousComponent d f ∈ I k m := by
  have h := psi_ker hf
  rw [← sum_homogeneousComponent f, map_sum] at h
  simp_rw [psi_homog (homogeneousComponent_isHomogeneous _ f)] at h
  have h2 := congrArg (fun P => Polynomial.coeff P (3 * d)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C,
    Polynomial.coeff_zero] at h2
  by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single d] at h2
    · change param k m _ = 0
      simpa using h2
    · intro e _ hed
      split_ifs with h3 h4
      · omega
      · rfl
      · rfl
    · exact fun h => absurd hd h
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hd)]
    exact Ideal.zero_mem _

/-! ### The quadrics and the two forms -/

theorem quad_mem : (x 0 * x 2 - x 1 ^ 2 : R k m) ∈ I k m ∧ (x 1 * x 3 - x 2 ^ 2 : R k m) ∈ I k m ∧
    (x 0 * x 3 - x 1 * x 2 : R k m) ∈ I k m := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change param k m _ = 0
    simp only [map_sub, map_mul, map_pow, param_x]
    norm_num
    ring

/-- A point where the three quadrics vanish lies on the cone. -/
theorem points {F : Type} [Field F] [IsAlgClosed F] {a b c d : F} (eA : a * c - b ^ 2 = 0)
    (eB : b * d - c ^ 2 = 0) (eC : a * d - b * c = 0) :
    ∃ s t : F, a = s ^ 3 ∧ b = s ^ 2 * t ∧ c = s * t ^ 2 ∧ d = t ^ 3 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq d (n := 3) (by norm_num)
  by_cases hd : d = 0
  · subst hd
    have hc : c = 0 := by simpa using eB
    subst hc
    have hb : b = 0 := by simpa using eA
    subst hb
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 3) (by norm_num)
    exact ⟨s, 0, hs.symm, by simp, by simp, by simp⟩
  · have ht0 : t ≠ 0 := by rintro rfl; exact hd (by rw [← ht]; simp)
    subst ht
    refine ⟨c / t ^ 2, t, ?_, ?_, ?_, rfl⟩
    · have hb : b = c ^ 2 / t ^ 3 := by rw [eq_div_iff hd]; linear_combination eB
      have ha : a = b * c / t ^ 3 := by rw [eq_div_iff hd]; linear_combination eC
      rw [ha, hb]; field_simp
    · have hb : b = c ^ 2 / t ^ 3 := by rw [eq_div_iff hd]; linear_combination eB
      rw [hb]; field_simp
    · field_simp


theorem radical_eq : I k m = (Ideal.span {x 0 * x 2 - x 1 ^ 2,
    x 0 * x 3 ^ 2 - 2 * x 1 * x 2 * x 3 + x 2 ^ 3}).radical := by
  have hprime : (I k m).IsPrime := RingHom.ker_isPrime _
  apply le_antisymm
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hP, hPp⟩
    have hA : (x 0 * x 2 - x 1 ^ 2 : R k m) ∈ P := hP (Ideal.subset_span (by simp))
    have hg : (x 0 * x 3 ^ 2 - 2 * x 1 * x 2 * x 3 + x 2 ^ 3 : R k m) ∈ P :=
      hP (Ideal.subset_span (by simp))
    have hB : (x 1 * x 3 - x 2 ^ 2 : R k m) ∈ P := hPp.mem_of_pow_mem 2 (by
      have : (x 1 * x 3 - x 2 ^ 2 : R k m) ^ 2 = x 2 * (x 0 * x 3 ^ 2 - 2 * x 1 * x 2 * x 3 + x 2 ^ 3) -
        x 3 ^ 2 * (x 0 * x 2 - x 1 ^ 2) := by ring
      rw [this]; exact P.sub_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hA))
    have hC : (x 0 * x 3 - x 1 * x 2 : R k m) ∈ P := hPp.mem_of_pow_mem 2 (by
      have : (x 0 * x 3 - x 1 * x 2 : R k m) ^ 2 = x 0 * (x 0 * x 3 ^ 2 - 2 * x 1 * x 2 * x 3 + x 2 ^ 3) -
        x 2 ^ 2 * (x 0 * x 2 - x 1 ^ 2) := by ring
      rw [this]; exact P.sub_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hA))
    -- the generic point of `P` lies on the cone, over an algebraically closed field
    let K := AlgebraicClosure (FractionRing (R k m ⧸ P))
    let θ : R k m →ₐ[k] K :=
      (IsScalarTower.toAlgHom k (R k m ⧸ P) K).comp (Ideal.Quotient.mkₐ k P)
    have hθ : ∀ f, θ f = 0 ↔ f ∈ P := fun f => by
      have hi : Function.Injective (algebraMap (R k m ⧸ P) K) := by
        rw [IsScalarTower.algebraMap_eq (R k m ⧸ P) (FractionRing (R k m ⧸ P)) K]
        exact (algebraMap (FractionRing (R k m ⧸ P)) K).injective.comp (IsFractionRing.injective _ _)
      change algebraMap (R k m ⧸ P) K (Ideal.Quotient.mk P f) = 0 ↔ _
      rw [map_eq_zero_iff _ hi, Ideal.Quotient.eq_zero_iff_mem]
    have eA := (hθ _).2 hA
    have eB := (hθ _).2 hB
    have eC := (hθ _).2 hC
    simp only [map_sub, map_mul, map_pow] at eA eB eC
    obtain ⟨s, t, h0, h1, h2, h3⟩ : ∃ s t : K, θ (x 0) = s ^ 3 ∧ θ (x 1) = s ^ 2 * t ∧
        θ (x 2) = s * t ^ 2 ∧ θ (x 3) = t ^ 3 := by
      exact points eA eB eC
    let ev : MvPolynomial (Fin 2 ⊕ Fin m) k →ₐ[k] K :=
      aeval (Sum.elim ![s, t] fun j => θ (X (Sum.inr j)))
    have hev : ev.comp (param k m) = θ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rcases i with i | j
      · rw [AlgHom.comp_apply, param_x]
        fin_cases i
        · simpa [ev] using h0.symm
        · simpa [ev] using h1.symm
        · simpa [ev] using h2.symm
        · simpa [ev] using h3.symm
      · rw [AlgHom.comp_apply, param_z]
        simp [ev]
    intro f hf
    have h0 : param k m f = 0 := hf
    rw [← hθ, ← hev, AlgHom.comp_apply, h0, map_zero]
  · rw [hprime.radical_le_iff, Ideal.span_le]
    obtain ⟨hA, hB, hC⟩ := quad_mem (k := k) (m := m)
    rintro f (rfl | rfl)
    · exact hA
    · have : (x 0 * x 3 ^ 2 - 2 * x 1 * x 2 * x 3 + x 2 ^ 3 : R k m) =
        x 3 * (x 0 * x 3 - x 1 * x 2) - x 2 * (x 1 * x 3 - x 2 ^ 2) := by ring
      rw [this]
      exact (I k m).sub_mem ((I k m).mul_mem_left _ hC) ((I k m).mul_mem_left _ hB)

/-! ### Two polynomials do not suffice -/

/-- Exponents of the parametrisation. -/
noncomputable def ex (m : ℕ) : Fin 4 ⊕ Fin m → (Fin 2 ⊕ Fin m →₀ ℕ) :=
  Sum.elim (fun i => Finsupp.single (Sum.inl 0) (3 - (i : ℕ)) + Finsupp.single (Sum.inl 1) (i : ℕ))
    (fun j => Finsupp.single (Sum.inr j) 1)

theorem param_X (i : Fin 4 ⊕ Fin m) : param k m (X i) = monomial (ex m i) 1 := by
  rcases i with i | j
  · rw [param_x, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]; rfl
  · rw [param_z]; rfl

theorem ex_inj : Function.Injective (ex m) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · have := DFunLike.congr_fun h (Sum.inl 1)
    simp [ex] at this
    rw [Fin.ext this]
  · have h1 := DFunLike.congr_fun h (Sum.inl 1)
    have h2 := DFunLike.congr_fun h (Sum.inl 0)
    simp [ex] at h1 h2
    have := a.2
    exfalso; omega
  · have h1 := DFunLike.congr_fun h (Sum.inl 1)
    have h2 := DFunLike.congr_fun h (Sum.inl 0)
    simp [ex] at h1 h2
    have := b.2
    exfalso; omega
  · have := DFunLike.congr_fun h (Sum.inr a)
    simp [ex, Finsupp.single_apply] at this
    rw [this]

/-- The ideal contains no constants and no linear forms. -/
theorem low_coeff {f : R k m} (hf : f ∈ I k m) {e : Fin 4 ⊕ Fin m →₀ ℕ} (he : e.degree < 2) :
    coeff e f = 0 := by
  have hc : e.degree = 0 ∨ e.degree = 1 := by omega
  rcases hc with hc | hc
  · have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).1 hc
    subst he0
    have h := homog_mem hf 0
    rw [homogeneousComponent_zero] at h
    have h2 : param k m (C (coeff 0 f)) = 0 := h
    simpa [param] using h2
  · have h := homog_mem hf 1
    have hh := homogeneousComponent_isHomogeneous 1 f
    have hs : homogeneousComponent 1 f ∈ Submodule.span k (Set.range (X : _ → R k m)) := by
      rw [← homogeneousSubmodule_one_eq_span_X]; exact hh
    obtain ⟨c, hcs⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hs
    have h0 : param k m (homogeneousComponent 1 f) = 0 := h
    have hz : ∀ i, c i = 0 := by
      intro i
      rw [← hcs, map_sum] at h0
      have h3 := congrArg (coeff (ex m i)) h0
      classical
      simp only [map_smul, param_X, coeff_sum, coeff_smul, coeff_monomial, ex_inj.eq_iff, coeff_zero,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
      exact h3
    have h4 : homogeneousComponent 1 f = 0 := by rw [← hcs]; simp [hz]
    have h5 := congrArg (coeff e) h4
    rwa [coeff_homogeneousComponent, if_pos hc, coeff_zero] at h5

theorem coeff_two {a p : R k m} (ha : a ∈ I k m) {n : Fin 4 ⊕ Fin m →₀ ℕ} (hn : n.degree = 2) :
    coeff n (p * a) = coeff 0 p * coeff n a := by
  classical
  rw [coeff_mul, Finset.sum_eq_single ((0 : Fin 4 ⊕ Fin m →₀ ℕ), n)]
  · rintro ⟨i, j⟩ hij hne
    have hadd : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have hdeg : i.degree + j.degree = 2 := by rw [← hn, ← hadd, map_add]
    have hi : i ≠ 0 := by
      rintro rfl
      exact hne (by rw [← hadd, zero_add])
    have hi' : i.degree ≠ 0 := fun h => hi ((Finsupp.degree_eq_zero_iff i).1 h)
    rw [low_coeff ha (show j.degree < 2 by omega), mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n)) h

/-- Exponent of `xᵢ xⱼ`. -/
noncomputable def pr (m : ℕ) (i j : Fin 4) : Fin 4 ⊕ Fin m →₀ ℕ :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1

theorem coeff_pr (a b i j : Fin 4) : coeff (pr m a b) (x i * x j : R k m) =
    if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0 := by
  classical
  have hm : (x i * x j : R k m) = monomial (pr m i j) 1 := by
    rw [pr, ← one_mul (1 : k), ← monomial_mul]; rfl
  rw [hm, coeff_monomial]
  clear hm
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    have h1 : ∀ r : Fin 4, (if i = r then 1 else 0) + (if j = r then 1 else 0) =
        (if a = r then 1 else 0) + (if b = r then 1 else 0) := fun r => by
      have := DFunLike.congr_fun h (Sum.inl r)
      simpa [pr, Finsupp.single_apply] using this
    clear h
    revert h1
    revert a b i j
    decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [pr, pr, add_comm]

theorem not_two (a b : R k m) : I k m ≠ Ideal.span {a, b} := by
  intro h
  have ha : a ∈ I k m := by rw [h]; exact Ideal.subset_span (by simp)
  have hb : b ∈ I k m := by rw [h]; exact Ideal.subset_span (by simp)
  obtain ⟨hA, hB, hC⟩ := quad_mem (k := k) (m := m)
  have hdeg : ∀ i j, (pr m i j).degree = 2 := fun i j => by simp [pr]
  have key : ∀ f ∈ I k m, ∃ p q : k, ∀ i j, coeff (pr m i j) f =
      p * coeff (pr m i j) a + q * coeff (pr m i j) b := by
    intro f hf
    rw [h, Ideal.mem_span_pair] at hf
    obtain ⟨p, q, rfl⟩ := hf
    exact ⟨coeff 0 p, coeff 0 q, fun i j => by
      rw [coeff_add, coeff_two ha (hdeg i j), coeff_two hb (hdeg i j)]⟩
  obtain ⟨p1, q1, e1⟩ := key _ hA
  obtain ⟨p2, q2, e2⟩ := key _ hB
  obtain ⟨p3, q3, e3⟩ := key _ hC
  simp only [pow_two, coeff_sub, coeff_pr] at e1 e2 e3
  have a1 := e1 0 2
  have a2 := e1 1 3
  have a3 := e1 0 3
  have b1 := e2 0 2
  have b2 := e2 1 3
  have b3 := e2 0 3
  have c1 := e3 0 2
  have c2 := e3 1 3
  have c3 := e3 0 3
  simp only [Fin.isValue, Fin.reduceEq, and_true, and_false, true_and, or_false, false_or, or_self,
    if_true, if_false, sub_zero] at a1 a2 a3 b1 b2 b3 c1 c2 c3
  generalize coeff (pr m 0 2) a = u1 at *
  generalize coeff (pr m 1 3) a = u2 at *
  generalize coeff (pr m 0 3) a = u3 at *
  generalize coeff (pr m 0 2) b = v1 at *
  generalize coeff (pr m 1 3) b = v2 at *
  generalize coeff (pr m 0 3) b = v3 at *
  have det : (p1 * u1 + q1 * v1) * ((p2 * u2 + q2 * v2) * (p3 * u3 + q3 * v3) -
        (p2 * u3 + q2 * v3) * (p3 * u2 + q3 * v2)) -
      (p1 * u2 + q1 * v2) * ((p2 * u1 + q2 * v1) * (p3 * u3 + q3 * v3) -
        (p2 * u3 + q2 * v3) * (p3 * u1 + q3 * v1)) +
      (p1 * u3 + q1 * v3) * ((p2 * u1 + q2 * v1) * (p3 * u2 + q3 * v2) -
        (p2 * u2 + q2 * v2) * (p3 * u1 + q3 * v1)) = 0 := by ring
  rw [← a1, ← a2, ← a3, ← b1, ← b2, ← b3, ← c1, ← c2, ← c3] at det
  norm_num at det

end TwistedCone

open TwistedCone OMA.S_mo_480839_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_480839_c2.main := by
  intro k _ m
  refine ⟨RingHom.ker_isPrime _, fun f hf d => homog_mem hf d, dim_eq, fun h => by omega,
    ⟨_, _, ?_, ?_, radical_eq⟩, not_two⟩
  · exact ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)
  · have h1 : (x 0 * x 3 ^ 2 : R k m).IsHomogeneous 3 :=
      (isHomogeneous_X k _).mul ((isHomogeneous_X k _).pow 2)
    have h2 : (2 * x 1 * x 2 * x 3 : R k m).IsHomogeneous 3 := by
      have : (2 * x 1 * x 2 * x 3 : R k m) = C 2 * (x 1 * x 2 * x 3) := by
        rw [show (C 2 : R k m) = 2 from map_ofNat C 2]; ring
      rw [this]
      exact (((isHomogeneous_X k _).mul (isHomogeneous_X k _)).mul (isHomogeneous_X k _)).C_mul 2
    exact (h1.sub h2).add ((isHomogeneous_X k _).pow 3)
