import OMAStatements.S_mo_308032_c2

open OMA.S_mo_308032_c2
open scoped TensorProduct
open Filter NumberField

namespace MO308032
noncomputable section

/- 有限直积上的乘法算子是分块对角的。 -/
private theorem normPi (F : Type) [Field F] (ι : Type) [Fintype ι]
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]
    [∀ i, Module.Finite F (A i)] (x : ∀ i, A i) :
    Algebra.norm F x = ∏ i, Algebra.norm F (x i) := by
  classical
  revert A
  refine Fintype.induction_empty_option (P := fun I _ =>
    ∀ (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra F (B i)]
      [∀ i, Module.Finite F (B i)] (y : ∀ i, B i),
      Algebra.norm F y = ∏ i, Algebra.norm F (y i)) ?_ ?_ ?_ ι
  · intro α β fb e ih B _ _ _ y
    let := Fintype.ofEquiv β e.symm
    rw [← Algebra.norm_eq_of_algEquiv (AlgEquiv.piCongrLeft F B e).symm, ih]
    exact Fintype.prod_equiv e _ _ (fun i => rfl)
  · intro B _ _ _ y
    rw [Subsingleton.elim y 1, map_one, Fintype.prod_empty]
  · intro α _ ih B _ _ _ y
    let e : (∀ i, B i) ≃ₐ[F] B none × (∀ j, B (some j)) :=
      { RingEquiv.piOptionEquivProd with commutes' := fun _ => rfl }
    rw [← Algebra.norm_eq_of_algEquiv e, Fintype.prod_option,
        ← ih (fun i => B (some i)) (fun i => y (some i))]
    exact LinearMap.det_prodMap (Algebra.lmul F _ (y none))
      (Algebra.lmul F _ (fun i => y (some i)))

private theorem normTensor (F K : Type) [Field F] [CharZero F] [Field K] [NumberField K]
    (a : K) :
    Algebra.norm F ((1 : F) ⊗ₜ[ℚ] a) = (Algebra.norm ℚ a : F) := by
  have eq : Algebra.lmul F (F ⊗[ℚ] K) ((1 : F) ⊗ₜ[ℚ] a) =
      (Algebra.lmul ℚ K a).baseChange F := by
    ext x
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [Algebra.norm_apply, eq, LinearMap.det_baseChange, Algebra.norm_apply]
  rfl

private theorem normFactors (F A : Type) [Field F] [CommRing A] [Algebra F A]
    [Module.Finite F A] [IsReduced A] [Fintype (MaximalSpectrum A)] (x : A) :
    (∏ v : MaximalSpectrum A, Algebra.norm F (Ideal.Quotient.mk v.asIdeal x)) =
      Algebra.norm F x := by
  let := IsArtinianRing.of_finite F A
  let e := (IsArtinianRing.equivPi A).restrictScalars F
  rw [← Algebra.norm_eq_of_algEquiv e x, normPi]
  rfl

private theorem chi_sq {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ p = 1 := by
  rw [ZMod.χ₄_eq_neg_one_pow (hp.eq_two_or_odd.resolve_left h), ← mul_pow]
  simp

private theorem symbol_mul (p : ℕ) [hp : Fact p.Prime] {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    rationalSymbol p (x*y) = rationalSymbol p x * rationalSymbol p y := by
  by_cases h : p = 2
  · subst p
    have hu : dyadicPart (x*y) = dyadicPart x * dyadicPart y := by
      apply PadicInt.ext
      change x*y * (2 : ℚ_[2]) ^ (-(x*y).valuation) =
        x * 2 ^ (-x.valuation) * (y * 2 ^ (-y.valuation))
      simp only [Padic.valuation_mul hx hy, neg_add,
        zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
      ring
    simp [rationalSymbol, hu, -ZMod.χ₄_apply]
  · simp only [rationalSymbol, dif_neg h, Padic.valuation_mul hx hy, Int.even_add]
    by_cases h₁ : Even x.valuation <;> by_cases h₂ : Even y.valuation <;>
      simp [h₁, h₂, chi_sq hp.out h, -ZMod.χ₄_apply]

private theorem symbol_one (p : ℕ) [Fact p.Prime] : rationalSymbol p 1 = 1 := by
  by_cases h : p = 2
  · subst p
    have h1 : dyadicPart 1 = 1 := by
      apply PadicInt.ext
      simp [dyadicPart]
    simp [rationalSymbol, h1, -ZMod.χ₄_apply]
  · simp [rationalSymbol, h]

private theorem symbol_prod (p : ℕ) [Fact p.Prime] {ι : Type} (s : Finset ι) (f : ι → ℚ_[p])
    (h : ∏ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, rationalSymbol p (f i)) = rationalSymbol p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symbol_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    rw [Finset.prod_insert hi, Finset.prod_insert hi, symbol_mul p h₁ h₂, ih h₂]

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem above_eq {K : Type} [Field K] [NumberField K] {a : K} (ha : a ≠ 0)
    (p : Nat.Primes) :
    above a p = rationalSymbol p.val (Algebra.norm ℚ a : ℚ_[p.val]) := by
  let A := LocalAlgebra K p.val
  let := Algebra.FormallyUnramified.of_isSeparable ℚ K
  let : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field ℚ_[p.val] A
  let : IsArtinianRing A := IsArtinianRing.of_finite ℚ_[p.val] A
  let := Fintype.ofFinite (MaximalSpectrum A)
  have hn := normFactors ℚ_[p.val] A ((1 : ℚ_[p.val]) ⊗ₜ[ℚ] a)
  rw [normTensor] at hn
  unfold above hilbertNegOne
  rw [finprod_eq_prod_of_fintype, symbol_prod, hn]
  rw [hn]
  exact_mod_cast (Algebra.norm_ne_zero_iff.mpr ha : Algebra.norm ℚ a ≠ 0)

/- 有理数情形。奇素数 q 只在 q 与 2 处有可能贡献负号。 -/
private def partialProduct (s : Finset Nat.Primes) (x : ℚ) : ℤ :=
  ∏ p ∈ s, rationalSymbol p.val (x : ℚ_[p.val])

private theorem partial_mul (s : Finset Nat.Primes) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    partialProduct s (x*y) = partialProduct s x * partialProduct s y := by
  unfold partialProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Rat.cast_mul, symbol_mul _ (by exact_mod_cast hx) (by exact_mod_cast hy)]

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩

private theorem away {q : ℕ} (hq : q.Prime) (p : Nat.Primes)
    (h2 : p ≠ two) (hne : p ≠ ⟨q,hq⟩) :
    rationalSymbol p.val (q : ℚ_[p.val]) = 1 := by
  have h : p.val ≠ 2 := fun e => h2 (Subtype.ext e)
  have nd : ¬p.val ∣ q := fun d =>
    hne (Subtype.ext ((hq.dvd_iff_eq p.property.ne_one).mp d).symm)
  simp [rationalSymbol, h, Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd nd]

private theorem at_two (x : ℚ_[2]) :
    rationalSymbol 2 x = ZMod.χ₄ (PadicInt.toZModPow 2 (dyadicPart x)) := by
  simp [rationalSymbol, -ZMod.χ₄_apply]

private theorem prime_product {q : ℕ} (hq : q.Prime) :
    ∀ᶠ s : Finset Nat.Primes in atTop, partialProduct s q = 1 := by
  let Q : Nat.Primes := ⟨q,hq⟩
  filter_upwards [eventually_ge_atTop ({two, Q} : Finset Nat.Primes)] with s hs
  have h2 : two ∈ s := hs (by simp)
  have hQ : Q ∈ s := hs (by simp)
  unfold partialProduct
  simp only [Rat.cast_natCast]
  rw [← Finset.prod_erase_mul _ _ h2]
  by_cases he : q = 2
  · subst q
    rw [Finset.prod_eq_one (fun p hp =>
      away hq p (Finset.mem_erase.mp hp).1 (Finset.mem_erase.mp hp).1), one_mul]
    change rationalSymbol 2 ((2 : ℕ) : ℚ_[2]) = 1
    have hu : dyadicPart ((2 : ℕ) : ℚ_[2]) = 1 := by
      apply PadicInt.ext
      simp only [dyadicPart, Padic.valuation_p, PadicInt.coe_one]
      norm_num
    rw [at_two, hu, map_one, map_one]
  · have hne : Q ≠ two := fun e => he (congrArg Subtype.val e)
    rw [Finset.prod_eq_single_of_mem Q (Finset.mem_erase.mpr ⟨hne,hQ⟩)
      (fun p hp h => away hq p (Finset.mem_erase.mp hp).1 h)]
    let : Fact q.Prime := ⟨hq⟩
    change rationalSymbol q (q : ℚ_[q]) * rationalSymbol 2 (q : ℚ_[2]) = 1
    have hu : dyadicPart (q : ℚ_[2]) = (q : ℤ_[2]) := by
      apply PadicInt.ext
      have nd : ¬2 ∣ q := fun d => he ((hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp d)
      simp [dyadicPart, Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd nd]
    rw [at_two, hu, map_natCast]
    have hq' : rationalSymbol q (q : ℚ_[q]) = ZMod.χ₄ q := by
      simp [rationalSymbol, he, -ZMod.χ₄_apply]
    rw [hq']
    exact chi_sq hq he

private theorem nat_product (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ s : Finset Nat.Primes in atTop, partialProduct s n = 1 := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => exact Eventually.of_forall fun s => by simp [partialProduct, symbol_one]
  | prime_mul q n hq ih =>
    have hn' := (mul_ne_zero_iff.mp hn).2
    filter_upwards [prime_product hq, ih hn'] with s hs ht
    rw [Nat.cast_mul, partial_mul s (by exact_mod_cast hq.ne_zero)
      (by exact_mod_cast hn'), hs, ht, one_mul]

private theorem val_neg_one (p : ℕ) [Fact p.Prime] :
    Padic.valuation (-1 : ℚ_[p]) = 0 := by
  have h := Padic.valuation_mul (by norm_num : (-1 : ℚ_[p]) ≠ 0)
    (by norm_num : (-1 : ℚ_[p]) ≠ 0)
  rw [neg_one_mul, neg_neg, Padic.valuation_one] at h
  omega

private theorem neg_product :
    ∀ᶠ s : Finset Nat.Primes in atTop, partialProduct s (-1) = -1 := by
  filter_upwards [eventually_ge_atTop ({two} : Finset Nat.Primes)] with s hs
  unfold partialProduct
  simp only [Rat.cast_neg, Rat.cast_one]
  rw [Finset.prod_eq_single_of_mem two (hs (by simp))]
  · change rationalSymbol 2 (-1) = -1
    have hu : dyadicPart (-1) = -1 := by
      apply PadicInt.ext
      simp [dyadicPart, val_neg_one]
    rw [at_two, hu, map_neg, map_one]
    decide
  · intro p _ h
    have hn : p.val ≠ 2 := fun e => h (Subtype.ext e)
    simp [rationalSymbol, hn, val_neg_one]

private theorem rational_product (x : ℚ) (hx : x ≠ 0) :
    ∀ᶠ s : Finset Nat.Primes in atTop, partialProduct s x = if 0 < x then 1 else -1 := by
  have hn := Rat.num_ne_zero.mpr hx
  have hn' : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  filter_upwards [nat_product x.den x.den_ne_zero, nat_product x.num.natAbs hn', neg_product]
    with s hd hnabs hneg
  conv_lhs =>
    rw [← mul_one (partialProduct s x), ← hd, ← partial_mul s hx (by exact_mod_cast x.den_ne_zero),
      Rat.mul_den_eq_num]
  split
  · next h =>
      have he : (x.num.natAbs : ℤ) = x.num :=
        (Int.natCast_natAbs _).trans (abs_of_pos (Rat.num_pos.mpr h))
      rw [← he, Int.cast_natCast, hnabs]
  · next h =>
      have hnneg : x.num < 0 := lt_of_le_of_ne (le_of_not_gt (mt Rat.num_pos.mp h)) hn
      have he : (x.num : ℚ) = -1 * (x.num.natAbs : ℚ) := by
        rw [neg_one_mul, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hnneg,
          Int.cast_neg, neg_neg]
      rw [he, partial_mul s (by norm_num) (by exact_mod_cast hn'), hneg, hnabs, mul_one]

private theorem sign_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    (if 0 < ∏ i ∈ s, f i then (1 : ℤ) else -1) =
      ∏ i ∈ s, if 0 < f i then (1 : ℤ) else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]
    have hne : ∏ j ∈ s, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hf j
    rcases lt_or_gt_of_ne (hf i) with h | h <;> rcases lt_or_gt_of_ne hne with k | k
    · simp [h.not_gt, k.not_gt, mul_pos_of_neg_of_neg h k]
    · simp [h.not_gt, k, (mul_neg_of_neg_of_pos h k).not_gt]
    · simp [h, k.not_gt, (mul_neg_of_pos_of_neg h k).not_gt]
    · simp [h, k, mul_pos h k]

private theorem real_signs {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    {a : K} (ha : a ≠ 0) :
    (if 0 < Algebra.norm ℚ a then (1 : ℤ) else -1) =
      ∏ σ : K →ₐ[ℚ] ℂ, if 0 < (σ a).re then (1 : ℤ) else -1 := by
  have hr (σ : K →ₐ[ℚ] ℂ) : ((σ a).re : ℂ) = σ a := by
    have h := (IsTotallyReal.complexEmbedding_isReal σ.toRingHom).coe_embedding_apply a
    change _ = σ a at h
    rw [← h, Complex.ofReal_re]
  have hn : (Algebra.norm ℚ a : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, (σ a).re := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast, Complex.ofReal_prod]
    simp_rw [hr]
    exact Algebra.norm_eq_prod_embeddings ℚ ℂ a
  have hne (σ : K →ₐ[ℚ] ℂ) : (σ a).re ≠ 0 := by
    intro hz
    have hz' := hr σ
    rw [hz, Complex.ofReal_zero] at hz'
    exact ha (σ.injective (hz'.symm.trans (map_zero σ).symm))
  rw [← sign_prod Finset.univ _ hne, ← hn]
  simp only [Rat.cast_pos]

end
end MO308032

open MO308032 in
theorem OMA.solution : type_of% @OMA.S_mo_308032_c2.main := by
  intro K _ _ _ a ha
  refine ⟨?_, real_signs ha⟩
  filter_upwards [rational_product (Algebra.norm ℚ a) (Algebra.norm_ne_zero_iff.mpr ha)]
    with s hs
  exact (Finset.prod_congr rfl (fun p _ => above_eq ha p)).trans hs

