import OMAStatements.S_mo_320464_c2

namespace OMA.S_mo_320464_c2

open MvPolynomial

variable {n B d D : ℕ}

private def code (d : ℕ) (a : Fin n → ℕ) : ℕ :=
  ∑ i, (d + 2) ^ i.val * a i

private lemma code_succ (a : Fin (n+1) → ℕ) :
    code d a = a 0 + (d + 2) * code d (fun i : Fin n => a i.succ) := by
  simp [code, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, mul_assoc]

private lemma code_inj {a b : Fin n → ℕ} (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d)
    (he : code d a = code d b) : a = b := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [code_succ, code_succ] at he
    have h0 : a 0 = b 0 := by
      have hm := congrArg (· % (d + 2)) he
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a 0 < d + 2 by
        have := ha 0; omega), Nat.mod_eq_of_lt (show b 0 < d + 2 by have := hb 0; omega)] using hm
    rw [h0] at he
    have ht := ih (a := fun i => a i.succ) (b := fun i => b i.succ)
      (fun i => ha _) (fun i => hb _)
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 2) (Nat.add_left_cancel he))
    exact funext (Fin.cases h0 (fun i => congrFun ht i))

private lemma pack_coeff {p : Poly n} (hd : ∀ i, degreeOf i p ≤ d)
    {e : Fin n →₀ ℕ} (he : e ∈ p.support) :
    (pack n d p).coeff (code d e) = coeff e p := by
  have hmono (a : Fin n →₀ ℕ) (z : ℤ) :
      pack n d (monomial a z) = Polynomial.C z * Polynomial.X ^ code d a := by
    rw [pack, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_pow, code,
      ← Finset.prod_pow_eq_pow_sum]
    simp only [pow_mul]
  conv_lhs => rw [p.as_sum, map_sum]
  simp_rw [hmono]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem e he]
  · simp
  · intro a ha hne
    have hcode : code d a ≠ code d e := by
      intro h
      apply hne
      exact Finsupp.ext (congrFun (code_inj
        (fun i => degreeOf_le_iff.mp (hd i) a ha)
        (fun i => degreeOf_le_iff.mp (hd i) e he) h))
    simp [Ne.symm hcode]

private lemma pack_ne {p : Poly n} (hd : ∀ i, degreeOf i p ≤ d) (hp : p ≠ 0) :
    pack n d p ≠ 0 := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero hp
  intro h
  have hh := pack_coeff hd (mem_support_iff.mpr he)
  rw [h, Polynomial.coeff_zero] at hh
  exact he hh.symm

private lemma norm_natAbs_real (z : ℤ) : (z.natAbs : ℝ) = ‖z‖ := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma divisor_bound {f g : Polynomial ℤ} (hf : f ≠ 0) (hg : g ∣ f) (j : ℕ) :
    (g.coeff j).natAbs ≤ 2 ^ f.natDegree * ∑ i ∈ f.support, (f.coeff i).natAbs := by
  let v : ℤ →+* ℂ := Int.castRingHom ℂ
  have hv : Isometry v := Complex.isometry_intCast
  have hdeg : g.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hg hf
  have hM : g.mapMahlerMeasure v ≤ f.mapMahlerMeasure v := by
    obtain ⟨h, rfl⟩ := hg
    have hne := right_ne_zero_of_mul hf
    have hl : 1 ≤ h.leadingCoeff.natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne))
    have h1 : (1 : ℝ) ≤ ‖h.leadingCoeff‖ := by
      rw [← norm_natAbs_real]
      exact_mod_cast hl
    rw [Polynomial.mapMahlerMeasure_mul]
    exact le_mul_of_one_le_right (Polynomial.mapMahlerMeasure_nonneg _ _)
      (h1.trans (h.leadingCoeff_le_mapMahlerMeasure v hv))
  have hc : g.natDegree.choose j ≤ 2 ^ f.natDegree :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hdeg)
  have hsum := f.mapMahlerMeasure_le_sum_norm_coeff v hv
  rw [Polynomial.sum_def] at hsum
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_sum, norm_natAbs_real]
  simp_rw [norm_natAbs_real]
  exact (Polynomial.norm_coeff_le_choose_mul_mapMahlerMeasure v hv j g).trans
    (mul_le_mul (Nat.cast_le.mpr hc) (hM.trans hsum)
      (Polynomial.mapMahlerMeasure_nonneg _ _) (by positivity))

private lemma exp_mem {e : Fin n →₀ ℕ} :
    e ∈ exponents n d ↔ ∀ i, e i ≤ d := by
  rw [exponents, Finset.mem_Iic]
  exact Iff.rfl

private lemma box_mem {p : Poly n} :
    p ∈ box n B d ↔ (∀ e, (coeff e p).natAbs ≤ B) ∧ ∀ i, degreeOf i p ≤ d := by
  rw [box, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    let q : Poly n := ∑ e : ↥(exponents n d), monomial e.val (a e)
    have hout (e : Fin n →₀ ℕ) (he : e ∉ exponents n d) : coeff e q = 0 := by
      unfold q
      rw [coeff_sum]
      apply Finset.sum_eq_zero
      intro m _
      have hne : m.val ≠ e := fun h => he (h ▸ m.property)
      simp [coeff_monomial, hne]
    constructor
    · intro e
      change (coeff e q).natAbs ≤ B
      by_cases he : e ∈ exponents n d
      · let m : ↥(exponents n d) := ⟨e, he⟩
        have hc : coeff e q = a m := by
          unfold q
          rw [coeff_sum, Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
          · simp [coeff_monomial, m]
          · intro k _ hne
            have h : k.val ≠ e := fun hk => hne (Subtype.ext hk)
            simp [coeff_monomial, h]
        rw [hc]
        have ha' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha m)
        omega
      · simp [hout e he]
    · intro i
      refine degreeOf_le_iff.mpr fun e he => exp_mem.mp ?_ i
      by_contra h
      exact mem_support_iff.mp he (hout e h)
  · rintro ⟨hb, hd⟩
    refine ⟨fun e => coeff e.val p, Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro e
      apply Finset.mem_Icc.mpr
      have := hb e.val
      omega
    · rw [Finset.sum_coe_sort (exponents n d) (fun e => monomial e (coeff e p))]
      refine Eq.trans ?_ p.as_sum.symm
      symm
      apply Finset.sum_subset
      · exact fun e he => exp_mem.mpr fun i => degreeOf_le_iff.mp (hd i) e he
      · intro e _ he
        simp [notMem_support_iff.mp he]

private lemma factor_mem {p g : Poly n} (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p ≤ d) (hg : g ∣ p) :
    g ∈ box n (factorBound d p) d := by
  have hgd : ∀ i, degreeOf i g ≤ d := by
    obtain ⟨h, rfl⟩ := hg
    intro i
    have hi := hd i
    rw [degreeOf_mul_eq (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)] at hi
    exact (Nat.le_add_right _ _).trans hi
  refine box_mem.mpr ⟨fun e => ?_, hgd⟩
  by_cases he : e ∈ g.support
  · rw [← pack_coeff hgd he]
    exact divisor_bound (pack_ne hd hp) (map_dvd (pack n d) hg) _
  · simp [notMem_support_iff.mp he]

private lemma unit_iff {p : Poly n} : IsUnit p ↔ p = 1 ∨ p = -1 := by
  rw [isUnit_iff_eq_C_of_isReduced]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases Int.isUnit_iff.mp hz with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, isUnit_one, by simp⟩
    · exact ⟨-1, isUnit_one.neg, by simp⟩

private lemma candidate_iff (p : Poly n) :
    p ∈ candidates n B d D ↔ admissible B d D p := by
  rw [candidates, Finset.mem_filter, box_mem]
  constructor
  · rintro ⟨⟨hb, hd⟩, hD, hp, h1, hm, ht⟩
    refine ⟨hb, hd, hD, irreducible_iff.mpr ⟨?_, ?_⟩⟩
    · rw [unit_iff]
      exact not_or.mpr ⟨h1, hm⟩
    · intro g h he
      by_contra hn
      rw [unit_iff, unit_iff, not_or, not_or, not_or] at hn
      have hg := factor_mem hp hd (show g ∣ p from ⟨h, he⟩)
      have hh := factor_mem hp hd (show h ∣ p from ⟨g, he.trans (mul_comm _ _)⟩)
      exact (Finset.eq_empty_iff_forall_notMem.mp ht (g, h))
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩,
          he, hn.1.1, hn.1.2, hn.2.1, hn.2.2⟩)
  · rintro ⟨hb, hd, hD, hir⟩
    have hu := mt unit_iff.mpr hir.not_isUnit
    refine ⟨⟨hb, hd⟩, hD, hir.ne_zero, (not_or.mp hu).1, (not_or.mp hu).2, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨g,h⟩ hm
    obtain ⟨_, he, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hm
    rcases (irreducible_iff.mp hir).2 he with hg | hh
    · exact (not_or.mpr ⟨h1,h2⟩) (unit_iff.mp hg)
    · exact (not_or.mpr ⟨h3,h4⟩) (unit_iff.mp hh)

private lemma count_le {p : Poly n} (hp : p ≠ 0) (ℓ : ℕ) :
    rootCount ℓ p * (2 * ℓ + 1) ≤ p.totalDegree * (2 * ℓ + 1) ^ n := by
  let S := Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)
  have hc : S.card = 2 * ℓ + 1 := by
    unfold S
    rw [Int.card_Icc]
    omega
  have h := schwartz_zippel_totalDegree hp S
  change (rootCount ℓ p : ℚ≥0) / (S.card : ℚ≥0) ^ n ≤
    (p.totalDegree : ℚ≥0) / (S.card : ℚ≥0) at h
  rw [hc, div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast h

end OMA.S_mo_320464_c2

open OMA.S_mo_320464_c2

theorem OMA.solution : type_of% @OMA.S_mo_320464_c2.main := by
  intro n B d D ℓ
  refine ⟨candidate_iff, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hne : (candidates n B d D).Nonempty := ⟨p, (candidate_iff p).mpr hp⟩
    obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup _ hne (rootCount ℓ)
    refine ⟨⟨q, (candidate_iff q).mp hq, he.symm⟩, ?_⟩
    rintro k ⟨r, hr, rfl⟩
    exact Finset.le_sup (f := rootCount ℓ) ((candidate_iff r).mpr hr)
  · unfold answer
    rcases (candidates n B d D).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup _ h (rootCount ℓ)
    obtain ⟨_, _, hD, hir⟩ := (candidate_iff q).mp hq
    rw [he, ← hD]
    exact count_le hir.ne_zero ℓ

