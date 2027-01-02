import OMAStatements.S_mo_265687_c2

open OMA.S_mo_265687_c2 Polynomial Finset IsLocalRing

/- 圆分乘积给出 p = (1−ζ)^(p−1) P。Wilson 定理给出 P 的剩余类为 −1，
故 X^(p−1) + P 在剩余域中有单根 1，可提升到整数环。 -/
private theorem cycloRoot {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]
    [IsDomain B] [CharZero B] [HenselianLocalRing B] [CharP (ResidueField B) p]
    {ζ : B} (hζ : IsPrimitiveRoot ζ p) : ∃ π : B, π ^ (p - 1) = -(p : B) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hn : p - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hp.out.one_lt)
  let P : B := ∏ i ∈ range (p - 1), ∑ j ∈ range (i + 1), ζ ^ j
  have hfactor : (1 - ζ) ^ (p - 1) * P = (p : B) := by
    have hζ' : IsPrimitiveRoot ζ (p - 1 + 1) := by
      rwa [Nat.sub_add_cancel hp1]
    have hprod := hζ'.prod_one_sub_pow_eq_order
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp1] at hprod
    calc
      _ = ∏ i ∈ range (p - 1), (1 - ζ) * (∑ j ∈ range (i + 1), ζ ^ j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = _ := by simpa only [mul_neg_geom_sum] using hprod
  have hz : residue B ζ = 1 := by
    apply frobenius_inj (ResidueField B) p
    rw [map_one, frobenius_def, ← map_pow, hζ.pow_eq_one, map_one]
  have hP : residue B P = -1 := by
    have hw := congrArg (ZMod.castHom (dvd_refl p) (ResidueField B)) (ZMod.wilsons_lemma p)
    rw [map_natCast, map_neg, map_one, Nat.factorial_eq_prod_range_add_one,
      Nat.cast_prod] at hw
    simpa only [P, map_prod, map_sum, map_pow, hz, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] using hw
  let f : B[X] := X ^ (p - 1) - C (-P)
  have hf : f.Monic := monic_X_pow_sub_C _ hn
  have hv : f.eval 1 ∈ maximalIdeal B := by
    apply (residue_eq_zero_iff _).mp
    unfold f
    rw [eval_sub, eval_pow, eval_X, one_pow, eval_C, map_sub,
      map_neg, map_one, hP, neg_neg, sub_self]
  have hd : IsUnit (f.derivative.eval 1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    unfold f
    rw [map_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
      eval_C, eval_pow, eval_X, one_pow, mul_one, map_natCast]
    rw [Nat.cast_sub hp1, Nat.cast_one, CharP.cast_eq_zero (ResidueField B) p,
      zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨w, hw, _⟩ := HenselianLocalRing.is_henselian f hf 1 hv hd
  have hw' : w ^ (p - 1) = -P := by
    simpa only [Polynomial.IsRoot.def, f, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero] using hw
  exact ⟨(1 - ζ) * w, by rw [mul_pow, hw', mul_neg, hfactor]⟩

/- 给定 sₙ₊₁^p = sₙ 和 bₙ^(p−1) = sₙ，整闭性保证 sₙ₊₁ 整除 bₙ。
商 bₙ₊₁ 同时满足两个相容条件。 -/
private theorem compatibleRoots {p : ℕ} [hp : Fact p.Prime]
    {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (s : ℕ → B) (hs : ∀ n, s (n + 1) ^ p = s n) (hs0 : s 0 ≠ 0)
    (π : B) (hπ : π ^ (p - 1) = s 0) :
    ∃ b : ℕ → B, (∀ n, b (n + 1) ^ p = b n) ∧ ∀ n, b n ^ (p - 1) = s n := by
  have hn : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  have hsucc : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  have hne : ∀ n, s n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hs0
    | succ n ih =>
      intro h
      apply ih
      rw [← hs n, h, zero_pow hp.out.ne_zero]
  let D (n : ℕ) := {x : B // x ^ (p - 1) = s n}
  have step (n : ℕ) (x : D n) : ∃ y : D (n + 1), y.val ^ p = x.val := by
    have hdiv : s (n + 1) ∣ x.val := by
      apply (IsIntegrallyClosed.pow_dvd_pow_iff hn).mp
      rw [x.property, ← hs n]
      exact pow_dvd_pow _ (Nat.sub_le p 1)
    obtain ⟨z, hz⟩ := hdiv
    have heq : z ^ (p - 1) = s (n + 1) := by
      apply mul_left_cancel₀ (pow_ne_zero (p - 1) (hne (n + 1)))
      rw [← mul_pow, ← hz, x.property, ← pow_succ, hsucc, hs]
    refine ⟨⟨z, heq⟩, ?_⟩
    change z ^ p = x.val
    calc
      _ = z ^ (p - 1) * z := by rw [← pow_succ, hsucc]
      _ = _ := by rw [heq, ← hz]
  let b : ∀ n, D n := Nat.rec (motive := D) ⟨π, hπ⟩ (fun n x => (step n x).choose)
  exact ⟨fun n => (b n).val, fun n => (step n (b n)).choose_spec, fun n => (b n).property⟩

private theorem tiltRoot {p : ℕ} [hp : Fact p.Prime]
    {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [CharZero B]
    [IsIntegrallyClosed B] [HenselianLocalRing B] [CharP (ResidueField B) p]
    [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
    (i : A →+* B) {ζ : B} (hζ : IsPrimitiveRoot ζ p) (r : ℕ → A)
    (h0 : r 0 = p) (hr : ∀ n, r (n + 1) ^ p = r n) :
    ∃ b : PreTilt B p, b ^ (p - 1) = -tiltMap p i (reduceTower p r hr) := by
  by_cases h2 : p = 2
  · exact ⟨-tiltMap p i (reduceTower p r hr), by rw [show p - 1 = 1 by omega, pow_one]⟩
  have hodd := hp.out.odd_of_ne_two h2
  let s : ℕ → B := fun n => -i (r n)
  have hs (n : ℕ) : s (n + 1) ^ p = s n := by
    simp only [s, hodd.neg_pow, ← map_pow, hr]
  have hs0 : s 0 = -(p : B) := by simp only [s, h0, map_natCast]
  obtain ⟨π, hπ⟩ := cycloRoot hζ
  obtain ⟨b, hb, hpow⟩ := compatibleRoots s hs
    (by rw [hs0]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)) π
    (hπ.trans hs0.symm)
  refine ⟨reduceTower p b hb, ?_⟩
  apply Perfection.ext
  intro n
  change PreTilt.coeff n (reduceTower p b hb ^ (p - 1)) =
    PreTilt.coeff n (-tiltMap p i (reduceTower p r hr))
  rw [map_pow, map_neg]
  change (Ideal.Quotient.mk (Ideal.span {(p : B)}) (b n)) ^ (p - 1) =
    -Ideal.Quotient.mk (Ideal.span {(p : B)}) (i (r n))
  rw [← map_pow, hpow]
  exact map_neg _ _

private theorem cycloBound {p : ℕ} [hp : Fact p.Prime] {K L : Type} [Field K] [Field L]
    [CharZero K] [Algebra K L] {z : L} (hz : IsPrimitiveRoot z p)
    (hL : IntermediateField.adjoin K ({z} : Set L) = ⊤) :
    0 < Module.finrank K L ∧ Module.finrank K L ≤ p - 1 := by
  have he : aeval z (cyclotomic p K) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hz.isRoot_cyclotomic hp.out.pos
  have hi : IsIntegral K z := ⟨cyclotomic p K, cyclotomic.monic p K, he⟩
  rw [← IntermediateField.finrank_top', ← hL, IntermediateField.adjoin.finrank hi]
  refine ⟨minpoly.natDegree_pos hi, ?_⟩
  calc
    _ ≤ (cyclotomic p K).natDegree :=
      natDegree_le_of_dvd (minpoly.dvd K z he) (cyclotomic.monic p K).ne_zero
    _ = p - 1 := by rw [natDegree_cyclotomic, Nat.totient_prime hp.out]

/- 用有限层的和逼近 x，误差小于 ‖x‖。各非零项的范数取 p^n 次幂后，
所得 p 的指数模 p^n 两两不同，所以最大的那一项决定整个和的范数。 -/
private theorem towerNorm {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (R : ℕ → K)
    (hR : ∀ n, R n ^ (p ^ n) = (p : K))
    (hdense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
      ‖x - ∑ j ∈ Finset.range (p ^ n), algebraMap ℚ_[p] K (c j) * R n ^ j‖ < ε)
    (x : K) (hx : x ≠ 0) : ∃ k : ℕ, ∃ m : ℤ, ‖x‖ ^ (p ^ k) = (p : ℝ) ^ m := by
  classical
  obtain ⟨n, c, happ⟩ := hdense x ‖x‖ (norm_pos_iff.mpr hx)
  let N := p ^ n
  let f (j : ℕ) := algebraMap ℚ_[p] K (c j) * R n ^ j
  let s := (Finset.range N).filter fun j => c j ≠ 0
  have hsum : ∑ j ∈ s, f j = ∑ j ∈ Finset.range N, f j := by
    apply Finset.sum_filter_of_ne
    intro j _ h hj
    exact h (by simp [f, hj])
  change ‖x - ∑ j ∈ Finset.range N, f j‖ < ‖x‖ at happ
  rw [← hsum, sub_eq_add_neg] at happ
  have he : ‖x‖ = ‖∑ j ∈ s, f j‖ := by
    by_contra h
    have hne : ‖x‖ ≠ ‖-(∑ j ∈ s, f j)‖ := by rwa [norm_neg]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne] at happ
    exact (not_lt_of_ge (le_max_left _ _)) happ
  have hs : s.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty, norm_zero] at he
    exact hx (norm_eq_zero.mp he)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hnR : ‖R n‖ ^ N = (p : ℝ)⁻¹ := by
    unfold N
    rw [← norm_pow, hR, ← map_natCast (algebraMap ℚ_[p] K) p,
      norm_algebraMap', Padic.norm_p]
  let e (j : ℕ) : ℤ := -((j : ℤ) + (c j).valuation * (N : ℤ))
  have hterm (j : ℕ) (hj : j ∈ s) : ‖f j‖ ^ N = (p : ℝ) ^ e j := by
    have hc := (Finset.mem_filter.mp hj).2
    unfold f e
    rw [norm_mul, norm_algebraMap', norm_pow, mul_pow, ← pow_mul,
      Nat.mul_comm j N, pow_mul, hnR, Padic.norm_eq_zpow_neg_valuation hc,
      neg_add_rev, zpow_add₀ hp0.ne', ← neg_mul, zpow_mul, zpow_natCast,
      zpow_neg _ (j : ℤ), zpow_natCast, inv_pow]
  have hres (j : ℕ) (hj : j ∈ s) : (-e j) % (N : ℤ) = (j : ℤ) := by
    have hjN := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    unfold e
    rw [neg_neg, Int.add_mul_emod_self_right, Int.emod_eq_of_lt
      (Int.natCast_nonneg j) (by exact_mod_cast hjN)]
  have hpw : Set.Pairwise (s : Set ℕ) (fun i j => ‖f i‖ ≠ ‖f j‖) := by
    intro i hi j hj hij heq
    have hpow := congrArg (fun r : ℝ => r ^ N) heq
    change ‖f i‖ ^ N = ‖f j‖ ^ N at hpow
    rw [hterm i hi, hterm j hj] at hpow
    have heij := (zpow_right_inj₀ hp0 hp1.ne').mp hpow
    apply hij
    have hmod := hres i hi
    rw [heij, hres j hj] at hmod
    exact_mod_cast hmod.symm
  obtain ⟨j, hj, hmax⟩ := s.exists_mem_eq_sup' hs (fun i => ‖f i‖)
  refine ⟨n, e j, ?_⟩
  rw [he, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hs hpw, hmax]
  exact hterm j hj

/- ♯ 是乘法映射。先平方消去符号，再清分母，因此无需假设它保持加法。 -/
private theorem untiltRelation {p : ℕ} [hp : Fact p.Prime]
    {A : Type} [CommRing A] [IsDomain A] [CharZero A] [Fact (¬ IsUnit (p : A))]
    [IsAdicComplete (Ideal.span {(p : A)}) A]
    {F K : Type} [Field F] [Field K] [Algebra (PreTilt A p) F]
    [IsFractionRing (PreTilt A p) F] [Algebra A K] [IsFractionRing A K]
    (r : ℕ → A) (h0 : r 0 = p) (hr : ∀ n, r (n + 1) ^ p = r n)
    (w : F) (d m : ℕ)
    (he : w ^ d = (-(algebraMap (PreTilt A p) F (reduceTower p r hr))) ^ m) :
    ∃ y : K, y ^ (2 * d) = (p : K) ^ (2 * m) := by
  have ht : PreTilt.untilt (reduceTower p r hr) = (p : A) := by
    let x : Perfection A p := ⟨r, hr⟩
    exact (Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk
      (p := p) (I := Ideal.span {(p : A)}) (x := x)).trans h0
  have he' : w ^ (2 * d) =
      (algebraMap (PreTilt A p) F (reduceTower p r hr)) ^ (2 * m) := by
    rw [Nat.mul_comm 2 d, pow_mul, he, ← pow_mul, Nat.mul_comm m 2, pow_mul, neg_sq,
      ← pow_mul]
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (PreTilt A p) w
  have := (algebraMap (PreTilt A p) F).domain_nontrivial
  have hvF : algebraMap (PreTilt A p) F v ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  have hvA : PreTilt.untilt v ≠ 0 := by
    intro h
    apply hvF
    apply (IsFractionRing.to_map_eq_zero_iff).mpr
    apply Perfection.ext
    intro n
    change PreTilt.coeff n v = PreTilt.coeff n (0 : PreTilt A p)
    have hz := eq_zero_of_pow_eq_zero
      ((PreTilt.untilt_iterate_frobeniusEquiv_symm_pow v n).trans h)
    have hq := PreTilt.mk_untilt_eq_coeff_zero
      (((frobeniusEquiv (PreTilt A p) p).symm^[n]) v)
    rw [hz, map_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add] at hq
    rw [map_zero]
    exact hq.symm
  have hclear : u ^ (2 * d) = (reduceTower p r hr) ^ (2 * m) * v ^ (2 * d) := by
    apply IsFractionRing.injective (PreTilt A p) F
    rw [map_mul, map_pow, map_pow, map_pow]
    rw [div_pow] at he'
    exact (div_eq_iff (pow_ne_zero _ hvF)).mp he'
  have hA := congrArg (PreTilt.untilt (O := A) (p := p)) hclear
  rw [map_mul, map_pow, map_pow, map_pow, ht] at hA
  have hvK : algebraMap A K (PreTilt.untilt v) ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp hvA
  refine ⟨algebraMap A K (PreTilt.untilt u) / algebraMap A K (PreTilt.untilt v), ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hvK), ← map_pow, hA, map_mul, map_pow,
    map_natCast, map_pow]

/- 在 K 中比较范数。根塔只允许分母为 p 的幂，而 p−1 与 p 互素。 -/
private theorem degreeDiv {p : ℕ} [hp : Fact p.Prime] {K : Type}
    [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    (hvalue : ∀ x : K, x ≠ 0 → ∃ k : ℕ, ∃ m : ℤ, ‖x‖ ^ (p ^ k) = (p : ℝ) ^ m)
    (d : ℕ) (y : K) (he : y ^ (2 * (p - 1)) = (p : K) ^ (2 * d)) : p - 1 ∣ d := by
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hy : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity : 2 * (p - 1) ≠ 0)] at he
    exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : K) ≠ 0)) he.symm
  obtain ⟨k, m, hm⟩ := hvalue y hy
  have he' := congrArg (fun z : K => ‖z‖) he
  simp only [norm_pow] at he'
  have hnp : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap', Padic.norm_p]
  rw [hnp] at he'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hi : m * (↑(2 * (p - 1) : ℕ) : ℤ) = - ↑(2 * d * p ^ k : ℕ) := by
    apply (zpow_right_inj₀ (zero_lt_one.trans hp1) hp1.ne').mp
    rw [zpow_mul, zpow_natCast, zpow_neg, zpow_natCast, ← hm, ← pow_mul,
      Nat.mul_comm (p ^ k), pow_mul, he', ← pow_mul, inv_pow]
  have hdvd : p - 1 ∣ d * p ^ k := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-m, ?_⟩
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hi ⊢
    linarith
  have hc : Nat.Coprime (p - 1) p :=
    (Nat.coprime_self_sub_left hp.out.pos).mpr (Nat.coprime_one_left p)
  exact (hc.pow_right k).dvd_of_dvd_mul_right hdvd

/- 在单扩张中取范数，得到对其次数的整除性。 -/
private theorem tiltGenerator {p : ℕ} [hp : Fact p.Prime] {F E : Type}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hd : Module.finrank F E ≤ p - 1) (t : F)
    (hdiv : ∀ (w : F) (m : ℕ), w ^ (p - 1) = (-t) ^ m → p - 1 ∣ m)
    (a : E) (ha : a ^ (p - 1) = algebraMap F E (-t)) :
    Module.finrank F E = p - 1 ∧ IntermediateField.adjoin F ({a} : Set E) = ⊤ ∧
      minpoly F a = X ^ (p - 1) + C t := by
  let M := IntermediateField.adjoin F ({a} : Set E)
  let b : M := ⟨a, IntermediateField.mem_adjoin_simple_self F a⟩
  have hb : b ^ (p - 1) = algebraMap F M (-t) := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow]
    exact ha
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  let N := Algebra.norm F b
  have hN : N ^ (p - 1) = (-t) ^ Module.finrank F M := by
    unfold N
    rw [← map_pow, hb, Algebra.norm_algebraMap]
  have hle : p - 1 ≤ Module.finrank F M :=
    Nat.le_of_dvd Module.finrank_pos (hdiv N _ hN)
  have htop : M = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top']
    exact hd.trans hle
  refine ⟨hd.antisymm ?_, htop, ?_⟩
  · rwa [htop, IntermediateField.finrank_top'] at hle
  · have hi : IsIntegral F a := IsIntegral.of_finite F a
    rw [show X ^ (p - 1) + C t = X ^ (p - 1) - C (-t) by rw [map_neg, sub_neg_eq_add]]
    symm
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C _ hpos.ne') (minpoly.dvd F a ?_) ?_
    · rw [map_sub, map_pow, aeval_X, aeval_C, ha, sub_self]
    · rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hi]
      exact hle

theorem OMA.solution : type_of% @OMA.S_mo_265687_c2.main := by
  intro p hp K _ _ _ _ _ L _ _ _ A B _ _ _ _ _ _ _ _ hH _ _ _ _ _ hA hB _ _ _
    i hi ζ hζ hL r h0 hr hdense F E _ _ _ _ _ _ _ hmap hdeg t
  have bounds := cycloBound (hζ.map_of_injective (IsFractionRing.injective B L)) hL
  rw [← hdeg] at bounds
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos bounds.1
  let R (n : ℕ) := algebraMap A K (r n)
  have hR (n : ℕ) : R n ^ (p ^ n) = (p : K) := by
    induction n with
    | zero => simp [R, h0]
    | succ n ih =>
      rw [pow_succ' p n, pow_mul, show R (n + 1) ^ p = R n by
        unfold R
        rw [← map_pow, hr], ih]
  have hdiv (w : F) (m : ℕ) (hw : w ^ (p - 1) = (-t) ^ m) : p - 1 ∣ m := by
    obtain ⟨y, he⟩ := untiltRelation (K := K) r h0 hr w (p - 1) m hw
    exact degreeDiv (towerNorm R hR hdense) m y he
  obtain ⟨b, hb⟩ := tiltRoot i hζ r h0 hr
  refine ⟨b, hb, tiltGenerator bounds.2 t hdiv _ ?_⟩
  unfold t
  rw [← map_pow, hb, map_neg, map_neg, hmap]
