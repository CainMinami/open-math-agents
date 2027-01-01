import OMAStatements.S_mo_239976_c2

open Polynomial OMA.S_mo_239976_c2
open scoped Topology

namespace RootDecision

variable {n m d k : ℕ}

lemma evalQ (v : Fin m → ℚ) (z : ℚ) : value v z = (ofFn m v).eval z := by
  simp only [value, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]

lemma evalZ (v : Fin m → ℤ) (z : ℤ) : intValue v z = (ofFn m v).eval z := by
  simp only [intValue, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]

lemma degVec {R : Type} [CommRing R] [DecidableEq R] (v : Fin m → R) :
    (ofFn m v).natDegree ≤ m := by
  cases m with
  | zero => simp
  | succ m => exact (ofFn_natDegree_lt (Nat.succ_pos _) _).le

lemma degZ (f : Fin (d+1) → ℤ) : (ofFn (d+1) f).natDegree ≤ d :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _)

lemma monicZ {f : Fin (d+1) → ℤ} (hl : f (Fin.last d) = 1) :
    (ofFn (d+1) f).Monic ∧ (ofFn (d+1) f).natDegree = d := by
  have h : (ofFn (d+1) f).coeff d = 1 := by
    rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self d)]
    exact hl
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (degZ f) (h ▸ one_ne_zero)
  exact ⟨by rw [Monic.def, leadingCoeff, hd, h], hd⟩

lemma constZ (f : Fin (d+1) → ℤ) :
    (∀ j : Fin (d+1), j.val ≠ 0 → f j = 0) ↔ (ofFn (d+1) f).natDegree = 0 := by
  constructor
  · intro h
    apply Nat.eq_zero_of_le_zero
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases hj' : j < d + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hj']
      exact h _ hj.ne'
    · exact ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hj')
  · intro h j hj
    have he := coeff_eq_zero_of_natDegree_lt (p := ofFn (d+1) f)
      (show (ofFn (d+1) f).natDegree < j.val by rw [h]; omega)
    rwa [ofFn_coeff_eq_val_of_lt _ j.isLt] at he

lemma intProduct (f u v : Fin (d+1) → ℤ) :
    (∀ r : Fin (2*d+1), intValue f r.val = intValue u r.val * intValue v r.val) ↔
    ofFn (d+1) f = ofFn (d+1) u * ofFn (d+1) v := by
  simp only [evalZ, ← eval_mul]
  constructor
  · intro he
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (2*d+1) => (i.val : ℤ))
      (fun i j h => Fin.ext (Int.ofNat_injective h)) he
    rw [Fintype.card_fin]
    have hh := natDegree_mul_le (p := ofFn (d+1) u) (q := ofFn (d+1) v)
    have := degZ u
    have := degZ v
    have := degZ f
    omega
  · intro he r
    rw [he]

/- 整因子经复数嵌入后，利用 Mahler 测度的乘法性和 Mignotte 界。 -/
lemma boundedFactor {f : Fin (d+1) → ℤ} {u : ℤ[X]} (hf : ofFn (d+1) f ≠ 0)
    (hu : u ∣ ofFn (d+1) f) (i : ℕ) :
    (u.coeff i).natAbs ≤ bound f := by
  let e := Int.castRingHom ℂ
  have hdeg := (natDegree_le_of_dvd hu hf).trans (degZ f)
  obtain ⟨v, hv⟩ := hu
  have hv0 : v ≠ 0 := by intro h; rw [hv, h, mul_zero] at hf; contradiction
  have hc := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (u.map e) (v.map e) (one_le_mahlerMeasure_of_ne_zero hv0)
  rw [← Polynomial.map_mul, ← hv] at hc
  have hb : (u.map e).natDegree.choose i ≤ 2 ^ d :=
    (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (natDegree_map_le.trans hdeg))
  have hm : ((ofFn (d+1) f).map e).mahlerMeasure ≤
      ((∑ j, (f j).natAbs : ℕ) : ℝ) := by
    apply (mahlerMeasure_le_sum_norm_coeff _).trans
    rw [sum_over_range' _ (by simp) (d+1)
      (Nat.lt_succ_of_le (natDegree_map_le.trans (degZ f))), ← Fin.sum_univ_eq_sum_range]
    simp [coeff_map, e]
    exact Finset.sum_le_sum fun j _ => by rw [ofFn_coeff_eq_val_of_lt _ j.isLt]
  have h : ‖(u.map e).coeff i‖ ≤ ((bound f : ℕ) : ℝ) := by
    apply hc.trans
    unfold bound
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hb) hm (mahlerMeasure_nonneg _) (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  simpa [coeff_map, e] using h

lemma packFactor {f : Fin (d+1) → ℤ} (hf : ofFn (d+1) f ≠ 0)
    {u : ℤ[X]} (hu : u ∣ ofFn (d+1) f) :
    ∃ a : Fin (d+1) → Fin (2 * bound f + 1), ofFn (d+1) (unpack a) = u := by
  have hb := boundedFactor hf hu
  let a : Fin (d+1) → Fin (2 * bound f + 1) := fun i =>
    ⟨(u.coeff i + (bound f : ℤ)).toNat, by have := hb i; omega⟩
  refine ⟨a, ?_⟩
  have ha : unpack a = toFn (d+1) u := by
    funext i
    change (((u.coeff i + (bound f : ℤ)).toNat : ℤ) - bound f) = u.coeff i
    have := hb i
    omega
  rw [ha, ofFn_comp_toFn_eq_id_of_natDegree_lt
    (Nat.lt_succ_of_le ((natDegree_le_of_dvd hu hf).trans (degZ f)))]

lemma factors {f : Fin (d+1) → ℤ} (hd : 0 < d) (hl : f (Fin.last d) = 1) :
    factorTest f = true ↔ Irreducible (ofFn (d+1) f) := by
  obtain ⟨hm, he⟩ := monicZ hl
  simp only [factorTest, decide_eq_true_eq, intProduct, constZ]
  constructor
  · intro h
    refine ⟨fun hunit => hd.ne' (he.symm.trans (natDegree_eq_zero_of_isUnit hunit)), ?_⟩
    intro u v huv
    have hu : u ∣ ofFn (d+1) f := ⟨v, huv⟩
    have hv : v ∣ ofFn (d+1) f := ⟨u, huv.trans (mul_comm _ _)⟩
    obtain ⟨a, ha⟩ := packFactor hm.ne_zero hu
    obtain ⟨b, hb⟩ := packFactor hm.ne_zero hv
    have hc := h a b (by rw [ha, hb, huv])
    rw [ha, hb] at hc
    by_contra! h'
    have h1 := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_not_isUnit_of_dvd_monic hm h'.1 hu)
    have h2 := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_not_isUnit_of_dvd_monic hm h'.2 hv)
    omega
  · intro h u v huv
    exact (h.isUnit_or_isUnit huv).imp natDegree_eq_zero_of_isUnit natDegree_eq_zero_of_isUnit


/- 有理矩阵的右逆与非零左核向量分别给出两类可核验的证书。 -/
lemma rightInverse (g : Fin n → Fin d → ℚ) :
    (∃ L : Fin d → Fin n → ℚ, ∀ i j, ∑ r, g i r * L r j =
      if i = j then 1 else 0) ↔ LinearIndependent ℚ g := by
  let M : Matrix (Fin n) (Fin d) ℚ := Matrix.of g
  constructor
  · rintro ⟨L, h⟩
    have he : M * Matrix.of L = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact h i j
    change LinearIndependent ℚ M.row
    rw [← Matrix.vecMul_injective_iff]
    intro x y hxy
    have := congrArg (fun z => Matrix.vecMul z (Matrix.of L)) hxy
    simpa only [Matrix.vecMul_vecMul, he, Matrix.vecMul_one] using this
  · intro h
    have hi : Function.Injective (Matrix.toLin' M.transpose) :=
      Matrix.mulVec_injective_iff.mpr (show LinearIndependent ℚ M.transpose.col from h)
    obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective _
      (LinearMap.ker_eq_bot.mpr hi)
    obtain ⟨N, rfl⟩ := Matrix.toLin'.surjective T
    have hN : N * M.transpose = 1 := Matrix.toLin'.injective (by
      rw [Matrix.toLin'_mul, hT, Matrix.toLin'_one])
    have he : M * N.transpose = 1 := by
      simpa using congrArg Matrix.transpose hN
    refine ⟨N.transpose, fun i j => ?_⟩
    have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A i j) he
    simpa only [Matrix.mul_apply, Matrix.one_apply, M, Matrix.of_apply] using hij

lemma dependence (g : Fin n → Fin d → ℚ) :
    (∃ c : Fin n → ℚ, (∃ i, c i ≠ 0) ∧ ∀ r, ∑ i, c i * g i r = 0) ↔
    ¬LinearIndependent ℚ g := by
  rw [Fintype.not_linearIndependent_iff]
  apply exists_congr
  intro c
  rw [and_comm]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]

lemma rankComplete (g : Fin n → Fin d → ℚ) :
    ∃ L c ans, rankTest g L c ans = true := by
  by_cases h : LinearIndependent ℚ g
  · obtain ⟨L, hL⟩ := (rightInverse g).mpr h
    exact ⟨L, 0, true, by simpa only [rankTest, if_true, decide_eq_true_eq]⟩
  · obtain ⟨c, hc⟩ := (dependence g).mpr h
    exact ⟨0, c, false, by simpa [rankTest] using hc⟩

lemma rankSound {g : Fin n → Fin d → ℚ} {L c ans}
    (h : rankTest g L c ans = true) : ans = true ↔ LinearIndependent ℚ g := by
  cases ans with
  | true =>
    simp only [rankTest, if_true, decide_eq_true_eq] at h
    exact iff_of_true rfl ((rightInverse g).mp ⟨L, h⟩)
  | false =>
    simp [rankTest] at h
    exact iff_of_false (by decide) ((dependence g).mp ⟨c, h⟩)

lemma rationalMap (f : Fin m → ℤ) :
    ofFn m (fun j => (f j : ℚ)) = (ofFn m f).map (algebraMap ℤ ℚ) := by
  ext j
  rw [coeff_map]
  by_cases hj : j < m
  · simp [hj]
  · simp [not_lt.mp hj]

lemma checksIdentity (p : Fin m → ℚ) (f : Fin (d+1) → ℤ)
    (g : Fin d → ℚ) (h : Fin k → ℚ) :
    (∀ r : Fin (m*d+d+k+1), value p (value g r.val) =
      value (fun j => f j) r.val * value h r.val) ↔
    (ofFn m p).comp (ofFn d g) = (ofFn (d+1) f).map (algebraMap ℤ ℚ) * ofFn k h := by
  simp only [evalQ, rationalMap, ← eval_mul, ← eval_comp]
  constructor
  · intro he
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : Fin (m*d+d+k+1) => (i.val : ℚ))
      (fun i j hij => Fin.ext (Nat.cast_injective (R := ℚ) hij)) he
    rw [Fintype.card_fin, natDegree_comp]
    have h1 := Nat.mul_le_mul (degVec p) (degVec g)
    have h2 := (natDegree_mul_le
      (p := (ofFn (d+1) f).map (algebraMap ℤ ℚ)) (q := ofFn k h)).trans
        (Nat.add_le_add (natDegree_map_le.trans (degZ f)) (degVec h))
    omega
  · intro he i
    rw [he]

lemma realEval (g : Fin d → ℚ) (t : ℝ) :
    aeval t (ofFn d g) = ∑ j, (g j : ℝ) * t ^ (j : ℕ) := by
  simp [ofFn_eq_sum_monomial, aeval_monomial]

lemma castEval (g : Fin d → ℚ) (a : ℚ) :
    (value g a : ℝ) = aeval (a : ℝ) (ofFn d g) := by
  simp [value, realEval]

lemma powers (t : ℝ) (g : Fin n → Fin d → ℚ)
    (ht : (minpoly ℚ t).natDegree = d) :
    LinearIndependent ℚ (fun i => aeval t (ofFn d (g i))) ↔ LinearIndependent ℚ g := by
  let T := Fintype.linearCombination ℚ (fun j : Fin d => t ^ j.val)
  have hi : Function.Injective T := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mp
    rw [← ht]
    exact linearIndependent_pow t
  have he : (fun i => aeval t (ofFn d (g i))) = T ∘ g := by
    funext i
    simp [T, Fintype.linearCombination_apply, Rat.smul_def, realEval]
  rw [he]
  exact T.linearIndependent_iff_of_injOn hi.injOn


/- 生成元区间限制在非负半轴，故可逐项控制每一幂。 -/
noncomputable def low (g : Fin d → ℚ) (z : ℝ × ℝ) : ℝ :=
  ∑ j, min ((g j : ℝ) * z.1 ^ (j : ℕ)) ((g j : ℝ) * z.2 ^ (j : ℕ))

noncomputable def high (g : Fin d → ℚ) (z : ℝ × ℝ) : ℝ :=
  ∑ j, max ((g j : ℝ) * z.1 ^ (j : ℕ)) ((g j : ℝ) * z.2 ^ (j : ℕ))

lemma castLow (g : Fin d → ℚ) (a b : ℚ) :
    (lower g a b : ℝ) = low g (a, b) := by simp [lower, low]

lemma castHigh (g : Fin d → ℚ) (a b : ℚ) :
    (upper g a b : ℝ) = high g (a, b) := by simp [upper, high]

lemma encloses (g : Fin d → ℚ) {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    low g (a,b) ≤ aeval t (ofFn d g) ∧ aeval t (ofFn d g) ≤ high g (a,b) := by
  have h (j : Fin d) :
      min ((g j : ℝ) * a ^ (j : ℕ)) ((g j : ℝ) * b ^ (j : ℕ)) ≤ (g j : ℝ) * t ^ (j : ℕ) ∧
      (g j : ℝ) * t ^ (j : ℕ) ≤ max ((g j : ℝ) * a ^ (j : ℕ)) ((g j : ℝ) * b ^ (j : ℕ)) := by
    have h₁ := pow_le_pow_left₀ ha hat j.val
    have h₂ := pow_le_pow_left₀ (ha.trans hat) htb j.val
    rcases le_total 0 (g j : ℝ) with hp | hp
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ hp),
        (mul_le_mul_of_nonneg_left h₂ hp).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ hp),
        (mul_le_mul_of_nonpos_left h₁ hp).trans (le_max_left _ _)⟩
  rw [realEval]
  exact ⟨Finset.sum_le_sum fun j _ => (h j).1, Finset.sum_le_sum fun j _ => (h j).2⟩

lemma hasRoot {f : Fin (d+1) → ℤ} {a b : ℚ} (hab : a ≤ b)
    (hs : value (fun j => f j) a * value (fun j => f j) b ≤ 0) :
    ∃ t : ℝ, t ∈ Set.Icc (a : ℝ) (b : ℝ) ∧
      aeval t ((ofFn (d+1) f).map (algebraMap ℤ ℚ)) = 0 := by
  let F := (ofFn (d+1) f).map (algebraMap ℤ ℚ)
  have he : aeval (a : ℝ) F * aeval (b : ℝ) F ≤ 0 := by
    unfold F
    rw [← rationalMap, ← castEval, ← castEval]
    exact_mod_cast hs
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rcases mul_nonpos_iff.mp he with h | h
  · exact intermediate_value_Icc' hab' F.continuous_aeval.continuousOn ⟨h.2, h.1⟩
  · exact intermediate_value_Icc hab' F.continuous_aeval.continuousOn h

lemma rootsSound {p : Fin n → Fin m → ℚ} {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : ∀ i, specifiedRoot (ofFn m (p i)) (lo i) (hi i) (x i))
    {f : Fin (d+1) → ℤ} {a b : ℚ} {g : Fin n → Fin d → ℚ} {h : Fin n → Fin k → ℚ}
    (hc : rootTest p lo hi f a b g h = true) :
    LinearIndependent ℚ x ↔ LinearIndependent ℚ g := by
  simp only [rootTest, Bool.and_eq_true, decide_eq_true_eq, checksIdentity] at hc
  obtain ⟨⟨hd, hl, ha, hab, hs, hb, hid⟩, hf⟩ := hc
  obtain ⟨t, ⟨hat, htb⟩, ht⟩ := hasRoot hab hs
  obtain ⟨hm, he⟩ := monicZ hl
  have hir := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    ((factors hd hl).mp hf)
  have hdeg : (minpoly ℚ t).natDegree = d := by
    rw [← minpoly.eq_of_irreducible_of_monic hir ht (hm.map _), hm.natDegree_map, he]
  have hxg : x = fun i => aeval t (ofFn d (g i)) := by
    funext i
    obtain ⟨hlow, hhigh⟩ := encloses (g i) (by exact_mod_cast ha) hat htb
    rw [← castLow] at hlow
    rw [← castHigh] at hhigh
    apply Eq.symm
    apply (hx i).2.2.2.2
    · exact lt_of_lt_of_le (by exact_mod_cast (hb i).1) hlow
    · exact lt_of_le_of_lt hhigh (by exact_mod_cast (hb i).2)
    · rw [← aeval_comp, hid i, map_mul, ht, zero_mul]
  rw [hxg]
  exact powers t g hdeg


/- 以下只在证明搜索终止时使用原始元定理。先清除分母，再平移到正半轴。 -/
open IntermediateField

lemma primitive {x : Fin n → ℝ} (hx : ∀ i, IsIntegral ℚ (x i)) :
    ∃ t : ℝ, 0 < t ∧ IsIntegral ℤ t ∧ ∀ i, x i ∈ ℚ⟮t⟯ := by
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hx i)
  obtain ⟨u, hu⟩ := Field.exists_primitive_element ℚ K
  have hu' : ℚ⟮(u : ℝ)⟯ = K := by
    erw [← lift_adjoin_simple ℚ K u, hu, lift_top]
  have hint : IsIntegral ℚ (u : ℝ) := (Algebra.IsIntegral.isIntegral (R := ℚ) u).map K.val
  have halg : IsAlgebraic ℤ (u : ℝ) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hint.isAlgebraic
  obtain ⟨z, hz, hzint⟩ := halg.exists_integral_multiple
  obtain ⟨N, hN⟩ := exists_nat_gt (-(z • (u : ℝ)))
  let t := z • (u : ℝ) + (N : ℝ)
  have ht : 0 < t := by unfold t; linarith
  refine ⟨t, ht, hzint.add (isIntegral_natCast _), ?_⟩
  have huK : (u : ℝ) ∈ ℚ⟮t⟯ := by
    have h := ℚ⟮t⟯.div_mem
      (ℚ⟮t⟯.sub_mem (mem_adjoin_simple_self ℚ t) (ℚ⟮t⟯.natCast_mem N))
      (ℚ⟮t⟯.intCast_mem z)
    have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
    simpa [t, zsmul_eq_mul, mul_div_cancel_left₀ _ hz'] using h
  have hle : K ≤ ℚ⟮t⟯ := by rw [← hu', adjoin_simple_le_iff]; exact huK
  exact fun i => hle (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)

lemma coordinates {t : ℝ} (ht : IsIntegral ℤ t) {y : ℝ} (hy : y ∈ ℚ⟮t⟯) :
    ∃ g : Fin (minpoly ℤ t).natDegree → ℚ,
      aeval t (ofFn (minpoly ℤ t).natDegree g) = y := by
  have hq : IsIntegral ℚ t := ht.tower_top
  have hdeg : (minpoly ℚ t).natDegree = (minpoly ℤ t).natDegree := by
    have he : minpoly ℚ t = (minpoly ℤ t).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ ht
    rw [he, (minpoly.monic ht).natDegree_map]
  have hp : ∃ p : ℚ[X], y = aeval t p := by
    change y ∈ (ℚ⟮t⟯).toSubalgebra at hy
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hq.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨p, h⟩ := hy
    exact ⟨p, h.symm⟩
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hq.mem_span_pow hp)
  rw [← hdeg]
  exact ⟨g, by simpa [realEval, Rat.smul_def] using hg⟩

lemma quotients {t : ℝ} {p : Fin n → Fin m → ℚ} {g : Fin n → Fin d → ℚ}
    (hp : ∀ i, aeval (aeval t (ofFn d (g i))) (ofFn m (p i)) = 0) :
    ∃ k : ℕ, ∃ h : Fin n → Fin k → ℚ, ∀ i,
      (ofFn m (p i)).comp (ofFn d (g i)) = minpoly ℚ t * ofFn k (h i) := by
  have hd : ∀ i, minpoly ℚ t ∣ (ofFn m (p i)).comp (ofFn d (g i)) :=
    fun i => minpoly.dvd ℚ t (by rw [aeval_comp, hp i])
  choose q hq using hd
  let k := Finset.univ.sup (fun i => (q i).natDegree) + 1
  refine ⟨k, fun i => toFn k (q i), fun i => ?_⟩
  have hlt : (q i).natDegree < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_univ i))
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt hlt, hq i]


/- 单根两侧可同时满足有限多个严格区间约束。 -/
lemma bracket {F : ℚ[X]} {t : ℝ} (ht : 0 < t) (hs : F.Separable)
    (hr : aeval t F = 0) {P : ℝ × ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (t,t), P z) :
    ∃ a b : ℚ, 0 ≤ a ∧ a ≤ b ∧ aeval (a : ℝ) F * aeval (b : ℝ) F ≤ 0 ∧
      P ((a : ℝ), (b : ℝ)) := by
  have hroot : (F.map (algebraMap ℚ ℝ)).IsRoot t := by
    rw [IsRoot, eval_map_algebraMap, hr]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hsep : ((X - C t) * q).Separable := by rw [← hq]; exact hs.map
  have hn : q.eval t ≠ 0 := fun h =>
    not_isUnit_X_sub_C t (hsep.isCoprime.isUnit_of_dvd (dvd_iff_isRoot.mpr h))
  have hc : Continuous (fun z : ℝ × ℝ => q.eval z.1 * q.eval z.2) :=
    (q.continuous.comp continuous_fst).mul (q.continuous.comp continuous_snd)
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), 0 < q.eval z.1 * q.eval z.2 :=
    Filter.Tendsto.eventually_const_lt (mul_self_pos.mpr hn) hc.continuousAt
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hp.and hpos)
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (max_lt ht (sub_lt_self t hε))
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  obtain ⟨ha0, haε⟩ := max_lt_iff.mp ha
  have hd : dist ((a : ℝ), (b : ℝ)) (t,t) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith
  obtain ⟨hP, hprod⟩ := he hd
  refine ⟨a, b, by exact_mod_cast ha0.le, by exact_mod_cast (hat.trans htb).le, ?_, hP⟩
  rw [← eval_map_algebraMap, ← eval_map_algebraMap F (b : ℝ), hq]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [mul_mul_mul_comm]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hat.le) (sub_nonneg.mpr htb.le))
    hprod.le

lemma nearGenerator {g : Fin n → Fin d → ℚ} {t : ℝ} {lo hi : Fin n → ℚ}
    (hx : ∀ i, (lo i : ℝ) < aeval t (ofFn d (g i)) ∧ aeval t (ofFn d (g i)) < (hi i : ℝ)) :
    ∀ᶠ z in 𝓝 (t,t), ∀ i, (lo i : ℝ) < low (g i) z ∧ high (g i) z < (hi i : ℝ) := by
  apply Filter.eventually_all.mpr
  intro i
  have hl : Continuous (low (g i)) := by unfold low; fun_prop
  have hu : Continuous (high (g i)) := by unfold high; fun_prop
  have hlo : (lo i : ℝ) < low (g i) (t,t) := by simpa [low, realEval] using (hx i).1
  have hhi : high (g i) (t,t) < (hi i : ℝ) := by simpa [high, realEval] using (hx i).2
  exact (Filter.Tendsto.eventually_const_lt hlo hl.continuousAt).and
    (Filter.Tendsto.eventually_lt_const hhi hu.continuousAt)

lemma rootsComplete {p : Fin n → Fin m → ℚ} {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : ∀ i, specifiedRoot (ofFn m (p i)) (lo i) (hi i) (x i)) :
    ∃ (d k : ℕ) (f : Fin (d+1) → ℤ) (a b : ℚ) (g : Fin n → Fin d → ℚ)
      (h : Fin n → Fin k → ℚ), rootTest p lo hi f a b g h = true := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i =>
    isAlgebraic_iff_isIntegral.mp ⟨ofFn m (p i), (hx i).1.ne_zero, (hx i).2.2.2.1⟩
  obtain ⟨t, ht, htint, hmem⟩ := primitive hint
  let d := (minpoly ℤ t).natDegree
  let f := toFn (d+1) (minpoly ℤ t)
  have hd : 0 < d := minpoly.natDegree_pos htint
  have he : ofFn (d+1) f = minpoly ℤ t :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _)
  have hl : f (Fin.last d) = 1 := (minpoly.monic htint).leadingCoeff
  have hF : (ofFn (d+1) f).map (algebraMap ℤ ℚ) = minpoly ℚ t := by
    rw [he]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℝ htint).symm
  choose g hg using fun i => coordinates htint (hmem i)
  have hp : ∀ i, aeval (aeval t (ofFn d (g i))) (ofFn m (p i)) = 0 := by
    intro i
    rw [hg i]
    exact (hx i).2.2.2.1
  obtain ⟨k, h, hq⟩ := quotients hp
  have hb : ∀ i, (lo i : ℝ) < aeval t (ofFn d (g i)) ∧
      aeval t (ofFn d (g i)) < (hi i : ℝ) := by
    intro i
    rw [hg i]
    exact ⟨(hx i).2.1, (hx i).2.2.1⟩
  have hsep := (minpoly.irreducible (show IsIntegral ℚ t from htint.tower_top)).separable
  obtain ⟨a, b, ha, hab, hs, hbox⟩ := bracket ht hsep (minpoly.aeval ℚ t) (nearGenerator hb)
  refine ⟨d, k, f, a, b, g, h, ?_⟩
  simp only [rootTest, Bool.and_eq_true, decide_eq_true_eq, checksIdentity]
  refine ⟨⟨hd, hl, ha, hab, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hF, ← rationalMap, ← castEval, ← castEval] at hs
    exact_mod_cast hs
  · intro i
    have hi' := hbox i
    rw [← castLow, ← castHigh] at hi'
    exact_mod_cast hi'
  · intro i
    rw [hF]
    exact hq i
  · rw [factors hd hl, he]
    exact minpoly.irreducible htint

lemma halts {p : Fin n → Fin m → ℚ} {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : ∀ i, specifiedRoot (ofFn m (p i)) (lo i) (hi i) (x i)) :
    ∃ s, (trial p lo hi s).isSome = true := by
  obtain ⟨d, k, f, a, b, g, h, hr⟩ := rootsComplete hx
  obtain ⟨L, c, ans, ha⟩ := rankComplete g
  let w : Certificate n := ⟨d, k, f, a, b, g, h, L, c, ans⟩
  refine ⟨Encodable.encode w, ?_⟩
  unfold trial
  rw [Encodable.encodek]
  simp only [w, hr, ha, Bool.and_self, if_true, Option.isSome_some]

lemma sound {p : Fin n → Fin m → ℚ} {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : ∀ i, specifiedRoot (ofFn m (p i)) (lo i) (hi i) (x i))
    {s : ℕ} {ans : Bool} (hs : trial p lo hi s = some ans) :
    ans = true ↔ LinearIndependent ℚ x := by
  unfold trial at hs
  cases he : Encodable.decode (α := Certificate n) s with
  | none => simp [he] at hs
  | some w =>
    obtain ⟨d, k, f, a, b, g, h, L, c, y⟩ := w
    rw [he] at hs
    change (if rootTest p lo hi f a b g h && rankTest g L c y then some y else none) =
      some ans at hs
    split at hs
    · next hc =>
      obtain ⟨hr, ha⟩ := Bool.and_eq_true_iff.mp hc
      cases Option.some.inj hs
      exact (rankSound ha).trans (rootsSound hx hr).symm
    · contradiction

end RootDecision

theorem OMA.solution : type_of% @OMA.S_mo_239976_c2.main := by
  intro n m p lo hi x hx
  refine ⟨RootDecision.halts hx, fun halt => ?_⟩
  exact RootDecision.sound hx (s := Nat.find halt) (Option.some_get (Nat.find_spec halt)).symm
