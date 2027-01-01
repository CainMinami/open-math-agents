import OMAStatements.S_mo_450922_c2

namespace OMA.S_mo_450922_c2.Proof

open MvPolynomial

/-! ### Part 1: Exponent helpers, `invPair`, derivations, and weight shifts -/

private noncomputable def mkExp (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) : Var3 →₀ ℕ :=
  Finsupp.single (Sum.inl 0) a₀ + Finsupp.single (Sum.inl 1) a₁ +
  Finsupp.single (Sum.inl 2) a₂ + Finsupp.single (Sum.inr 0) b₀ +
  Finsupp.single (Sum.inr 1) b₁ + Finsupp.single (Sum.inr 2) b₂

private lemma var3_ext {d e : Var3 →₀ ℕ}
    (h0 : d (Sum.inl 0) = e (Sum.inl 0)) (h1 : d (Sum.inl 1) = e (Sum.inl 1))
    (h2 : d (Sum.inl 2) = e (Sum.inl 2)) (h3 : d (Sum.inr 0) = e (Sum.inr 0))
    (h4 : d (Sum.inr 1) = e (Sum.inr 1)) (h5 : d (Sum.inr 2) = e (Sum.inr 2)) : d = e :=
  Finsupp.ext fun v => by rcases v with i | i <;> fin_cases i <;> assumption

private lemma X_pow_eq_monomial (v : Var3) (k : ℕ) :
    (X v : MvPolynomial Var3 ℂ) ^ k = monomial (Finsupp.single v k) (1 : ℂ) := by
  induction k with
  | zero => simp [monomial_zero']
  | succ k ih =>
    rw [pow_succ, ih, X, monomial_mul, one_mul, ← Finsupp.single_add]

private lemma monomial_3_inl (a b c : ℕ) :
    (X (Sum.inl 0) : MvPolynomial Var3 ℂ) ^ a * X (Sum.inl 1) ^ b * X (Sum.inl 2) ^ c =
      monomial (mkExp a b c 0 0 0) (1 : ℂ) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, one_mul, one_mul]
  exact congrArg (fun d => monomial d (1 : ℂ)) (var3_ext (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]))

private lemma monomial_3_inr (a b c : ℕ) :
    (X (Sum.inr 0) : MvPolynomial Var3 ℂ) ^ a * X (Sum.inr 1) ^ b * X (Sum.inr 2) ^ c =
      monomial (mkExp 0 0 0 a b c) (1 : ℂ) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul, one_mul, one_mul]
  exact congrArg (fun d => monomial d (1 : ℂ)) (var3_ext (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]))

private lemma hwv_eq_monomial (m₁ m₂ : ℕ) :
    hwv m₁ m₂ = monomial (mkExp m₁ 0 0 m₂ 0 0) (1 : ℂ) := by
  unfold hwv
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  exact congrArg (fun d => monomial d (1 : ℂ)) (var3_ext (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]))

@[simp] private lemma mkExp_inl0 (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ (Sum.inl 0) = a₀ := by
  simp [mkExp]

@[simp] private lemma mkExp_inl1 (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ (Sum.inl 1) = a₁ := by
  simp [mkExp]

@[simp] private lemma mkExp_inl2 (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ (Sum.inl 2) = a₂ := by
  simp [mkExp]

@[simp] private lemma mkExp_inr0 (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ (Sum.inr 0) = b₀ := by
  simp [mkExp]

@[simp] private lemma mkExp_inr1 (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ (Sum.inr 1) = b₁ := by
  simp [mkExp]

@[simp] private lemma mkExp_inr2 (a₀ a₁ a₂ b₀ b₁ b₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ (Sum.inr 2) = b₂ := by
  simp [mkExp]

private lemma mkExp_eq_self (d : Var3 →₀ ℕ) :
    mkExp (d (Sum.inl 0)) (d (Sum.inl 1)) (d (Sum.inl 2))
      (d (Sum.inr 0)) (d (Sum.inr 1)) (d (Sum.inr 2)) = d :=
  var3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private lemma mkExp_add (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : ℕ) :
    mkExp a₀ a₁ a₂ b₀ b₁ b₂ + mkExp c₀ c₁ c₂ d₀ d₁ d₂ =
    mkExp (a₀ + c₀) (a₁ + c₁) (a₂ + c₂) (b₀ + d₀) (b₁ + d₁) (b₂ + d₂) :=
  var3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

private noncomputable def e0 : Var3 →₀ ℕ := mkExp 1 0 0 0 0 1
private noncomputable def e1 : Var3 →₀ ℕ := mkExp 0 1 0 0 1 0
private noncomputable def e2 : Var3 →₀ ℕ := mkExp 0 0 1 1 0 0

private lemma invPair_eq_monomial :
    invPair = monomial e0 (1 : ℂ) - monomial e1 (1 : ℂ) + monomial e2 (1 : ℂ) := by
  unfold invPair
  simp only [X, monomial_mul, one_mul]
  have h0 : Finsupp.single (Sum.inl 0 : Var3) 1 + Finsupp.single (Sum.inr 2) 1 = e0 :=
    var3_ext (by simp [e0]) (by simp [e0]) (by simp [e0]) (by simp [e0]) (by simp [e0]) (by simp [e0])
  have h1 : Finsupp.single (Sum.inl 1 : Var3) 1 + Finsupp.single (Sum.inr 1) 1 = e1 :=
    var3_ext (by simp [e1]) (by simp [e1]) (by simp [e1]) (by simp [e1]) (by simp [e1]) (by simp [e1])
  have h2 : Finsupp.single (Sum.inl 2 : Var3) 1 + Finsupp.single (Sum.inr 0) 1 = e2 :=
    var3_ext (by simp [e2]) (by simp [e2]) (by simp [e2]) (by simp [e2]) (by simp [e2]) (by simp [e2])
  rw [h0, h1, h2]

private lemma isWeightExp_e0 : isWeightExp 1 1 1 1 1 e0 := by
  simp [isWeightExp, e0]

private lemma isWeightExp_e1 : isWeightExp 1 1 1 1 1 e1 := by
  simp [isWeightExp, e1]

private lemma isWeightExp_e2 : isWeightExp 1 1 1 1 1 e2 := by
  simp [isWeightExp, e2]

private lemma isWeightExp_add {m₁ m₂ c₁ c₂ c₃ m₁' m₂' c₁' c₂' c₃' : ℕ}
    {d d' : Var3 →₀ ℕ}
    (h1 : isWeightExp m₁ m₂ c₁ c₂ c₃ d) (h2 : isWeightExp m₁' m₂' c₁' c₂' c₃' d') :
    isWeightExp (m₁ + m₁') (m₂ + m₂') (c₁ + c₁') (c₂ + c₂') (c₃ + c₃') (d + d') := by
  unfold isWeightExp at h1 h2 ⊢
  simp only [Finsupp.add_apply]
  omega

private lemma isWeightExp_of_add_e {m₁ m₂ c₁ c₂ c₃ : ℕ} {d e : Var3 →₀ ℕ}
    (he : isWeightExp 1 1 1 1 1 e) (h : isWeightExp m₁ m₂ c₁ c₂ c₃ (d + e)) :
    1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
    isWeightExp (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) d := by
  unfold isWeightExp at he h ⊢
  simp only [Finsupp.add_apply] at h
  omega

private lemma invPair_ne_zero : invPair ≠ 0 := by
  intro h
  have hc : coeff e0 invPair = 1 := by
    rw [invPair_eq_monomial]
    simp only [coeff_add, coeff_sub, coeff_monomial]
    have h10 : e1 ≠ e0 := by intro he; have := congrArg (fun f => f (Sum.inl 0)) he; simp [e0, e1] at this
    have h20 : e2 ≠ e0 := by intro he; have := congrArg (fun f => f (Sum.inl 0)) he; simp [e0, e2] at this
    simp [h10, h20]
  rw [h, coeff_zero] at hc
  exact zero_ne_one hc

private lemma deriv_invPair_zero :
    derivY1 invPair = 0 ∧ derivY2 invPair = 0 ∧
    derivX1 invPair = 0 ∧ derivX2 invPair = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold derivY1 invPair
    simp [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
    ring
  · unfold derivY2 invPair
    simp [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
    ring
  · unfold derivX1 invPair
    simp [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
    ring
  · unfold derivX2 invPair
    simp [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
    ring

private lemma X_mul_pderiv_monomial (u v : Var3) (d : Var3 →₀ ℕ) (a : ℂ) :
    X u * pderiv v (monomial d a) =
      if d v = 0 then 0 else monomial (d - Finsupp.single v 1 + Finsupp.single u 1) (a * d v) := by
  rw [pderiv_monomial]
  split_ifs with h
  · simp [h]
  · rw [X, monomial_mul, one_mul, add_comm (Finsupp.single u 1)]

private lemma hwv_props (m₁ m₂ : ℕ) :
    hwv m₁ m₂ ∈ weightPoly m₁ m₂ (m₁ + m₂) m₂ 0 ∧
    derivX1 (hwv m₁ m₂) = 0 ∧ derivX2 (hwv m₁ m₂) = 0 := by
  have hhwv_eq : hwv m₁ m₂ = monomial (mkExp m₁ 0 0 m₂ 0 0) (1 : ℂ) := hwv_eq_monomial m₁ m₂
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [hhwv_eq] at hd
    have hde : d = mkExp m₁ 0 0 m₂ 0 0 := (support_monomial_subset hd) |> Finset.mem_singleton.mp
    rw [hde]; simp [isWeightExp]
  · rw [hhwv_eq]; unfold derivX1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp
  · rw [hhwv_eq]; unfold derivX2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp

private lemma weightPoly_mem_sum {m₁ m₂ c₁ c₂ c₃ : ℕ} {s : Finset (Var3 →₀ ℕ)}
    {f : (Var3 →₀ ℕ) → MvPolynomial Var3 ℂ}
    (hf : ∀ d ∈ s, f d ∈ weightPoly m₁ m₂ c₁ c₂ c₃) :
    (∑ d ∈ s, f d) ∈ weightPoly m₁ m₂ c₁ c₂ c₃ :=
  Submodule.sum_mem _ hf

private lemma X_mul_pderiv_weight_shift (u v : Var3) (d : Var3 →₀ ℕ) (a : ℂ)
    {m₁ m₂ c₁ c₂ c₃ m₁' m₂' c₁' c₂' c₃' : ℕ}
    (hshift : 1 ≤ d v → isWeightExp m₁ m₂ c₁ c₂ c₃ d →
      isWeightExp m₁' m₂' c₁' c₂' c₃' (d - Finsupp.single v 1 + Finsupp.single u 1))
    (hd : isWeightExp m₁ m₂ c₁ c₂ c₃ d) :
    X u * pderiv v (monomial d a) ∈ weightPoly m₁' m₂' c₁' c₂' c₃' := by
  rw [X_mul_pderiv_monomial]
  split_ifs with h
  · exact Submodule.zero_mem _
  · intro e he
    have heq : e = d - Finsupp.single v 1 + Finsupp.single u 1 :=
      Finset.mem_singleton.mp (support_monomial_subset he)
    rw [heq]; exact hshift (Nat.pos_of_ne_zero h) hd

private lemma derivY_weight_shift (m₁ m₂ c₁ c₂ c₃ : ℕ) (p : MvPolynomial Var3 ℂ)
    (hp : p ∈ weightPoly m₁ m₂ c₁ c₂ c₃) :
    (1 ≤ c₁ → derivY1 p ∈ weightPoly m₁ m₂ (c₁ - 1) (c₂ + 1) c₃) ∧
    (c₁ = 0 → derivY1 p = 0) ∧
    (1 ≤ c₂ → derivY2 p ∈ weightPoly m₁ m₂ c₁ (c₂ - 1) (c₃ + 1)) ∧
    (c₂ = 0 → derivY2 p = 0) := by
  have hsum : p = ∑ d ∈ p.support, monomial d (coeff d p) := p.as_sum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc1
    rw [hsum, map_sum]
    refine weightPoly_mem_sum fun d hd => ?_
    unfold derivY1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · exact X_mul_pderiv_weight_shift (Sum.inl 1) (Sum.inl 0) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
    · exact X_mul_pderiv_weight_shift (Sum.inr 2) (Sum.inr 1) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
  · intro hc1
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hw := hp d hd
    unfold isWeightExp at hw
    unfold derivY1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    have h0 : d (Sum.inl 0) = 0 := by omega
    have h1 : d (Sum.inr 1) = 0 := by omega
    simp [h0, h1]
  · intro hc2
    rw [hsum, map_sum]
    refine weightPoly_mem_sum fun d hd => ?_
    unfold derivY2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · exact X_mul_pderiv_weight_shift (Sum.inl 2) (Sum.inl 1) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
    · exact X_mul_pderiv_weight_shift (Sum.inr 1) (Sum.inr 0) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
  · intro hc2
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hw := hp d hd
    unfold isWeightExp at hw
    unfold derivY2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    have h0 : d (Sum.inl 1) = 0 := by omega
    have h1 : d (Sum.inr 0) = 0 := by omega
    simp [h0, h1]

private lemma derivX_weight_shift (m₁ m₂ c₁ c₂ c₃ : ℕ) (p : MvPolynomial Var3 ℂ)
    (hp : p ∈ weightPoly m₁ m₂ c₁ c₂ c₃) :
    (1 ≤ c₂ → derivX1 p ∈ weightPoly m₁ m₂ (c₁ + 1) (c₂ - 1) c₃) ∧
    (c₂ = 0 → derivX1 p = 0) ∧
    (1 ≤ c₃ → derivX2 p ∈ weightPoly m₁ m₂ c₁ (c₂ + 1) (c₃ - 1)) ∧
    (c₃ = 0 → derivX2 p = 0) := by
  have hsum : p = ∑ d ∈ p.support, monomial d (coeff d p) := p.as_sum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc2
    rw [hsum, map_sum]
    refine weightPoly_mem_sum fun d hd => ?_
    unfold derivX1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · exact X_mul_pderiv_weight_shift (Sum.inl 0) (Sum.inl 1) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
    · exact X_mul_pderiv_weight_shift (Sum.inr 1) (Sum.inr 2) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
  · intro hc2
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hw := hp d hd
    unfold isWeightExp at hw
    unfold derivX1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp [show d (Sum.inl 1) = 0 by omega, show d (Sum.inr 2) = 0 by omega]
  · intro hc3
    rw [hsum, map_sum]
    refine weightPoly_mem_sum fun d hd => ?_
    unfold derivX2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · exact X_mul_pderiv_weight_shift (Sum.inl 1) (Sum.inl 2) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
    · exact X_mul_pderiv_weight_shift (Sum.inr 0) (Sum.inr 1) d (coeff d p)
        (fun hpos hw => by
          unfold isWeightExp at hw ⊢
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          omega)
        (hp d hd)
  · intro hc3
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hw := hp d hd
    unfold isWeightExp at hw
    unfold derivX2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp [show d (Sum.inl 2) = 0 by omega, show d (Sum.inr 1) = 0 by omega]

/-! ### Part 2: Weight projections, `invSub`, standard monomials, and Kostka formula -/

private noncomputable def wtProj (m₁ m₂ c₁ c₂ c₃ : ℕ) (p : MvPolynomial Var3 ℂ) :
    MvPolynomial Var3 ℂ :=
  letI := Classical.decPred (isWeightExp m₁ m₂ c₁ c₂ c₃)
  ∑ d ∈ p.support.filter (isWeightExp m₁ m₂ c₁ c₂ c₃), monomial d (coeff d p)

private lemma coeff_wtProj (m₁ m₂ c₁ c₂ c₃ : ℕ) (p : MvPolynomial Var3 ℂ) (d : Var3 →₀ ℕ) :
    letI := Classical.decPred (isWeightExp m₁ m₂ c₁ c₂ c₃)
    coeff d (wtProj m₁ m₂ c₁ c₂ c₃ p) =
      if isWeightExp m₁ m₂ c₁ c₂ c₃ d then coeff d p else 0 := by
  classical
  unfold wtProj
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hw : isWeightExp m₁ m₂ c₁ c₂ c₃ d
  · by_cases hm : d ∈ p.support
    · rw [Finset.sum_eq_single d]
      · simp [hw]
      · intro e _ hed; simp [hed]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, hw⟩) h
    · simp only [hw, ↓reduceIte]
      have hz : coeff d p = 0 := notMem_support_iff.mp hm
      rw [hz]
      refine Finset.sum_eq_zero fun e he => ?_
      have hne : e ≠ d := fun h => hm (h ▸ (Finset.mem_filter.mp he).1)
      simp [hne]
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e ≠ d := fun h => hw (h ▸ (Finset.mem_filter.mp he).2)
    simp [hne]

private lemma wtProj_mem (m₁ m₂ c₁ c₂ c₃ : ℕ) (p : MvPolynomial Var3 ℂ) :
    wtProj m₁ m₂ c₁ c₂ c₃ p ∈ weightPoly m₁ m₂ c₁ c₂ c₃ := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_wtProj] at hd
  by_contra h
  simp [h] at hd

private lemma wtProj_eq_self {m₁ m₂ c₁ c₂ c₃ : ℕ} {p : MvPolynomial Var3 ℂ}
    (hp : p ∈ weightPoly m₁ m₂ c₁ c₂ c₃) :
    wtProj m₁ m₂ c₁ c₂ c₃ p = p := by
  classical
  ext d
  rw [coeff_wtProj]
  split_ifs with hw
  · rfl
  · exact (notMem_support_iff.mp fun h => hw (hp d h)).symm

private lemma wtProj_add (m₁ m₂ c₁ c₂ c₃ : ℕ) (p q : MvPolynomial Var3 ℂ) :
    wtProj m₁ m₂ c₁ c₂ c₃ (p + q) =
      wtProj m₁ m₂ c₁ c₂ c₃ p + wtProj m₁ m₂ c₁ c₂ c₃ q := by
  classical
  ext d; simp [coeff_wtProj, coeff_add]; split_ifs <;> ring

private lemma wtProj_sub (m₁ m₂ c₁ c₂ c₃ : ℕ) (p q : MvPolynomial Var3 ℂ) :
    wtProj m₁ m₂ c₁ c₂ c₃ (p - q) =
      wtProj m₁ m₂ c₁ c₂ c₃ p - wtProj m₁ m₂ c₁ c₂ c₃ q := by
  classical
  ext d; simp [coeff_wtProj, coeff_sub]; split_ifs <;> ring

private lemma wtProj_monomial_invPair (m₁ m₂ c₁ c₂ c₃ : ℕ) (d : Var3 →₀ ℕ) (a : ℂ) :
    wtProj m₁ m₂ c₁ c₂ c₃ (invPair * monomial d a) =
      if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ then
        invPair * wtProj (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) (monomial d a)
      else 0 := by
  classical
  have hmul : invPair * monomial d a =
      monomial (e0 + d) a - monomial (e1 + d) a + monomial (e2 + d) a := by
    rw [invPair_eq_monomial, add_mul, sub_mul, monomial_mul, monomial_mul, monomial_mul]
    simp only [one_mul]
  have hiff : ∀ e : Var3 →₀ ℕ, isWeightExp 1 1 1 1 1 e →
      (isWeightExp m₁ m₂ c₁ c₂ c₃ (e + d) ↔
       1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
       isWeightExp (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) d) := by
    intro e he
    constructor
    · intro h; rw [add_comm] at h; exact isWeightExp_of_add_e he h
    · rintro ⟨h1, h2, h3, h4, h5, hd⟩
      have := isWeightExp_add he hd
      rwa [show 1 + (m₁ - 1) = m₁ by omega, show 1 + (m₂ - 1) = m₂ by omega,
        show 1 + (c₁ - 1) = c₁ by omega, show 1 + (c₂ - 1) = c₂ by omega,
        show 1 + (c₃ - 1) = c₃ by omega] at this
  ext f
  rw [coeff_wtProj, hmul]
  simp only [coeff_add, coeff_sub, coeff_monomial]
  by_cases hge : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃
  · simp only [hge, ↓reduceIte]
    have hwp : wtProj (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) (monomial d a) =
        if isWeightExp (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) d then monomial d a else 0 := by
      ext g; rw [coeff_wtProj, coeff_monomial]
      by_cases hg : isWeightExp (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) d
      · rw [if_pos hg, coeff_monomial]; split_ifs with h1 h2 <;> simp_all
      · rw [if_neg hg, coeff_zero]; split_ifs with h1 h2 <;> simp_all
    rw [hwp]
    by_cases hdw : isWeightExp (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) d
    · rw [if_pos hdw, hmul]
      simp only [hge, and_self, ↓reduceIte, coeff_add, coeff_sub, coeff_monomial]
      by_cases hf : isWeightExp m₁ m₂ c₁ c₂ c₃ f
      · simp [hf]
      · simp only [hf, ↓reduceIte]
        have h0 : e0 + d ≠ f := fun h => hf (h ▸ (hiff e0 isWeightExp_e0).mpr ⟨hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2, hdw⟩)
        have h1 : e1 + d ≠ f := fun h => hf (h ▸ (hiff e1 isWeightExp_e1).mpr ⟨hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2, hdw⟩)
        have h2 : e2 + d ≠ f := fun h => hf (h ▸ (hiff e2 isWeightExp_e2).mpr ⟨hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2, hdw⟩)
        simp [h0, h1, h2]
    · rw [if_neg hdw, mul_zero]
      simp only [hge, and_self, ↓reduceIte, coeff_zero]
      by_cases hf : isWeightExp m₁ m₂ c₁ c₂ c₃ f
      · simp only [hf, ↓reduceIte]
        have h0 : e0 + d ≠ f := fun h => hdw ((hiff e0 isWeightExp_e0).mp (h.symm ▸ hf)).2.2.2.2.2
        have h1 : e1 + d ≠ f := fun h => hdw ((hiff e1 isWeightExp_e1).mp (h.symm ▸ hf)).2.2.2.2.2
        have h2 : e2 + d ≠ f := fun h => hdw ((hiff e2 isWeightExp_e2).mp (h.symm ▸ hf)).2.2.2.2.2
        simp [h0, h1, h2]
      · simp [hf]
  · simp only [hge, ↓reduceIte, coeff_zero]
    by_cases hf : isWeightExp m₁ m₂ c₁ c₂ c₃ f
    · simp only [hf, ↓reduceIte]
      have h0 : e0 + d ≠ f := fun h => hge (let x := (hiff e0 isWeightExp_e0).mp (h.symm ▸ hf); ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩)
      have h1 : e1 + d ≠ f := fun h => hge (let x := (hiff e1 isWeightExp_e1).mp (h.symm ▸ hf); ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩)
      have h2 : e2 + d ≠ f := fun h => hge (let x := (hiff e2 isWeightExp_e2).mp (h.symm ▸ hf); ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩)
      simp [h0, h1, h2]
    · simp [hf]

private lemma wtProj_invPair_mul (m₁ m₂ c₁ c₂ c₃ : ℕ) (q : MvPolynomial Var3 ℂ) :
    wtProj m₁ m₂ c₁ c₂ c₃ (invPair * q) =
      if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ then
        invPair * wtProj (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) q
      else 0 := by
  have hsum_add : ∀ (s : Finset (Var3 →₀ ℕ)) (f : (Var3 →₀ ℕ) → MvPolynomial Var3 ℂ),
      wtProj m₁ m₂ c₁ c₂ c₃ (∑ d ∈ s, f d) = ∑ d ∈ s, wtProj m₁ m₂ c₁ c₂ c₃ (f d) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => ext g; simp [coeff_wtProj]
    | insert a s ha ih => rw [Finset.sum_insert ha, wtProj_add, ih, Finset.sum_insert ha]
  have hsum_add' : ∀ (a b c d e : ℕ) (s : Finset (Var3 →₀ ℕ)) (f : (Var3 →₀ ℕ) → MvPolynomial Var3 ℂ),
      wtProj a b c d e (∑ x ∈ s, f x) = ∑ x ∈ s, wtProj a b c d e (f x) := by
    intro a b c d e s f; classical
    induction s using Finset.induction_on with
    | empty => ext g; simp [coeff_wtProj]
    | insert x s hx ih => rw [Finset.sum_insert hx, wtProj_add, ih, Finset.sum_insert hx]
  conv_lhs => rw [q.as_sum, Finset.mul_sum]
  rw [hsum_add]
  simp_rw [wtProj_monomial_invPair]
  split_ifs with hge
  · rw [← Finset.mul_sum, ← hsum_add', ← q.as_sum]
  · simp

private lemma invSub_mem_iff {m₁ m₂ c₁ c₂ c₃ : ℕ} (p : weightPoly m₁ m₂ c₁ c₂ c₃) :
    p ∈ invSub m₁ m₂ c₁ c₂ c₃ ↔
      if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ then
        ∃ q ∈ weightPoly (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1), p.1 = invPair * q
      else p.1 = 0 := by
  change p.1 ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) ↔ _
  rw [Ideal.mem_span_singleton]
  split_ifs with hge
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨wtProj (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) q, wtProj_mem _ _ _ _ _ _, ?_⟩
      have h := wtProj_invPair_mul m₁ m₂ c₁ c₂ c₃ q
      rw [if_pos hge, ← hq, wtProj_eq_self p.2] at h
      exact h
    · rintro ⟨q, _, hq⟩; exact ⟨q, hq⟩
  · constructor
    · rintro ⟨q, hq⟩
      have h := wtProj_invPair_mul m₁ m₂ c₁ c₂ c₃ q
      rw [if_neg hge, ← hq, wtProj_eq_self p.2] at h
      exact h
    · intro h; exact ⟨0, by simp [h]⟩

/-- Finite set of all exponent vectors with bidegree `(m₁, m₂)` and weight `(c₁, c₂, c₃)`. -/
private noncomputable def expSet (m₁ m₂ c₁ c₂ c₃ : ℕ) : Finset (Var3 →₀ ℕ) :=
  letI := Classical.decEq (Var3 →₀ ℕ)
  (Finset.range (m₁ + 1) ×ˢ
    (Finset.range (m₁ + 1) ×ˢ
      (Finset.range (m₁ + 1) ×ˢ
        (Finset.range (m₂ + 1) ×ˢ
          (Finset.range (m₂ + 1) ×ˢ Finset.range (m₂ + 1)))))).filter
    (fun t =>
      t.1 + t.2.1 + t.2.2.1 = m₁ ∧
      t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2 = m₂ ∧
      t.1 + t.2.2.2.1 + t.2.2.2.2.1 = c₁ ∧
      t.2.1 + t.2.2.2.1 + t.2.2.2.2.2 = c₂ ∧
      t.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2 = c₃)
    |>.image fun t => mkExp t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

private lemma mem_expSet_iff (m₁ m₂ c₁ c₂ c₃ : ℕ) (d : Var3 →₀ ℕ) :
    d ∈ expSet m₁ m₂ c₁ c₂ c₃ ↔ isWeightExp m₁ m₂ c₁ c₂ c₃ d := by
  classical
  unfold expSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a₀, a₁, a₂, b₀, b₁, b₂⟩, ⟨_, h⟩, rfl⟩
    simpa [isWeightExp] using h
  · intro hw
    have hw' := hw
    rcases hw' with ⟨hm1, hm2, hc1, hc2, hc3⟩
    refine ⟨(d (Sum.inl 0), d (Sum.inl 1), d (Sum.inl 2),
      d (Sum.inr 0), d (Sum.inr 1), d (Sum.inr 2)), ?_, mkExp_eq_self d⟩
    dsimp only
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, hw⟩

private noncomputable def stdExpSet (m₁ m₂ c₁ c₂ c₃ : ℕ) : Finset (Var3 →₀ ℕ) :=
  letI := Classical.decEq (Var3 →₀ ℕ)
  (expSet m₁ m₂ c₁ c₂ c₃).filter fun d => d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0

private noncomputable def weightPolyEquiv (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    weightPoly m₁ m₂ c₁ c₂ c₃ ≃ₗ[ℂ] (expSet m₁ m₂ c₁ c₂ c₃ → ℂ) :=
  { toFun := fun p d => coeff d.1 p.1
    map_add' := fun p q => by funext d; simp [coeff_add]
    map_smul' := fun a p => by funext d; simp [coeff_smul]
    invFun := fun f =>
      ⟨∑ d : expSet m₁ m₂ c₁ c₂ c₃, monomial d.1 (f d), by
        refine Submodule.sum_mem (weightPoly m₁ m₂ c₁ c₂ c₃) fun d _ => ?_
        intro g hg
        have hgd : g = d.1 := Finset.mem_singleton.mp (support_monomial_subset hg)
        rw [hgd]; exact (mem_expSet_iff m₁ m₂ c₁ c₂ c₃ d.1).mp d.2⟩
    left_inv := fun p => by
      classical
      apply Subtype.ext; ext d
      change coeff d (∑ x : expSet m₁ m₂ c₁ c₂ c₃, monomial x.1 (coeff x.1 p.1)) = coeff d p.1
      rw [coeff_sum]; simp_rw [coeff_monomial]
      by_cases hd : d ∈ expSet m₁ m₂ c₁ c₂ c₃
      · rw [Finset.sum_eq_single ⟨d, hd⟩]
        · simp
        · intro b _ hbd; exact if_neg (fun h => hbd (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hz : coeff d p.1 = 0 :=
          notMem_support_iff.mp fun h => hd ((mem_expSet_iff m₁ m₂ c₁ c₂ c₃ d).mpr (p.2 d h))
        rw [hz]
        exact Finset.sum_eq_zero fun b _ => if_neg (fun h => hd (by rw [← h]; exact b.2))
    right_inv := fun f => by
      classical
      funext d
      change coeff d.1 (∑ x : expSet m₁ m₂ c₁ c₂ c₃, monomial x.1 (f x)) = f d
      rw [coeff_sum]; simp_rw [coeff_monomial]
      rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; exact if_neg (fun h => hbd (Subtype.ext h))
      · intro h; exact absurd (Finset.mem_univ _) h }

private instance instFiniteWeightPoly (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    Module.Finite ℂ (weightPoly m₁ m₂ c₁ c₂ c₃) :=
  Module.Finite.equiv (weightPolyEquiv m₁ m₂ c₁ c₂ c₃).symm

private lemma finrank_weightPoly (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    Module.finrank ℂ (weightPoly m₁ m₂ c₁ c₂ c₃) = (expSet m₁ m₂ c₁ c₂ c₃).card := by
  rw [LinearEquiv.finrank_eq (weightPolyEquiv m₁ m₂ c₁ c₂ c₃), Module.finrank_pi, Fintype.card_coe]

private lemma finrank_invSub (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    Module.finrank ℂ (invSub m₁ m₂ c₁ c₂ c₃) =
      if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ then
        (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1)).card
      else 0 := by
  split_ifs with hge
  · let f : weightPoly (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) →ₗ[ℂ]
        invSub m₁ m₂ c₁ c₂ c₃ :=
      { toFun := fun q =>
          ⟨⟨invPair * q.1, by
            have h := wtProj_invPair_mul m₁ m₂ c₁ c₂ c₃ q.1
            rw [if_pos hge, wtProj_eq_self q.2] at h
            rw [← h]; exact wtProj_mem _ _ _ _ _ _⟩,
          (invSub_mem_iff _).mpr (by rw [if_pos hge]; exact ⟨q.1, q.2, rfl⟩)⟩
        map_add' := fun p q => by apply Subtype.ext; apply Subtype.ext; simp [mul_add]
        map_smul' := fun a q => by apply Subtype.ext; apply Subtype.ext; simp [mul_smul_comm] }
    have hbij : Function.Bijective f := by
      constructor
      · intro p q h
        have hm : invPair * p.1 = invPair * q.1 := congrArg (fun x => x.1.1) h
        exact Subtype.ext (mul_left_cancel₀ invPair_ne_zero hm)
      · intro p
        have hmem := (invSub_mem_iff p.1).mp p.2
        rw [if_pos hge] at hmem
        rcases hmem with ⟨q, hq, heq⟩
        exact ⟨⟨q, hq⟩, Subtype.ext (Subtype.ext heq.symm)⟩
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij), finrank_weightPoly]
  · have hbot : invSub m₁ m₂ c₁ c₂ c₃ = ⊥ := by
      ext p; simp only [Submodule.mem_bot, invSub_mem_iff, hge, ↓reduceIte]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hbot, finrank_bot]

private lemma card_expSet_sub_eq_std (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    (expSet m₁ m₂ c₁ c₂ c₃).card -
      (if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ then
        (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1)).card
      else 0) =
    (stdExpSet m₁ m₂ c₁ c₂ c₃).card := by
  classical
  have hpart : (expSet m₁ m₂ c₁ c₂ c₃).card =
      (stdExpSet m₁ m₂ c₁ c₂ c₃).card +
      ((expSet m₁ m₂ c₁ c₂ c₃).filter fun d => 1 ≤ d (Sum.inl 0) ∧ 1 ≤ d (Sum.inr 2)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := expSet m₁ m₂ c₁ c₂ c₃)
      (p := fun d => d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0)
    have hcomp : ((expSet m₁ m₂ c₁ c₂ c₃).filter fun d => ¬ (d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0)) =
        (expSet m₁ m₂ c₁ c₂ c₃).filter fun d => 1 ≤ d (Sum.inl 0) ∧ 1 ≤ d (Sum.inr 2) := by
      ext d; simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hcomp] at h
    exact h.symm
  have hpos : ((expSet m₁ m₂ c₁ c₂ c₃).filter fun d => 1 ≤ d (Sum.inl 0) ∧ 1 ≤ d (Sum.inr 2)).card =
      if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ then
        (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1)).card
      else 0 := by
    split_ifs with hge
    · refine (Finset.card_bij (fun d _ => d + e0) ?_ ?_ ?_).symm
      · intro d hd
        rw [mem_expSet_iff] at hd
        rw [Finset.mem_filter, mem_expSet_iff]
        refine ⟨?_, ?_, ?_⟩
        · have := isWeightExp_add hd isWeightExp_e0
          rwa [show m₁ - 1 + 1 = m₁ by omega, show m₂ - 1 + 1 = m₂ by omega,
            show c₁ - 1 + 1 = c₁ by omega, show c₂ - 1 + 1 = c₂ by omega,
            show c₃ - 1 + 1 = c₃ by omega] at this
        · simp [Finsupp.add_apply, e0]
        · simp [Finsupp.add_apply, e0]
      · intro a _ b _ h; exact add_right_cancel h
      · intro d hd
        rw [Finset.mem_filter, mem_expSet_iff] at hd
        refine ⟨d - e0, ?_, ?_⟩
        · rw [mem_expSet_iff]
          have h := hd.1; unfold isWeightExp at h ⊢
          simp only [Finsupp.tsub_apply, e0, mkExp_inl0, mkExp_inl1, mkExp_inl2,
            mkExp_inr0, mkExp_inr1, mkExp_inr2]
          omega
        · apply var3_ext <;> simp [e0] <;> omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd hpos'
      rw [mem_expSet_iff] at hd
      unfold isWeightExp at hd
      omega
  rw [hpart, hpos]; omega

private lemma finrank_Vwt_eq_std (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ c₃) = (stdExpSet m₁ m₂ c₁ c₂ c₃).card := by
  have hq := Submodule.finrank_quotient_add_finrank (invSub m₁ m₂ c₁ c₂ c₃)
  rw [finrank_weightPoly, finrank_invSub] at hq
  have hsub := card_expSet_sub_eq_std m₁ m₂ c₁ c₂ c₃
  rw [← hsub, ← hq]
  exact (Nat.add_sub_cancel _ _).symm

private lemma card_stdExpSet_eq_kostka (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    (stdExpSet m₁ m₂ c₁ c₂ c₃).card = kostkaFormula m₁ m₂ c₁ c₂ c₃ := by
  classical
  unfold kostkaFormula
  split_ifs with hsum
  · set b2star : ℕ := ((m₂ : ℤ) - c₁).toNat
    set lo : ℤ := max 0 ((m₂ : ℤ) - c₂)
    set hi : ℤ := min (m₂ : ℤ) c₁ - max 0 ((m₂ : ℤ) - c₃)
    have hcard_Icc : (Finset.Icc lo hi).card = (hi + 1 - lo).toNat := by
      rw [Int.card_Icc]
    have hlen : (hi + 1 - lo).toNat =
        ((min ((m₁ + m₂ : ℤ) - c₁) c₂ + 1) -
          max 0 (max ((c₂ : ℤ) - c₁) (max ((c₂ : ℤ) - m₂) ((m₂ : ℤ) - c₁)))).toNat := by
      congr 1; omega
    rw [← hlen, ← hcard_Icc]
    refine Finset.card_bij (fun d _ => (d (Sum.inr 1) : ℤ)) ?_ ?_ ?_
    · intro d hd
      rw [stdExpSet, Finset.mem_filter, mem_expSet_iff] at hd
      have hw := hd.1; unfold isWeightExp at hw
      rw [Finset.mem_Icc]; omega
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [stdExpSet, Finset.mem_filter, mem_expSet_iff] at hd₁ hd₂
      have hw₁ := hd₁.1; have hw₂ := hd₂.1; unfold isWeightExp at hw₁ hw₂
      have hb1 : d₁ (Sum.inr 1) = d₂ (Sum.inr 1) := by exact_mod_cast heq
      have hb2₁ : d₁ (Sum.inr 2) = b2star := by omega
      have hb2₂ : d₂ (Sum.inr 2) = b2star := by omega
      apply var3_ext <;> omega
    · intro b1z hb1z
      rw [Finset.mem_Icc] at hb1z
      set b1 := b1z.toNat
      have hb1_eq : (b1 : ℤ) = b1z := Int.toNat_of_nonneg (by omega)
      set b2 := b2star
      set b0 := m₂ - b1 - b2
      set a0 := c₁ - b0 - b1
      set a1 := c₂ - b0 - b2
      set a2 := c₃ - b1 - b2
      refine ⟨mkExp a0 a1 a2 b0 b1 b2, ?_, by simp [hb1_eq]⟩
      rw [stdExpSet, Finset.mem_filter, mem_expSet_iff]
      refine ⟨by unfold isWeightExp; simp; omega, by simp; omega⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [stdExpSet, Finset.mem_filter, mem_expSet_iff] at hd
    have hw := hd.1; unfold isWeightExp at hw
    omega

private lemma card_ssytSet_eq_kostka (m₁ m₂ c₁ c₂ c₃ : ℕ) :
    (ssytSet m₁ m₂ c₁ c₂ c₃).card = kostkaFormula m₁ m₂ c₁ c₂ c₃ := by
  unfold kostkaFormula
  split_ifs with hsum
  · set lo : ℤ := max 0 (max ((c₂ : ℤ) - c₁) (max ((c₂ : ℤ) - m₂) ((m₂ : ℤ) - c₁)))
    set hi : ℤ := min ((m₁ + m₂ : ℤ) - c₁) c₂
    have hcard_Icc : (Finset.Icc lo hi).card = (hi + 1 - lo).toNat := by
      rw [Int.card_Icc]
    rw [← hcard_Icc]
    refine Finset.card_bij (fun t _ => (t.2.1 : ℤ)) ?_ ?_ ?_
    · intro t ht
      unfold ssytSet at ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      rw [Finset.mem_Icc]; omega
    · intro t₁ ht₁ t₂ ht₂ heq
      unfold ssytSet at ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht₁ ht₂
      have ha2 : t₁.2.1 = t₂.2.1 := by exact_mod_cast heq
      rcases t₁ with ⟨a1, a2, a3, b2, b3⟩
      rcases t₂ with ⟨a1', a2', a3', b2', b3'⟩
      dsimp only at ht₁ ht₂ ha2
      have : a1 = a1' ∧ a3 = a3' ∧ b2 = b2' ∧ b3 = b3' := by omega
      simp [this.1, ha2, this.2.1, this.2.2.1, this.2.2.2]
    · intro tz htz
      rw [Finset.mem_Icc] at htz
      set a2 := tz.toNat
      have ha2_eq : (a2 : ℤ) = tz := Int.toNat_of_nonneg (by omega)
      have htz' := htz
      simp only [lo, hi, max_le_iff, le_min_iff] at htz'
      have h_a2z : (0 : ℤ) ≤ a2 ∧ (c₂ : ℤ) - c₁ ≤ a2 ∧ (c₂ : ℤ) - m₂ ≤ a2 ∧
          (m₂ : ℤ) - c₁ ≤ a2 ∧ (a2 : ℤ) ≤ (m₁ + m₂ : ℤ) - c₁ ∧ (a2 : ℤ) ≤ c₂ := by
        rw [ha2_eq]; exact ⟨htz'.1.1, htz'.1.2.1, htz'.1.2.2.1, htz'.1.2.2.2, htz'.2.1, htz'.2.2⟩
      refine ⟨(c₁, a2, m₁ + m₂ - c₁ - a2, c₂ - a2, m₂ - (c₂ - a2)), ?_, by simp [ha2_eq]⟩
      unfold ssytSet
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
        by omega, by omega, by omega, by omega, trivial, by omega, by omega⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    unfold ssytSet at ht
    simp only [Finset.mem_filter] at ht
    omega

private lemma kostka_symm_S3 (m₁ m₂ c₁ c₂ c₃ : ℕ) (σ : Equiv.Perm (Fin 3)) :
    let c : Fin 3 → ℕ := ![c₁, c₂, c₃]
    kostkaFormula m₁ m₂ (c (σ 0)) (c (σ 1)) (c (σ 2)) =
      kostkaFormula m₁ m₂ c₁ c₂ c₃ := by
  intro c
  have h12 : ∀ a b d : ℕ, kostkaFormula m₁ m₂ b a d = kostkaFormula m₁ m₂ a b d := by
    intro a b d; unfold kostkaFormula
    by_cases h : a + b + d = m₁ + 2 * m₂
    · rw [if_pos (by omega), if_pos h]; congr 1; omega
    · rw [if_neg (by omega), if_neg h]
  have h23 : ∀ a b d : ℕ, kostkaFormula m₁ m₂ a d b = kostkaFormula m₁ m₂ a b d := by
    intro a b d; unfold kostkaFormula
    by_cases h : a + b + d = m₁ + 2 * m₂
    · rw [if_pos (by omega), if_pos h]; congr 1; omega
    · rw [if_neg (by omega), if_neg h]
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12' : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hcases : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
    generalize hx0 : σ 0 = x0 at h01 h02
    generalize hx1 : σ 1 = x1 at h01 h12'
    generalize hx2 : σ 2 = x2 at h02 h12'
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> simp_all
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp [h0, h1, h2, c]
  · simp only [h0, h1, h2, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact h23 c₁ c₂ c₃
  · simp only [h0, h1, h2, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact h12 c₁ c₂ c₃
  · simp only [h0, h1, h2, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [h23, h12]
  · simp only [h0, h1, h2, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [h12, h23]
  · simp only [h0, h1, h2, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [h12, h23, h12]

private lemma card_simplex3 (m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter fun p => p.1.1 + p.2.1 ≤ m).card =
      (m + 1) * (m + 2) / 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hsplit : (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m + 1).card =
        (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m).card +
        (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 = m + 1).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m + 1)
        (p := fun p => p.1.1 + p.2.1 ≤ m)
      have h1 : ((Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m + 1).filter
          fun p => p.1.1 + p.2.1 ≤ m) =
          Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m := by
        ext p; simp; omega
      have h2 : ((Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m + 1).filter
          fun p => ¬ p.1.1 + p.2.1 ≤ m) =
          Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 = m + 1 := by
        ext p; simp; omega
      rw [h1, h2] at h; exact h.symm
    have hsub : (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 ≤ m).card =
        (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1.1 + p.2.1 ≤ m).card :=
      Finset.card_bij (fun p _ => (⟨p.1.1, by simp_all; omega⟩, ⟨p.2.1, by simp_all; omega⟩))
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ _ _ h => by simp only [Prod.mk.injEq, Fin.ext_iff] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        (fun p hp => ⟨(p.1.castSucc, p.2.castSucc),
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
          Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
    have hdiag : (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 = m + 1).card =
        m + 2 := by
      calc (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1.1 + p.2.1 = m + 1).card
          = (Finset.univ : Finset (Fin (m + 2))).card :=
            Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                exact Prod.ext h (Fin.ext (by have := congrArg Fin.val h; omega)))
              (fun i _ => ⟨(i, ⟨m + 1 - i.1, by omega⟩),
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩)
        _ = m + 2 := Finset.card_fin (m + 2)
    rw [hsplit, hsub, ih, hdiag]
    set a := (m + 1) * (m + 2) / 2
    set b := (m + 2) * (m + 3) / 2
    have h1 : 2 * a = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
    have h2 : 2 * b = (m + 2) * (m + 3) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 2)))
    have h2eq : 2 * (a + (m + 2)) = 2 * b := by linarith [h1, h2]
    omega

private lemma sum_card_expSet (m₁ m₂ : ℕ) :
    (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
      ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
        (expSet m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂)).card) =
    ((m₁ + 1) * (m₁ + 2) / 2) * ((m₂ + 1) * (m₂ + 2) / 2) := by
  classical
  set S₁ := (Finset.univ : Finset (Fin (m₁ + 1) × Fin (m₁ + 1))).filter fun p => p.1.1 + p.2.1 ≤ m₁
  set S₂ := (Finset.univ : Finset (Fin (m₂ + 1) × Fin (m₂ + 1))).filter fun p => p.1.1 + p.2.1 ≤ m₂
  set I := (Finset.range (m₁ + 2 * m₂ + 1)).biUnion fun c₁ =>
    (Finset.range (m₁ + 2 * m₂ + 1 - c₁)).image fun c₂ => (c₁, c₂)
  have hsum_eq : (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
      ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
        (expSet m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂)).card) =
      (I.biUnion fun c => expSet m₁ m₂ c.1 c.2 (m₁ + 2 * m₂ - c.1 - c.2)).card := by
    rw [Finset.card_biUnion]
    · unfold I
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ h; exact congrArg Prod.snd h
      · intro a _ b _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    · intro c _ d _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro e he1 he2
      rw [mem_expSet_iff] at he1 he2
      unfold isWeightExp at he1 he2
      exact hne (Prod.ext (by omega) (by omega))
  rw [hsum_eq, ← card_simplex3 m₁, ← card_simplex3 m₂, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (pq : (Fin (m₁ + 1) × Fin (m₁ + 1)) × (Fin (m₂ + 1) × Fin (m₂ + 1))) _ =>
      mkExp pq.1.1.1 pq.1.2.1 (m₁ - pq.1.1.1 - pq.1.2.1)
            pq.2.1.1 pq.2.2.1 (m₂ - pq.2.1.1 - pq.2.2.1))
    ?_ ?_ ?_).symm
  · intro pq hpq
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    simp only [Finset.mem_biUnion, I, Finset.mem_image, Finset.mem_range, mem_expSet_iff]
    refine ⟨(pq.1.1.1 + pq.2.1.1 + pq.2.2.1, pq.1.2.1 + pq.2.1.1 + (m₂ - pq.2.1.1 - pq.2.2.1)),
      ⟨pq.1.1.1 + pq.2.1.1 + pq.2.2.1, by omega,
       pq.1.2.1 + pq.2.1.1 + (m₂ - pq.2.1.1 - pq.2.2.1), by omega, rfl⟩,
      by unfold isWeightExp; simp; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h0 := congrArg (fun f => f (Sum.inl 0)) heq
    have h1 := congrArg (fun f => f (Sum.inl 1)) heq
    have h2 := congrArg (fun f => f (Sum.inr 0)) heq
    have h3 := congrArg (fun f => f (Sum.inr 1)) heq
    simp at h0 h1 h2 h3
    exact Prod.ext (Prod.ext (Fin.ext h0) (Fin.ext h1)) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  · intro d hd
    simp only [Finset.mem_biUnion, I, Finset.mem_image, Finset.mem_range, mem_expSet_iff] at hd
    rcases hd with ⟨⟨c₁, c₂⟩, _, hw⟩
    unfold isWeightExp at hw
    refine ⟨((⟨d (Sum.inl 0), by omega⟩, ⟨d (Sum.inl 1), by omega⟩),
             (⟨d (Sum.inr 0), by omega⟩, ⟨d (Sum.inr 1), by omega⟩)), ?_, ?_⟩
    · simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply var3_ext <;> simp <;> omega

private lemma total_dim_formula (m₁ m₂ : ℕ) :
    (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
      ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
        Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂))) =
    (m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2) / 2 := by
  have hterm : ∀ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
      ∀ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
        Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂)) +
          (if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ m₁ + 2 * m₂ - c₁ - c₂ then
            (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (m₁ + 2 * m₂ - c₁ - c₂ - 1)).card
          else 0) =
        (expSet m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂)).card := by
    intro c₁ _ c₂ _
    have hq := Submodule.finrank_quotient_add_finrank
      (invSub m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂))
    rw [finrank_weightPoly, finrank_invSub] at hq
    exact hq
  have hsum_add :
      (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
        ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
          Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂))) +
      (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
        ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
          if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ m₁ + 2 * m₂ - c₁ - c₂ then
            (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (m₁ + 2 * m₂ - c₁ - c₂ - 1)).card
          else 0) =
      ((m₁ + 1) * (m₁ + 2) / 2) * ((m₂ + 1) * (m₂ + 2) / 2) := by
    rw [← Finset.sum_add_distrib, ← sum_card_expSet m₁ m₂]
    refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c₂ hc₂ => hterm c₁ hc₁ c₂ hc₂
  have hshift :
      (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
        ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
          if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ m₁ + 2 * m₂ - c₁ - c₂ then
            (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (m₁ + 2 * m₂ - c₁ - c₂ - 1)).card
          else 0) =
      if 1 ≤ m₁ ∧ 1 ≤ m₂ then
        (m₁ * (m₁ + 1) / 2) * (m₂ * (m₂ + 1) / 2)
      else 0 := by
    split_ifs with h12
    · have hsc := sum_card_expSet (m₁ - 1) (m₂ - 1)
      rw [show m₁ - 1 + 1 = m₁ by omega, show m₁ - 1 + 2 = m₁ + 1 by omega,
        show m₂ - 1 + 1 = m₂ by omega, show m₂ - 1 + 2 = m₂ + 1 by omega] at hsc
      rw [← hsc]
      have hfilt : ∀ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
          (∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
            if 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ m₁ + 2 * m₂ - c₁ - c₂ then
              (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (m₁ + 2 * m₂ - c₁ - c₂ - 1)).card
            else 0) =
          if 1 ≤ c₁ ∧ c₁ ≤ m₁ + 2 * m₂ - 2 then
            ∑ c₂' ∈ Finset.range (m₁ - 1 + 2 * (m₂ - 1) + 1 - (c₁ - 1)),
              (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) c₂'
                (m₁ - 1 + 2 * (m₂ - 1) - (c₁ - 1) - c₂')).card
          else 0 := by
        intro c₁ hc₁
        rw [Finset.mem_range] at hc₁
        split_ifs with hc1b
        · refine (Finset.sum_bij_ne_zero (fun c₂' _ _ => c₂' + 1) ?_ ?_ ?_ ?_).symm
          · intro c₂' hc₂' _; rw [Finset.mem_range] at hc₂' ⊢; omega
          · intro a _ _ b _ _ h; omega
          · intro c₂ hc₂ hne
            rw [Finset.mem_range] at hc₂
            split_ifs at hne with hcond
            · refine ⟨c₂ - 1, Finset.mem_range.mpr (by omega), ?_, by omega⟩
              intro hz; apply hne
              have he : (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (m₁ + 2 * m₂ - c₁ - c₂ - 1)).card =
                  (expSet (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (m₁ - 1 + 2 * (m₂ - 1) - (c₁ - 1) - (c₂ - 1))).card := by
                congr 2; omega
              rw [he]; exact hz
            · exact absurd rfl hne
          · intro c₂' hc₂' _
            rw [Finset.mem_range] at hc₂'
            rw [if_pos (by omega)]
            congr 2 <;> omega
        · refine Finset.sum_eq_zero fun c₂ hc₂ => ?_
          rw [Finset.mem_range] at hc₂
          rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hfilt]
      refine (Finset.sum_bij_ne_zero (fun c₁' _ _ => c₁' + 1) ?_ ?_ ?_ ?_).symm
      · intro c₁' hc₁' _; rw [Finset.mem_range] at hc₁' ⊢; omega
      · intro a _ _ b _ _ h; omega
      · intro c₁ hc₁ hne
        rw [Finset.mem_range] at hc₁
        split_ifs at hne with hcond
        · refine ⟨c₁ - 1, Finset.mem_range.mpr (by omega), ?_, by omega⟩
          simpa [if_pos hcond] using hne
        · exact absurd rfl hne
      · intro c₁' hc₁' _
        rw [Finset.mem_range] at hc₁'
        rw [if_pos (by omega)]
        simp
    · refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
      rw [if_neg (by omega)]
  rw [hshift] at hsum_add
  set T1 := (m₁ + 1) * (m₁ + 2) / 2
  set T2 := (m₂ + 1) * (m₂ + 2) / 2
  have hT1 : 2 * T1 = (m₁ + 1) * (m₁ + 2) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m₁ + 1)))
  have hT2 : 2 * T2 = (m₂ + 1) * (m₂ + 2) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m₂ + 1)))
  have h4 : 4 * (T1 * T2 - (if 1 ≤ m₁ ∧ 1 ≤ m₂ then (m₁ * (m₁ + 1) / 2) * (m₂ * (m₂ + 1) / 2) else 0)) =
      2 * ((m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2)) := by
    split_ifs with h12
    · set S1 := m₁ * (m₁ + 1) / 2
      set S2 := m₂ * (m₂ + 1) / 2
      have hS1 : 2 * S1 = m₁ * (m₁ + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m₁))
      have hS2 : 2 * S2 = m₂ * (m₂ + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m₂))
      have hle : S1 * S2 ≤ T1 * T2 :=
        Nat.mul_le_mul (by nlinarith) (by nlinarith)
      have h1z : (2 : ℤ) * T1 = ((m₁ : ℤ) + 1) * (m₁ + 2) := by exact_mod_cast hT1
      have h2z : (2 : ℤ) * T2 = ((m₂ : ℤ) + 1) * (m₂ + 2) := by exact_mod_cast hT2
      have h3z : (2 : ℤ) * S1 = (m₁ : ℤ) * (m₁ + 1) := by exact_mod_cast hS1
      have h4z : (2 : ℤ) * S2 = (m₂ : ℤ) * (m₂ + 1) := by exact_mod_cast hS2
      zify [hle]
      calc (4 : ℤ) * ((T1 : ℤ) * T2 - (S1 : ℤ) * S2)
          = (2 * (T1 : ℤ)) * (2 * T2) - (2 * S1) * (2 * S2) := by ring
        _ = ((m₁ : ℤ) + 1) * (m₁ + 2) * (((m₂ : ℤ) + 1) * (m₂ + 2)) -
              (m₁ : ℤ) * (m₁ + 1) * ((m₂ : ℤ) * (m₂ + 1)) := by rw [h1z, h2z, h3z, h4z]
        _ = 2 * (((m₁ : ℤ) + 1) * (m₂ + 1) * (m₁ + m₂ + 2)) := by ring
    · rcases Nat.eq_zero_or_pos m₁ with rfl | h1
      · have hT1' : T1 = 1 := by norm_num [T1]
        have : 4 * (T1 * T2 - 0) = 2 * (2 * T2) := by rw [Nat.sub_zero, hT1']; ring
        rw [this, hT2]; ring
      · have hm2 : m₂ = 0 := by omega
        subst hm2
        have hT2' : T2 = 1 := by norm_num [T2]
        have : 4 * (T1 * T2 - 0) = 2 * (2 * T1) := by rw [Nat.sub_zero, hT2']; ring
        rw [this, hT1]; ring
  have hdvd : 2 ∣ (m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2) := by
    by_cases h1 : Even (m₁ + 1)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_iff_two_dvd.mp h1) _) _
    · by_cases h2 : Even (m₂ + 1)
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_iff_two_dvd.mp h2) _) _
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by rw [Nat.even_iff] at h1 h2 ⊢; omega)) _
  omega

/-! ### Part 3: Colored-walk expansion and red/blue vanishing -/

private lemma derivStep_leibniz (b : Bool) (p q : MvPolynomial Var3 ℂ) :
    (if b then derivY1 (p * q) else derivY2 (p * q)) =
      (if b then derivY1 p else derivY2 p) * q + p * (if b then derivY1 q else derivY2 q) := by
  cases b <;> simp [Derivation.leibniz, mul_comm, add_comm]

private lemma applyWord_append_singleton (w : List Bool) (b : Bool) (p : MvPolynomial Var3 ℂ) :
    applyWord (w ++ [b]) p = if b then derivY1 (applyWord w p) else derivY2 (applyWord w p) := by
  unfold applyWord; rw [List.foldl_append]; simp

private lemma subword_append_singleton (w mask : List Bool) (b c : Bool)
    (hlen : w.length = mask.length) :
    subword (w ++ [b]) (mask ++ [c]) =
      if c then subword w mask ++ [b] else subword w mask := by
  unfold subword
  rw [List.zip_append hlen, List.filterMap_append]
  cases c <;> simp

private lemma applyWord_colored_expansion (m₁ m₂ : ℕ) (w : List Bool) :
    applyWord w (hwv m₁ m₂) =
      ∑ mask : Fin w.length → Bool,
        applyWord (subword w (List.ofFn mask)) (X (Sum.inl 0) ^ m₁) *
        applyWord (subword w (List.ofFn (fun i => !mask i))) (X (Sum.inr 0) ^ m₂) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [applyWord, subword, hwv]
  | append_singleton w b ih =>
    rw [applyWord_append_singleton, ih, show (if b then derivY1 _ else derivY2 _) =
      ∑ mask : Fin w.length → Bool,
        (if b then derivY1 else derivY2)
          (applyWord (subword w (List.ofFn mask)) (X (Sum.inl 0) ^ m₁) *
           applyWord (subword w (List.ofFn (fun i => !mask i))) (X (Sum.inr 0) ^ m₂)) by
      cases b <;> simp [map_sum]]
    have hstep : ∀ mask : Fin w.length → Bool,
        (if b then derivY1 else derivY2)
          (applyWord (subword w (List.ofFn mask)) (X (Sum.inl 0) ^ m₁) *
           applyWord (subword w (List.ofFn (fun i => !mask i))) (X (Sum.inr 0) ^ m₂)) =
        applyWord (subword w (List.ofFn mask) ++ [b]) (X (Sum.inl 0) ^ m₁) *
          applyWord (subword w (List.ofFn (fun i => !mask i))) (X (Sum.inr 0) ^ m₂) +
        applyWord (subword w (List.ofFn mask)) (X (Sum.inl 0) ^ m₁) *
          applyWord (subword w (List.ofFn (fun i => !mask i)) ++ [b]) (X (Sum.inr 0) ^ m₂) := by
      intro mask
      rw [applyWord_append_singleton, applyWord_append_singleton]
      cases b <;> simp [Derivation.leibniz, mul_comm, add_comm]
    simp_rw [hstep, Finset.sum_add_distrib]
    let e : (Fin w.length → Bool) × Bool ≃ (Fin (w ++ [b]).length → Bool) :=
      { toFun := fun p i =>
          if h : i.1 < w.length then p.1 ⟨i.1, h⟩ else p.2
        invFun := fun f =>
          (fun i => f ⟨i.1, by simp⟩, f ⟨w.length, by simp⟩)
        left_inv := fun ⟨m, c⟩ => by
          ext i
          · simp [i.2]
          · simp
        right_inv := fun f => by
          funext i
          by_cases h : i.1 < w.length
          · simp [h]
          · have hi : i = ⟨w.length, by simp⟩ := Fin.ext (by
              dsimp only
              have h2 : i.1 < w.length + 1 := by simpa [List.length_append] using i.2
              omega)
            subst hi; simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Fintype.sum_bool]
    congr 1 <;> refine Finset.sum_congr rfl fun mask _ => ?_
    · have hm1 : List.ofFn (e (mask, true)) = List.ofFn mask ++ [true] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, e, Equiv.coe_fn_mk]
          by_cases h : i < w.length
          · rw [dif_pos h, List.getElem_append_left (by simp; exact h)]; simp
          · have hi : i = w.length := by simp at h1; omega
            subst hi; simp
      have hm2 : List.ofFn (fun i => !e (mask, true) i) = List.ofFn (fun i => !mask i) ++ [false] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, e, Equiv.coe_fn_mk]
          by_cases h : i < w.length
          · rw [dif_pos h, List.getElem_append_left (by simp; exact h)]; simp
          · have hi : i = w.length := by simp at h1; omega
            subst hi; simp
      rw [hm1, hm2, subword_append_singleton w (List.ofFn mask) b true (by simp),
        subword_append_singleton w (List.ofFn (fun i => !mask i)) b false (by simp)]
      simp
    · have hm1 : List.ofFn (e (mask, false)) = List.ofFn mask ++ [false] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, e, Equiv.coe_fn_mk]
          by_cases h : i < w.length
          · rw [dif_pos h, List.getElem_append_left (by simp; exact h)]; simp
          · have hi : i = w.length := by simp at h1; omega
            subst hi; simp
      have hm2 : List.ofFn (fun i => !e (mask, false) i) = List.ofFn (fun i => !mask i) ++ [true] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, e, Equiv.coe_fn_mk]
          by_cases h : i < w.length
          · rw [dif_pos h, List.getElem_append_left (by simp; exact h)]; simp
          · have hi : i = w.length := by simp at h1; omega
            subst hi; simp
      rw [hm1, hm2, subword_append_singleton w (List.ofFn mask) b false (by simp),
        subword_append_singleton w (List.ofFn (fun i => !mask i)) b true (by simp)]
      simp

private lemma applyWord_red_shape (m₁ : ℕ) (l : List Bool) :
    (¬ isValidRed m₁ l → applyWord l (X (Sum.inl 0) ^ m₁) = 0) ∧
    (isValidRed m₁ l →
      ∃ c : ℂ, applyWord l (X (Sum.inl 0) ^ m₁) =
        c • (X (Sum.inl 0) ^ (m₁ - l.count true) *
             X (Sum.inl 1) ^ (l.count true - l.count false) *
             X (Sum.inl 2) ^ (l.count false))) := by
  have hY1 : ∀ a b c : ℕ,
      derivY1 (X (Sum.inl 0) ^ a * X (Sum.inl 1) ^ b * X (Sum.inl 2) ^ c) =
        if a = 0 then 0 else (a : ℂ) • (X (Sum.inl 0) ^ (a - 1) * X (Sum.inl 1) ^ (b + 1) * X (Sum.inl 2) ^ c) := by
    intro a b c
    rw [monomial_3_inl]; unfold derivY1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp only [mkExp_inl0, mkExp_inr1, ↓reduceIte, add_zero]
    split_ifs with ha
    · rfl
    · rw [monomial_3_inl, smul_monomial, smul_eq_mul, mul_one, one_mul]
      exact congrArg (fun d => monomial d ((a : ℂ))) (var3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  have hY2 : ∀ a b c : ℕ,
      derivY2 (X (Sum.inl 0) ^ a * X (Sum.inl 1) ^ b * X (Sum.inl 2) ^ c) =
        if b = 0 then 0 else (b : ℂ) • (X (Sum.inl 0) ^ a * X (Sum.inl 1) ^ (b - 1) * X (Sum.inl 2) ^ (c + 1)) := by
    intro a b c
    rw [monomial_3_inl]; unfold derivY2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp only [mkExp_inl1, mkExp_inr0, ↓reduceIte, add_zero]
    split_ifs with hb
    · rfl
    · rw [monomial_3_inl, smul_monomial, smul_eq_mul, mul_one, one_mul]
      exact congrArg (fun d => monomial d ((b : ℂ))) (var3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd ⟨fun _ => by simp, by simp⟩ h, fun _ => ⟨1, by simp [applyWord]⟩⟩
  | append_singleton l b ih =>
    have hsplit_val : isValidRed m₁ (l ++ [b]) ↔
        isValidRed m₁ l ∧ (if b then l.count true + 1 ≤ m₁ else l.count false + 1 ≤ l.count true) := by
      unfold isValidRed
      constructor
      · rintro ⟨hp, ht⟩
        refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
        · by_cases hk : k ≤ l.length
          · simpa [List.take_append_of_le_length hk] using hp k
          · have hk' := hp l.length
            rw [List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)] at hk'
            rwa [List.take_of_length_le (by omega)]
        · cases b <;> simp at ht <;> omega
        · cases b
          · have := hp (l.length + 1); rw [List.take_of_length_le (by simp)] at this; simp at this ⊢; omega
          · simp only [↓reduceIte]; simp [List.count_append] at ht; omega
      · rintro ⟨⟨hp, ht⟩, hb⟩
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k ≤ l.length
          · simpa [List.take_append_of_le_length hk] using hp k
          · rw [List.take_of_length_le (by simp; omega)]
            cases b
            · simp at hb ⊢; omega
            · have := hp l.length; simp [List.take_of_length_le] at this; simp; omega
        · cases b <;> simp at hb ⊢ <;> omega
    constructor
    · intro hinv
      rw [applyWord_append_singleton]
      by_cases hl : isValidRed m₁ l
      · rcases ih.2 hl with ⟨c, hc⟩
        rw [hc]
        cases b
        · rw [if_neg Bool.false_ne_true, derivY2.map_smul, hY2]
          have hbad : ¬ l.count false + 1 ≤ l.count true := fun h => hinv (hsplit_val.mpr ⟨hl, h⟩)
          have h0 : l.count true - l.count false = 0 := by omega
          simp [h0]
        · rw [if_pos rfl, derivY1.map_smul, hY1]
          have hbad : ¬ l.count true + 1 ≤ m₁ := fun h => hinv (hsplit_val.mpr ⟨hl, h⟩)
          have h0 : m₁ - l.count true = 0 := by omega
          simp [h0]
      · rw [ih.1 hl]; cases b <;> simp
    · intro hval
      rcases hsplit_val.mp hval with ⟨hl, hb⟩
      rcases ih.2 hl with ⟨c, hc⟩
      rw [applyWord_append_singleton, hc]
      cases b
      · rw [if_neg Bool.false_ne_true, derivY2.map_smul, hY2]
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        refine ⟨c * ((l.count true - l.count false : ℕ) : ℂ), ?_⟩
        rw [if_neg (by omega), smul_smul]
        simp only [List.count_append, List.count_singleton, show (false == true) = false by rfl,
          add_zero, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        rw [show l.count true - l.count false - 1 = l.count true - (l.count false + 1) by omega]
      · rw [if_pos rfl, derivY1.map_smul, hY1]
        simp only [↓reduceIte] at hb
        refine ⟨c * ((m₁ - l.count true : ℕ) : ℂ), ?_⟩
        rw [if_neg (by omega), smul_smul]
        simp only [List.count_append, List.count_singleton, beq_self_eq_true,
          show (true == false) = false by rfl, add_zero, ↓reduceIte, Bool.false_eq_true]
        have hlen_l : l.count false ≤ l.count true := by
          have := hl.1 l.length; rwa [List.take_of_length_le (le_refl _)] at this
        rw [show m₁ - l.count true - 1 = m₁ - (l.count true + 1) by omega,
          show l.count true - l.count false + 1 = l.count true + 1 - l.count false by omega]

private lemma applyWord_blue_shape (m₂ : ℕ) (l : List Bool) :
    (¬ isValidBlue m₂ l → applyWord l (X (Sum.inr 0) ^ m₂) = 0) ∧
    (isValidBlue m₂ l →
      ∃ c : ℂ, applyWord l (X (Sum.inr 0) ^ m₂) =
        c • (X (Sum.inr 0) ^ (m₂ - l.count false) *
             X (Sum.inr 1) ^ (l.count false - l.count true) *
             X (Sum.inr 2) ^ (l.count true))) := by
  have hY2 : ∀ a b c : ℕ,
      derivY2 (X (Sum.inr 0) ^ a * X (Sum.inr 1) ^ b * X (Sum.inr 2) ^ c) =
        if a = 0 then 0 else (a : ℂ) • (X (Sum.inr 0) ^ (a - 1) * X (Sum.inr 1) ^ (b + 1) * X (Sum.inr 2) ^ c) := by
    intro a b c
    rw [monomial_3_inr]; unfold derivY2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp only [mkExp_inl1, mkExp_inr0, ↓reduceIte, zero_add]
    split_ifs with ha
    · rfl
    · rw [monomial_3_inr, smul_monomial, smul_eq_mul, mul_one, one_mul]
      exact congrArg (fun d => monomial d ((a : ℂ))) (var3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  have hY1 : ∀ a b c : ℕ,
      derivY1 (X (Sum.inr 0) ^ a * X (Sum.inr 1) ^ b * X (Sum.inr 2) ^ c) =
        if b = 0 then 0 else (b : ℂ) • (X (Sum.inr 0) ^ a * X (Sum.inr 1) ^ (b - 1) * X (Sum.inr 2) ^ (c + 1)) := by
    intro a b c
    rw [monomial_3_inr]; unfold derivY1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial]
    simp only [mkExp_inl0, mkExp_inr1, ↓reduceIte, zero_add]
    split_ifs with hb
    · rfl
    · rw [monomial_3_inr, smul_monomial, smul_eq_mul, mul_one, one_mul]
      exact congrArg (fun d => monomial d ((b : ℂ))) (var3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun h => absurd ⟨fun _ => by simp, by simp⟩ h, fun _ => ⟨1, by simp [applyWord]⟩⟩
  | append_singleton l b ih =>
    have hsplit_val : isValidBlue m₂ (l ++ [b]) ↔
        isValidBlue m₂ l ∧ (if b then l.count true + 1 ≤ l.count false else l.count false + 1 ≤ m₂) := by
      unfold isValidBlue
      constructor
      · rintro ⟨hp, ht⟩
        refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
        · by_cases hk : k ≤ l.length
          · simpa [List.take_append_of_le_length hk] using hp k
          · have hk' := hp l.length
            rw [List.take_append_of_le_length (le_refl _), List.take_of_length_le (le_refl _)] at hk'
            rwa [List.take_of_length_le (by omega)]
        · cases b <;> simp at ht <;> omega
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; simp [List.count_append] at ht; omega
          · have := hp (l.length + 1); rw [List.take_of_length_le (by simp)] at this; simp at this ⊢; omega
      · rintro ⟨⟨hp, ht⟩, hb⟩
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k ≤ l.length
          · simpa [List.take_append_of_le_length hk] using hp k
          · rw [List.take_of_length_le (by simp; omega)]
            cases b
            · have := hp l.length; simp [List.take_of_length_le] at this; simp; omega
            · simp at hb ⊢; omega
        · cases b <;> simp at hb ⊢ <;> omega
    constructor
    · intro hinv
      rw [applyWord_append_singleton]
      by_cases hl : isValidBlue m₂ l
      · rcases ih.2 hl with ⟨c, hc⟩
        rw [hc]
        cases b
        · rw [if_neg Bool.false_ne_true, derivY2.map_smul, hY2]
          have hbad : ¬ l.count false + 1 ≤ m₂ := fun h => hinv (hsplit_val.mpr ⟨hl, h⟩)
          have h0 : m₂ - l.count false = 0 := by omega
          simp [h0]
        · rw [if_pos rfl, derivY1.map_smul, hY1]
          have hbad : ¬ l.count true + 1 ≤ l.count false := fun h => hinv (hsplit_val.mpr ⟨hl, h⟩)
          have h0 : l.count false - l.count true = 0 := by omega
          simp [h0]
      · rw [ih.1 hl]; cases b <;> simp
    · intro hval
      rcases hsplit_val.mp hval with ⟨hl, hb⟩
      rcases ih.2 hl with ⟨c, hc⟩
      rw [applyWord_append_singleton, hc]
      cases b
      · rw [if_neg Bool.false_ne_true, derivY2.map_smul, hY2]
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        refine ⟨c * ((m₂ - l.count false : ℕ) : ℂ), ?_⟩
        rw [if_neg (by omega), smul_smul]
        simp only [List.count_append, List.count_singleton, show (false == true) = false by rfl,
          add_zero, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        have hlen_l : l.count true ≤ l.count false := by
          have := hl.1 l.length; rwa [List.take_of_length_le (le_refl _)] at this
        rw [show m₂ - l.count false - 1 = m₂ - (l.count false + 1) by omega,
          show l.count false - l.count true + 1 = l.count false + 1 - l.count true by omega]
      · rw [if_pos rfl, derivY1.map_smul, hY1]
        simp only [↓reduceIte] at hb
        refine ⟨c * ((l.count false - l.count true : ℕ) : ℂ), ?_⟩
        rw [if_neg (by omega), smul_smul]
        simp only [List.count_append, List.count_singleton, beq_self_eq_true,
          show (true == false) = false by rfl, add_zero, ↓reduceIte, Bool.false_eq_true]
        rw [show l.count false - l.count true - 1 = l.count false - (l.count true + 1) by omega]

/-! ### Part 4: Bargmann–Fock form, unique HWV, and spanning bound -/

private def expFac (d : Var3 →₀ ℕ) : ℕ :=
  ∏ v : Var3, (d v).factorial

private lemma expFac_pos (d : Var3 →₀ ℕ) : 0 < expFac d :=
  Finset.prod_pos fun v _ => Nat.factorial_pos (d v)

private noncomputable def bfInner (p q : MvPolynomial Var3 ℂ) : ℂ :=
  ∑ d ∈ p.support ∪ q.support, (expFac d : ℂ) * coeff d p * starRingEnd ℂ (coeff d q)

private lemma bfInner_eq_sum_sup (s : Finset (Var3 →₀ ℕ)) (p q : MvPolynomial Var3 ℂ)
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) :
    bfInner p q = ∑ d ∈ s, (expFac d : ℂ) * coeff d p * starRingEnd ℂ (coeff d q) := by
  unfold bfInner
  refine Finset.sum_subset (Finset.union_subset hp hq) fun d _ hd => ?_
  have h1 : coeff d p = 0 := notMem_support_iff.mp (fun h => hd (Finset.mem_union_left _ h))
  simp [h1]

private lemma bfInner_add_left (p₁ p₂ q : MvPolynomial Var3 ℂ) :
    bfInner (p₁ + p₂) q = bfInner p₁ q + bfInner p₂ q := by
  set s := p₁.support ∪ p₂.support ∪ q.support
  have h1 : (p₁ + p₂).support ⊆ s :=
    support_add.trans Finset.subset_union_left
  rw [bfInner_eq_sum_sup s (p₁ + p₂) q h1 (Finset.subset_union_right),
    bfInner_eq_sum_sup s p₁ q (Finset.subset_union_left.trans Finset.subset_union_left) (Finset.subset_union_right),
    bfInner_eq_sum_sup s p₂ q (Finset.subset_union_right.trans Finset.subset_union_left) (Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by simp [coeff_add]; ring

private lemma bfInner_add_right (p q₁ q₂ : MvPolynomial Var3 ℂ) :
    bfInner p (q₁ + q₂) = bfInner p q₁ + bfInner p q₂ := by
  set s := p.support ∪ (q₁.support ∪ q₂.support)
  have h1 : (q₁ + q₂).support ⊆ s :=
    support_add.trans (Finset.subset_union_right)
  rw [bfInner_eq_sum_sup s p (q₁ + q₂) Finset.subset_union_left h1,
    bfInner_eq_sum_sup s p q₁ Finset.subset_union_left (Finset.subset_union_left.trans Finset.subset_union_right),
    bfInner_eq_sum_sup s p q₂ Finset.subset_union_left (Finset.subset_union_right.trans Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by simp [coeff_add]; ring

private lemma bfInner_smul_left (a : ℂ) (p q : MvPolynomial Var3 ℂ) :
    bfInner (a • p) q = a * bfInner p q := by
  set s := p.support ∪ q.support
  rw [bfInner_eq_sum_sup s (a • p) q (support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    bfInner_eq_sum_sup s p q Finset.subset_union_left Finset.subset_union_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by simp [coeff_smul]; ring

private lemma bfInner_smul_right (a : ℂ) (p q : MvPolynomial Var3 ℂ) :
    bfInner p (a • q) = starRingEnd ℂ a * bfInner p q := by
  set s := p.support ∪ q.support
  rw [bfInner_eq_sum_sup s p (a • q) Finset.subset_union_left (support_smul.trans Finset.subset_union_right),
    bfInner_eq_sum_sup s p q Finset.subset_union_left Finset.subset_union_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by simp [coeff_smul]; ring

private lemma bfInner_self_eq_zero_iff (p : MvPolynomial Var3 ℂ) :
    bfInner p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hre : (bfInner p p).re = 0 := by rw [h]; rfl
    unfold bfInner at hre
    rw [Finset.union_self, Complex.re_sum] at hre
    have hterm : ∀ d ∈ p.support, ((expFac d : ℂ) * coeff d p * starRingEnd ℂ (coeff d p)).re =
        (expFac d : ℝ) * ‖coeff d p‖ ^ 2 := by
      intro d _
      have hz : coeff d p * starRingEnd ℂ (coeff d p) = ((‖coeff d p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hz, show (expFac d : ℂ) * ((‖coeff d p‖ ^ 2 : ℝ) : ℂ) =
          (((expFac d : ℝ) * ‖coeff d p‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [Finset.sum_congr rfl hterm] at hre
    have hnn : ∀ d ∈ p.support, 0 ≤ (expFac d : ℝ) * ‖coeff d p‖ ^ 2 := fun d _ =>
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
    ext d
    by_cases hd : d ∈ p.support
    · have hz := hall d hd
      have hpos : (0 : ℝ) < expFac d := Nat.cast_pos.mpr (expFac_pos d)
      have hn : ‖coeff d p‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hpos)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    · exact notMem_support_iff.mp hd
  · rintro rfl; simp [bfInner]

private lemma bfInner_X_pderiv_adj (u v : Var3) (huv : u ≠ v) (p q : MvPolynomial Var3 ℂ) :
    bfInner (X u * pderiv v p) q = bfInner p (X v * pderiv u q) := by
  have hmono : ∀ (d e : Var3 →₀ ℕ) (a b : ℂ),
      bfInner (X u * pderiv v (monomial d a)) (monomial e b) =
      bfInner (monomial d a) (X v * pderiv u (monomial e b)) := by
    intro d e a b
    have hbm : ∀ (f g : Var3 →₀ ℕ) (x y : ℂ),
        bfInner (monomial f x) (monomial g y) =
          if f = g then (expFac f : ℂ) * x * starRingEnd ℂ y else 0 := by
      intro f g x y
      rw [bfInner_eq_sum_sup {f, g} (monomial f x) (monomial g y)
        (support_monomial_subset.trans (by simp))
        (support_monomial_subset.trans (by simp))]
      by_cases hfg : f = g
      · subst hfg; simp [coeff_monomial]
      · rw [Finset.sum_pair hfg]; simp [coeff_monomial, hfg, Ne.symm hfg]
    rw [X_mul_pderiv_monomial, X_mul_pderiv_monomial]
    by_cases hdv : d v = 0
    · simp only [hdv, ↓reduceIte]
      have h0 : bfInner 0 (monomial e b) = 0 := by simp [bfInner]
      rw [h0]
      split_ifs with heu
      · simp [bfInner]
      · rw [hbm]; split_ifs with heq
        · exfalso
          have := congrArg (fun f => f v) heq
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, huv.symm, hdv] at this
        · rfl
    · by_cases heu : e u = 0
      · simp only [hdv, heu, ↓reduceIte]
        have h0 : bfInner (monomial d a) 0 = 0 := by simp [bfInner]
        rw [h0, hbm]; split_ifs with heq
        · exfalso
          have := congrArg (fun f => f u) heq
          simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, huv, heu] at this
        · rfl
      · simp only [hdv, heu, ↓reduceIte, hbm]
        have hiff : d - Finsupp.single v 1 + Finsupp.single u 1 = e ↔
            d = e - Finsupp.single u 1 + Finsupp.single v 1 := by
          constructor <;> intro h <;> ext w
          · have hw := congrArg (fun f => f w) h
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hw ⊢
            by_cases h1 : w = v <;> by_cases h2 : w = u
            · exact absurd (h1.symm.trans h2) huv.symm
            · subst h1; simp only [↓reduceIte, huv.symm, Ne.symm huv, Ne.symm huv.symm] at hw ⊢; omega
            · subst h2; simp only [↓reduceIte, huv, Ne.symm huv] at hw ⊢; omega
            · simp only [h1, h2, Ne.symm h1, Ne.symm h2, ↓reduceIte, add_zero, tsub_zero] at hw ⊢; omega
          · have hw := congrArg (fun f => f w) h
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hw ⊢
            by_cases h1 : w = v <;> by_cases h2 : w = u
            · exact absurd (h1.symm.trans h2) huv.symm
            · subst h1; simp only [↓reduceIte, huv.symm, Ne.symm huv, Ne.symm huv.symm] at hw ⊢; omega
            · subst h2; simp only [↓reduceIte, huv, Ne.symm huv] at hw ⊢; omega
            · simp only [h1, h2, Ne.symm h1, Ne.symm h2, ↓reduceIte, add_zero, tsub_zero] at hw ⊢; omega
        by_cases heq : d - Finsupp.single v 1 + Finsupp.single u 1 = e
        · rw [if_pos heq, if_pos (hiff.mp heq)]
          have hfac : expFac e * d v = expFac d * e u := by
            have hrel : ∀ w : Var3, w ≠ u → w ≠ v → e w = d w := fun w h1 h2 => by
              have hw := congrArg (fun f => f w) heq
              simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, h1.symm, h2.symm] at hw
              exact hw.symm
            have h_u : e u = d u + 1 := by
              have hw := congrArg (fun f => f u) heq
              simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, huv.symm] at hw
              omega
            have h_v : d v = e v + 1 := by
              have hw := congrArg (fun f => f v) heq
              simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, huv] at hw
              omega
            unfold expFac
            have hsplit : ∀ f : Var3 → ℕ, (∏ w : Var3, f w) =
                (∏ w ∈ (Finset.univ.erase u).erase v, f w) * f v * f u := fun f => by
              have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
              rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ u),
                ← Finset.prod_erase_mul _ _ hv_mem]
            rw [hsplit, hsplit]
            have hrest : (∏ w ∈ (Finset.univ.erase u).erase v, (e w).factorial) =
                ∏ w ∈ (Finset.univ.erase u).erase v, (d w).factorial :=
              Finset.prod_congr rfl fun w hw => by
                rw [hrel w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1]
            rw [hrest, h_u, h_v, Nat.factorial_succ, Nat.factorial_succ]
            ring
          have hfac' : (expFac e : ℂ) * (d v : ℂ) = (expFac d : ℂ) * (e u : ℂ) := by
            exact_mod_cast hfac
          simp only [map_mul, map_natCast]
          set e' := d - Finsupp.single v 1 + Finsupp.single u 1
          have hfac'' : (expFac e' : ℂ) * (d v : ℂ) = (expFac d : ℂ) * (e' u : ℂ) := by
            rw [heq]; exact hfac'
          rw [show e = e' from heq.symm]
          calc (expFac e' : ℂ) * (a * (d v : ℂ)) * starRingEnd ℂ b
              = a * starRingEnd ℂ b * ((expFac e' : ℂ) * (d v : ℂ)) := by ring
            _ = a * starRingEnd ℂ b * ((expFac d : ℂ) * (e' u : ℂ)) := by rw [hfac'']
            _ = (expFac d : ℂ) * a * (starRingEnd ℂ b * (e' u : ℂ)) := by ring
        · rw [if_neg heq, if_neg (fun h => heq (hiff.mpr h))]
  have hsum_l : ∀ (s : Finset (Var3 →₀ ℕ)) (f : (Var3 →₀ ℕ) → MvPolynomial Var3 ℂ) (q : MvPolynomial Var3 ℂ),
      bfInner (∑ d ∈ s, f d) q = ∑ d ∈ s, bfInner (f d) q := by
    intro s f q; induction s using Finset.induction_on with
    | empty => simp [bfInner]
    | insert a s ha ih => rw [Finset.sum_insert ha, bfInner_add_left, ih, Finset.sum_insert ha]
  have hsum_r : ∀ (p : MvPolynomial Var3 ℂ) (s : Finset (Var3 →₀ ℕ)) (g : (Var3 →₀ ℕ) → MvPolynomial Var3 ℂ),
      bfInner p (∑ e ∈ s, g e) = ∑ e ∈ s, bfInner p (g e) := by
    intro p s g; induction s using Finset.induction_on with
    | empty => simp [bfInner]
    | insert a s ha ih => rw [Finset.sum_insert ha, bfInner_add_right, ih, Finset.sum_insert ha]
  conv_lhs => rw [p.as_sum, q.as_sum]
  conv_rhs => rw [p.as_sum, q.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [hsum_l, hsum_l]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hsum_r, hsum_r]
  exact Finset.sum_congr rfl fun e _ => hmono d e (coeff d p) (coeff e q)

private lemma bfInner_derivY_adj (p q : MvPolynomial Var3 ℂ) :
    bfInner (derivY1 p) q = bfInner p (derivX1 q) ∧
    bfInner (derivY2 p) q = bfInner p (derivX2 q) := by
  constructor
  · unfold derivY1 derivX1
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    rw [bfInner_add_left, bfInner_add_right,
      bfInner_X_pderiv_adj (Sum.inl 1) (Sum.inl 0) (by decide),
      bfInner_X_pderiv_adj (Sum.inr 2) (Sum.inr 1) (by decide)]
  · unfold derivY2 derivX2
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    rw [bfInner_add_left, bfInner_add_right,
      bfInner_X_pderiv_adj (Sum.inl 2) (Sum.inl 1) (by decide),
      bfInner_X_pderiv_adj (Sum.inr 1) (Sum.inr 0) (by decide)]

private lemma bfInner_weight_orth {m₁ m₂ c₁ c₂ c₃ c₁' c₂' c₃' : ℕ}
    {p q : MvPolynomial Var3 ℂ}
    (hp : p ∈ weightPoly m₁ m₂ c₁ c₂ c₃) (hq : q ∈ weightPoly m₁ m₂ c₁' c₂' c₃')
    (hne : (c₁, c₂, c₃) ≠ (c₁', c₂', c₃')) :
    bfInner p q = 0 := by
  unfold bfInner
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases h1 : d ∈ p.support
  · by_cases h2 : d ∈ q.support
    · exfalso
      have w1 := hp d h1; have w2 := hq d h2
      unfold isWeightExp at w1 w2
      exact hne (by ext <;> dsimp <;> omega)
    · simp [notMem_support_iff.mp h2]
  · simp [notMem_support_iff.mp h1]

private lemma std_red_exists {m₁ m₂ c₁ c₂ c₃ : ℕ} (p : MvPolynomial Var3 ℂ)
    (hp : p ∈ weightPoly m₁ m₂ c₁ c₂ c₃) :
    ∃ pstd ∈ weightPoly m₁ m₂ c₁ c₂ c₃,
      (∀ d ∈ pstd.support, d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0) ∧
      p - pstd ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) := by
  suffices h : ∀ (K : ℕ) (p : MvPolynomial Var3 ℂ),
      p ∈ weightPoly m₁ m₂ c₁ c₂ c₃ →
      (∀ d ∈ p.support, 1 ≤ d (Sum.inl 0) ∧ 1 ≤ d (Sum.inr 2) → d (Sum.inl 0) ≤ K) →
      ∃ pstd ∈ weightPoly m₁ m₂ c₁ c₂ c₃,
        (∀ d ∈ pstd.support, d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0) ∧
        p - pstd ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) by
    exact h m₁ p hp fun d hd _ => by have w := hp d hd; unfold isWeightExp at w; omega
  intro K
  induction K with
  | zero =>
    intro p hp hK
    refine ⟨p, hp, fun d hd => ?_, by simp⟩
    by_contra h
    have := hK d hd (by omega)
    omega
  | succ K ih =>
    intro p hp hK
    set bad := p.support.filter fun d => 1 ≤ d (Sum.inl 0) ∧ 1 ≤ d (Sum.inr 2) ∧ d (Sum.inl 0) = K + 1
    set g := ∑ d ∈ bad, monomial (d - e0) (coeff d p)
    set p' := p - invPair * g
    have hp'_mem : p' ∈ weightPoly m₁ m₂ c₁ c₂ c₃ := by
      refine Submodule.sub_mem _ hp ?_
      rw [Finset.mul_sum]
      refine weightPoly_mem_sum fun d hd => ?_
      have hdm : d ∈ p.support := (Finset.mem_filter.mp hd).1
      have hbd : 1 ≤ d (Sum.inl 0) ∧ 1 ≤ d (Sum.inr 2) :=
        ⟨(Finset.mem_filter.mp hd).2.1, (Finset.mem_filter.mp hd).2.2.1⟩
      have hdw : isWeightExp (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) (d - e0) := by
        have hw := hp d hdm; unfold isWeightExp at hw ⊢
        simp only [Finsupp.tsub_apply, e0, mkExp_inl0, mkExp_inl1, mkExp_inl2,
          mkExp_inr0, mkExp_inr1, mkExp_inr2]; omega
      have hge : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ := by
        have hw := hp d hdm; unfold isWeightExp at hw; omega
      have hproj := wtProj_monomial_invPair m₁ m₂ c₁ c₂ c₃ (d - e0) (coeff d p)
      rw [if_pos hge] at hproj
      have hwp_self : wtProj (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) (monomial (d - e0) (coeff d p)) =
          monomial (d - e0) (coeff d p) := wtProj_eq_self fun f hf => by
        rw [Finset.mem_singleton.mp (support_monomial_subset hf)]; exact hdw
      rw [hwp_self] at hproj
      rw [← hproj]; exact wtProj_mem _ _ _ _ _ _
    have hcoeff_p' : ∀ f : Var3 →₀ ℕ, coeff f p' =
        coeff f p - ∑ d ∈ bad, (if e0 + (d - e0) = f then coeff d p else 0) +
          ∑ d ∈ bad, (if e1 + (d - e0) = f then coeff d p else 0) -
          ∑ d ∈ bad, (if e2 + (d - e0) = f then coeff d p else 0) := by
      intro f
      unfold p' g
      rw [coeff_sub, Finset.mul_sum, coeff_sum]
      have hterm : ∀ d ∈ bad, coeff f (invPair * monomial (d - e0) (coeff d p)) =
          (if e0 + (d - e0) = f then coeff d p else 0) -
          (if e1 + (d - e0) = f then coeff d p else 0) +
          (if e2 + (d - e0) = f then coeff d p else 0) := fun d _ => by
        rw [invPair_eq_monomial, add_mul, sub_mul, monomial_mul, monomial_mul, monomial_mul]
        simp only [one_mul, coeff_add, coeff_sub, coeff_monomial]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hp'_bound : ∀ f ∈ p'.support, 1 ≤ f (Sum.inl 0) ∧ 1 ≤ f (Sum.inr 2) → f (Sum.inl 0) ≤ K := by
      intro f hf ⟨hf0, hf2⟩
      by_contra hgt
      have hne := mem_support_iff.mp hf
      rw [hcoeff_p' f] at hne
      have hs1_zero : ∑ d ∈ bad, (if e1 + (d - e0) = f then coeff d p else 0) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have := (Finset.mem_filter.mp hd).2
          rw [if_neg]; intro heq
          have := congrArg (fun x => x (Sum.inl 0)) heq
          simp [Finsupp.add_apply, Finsupp.tsub_apply, e0, e1] at this; omega
      have hs2_zero : ∑ d ∈ bad, (if e2 + (d - e0) = f then coeff d p else 0) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have := (Finset.mem_filter.mp hd).2
          rw [if_neg]; intro heq
          have := congrArg (fun x => x (Sum.inl 0)) heq
          simp [Finsupp.add_apply, Finsupp.tsub_apply, e0, e2] at this; omega
      rw [hs1_zero, hs2_zero, add_zero, sub_zero] at hne
      by_cases hfbad : f ∈ bad
      · have hcancel : ∑ d ∈ bad, (if e0 + (d - e0) = f then coeff d p else 0) = coeff f p := by
          rw [Finset.sum_eq_single f]
          · have hfbd := (Finset.mem_filter.mp hfbad).2
            rw [if_pos]; ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, e0]
            rcases v with i | i <;> fin_cases i <;> simp <;> omega
          · intro d hd hne'
            have hdbd := (Finset.mem_filter.mp hd).2
            rw [if_neg]; intro heq; apply hne'
            have hde : e0 + (d - e0) = d := by
              ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, e0]
              rcases v with i | i <;> fin_cases i <;> simp <;> omega
            exact hde.symm.trans heq
          · intro h; exact absurd hfbad h
        rw [hcancel, sub_self] at hne; exact hne rfl
      · have hs0_zero : ∑ d ∈ bad, (if e0 + (d - e0) = f then coeff d p else 0) = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hdbd := (Finset.mem_filter.mp hd).2
            rw [if_neg]; intro heq
            have hde : e0 + (d - e0) = d := by
              ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, e0]
              rcases v with i | i <;> fin_cases i <;> simp <;> omega
            exact hfbad ((hde.symm.trans heq) ▸ hd)
        rw [hs0_zero, sub_zero] at hne
        have hfm : f ∈ p.support := mem_support_iff.mpr hne
        have hfle : f (Sum.inl 0) ≤ K + 1 := hK f hfm ⟨hf0, hf2⟩
        exact hfbad (Finset.mem_filter.mpr ⟨hfm, hf0, hf2, by omega⟩)
    rcases ih p' hp'_mem hp'_bound with ⟨pstd, hpm, hps, hmem⟩
    refine ⟨pstd, hpm, hps, ?_⟩
    have hdiff : p - pstd = invPair * g + (p' - pstd) := by unfold p'; ring
    rw [hdiff]
    exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr ⟨g, rfl⟩) hmem

private lemma std_indep {p : MvPolynomial Var3 ℂ}
    (hstd : ∀ d ∈ p.support, d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0)
    (hmem : p ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ))) :
    p = 0 := by
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  by_contra hp
  have hqne : q ≠ 0 := fun h => hp (by rw [hq, h, mul_zero])
  have hne : q.support.Nonempty := support_nonempty.mpr hqne
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image q.support (fun x => x (Sum.inl 0)) hne
  have hc : coeff (e0 + d) p = coeff d q := by
    rw [hq, q.as_sum, Finset.mul_sum, coeff_sum, Finset.sum_eq_single d]
    · rw [invPair_eq_monomial, add_mul, sub_mul, monomial_mul, monomial_mul, monomial_mul]
      simp only [one_mul, coeff_add, coeff_sub, coeff_monomial]
      have h10 : e1 + d ≠ e0 + d := fun h => by
        have := congrArg (fun x => x (Sum.inl 0)) h; simp [Finsupp.add_apply, e0, e1] at this
      have h20 : e2 + d ≠ e0 + d := fun h => by
        have := congrArg (fun x => x (Sum.inl 0)) h; simp [Finsupp.add_apply, e0, e2] at this
      simp [h10, h20]
    · intro d' hd' hne'
      rw [invPair_eq_monomial, add_mul, sub_mul, monomial_mul, monomial_mul, monomial_mul]
      simp only [one_mul, coeff_add, coeff_sub, coeff_monomial]
      have hle := hmax d' hd'
      have h0 : e0 + d' ≠ e0 + d := fun h => hne' (add_left_cancel h)
      have h1 : e1 + d' ≠ e0 + d := fun h => by
        have := congrArg (fun x => x (Sum.inl 0)) h; simp [Finsupp.add_apply, e0, e1] at this; omega
      have h2 : e2 + d' ≠ e0 + d := fun h => by
        have := congrArg (fun x => x (Sum.inl 0)) h; simp [Finsupp.add_apply, e0, e2] at this; omega
      simp [h0, h1, h2]
    · intro h; exact absurd hd h
  have hmem_p : e0 + d ∈ p.support := mem_support_iff.mpr (by rw [hc]; exact mem_support_iff.mp hd)
  rcases hstd (e0 + d) hmem_p with h0 | h2
  · simp [Finsupp.add_apply, e0] at h0
  · simp [Finsupp.add_apply, e0] at h2

private lemma hwv_unique_std {m₁ m₂ c₁ c₂ c₃ : ℕ} {p : MvPolynomial Var3 ℂ}
    (hp : p ∈ weightPoly m₁ m₂ c₁ c₂ c₃)
    (hstd : ∀ d ∈ p.support, d (Sum.inl 0) = 0 ∨ d (Sum.inr 2) = 0)
    (hX1 : derivX1 p ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)))
    (hX2 : derivX2 p ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ))) :
    (c₁ = m₁ + m₂ ∧ c₂ = m₂ ∧ c₃ = 0 ∧ ∃ α : ℂ, p = α • hwv m₁ m₂) ∨ p = 0 := by
  by_cases hcmp : m₂ ≤ c₁
  · have hy2_zero : ∀ d ∈ p.support, d (Sum.inr 2) = 0 := fun d hd => by
      rcases hstd d hd with h0 | h2
      · have hw := hp d hd; unfold isWeightExp at hw; omega
      · exact h2
    have hX1_std : ∀ e ∈ (derivX1 p).support, e (Sum.inl 0) = 0 ∨ e (Sum.inr 2) = 0 := by
      intro e he; right
      rw [p.as_sum, map_sum] at he
      rcases Finset.mem_biUnion.mp (support_sum he) with ⟨d, hd, hde⟩
      have hdy2 : d (Sum.inr 2) = 0 := hy2_zero d hd
      unfold derivX1 at hde
      simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial,
        hdy2, ↓reduceIte, add_zero] at hde
      split_ifs at hde with hdx1
      · simp at hde
      · have heq := Finset.mem_singleton.mp (support_monomial_subset hde)
        rw [heq]; simp [Finsupp.add_apply, Finsupp.tsub_apply, hdy2]
    have hX2_std : ∀ e ∈ (derivX2 p).support, e (Sum.inl 0) = 0 ∨ e (Sum.inr 2) = 0 := by
      intro e he; right
      rw [p.as_sum, map_sum] at he
      rcases Finset.mem_biUnion.mp (support_sum he) with ⟨d, hd, hde⟩
      have hdy2 : d (Sum.inr 2) = 0 := hy2_zero d hd
      unfold derivX2 at hde
      simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial,
        hdy2, ↓reduceIte] at hde
      rcases Finset.mem_union.mp (support_add hde) with h1 | h2
      · split_ifs at h1 with hdx2
        · simp at h1
        · have heq := Finset.mem_singleton.mp (support_monomial_subset h1)
          rw [heq]; simp [Finsupp.add_apply, Finsupp.tsub_apply, hdy2]
      · split_ifs at h2 with hdy1
        · simp at h2
        · have heq := Finset.mem_singleton.mp (support_monomial_subset h2)
          rw [heq]; simp [Finsupp.add_apply, Finsupp.tsub_apply, hdy2]
    have hx1_zero : derivX1 p = 0 := std_indep hX1_std hX1
    have hx2_zero : derivX2 p = 0 := std_indep hX2_std hX2
    by_cases hpe : p = 0
    · exact Or.inr hpe
    · left
      have hdx1_all : ∀ d ∈ p.support, d (Sum.inl 1) = 0 := by
        intro d hd
        have hdy2 : d (Sum.inr 2) = 0 := hy2_zero d hd
        by_contra hne
        set e := d - Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inl 0) 1
        have hc : coeff e (derivX1 p) = coeff d p * (d (Sum.inl 1) : ℂ) := by
          conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
          rw [Finset.sum_eq_single d]
          · unfold derivX1
            simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
              X_mul_pderiv_monomial, hdy2, hne, ↓reduceIte, add_zero, coeff_monomial]
            rw [if_pos rfl]
          · intro d' hd' hne'
            unfold derivX1
            simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
              X_mul_pderiv_monomial, hy2_zero d' hd', ↓reduceIte, add_zero]
            split_ifs with h0
            · exact coeff_zero e
            · rw [coeff_monomial, if_neg]; intro heq; apply hne'
              have h0v := congrArg (fun x => x (Sum.inl 0)) heq
              have h1v := congrArg (fun x => x (Sum.inl 1)) heq
              have h2v := congrArg (fun x => x (Sum.inl 2)) heq
              have h3v := congrArg (fun x => x (Sum.inr 0)) heq
              have h4v := congrArg (fun x => x (Sum.inr 1)) heq
              have h5v := congrArg (fun x => x (Sum.inr 2)) heq
              simp [e] at h0v h1v h2v h3v h4v h5v
              apply var3_ext <;> omega
          · intro h; exact absurd hd h
        rw [hx1_zero, coeff_zero] at hc
        exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr hne) hc.symm
      have hsupp : ∀ d ∈ p.support, d = mkExp m₁ 0 0 m₂ 0 0 := by
        intro d hd
        have hw := hp d hd; unfold isWeightExp at hw
        have hdy2 : d (Sum.inr 2) = 0 := hy2_zero d hd
        have hdx1 : d (Sum.inl 1) = 0 := hdx1_all d hd
        have hdx2_and_y1 : d (Sum.inl 2) = 0 ∧ d (Sum.inr 1) = 0 := by
          constructor
          · by_contra hne
            set e := d - Finsupp.single (Sum.inl 2) 1 + Finsupp.single (Sum.inl 1) 1
            have hc : coeff e (derivX2 p) = coeff d p * (d (Sum.inl 2) : ℂ) := by
              conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
              rw [Finset.sum_eq_single d]
              · unfold derivX2
                simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
                  X_mul_pderiv_monomial, hne, ↓reduceIte, coeff_add, coeff_monomial]
                have hno : ¬ (d (Sum.inr 1) ≠ 0 ∧ d - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1 = e) := by
                  rintro ⟨_, heq⟩; have := congrArg (fun x => x (Sum.inl 1)) heq
                  simp [e, Finsupp.add_apply, Finsupp.tsub_apply] at this
                by_cases h0 : d (Sum.inr 1) = 0
                · simp [h0, e]
                · rw [if_neg h0, coeff_monomial, if_neg (fun h => hno ⟨h0, h⟩)]; simp [e]
              · intro d' hd' hne'
                unfold derivX2
                simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
                  X_mul_pderiv_monomial, coeff_add]
                have h1 : coeff e (if d' (Sum.inl 2) = 0 then 0 else
                    monomial (d' - Finsupp.single (Sum.inl 2) 1 + Finsupp.single (Sum.inl 1) 1) (coeff d' p * d' (Sum.inl 2))) = 0 := by
                  split_ifs with h0
                  · exact coeff_zero e
                  · rw [coeff_monomial, if_neg]; intro heq; apply hne'
                    have h0v := congrArg (fun x => x (Sum.inl 0)) heq
                    have h1v := congrArg (fun x => x (Sum.inl 1)) heq
                    have h2v := congrArg (fun x => x (Sum.inl 2)) heq
                    have h3v := congrArg (fun x => x (Sum.inr 0)) heq
                    have h4v := congrArg (fun x => x (Sum.inr 1)) heq
                    have h5v := congrArg (fun x => x (Sum.inr 2)) heq
                    simp [e] at h0v h1v h2v h3v h4v h5v
                    apply var3_ext <;> omega
                have h2 : coeff e (if d' (Sum.inr 1) = 0 then 0 else
                    monomial (d' - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1) (coeff d' p * d' (Sum.inr 1))) = 0 := by
                  split_ifs with h0
                  · exact coeff_zero e
                  · rw [coeff_monomial, if_neg]; intro heq
                    have h1' := congrArg (fun x => x (Sum.inl 1)) heq
                    have h2' := congrArg (fun x => x (Sum.inr 2)) heq
                    simp [e, Finsupp.add_apply, Finsupp.tsub_apply, hdx1, hy2_zero d' hd'] at h1' h2'
                    have h1'' : d' (Sum.inl 1) = 1 := by omega
                    have := hdx1_all d' hd'
                    omega
                rw [h1, h2, add_zero]
              · intro h; exact absurd hd h
            rw [hx2_zero, coeff_zero] at hc
            exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr hne) hc.symm
          · by_contra hne
            set e := d - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1
            have hc : coeff e (derivX2 p) = coeff d p * (d (Sum.inr 1) : ℂ) := by
              conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
              rw [Finset.sum_eq_single d]
              · unfold derivX2
                simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
                  X_mul_pderiv_monomial, hne, ↓reduceIte, coeff_add, coeff_monomial]
                have hno : ¬ (d (Sum.inl 2) ≠ 0 ∧ d - Finsupp.single (Sum.inl 2) 1 + Finsupp.single (Sum.inl 1) 1 = e) := by
                  rintro ⟨_, heq⟩; have := congrArg (fun x => x (Sum.inl 1)) heq
                  simp [e, Finsupp.add_apply, Finsupp.tsub_apply, hdx1] at this
                by_cases h0 : d (Sum.inl 2) = 0
                · simp [h0, e]
                · rw [if_neg h0, coeff_monomial, if_neg (fun h => hno ⟨h0, h⟩)]; simp [e]
              · intro d' hd' hne'
                unfold derivX2
                simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
                  X_mul_pderiv_monomial, coeff_add]
                have h1 : coeff e (if d' (Sum.inl 2) = 0 then 0 else
                    monomial (d' - Finsupp.single (Sum.inl 2) 1 + Finsupp.single (Sum.inl 1) 1) (coeff d' p * d' (Sum.inl 2))) = 0 := by
                  split_ifs with h0
                  · exact coeff_zero e
                  · rw [coeff_monomial, if_neg]; intro heq
                    have h1' := congrArg (fun x => x (Sum.inl 1)) heq
                    simp [e, Finsupp.add_apply, Finsupp.tsub_apply, hdx1] at h1'
                have h2 : coeff e (if d' (Sum.inr 1) = 0 then 0 else
                    monomial (d' - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1) (coeff d' p * d' (Sum.inr 1))) = 0 := by
                  split_ifs with h0
                  · exact coeff_zero e
                  · rw [coeff_monomial, if_neg]; intro heq; apply hne'
                    have h0v := congrArg (fun x => x (Sum.inl 0)) heq
                    have h1v := congrArg (fun x => x (Sum.inl 1)) heq
                    have h2v := congrArg (fun x => x (Sum.inl 2)) heq
                    have h3v := congrArg (fun x => x (Sum.inr 0)) heq
                    have h4v := congrArg (fun x => x (Sum.inr 1)) heq
                    have h5v := congrArg (fun x => x (Sum.inr 2)) heq
                    simp [e] at h0v h1v h2v h3v h4v h5v
                    apply var3_ext <;> omega
                rw [h1, h2, add_zero]
              · intro h; exact absurd hd h
            rw [hx2_zero, coeff_zero] at hc
            exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr hne) hc.symm
        apply var3_ext <;> simp <;> omega
      obtain ⟨d0, hd0⟩ := support_nonempty.mpr hpe
      have hd0_eq := hsupp d0 hd0
      have hw := hp d0 hd0; rw [hd0_eq] at hw; unfold isWeightExp at hw; simp at hw
      refine ⟨by omega, by omega, by omega, coeff (mkExp m₁ 0 0 m₂ 0 0) p, ?_⟩
      ext d
      have hhwv_eq : hwv m₁ m₂ = monomial (mkExp m₁ 0 0 m₂ 0 0) (1 : ℂ) := hwv_eq_monomial m₁ m₂
      rw [hhwv_eq, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · rw [h]
      · exact notMem_support_iff.mp fun hm => h (hsupp d hm).symm
  · right
    by_contra hpe
    have hne : p.support.Nonempty := support_nonempty.mpr hpe
    have h_a0_zero : ∀ d ∈ p.support, d (Sum.inl 0) = 0 := fun d hd => by
      rcases hstd d hd with h0 | h2
      · exact h0
      · have hw := hp d hd; unfold isWeightExp at hw; omega
    have h_b2_pos : ∀ d ∈ p.support, 1 ≤ d (Sum.inr 2) := fun d hd => by
      have hw := hp d hd; have h0 := h_a0_zero d hd; unfold isWeightExp at hw; omega
    -- Reduce derivX1 p modulo invPair by replacing X₀ Y₂ ↦ X₁ Y₁ - X₂ Y₀!
    set f0 := fun d : Var3 →₀ ℕ =>
      d - Finsupp.single (Sum.inr 2) 1 + Finsupp.single (Sum.inr 1) 1
    set f1 := fun d : Var3 →₀ ℕ =>
      d - Finsupp.single (Sum.inl 1) 1 - Finsupp.single (Sum.inr 2) 1 +
      Finsupp.single (Sum.inl 2) 1 + Finsupp.single (Sum.inr 0) 1
    set q := ∑ d ∈ p.support,
      (monomial (f0 d) (coeff d p * ((d (Sum.inl 1) + d (Sum.inr 2) : ℕ) : ℂ)) -
       monomial (f1 d) (coeff d p * (d (Sum.inl 1) : ℂ)))
    have hq_diff : derivX1 p - q ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) := by
      have hsub_term : ∀ d ∈ p.support,
          derivX1 (monomial d (coeff d p)) -
          (monomial (f0 d) (coeff d p * ((d (Sum.inl 1) + d (Sum.inr 2) : ℕ) : ℂ)) -
           monomial (f1 d) (coeff d p * (d (Sum.inl 1) : ℂ))) =
          if d (Sum.inl 1) = 0 then 0
          else invPair * monomial (d - Finsupp.single (Sum.inl 1) 1 - Finsupp.single (Sum.inr 2) 1)
            (coeff d p * (d (Sum.inl 1) : ℂ)) := by
        intro d hd
        have hb2 := h_b2_pos d hd
        unfold derivX1
        simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, X_mul_pderiv_monomial,
          show d (Sum.inr 2) ≠ 0 by omega, ↓reduceIte]
        split_ifs with ha1
        · simp [ha1, f0]
        · rw [invPair_eq_monomial, add_mul, sub_mul, monomial_mul, monomial_mul, monomial_mul]
          simp only [one_mul]
          have h0e : e0 + (d - Finsupp.single (Sum.inl 1) 1 - Finsupp.single (Sum.inr 2) 1) =
              d - Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inl 0) 1 :=
            var3_ext (by simp [e0] <;> try omega) (by simp [e0] <;> try omega) (by simp [e0] <;> try omega)
              (by simp [e0] <;> try omega) (by simp [e0] <;> try omega) (by simp [e0] <;> try omega)
          have h1e : e1 + (d - Finsupp.single (Sum.inl 1) 1 - Finsupp.single (Sum.inr 2) 1) = f0 d :=
            var3_ext (by simp [e1, f0] <;> try omega) (by simp [e1, f0] <;> try omega) (by simp [e1, f0] <;> try omega)
              (by simp [e1, f0] <;> try omega) (by simp [e1, f0] <;> try omega) (by simp [e1, f0] <;> try omega)
          have h2e : e2 + (d - Finsupp.single (Sum.inl 1) 1 - Finsupp.single (Sum.inr 2) 1) = f1 d :=
            var3_ext (by simp [e2, f1] <;> try omega) (by simp [e2, f1] <;> try omega) (by simp [e2, f1] <;> try omega)
              (by simp [e2, f1] <;> try omega) (by simp [e2, f1] <;> try omega) (by simp [e2, f1] <;> try omega)
          rw [h0e, h1e, h2e]
          ext v; simp only [coeff_sub, coeff_add, coeff_monomial, Nat.cast_add]
          split_ifs <;> push_cast <;> ring
      rw [p.as_sum, map_sum]; unfold q
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun d hd => ?_
      rw [hsub_term d hd]
      split_ifs
      · exact Ideal.zero_mem _
      · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    have hq_span : q ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) := by
      have := Ideal.sub_mem _ hX1 hq_diff
      rwa [show derivX1 p - (derivX1 p - q) = q by ring] at this
    have hq_std : ∀ e ∈ q.support, e (Sum.inl 0) = 0 ∨ e (Sum.inr 2) = 0 := by
      intro e he; left
      unfold q at he
      rcases Finset.mem_biUnion.mp (support_sum he) with ⟨d, hd, hde⟩
      have hda0 := h_a0_zero d hd
      rw [mem_support_iff, coeff_sub, coeff_monomial, coeff_monomial] at hde
      by_cases h1 : f0 d = e
      · rw [← h1]; simp [f0, Finsupp.add_apply, Finsupp.tsub_apply, hda0]
      · by_cases h2 : f1 d = e
        · rw [← h2]; simp [f1, Finsupp.add_apply, Finsupp.tsub_apply, hda0]
        · simp [h1, h2] at hde
    have hq_zero : q = 0 := std_indep hq_std hq_span
    obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image p.support (fun x => x (Sum.inr 1)) hne
    have hcoeff_q : coeff (f0 d) q = coeff d p * ((d (Sum.inl 1) + d (Sum.inr 2) : ℕ) : ℂ) := by
      unfold q; rw [coeff_sum, Finset.sum_eq_single d]
      · rw [coeff_sub, coeff_monomial, coeff_monomial, if_pos rfl, if_neg]
        · ring
        · intro heq; have := congrArg (fun x => x (Sum.inr 1)) heq
          simp [f0, f1, Finsupp.add_apply, Finsupp.tsub_apply] at this
      · intro d' hd' hne'
        rw [coeff_sub, coeff_monomial, coeff_monomial, if_neg, if_neg]
        · ring
        · intro heq; have := congrArg (fun x => x (Sum.inr 1)) heq
          have hle := hmax d' hd'
          simp [f0, f1, Finsupp.add_apply, Finsupp.tsub_apply] at this; omega
        · intro heq; apply hne'
          have hb2 := h_b2_pos d hd; have hb2' := h_b2_pos d' hd'
          have h0v := congrArg (fun x => x (Sum.inl 0)) heq
          have h1v := congrArg (fun x => x (Sum.inl 1)) heq
          have h2v := congrArg (fun x => x (Sum.inl 2)) heq
          have h3v := congrArg (fun x => x (Sum.inr 0)) heq
          have h4v := congrArg (fun x => x (Sum.inr 1)) heq
          have h5v := congrArg (fun x => x (Sum.inr 2)) heq
          simp [f0] at h0v h1v h2v h3v h4v h5v
          apply var3_ext <;> omega
      · intro h; exact absurd hd h
    rw [hq_zero, coeff_zero] at hcoeff_q
    have hb2 := h_b2_pos d hd
    have hpos : ((d (Sum.inl 1) + d (Sum.inr 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mem_support_iff.mp hd) hpos hcoeff_q.symm

private lemma span_colored_walks_bound (m₁ m₂ r₁ r₂ : ℕ)
    (hr1 : r₁ ≤ m₁ + m₂) (hr2 : r₂ ≤ m₂ + r₁) :
    Module.finrank ℂ (Vwt m₁ m₂ (m₁ + m₂ - r₁) (m₂ + r₁ - r₂) r₂) ≤
      (validColoredWalks r₁ r₂ m₁ m₂).card := by
  classical
  -- For each weight c = (c₁, c₂, c₃) with c₁ + c₂ + c₃ = m₁ + 2 m₂, define spanHW
  let spanHW (c₁ c₂ c₃ : ℕ) : Submodule ℂ (MvPolynomial Var3 ℂ) :=
    Submodule.span ℂ
      { p | ∃ w : List Bool, applyWord w (hwv m₁ m₂) = p ∧
            p ∈ weightPoly m₁ m₂ c₁ c₂ c₃ }
  have happly_wt : ∀ w : List Bool,
      let t := w.count true; let f := w.count false
      (t ≤ m₁ + m₂ ∧ f ≤ m₂ + t →
        applyWord w (hwv m₁ m₂) ∈ weightPoly m₁ m₂ (m₁ + m₂ - t) (m₂ + t - f) f) ∧
      (¬ (t ≤ m₁ + m₂ ∧ f ≤ m₂ + t) → applyWord w (hwv m₁ m₂) = 0) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      simp only [List.count_nil, Nat.zero_le, tsub_zero, and_self, true_implies, not_true_eq_false,
        false_implies, and_true, applyWord, List.foldl_nil]
      exact (hwv_props m₁ m₂).1
    | append_singleton w b ih =>
      rw [applyWord_append_singleton]
      by_cases hprev : w.count true ≤ m₁ + m₂ ∧ w.count false ≤ m₂ + w.count true
      · have hpm := ih.1 hprev
        have hdw := derivY_weight_shift m₁ m₂ (m₁ + m₂ - w.count true)
          (m₂ + w.count true - w.count false) (w.count false) _ hpm
        cases b
        · rw [if_neg Bool.false_ne_true]
          have hct : (w ++ [false]).count true = w.count true := by simp [List.count_append]
          have hcf : (w ++ [false]).count false = w.count false + 1 := by simp [List.count_append]
          dsimp only; rw [hct, hcf]
          constructor
          · intro hcur
            have := hdw.2.2.1 (by omega)
            rwa [show m₂ + w.count true - w.count false - 1 = m₂ + w.count true - (w.count false + 1) by omega] at this
          · intro hcur; exact hdw.2.2.2 (by omega)
        · rw [if_pos rfl]
          have hct : (w ++ [true]).count true = w.count true + 1 := by simp [List.count_append]
          have hcf : (w ++ [true]).count false = w.count false := by simp [List.count_append]
          dsimp only; rw [hct, hcf]
          constructor
          · intro hcur
            have := hdw.1 (by omega)
            rwa [show m₁ + m₂ - w.count true - 1 = m₁ + m₂ - (w.count true + 1) by omega,
              show m₂ + w.count true - w.count false + 1 = m₂ + (w.count true + 1) - w.count false by omega] at this
          · intro hcur; exact hdw.2.1 (by omega)
      · rw [ih.2 hprev]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, map_zero, Submodule.zero_mem, implies_true, and_self]
  let S : Submodule ℂ (MvPolynomial Var3 ℂ) :=
    Submodule.span ℂ
      ({ p | ∃ w : List Bool, applyWord w (hwv m₁ m₂) = p } ∪
       { p | ∃ (c₁ c₂ c₃ : ℕ), p ∈ weightPoly m₁ m₂ c₁ c₂ c₃ ∧
              p ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) })
  have hS_Y1 : ∀ p ∈ S, derivY1 p ∈ S := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a x _ hx => by rw [derivY1.map_smul]; exact Submodule.smul_mem _ a hx) hp
    rintro x (⟨w, rfl⟩ | ⟨c₁, c₂, c₃, hx, hI⟩)
    · exact Submodule.subset_span (Or.inl ⟨w ++ [true], by rw [applyWord_append_singleton]; simp⟩)
    · refine Submodule.subset_span (Or.inr ?_)
      have hdw := derivY_weight_shift m₁ m₂ c₁ c₂ c₃ x hx
      by_cases hc1 : c₁ = 0
      · exact ⟨c₁, c₂, c₃, by rw [hdw.2.1 hc1]; exact Submodule.zero_mem _,
          by rw [hdw.2.1 hc1]; exact Ideal.zero_mem _⟩
      · refine ⟨c₁ - 1, c₂ + 1, c₃, hdw.1 (by omega), ?_⟩
        rcases Ideal.mem_span_singleton.mp hI with ⟨q, hq⟩
        rw [hq, Derivation.leibniz, deriv_invPair_zero.1]
        exact Ideal.mem_span_singleton.mpr ⟨derivY1 q, by ring⟩
  have hS_Y2 : ∀ p ∈ S, derivY2 p ∈ S := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a x _ hx => by rw [derivY2.map_smul]; exact Submodule.smul_mem _ a hx) hp
    rintro x (⟨w, rfl⟩ | ⟨c₁, c₂, c₃, hx, hI⟩)
    · exact Submodule.subset_span (Or.inl ⟨w ++ [false], by rw [applyWord_append_singleton]; simp⟩)
    · refine Submodule.subset_span (Or.inr ?_)
      have hdw := derivY_weight_shift m₁ m₂ c₁ c₂ c₃ x hx
      by_cases hc2 : c₂ = 0
      · exact ⟨c₁, c₂, c₃, by rw [hdw.2.2.2 hc2]; exact Submodule.zero_mem _,
          by rw [hdw.2.2.2 hc2]; exact Ideal.zero_mem _⟩
      · refine ⟨c₁, c₂ - 1, c₃ + 1, hdw.2.2.1 (by omega), ?_⟩
        rcases Ideal.mem_span_singleton.mp hI with ⟨q, hq⟩
        rw [hq, Derivation.leibniz, deriv_invPair_zero.2.1]
        exact Ideal.mem_span_singleton.mpr ⟨derivY2 q, by ring⟩
  have hS_proj : ∀ (c₁ c₂ c₃ : ℕ), ∀ p ∈ S,
      wtProj m₁ m₂ c₁ c₂ c₃ p ∈ spanHW c₁ c₂ c₃ ⊔
        ((Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ))).restrictScalars ℂ ⊓
         weightPoly m₁ m₂ c₁ c₂ c₃) := by
    intro c₁ c₂ c₃ p hp
    refine Submodule.span_induction ?_
      (by simp [wtProj])
      (fun x y _ _ hx hy => by rw [wtProj_add]; exact Submodule.add_mem _ hx hy)
      (fun a x _ hx => by
        have hs : wtProj m₁ m₂ c₁ c₂ c₃ (a • x) = a • wtProj m₁ m₂ c₁ c₂ c₃ x := by
          ext d; simp [coeff_wtProj, coeff_smul]
        rw [hs]; exact Submodule.smul_mem _ a hx) hp
    rintro x (⟨w, rfl⟩ | ⟨c₁', c₂', c₃', hx, hI⟩)
    · by_cases hw : w.count true ≤ m₁ + m₂ ∧ w.count false ≤ m₂ + w.count true
      · have hxm := (happly_wt w).1 hw
        by_cases heq : (m₁ + m₂ - w.count true, m₂ + w.count true - w.count false, w.count false) = (c₁, c₂, c₃)
        · simp only [Prod.mk.injEq] at heq
          rw [← heq.1, ← heq.2.1, ← heq.2.2, wtProj_eq_self hxm]
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨w, rfl, hxm⟩)
        · have hz : wtProj m₁ m₂ c₁ c₂ c₃ (applyWord w (hwv m₁ m₂)) = 0 := by
            ext d; rw [coeff_wtProj, coeff_zero]
            split_ifs with h1
            · exact notMem_support_iff.mp fun hm => by
                have h2 := hxm d hm; unfold isWeightExp at h1 h2
                exact heq (by ext <;> dsimp <;> omega)
            · rfl
          rw [hz]; exact Submodule.zero_mem _
      · rw [(happly_wt w).2 hw]; simp [wtProj]
    · by_cases heq : (c₁', c₂', c₃') = (c₁, c₂, c₃)
      · simp only [Prod.mk.injEq] at heq
        rw [← heq.1, ← heq.2.1, ← heq.2.2, wtProj_eq_self hx]
        exact Submodule.mem_sup_right ⟨hI, hx⟩
      · have hz : wtProj m₁ m₂ c₁ c₂ c₃ x = 0 := by
          ext d; rw [coeff_wtProj, coeff_zero]
          split_ifs with h1
          · exact notMem_support_iff.mp fun hm => by
              have h2 := hx d hm; unfold isWeightExp at h1 h2
              exact heq (by ext <;> dsimp <;> omega)
          · rfl
        rw [hz]; exact Submodule.zero_mem _
  -- Every weight polynomial lies in S (by maximizing 2*c₁ + c₂ in S^⊥)
  have hS_full : ∀ (c₁ c₂ c₃ : ℕ), c₁ + c₂ + c₃ = m₁ + 2 * m₂ →
      ∀ p ∈ weightPoly m₁ m₂ c₁ c₂ c₃, p ∈ S := by
    let badW (K : ℕ) : Prop :=
      ∀ (c₁ c₂ c₃ : ℕ), c₁ + c₂ + c₃ = m₁ + 2 * m₂ → 2 * c₁ + c₂ = K →
        ∀ u ∈ weightPoly m₁ m₂ c₁ c₂ c₃, (∀ s ∈ S, bfInner u s = 0) → u = 0
    have hK_all : ∀ (d : ℕ) (K : ℕ), 2 * (m₁ + 2 * m₂) - K = d → badW K := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro K hKd c₁ c₂ c₃ hcs hK u hu horth
        have hX1_zero : derivX1 u = 0 := by
          by_cases hc2 : c₂ = 0
          · exact (derivX_weight_shift m₁ m₂ c₁ c₂ c₃ u hu).2.1 hc2
          · refine ih (2 * (m₁ + 2 * m₂) - (K + 1)) (by omega) (K + 1) rfl
              (c₁ + 1) (c₂ - 1) c₃ (by omega) (by omega) (derivX1 u)
              ((derivX_weight_shift m₁ m₂ c₁ c₂ c₃ u hu).1 (by omega)) ?_
            intro s hs
            -- Need bfInner (derivX1 u) s = 0, i.e. bfInner u (derivY1 s) = 0!
            have hconj : ∀ a b : MvPolynomial Var3 ℂ,
                bfInner b a = starRingEnd ℂ (bfInner a b) := fun a b => by
              unfold bfInner; rw [Finset.union_comm, map_sum]
              refine Finset.sum_congr rfl fun e _ => by
                simp only [map_mul, map_natCast, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
            rw [hconj, ← (bfInner_derivY_adj s u).1, hconj, horth (derivY1 s) (hS_Y1 s hs), map_zero, map_zero]
        have hX2_zero : derivX2 u = 0 := by
          by_cases hc3 : c₃ = 0
          · exact (derivX_weight_shift m₁ m₂ c₁ c₂ c₃ u hu).2.2.2 hc3
          · refine ih (2 * (m₁ + 2 * m₂) - (K + 1)) (by omega) (K + 1) rfl
              c₁ (c₂ + 1) (c₃ - 1) (by omega) (by omega) (derivX2 u)
              ((derivX_weight_shift m₁ m₂ c₁ c₂ c₃ u hu).2.2.1 (by omega)) ?_
            intro s hs
            have hconj : ∀ a b : MvPolynomial Var3 ℂ,
                bfInner b a = starRingEnd ℂ (bfInner a b) := fun a b => by
              unfold bfInner; rw [Finset.union_comm, map_sum]
              refine Finset.sum_congr rfl fun e _ => by
                simp only [map_mul, map_natCast, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
            rw [hconj, ← (bfInner_derivY_adj s u).2, hconj, horth (derivY2 s) (hS_Y2 s hs), map_zero, map_zero]
        rcases std_red_exists u hu with ⟨ustd, hwm, hstd, hdiff⟩
        have hX1_std : derivX1 ustd ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) := by
          rcases Ideal.mem_span_singleton.mp hdiff with ⟨g, hg⟩
          have heq : ustd = u - invPair * g := by linear_combination -hg
          rw [heq, map_sub, hX1_zero, zero_sub, Derivation.leibniz, deriv_invPair_zero.2.2.1]
          exact Ideal.mem_span_singleton.mpr ⟨-derivX1 g, by ring⟩
        have hX2_std : derivX2 ustd ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) := by
          rcases Ideal.mem_span_singleton.mp hdiff with ⟨g, hg⟩
          have heq : ustd = u - invPair * g := by linear_combination -hg
          rw [heq, map_sub, hX2_zero, zero_sub, Derivation.leibniz, deriv_invPair_zero.2.2.2]
          exact Ideal.mem_span_singleton.mpr ⟨-derivX2 g, by ring⟩
        have hu_in_S : u ∈ S := by
          have hdiff_in_S : u - ustd ∈ S :=
            Submodule.subset_span (Or.inr ⟨c₁, c₂, c₃, Submodule.sub_mem _ hu hwm, hdiff⟩)
          have hustd_in_S : ustd ∈ S := by
            rcases hwv_unique_std hwm hstd hX1_std hX2_std with ⟨_, _, _, α, hα⟩ | h0
            · rw [hα]; exact Submodule.smul_mem _ α (Submodule.subset_span (Or.inl ⟨[], by simp [applyWord]⟩))
            · rw [h0]; exact Submodule.zero_mem _
          have : u = ustd + (u - ustd) := by ring
          rw [this]; exact Submodule.add_mem _ hustd_in_S hdiff_in_S
        exact (bfInner_self_eq_zero_iff u).mp (horth u hu_in_S)
    intro c₁ c₂ c₃ hcs p hp
    -- Orthogonally decompose p inside finite-dimensional weightPoly m₁ m₂ c₁ c₂ c₃
    let W := weightPoly m₁ m₂ c₁ c₂ c₃
    let SW : Submodule ℂ W := S.comap W.subtype
    haveI : FiniteDimensional ℂ W := instFiniteWeightPoly m₁ m₂ c₁ c₂ c₃
    -- Construct the orthogonal complement via the sesquilinear map W → (SW →ₗ⋆[ℂ] ℂ)
    let evalMap : W →ₗ[ℂ] (SW →ₗ⋆[ℂ] ℂ) :=
      { toFun := fun w =>
          { toFun := fun s => bfInner w.1 s.1.1
            map_add' := fun a b => bfInner_add_right w.1 a.1.1 b.1.1
            map_smul' := fun r a => bfInner_smul_right r w.1 a.1.1 }
        map_add' := fun a b => by ext s; exact bfInner_add_left a.1 b.1 s.1.1
        map_smul' := fun r a => by ext s; exact bfInner_smul_left r a.1 s.1.1 }
    have hker : ∀ u ∈ LinearMap.ker evalMap, u = 0 := by
      intro u hu
      have horth : ∀ s ∈ S, bfInner u.1 s = 0 := by
        intro s hs
        have hsp : wtProj m₁ m₂ c₁ c₂ c₃ s ∈ S := by
          rcases hS_proj c₁ c₂ c₃ s hs with hmem
          rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
          rw [← hab]
          refine Submodule.add_mem _ ?_ (Submodule.subset_span (Or.inr ⟨c₁, c₂, c₃, hb.2, hb.1⟩))
          refine Submodule.span_induction ?_ (Submodule.zero_mem _)
            (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
            (fun r x _ hx => Submodule.smul_mem _ r hx) ha
          rintro x ⟨w, rfl, _⟩; exact Submodule.subset_span (Or.inl ⟨w, rfl⟩)
        have heq_in : bfInner u.1 s = bfInner u.1 (wtProj m₁ m₂ c₁ c₂ c₃ s) := by
          have hs_sub : s - wtProj m₁ m₂ c₁ c₂ c₃ s =
              ∑ d ∈ s.support.filter (fun d => ¬ isWeightExp m₁ m₂ c₁ c₂ c₃ d), monomial d (coeff d s) := by
            classical
            ext d; rw [coeff_sub, coeff_wtProj, coeff_sum]; simp_rw [coeff_monomial]
            by_cases hw : isWeightExp m₁ m₂ c₁ c₂ c₃ d
            · simp only [hw, ↓reduceIte, sub_self]
              exact (Finset.sum_eq_zero fun e he => by
                simp only [Finset.mem_filter] at he
                exact if_neg (fun h => he.2 (by rw [h]; exact hw))).symm
            · simp only [hw, ↓reduceIte, sub_zero]
              by_cases hm : d ∈ s.support
              · rw [Finset.sum_eq_single d]; · simp
                · intro e _ hed; simp [hed]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, hw⟩) h
              · rw [notMem_support_iff.mp hm]
                exact (Finset.sum_eq_zero fun e he => by
                  simp [show e ≠ d from fun h => hm (h ▸ (Finset.mem_filter.mp he).1)]).symm
          have h0 : bfInner u.1 (s - wtProj m₁ m₂ c₁ c₂ c₃ s) = 0 := by
            rw [hs_sub]; unfold bfInner
            refine Finset.sum_eq_zero fun d _ => ?_
            by_cases h1 : d ∈ u.1.support
            · have h2 : coeff d (∑ e ∈ s.support.filter (fun e => ¬ isWeightExp m₁ m₂ c₁ c₂ c₃ e),
                  monomial e (coeff e s)) = 0 := by
                rw [coeff_sum]; simp_rw [coeff_monomial]
                exact Finset.sum_eq_zero fun e he => by
                  simp [show e ≠ d from fun h => (Finset.mem_filter.mp he).2 (h ▸ u.2 d h1)]
              simp [h2]
            · simp [notMem_support_iff.mp h1]
          have : bfInner u.1 s - bfInner u.1 (wtProj m₁ m₂ c₁ c₂ c₃ s) = 0 := by
            rw [← h0, show s - wtProj m₁ m₂ c₁ c₂ c₃ s = s + (-1 : ℂ) • wtProj m₁ m₂ c₁ c₂ c₃ s by simp [sub_eq_add_neg],
              bfInner_add_right, bfInner_smul_right]; simp; ring
          exact sub_eq_zero.mp this
        rw [heq_in]
        have := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) ⟨⟨wtProj m₁ m₂ c₁ c₂ c₃ s, wtProj_mem _ _ _ _ _ _⟩, hsp⟩
        exact this
      exact Subtype.ext (hK_all (2 * (m₁ + 2 * m₂) - (2 * c₁ + c₂)) (2 * c₁ + c₂) rfl c₁ c₂ c₃ hcs rfl u.1 u.2 horth)
    have hdisj : Disjoint SW (LinearMap.ker evalMap) := by
      rw [Submodule.disjoint_def]; intro x _ hx; exact hker x hx
    -- Actually ker evalMap = ⊥, so rank(evalMap) = finrank W, and finrank SW ≥ rank(evalMap) = finrank W!
    have hinj : Function.Injective evalMap := LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]; exact hker)
    have hdim_le : Module.finrank ℂ W ≤ Module.finrank ℂ SW := by
      haveI : Module.Free ℂ SW := Module.Free.of_divisionRing ℂ SW
      let b := Module.finBasis ℂ SW
      let e : (SW →ₗ⋆[ℂ] ℂ) ≃ₗ[ℂ] (Fin (Module.finrank ℂ SW) → ℂ) :=
        { toFun := fun f i => f (b i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun v =>
            { toFun := fun x => ∑ i, starRingEnd ℂ (b.repr x i) * v i
              map_add' := fun x y => by simp [map_add, add_mul, Finset.sum_add_distrib]
              map_smul' := fun r x => by
                simp [map_smul, mul_assoc, Finset.mul_sum] }
          left_inv := fun f => by
            ext x
            change ∑ i, starRingEnd ℂ (b.repr x i) * f (b i) = f x
            conv_rhs => rw [← b.sum_repr x]
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, smul_eq_mul]
          right_inv := fun v => by
            funext i
            simp only [LinearMap.coe_mk, AddHom.coe_mk, b.repr_self, Finsupp.single_apply]
            simp }
      have h1 := LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap.comp evalMap)
        (e.injective.comp hinj)
      rwa [Module.finrank_pi, Fintype.card_fin] at h1
    have hSW_top : SW = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le SW) hdim_le)
    have : (⟨p, hp⟩ : W) ∈ SW := by rw [hSW_top]; trivial
    exact this
  -- Now finish: Vwt is spanned by mkQ (applyWord w hwv) for words admitting a valid coloring!
  set c₁ := m₁ + m₂ - r₁
  set c₂ := m₂ + r₁ - r₂
  set c₃ := r₂
  let Q := Vwt m₁ m₂ c₁ c₂ c₃
  let mkQ : weightPoly m₁ m₂ c₁ c₂ c₃ →ₗ[ℂ] Q := (invSub m₁ m₂ c₁ c₂ c₃).mkQ
  let imgW : Finset Q := (validColoredWalks r₁ r₂ m₁ m₂).attach.image fun p =>
    mkQ ⟨applyWord (List.ofFn p.1.1) (hwv m₁ m₂), by
      have hct : (List.ofFn p.1.1).count true = r₁ := (Finset.mem_filter.mp p.2).2.1
      have hlen : (List.ofFn p.1.1).length = r₁ + r₂ := by simp
      have hcf : (List.ofFn p.1.1).count false = r₂ := by
        have hc : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
          induction l with | nil => simp | cons c l ih => cases c <;> simp [ih] <;> omega
        have := hc (List.ofFn p.1.1)
        omega
      have := (happly_wt (List.ofFn p.1.1)).1 (by omega)
      simpa [hct, hcf] using this⟩
  have hspan_top : Submodule.span ℂ (imgW : Set Q) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hpS := hS_full c₁ c₂ c₃ (by omega) p hp
    have hproj := hS_proj c₁ c₂ c₃ p hpS
    rw [wtProj_eq_self hp] at hproj
    rcases Submodule.mem_sup.mp hproj with ⟨a, ha, b, hb, hab⟩
    have ha_wt : a ∈ weightPoly m₁ m₂ c₁ c₂ c₃ := by
      have : a = p - b := eq_sub_of_add_eq hab
      rw [this]; exact Submodule.sub_mem _ hp hb.2
    have hmk_eq : mkQ ⟨p, hp⟩ = mkQ ⟨a, ha_wt⟩ := by
      have hsub : (⟨p, hp⟩ : weightPoly m₁ m₂ c₁ c₂ c₃) - ⟨a, ha_wt⟩ ∈ invSub m₁ m₂ c₁ c₂ c₃ := by
        rw [invSub_mem_iff]
        have hpa : ((⟨p, hp⟩ : weightPoly m₁ m₂ c₁ c₂ c₃) - ⟨a, ha_wt⟩).1 = b := by
          change p - a = b; exact (eq_sub_of_add_eq' hab).symm
        rw [hpa]
        have hbI : b ∈ Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ)) := hb.1
        rw [Ideal.mem_span_singleton] at hbI
        split_ifs with hge
        · rcases hbI with ⟨g, hg⟩
          refine ⟨wtProj (m₁ - 1) (m₂ - 1) (c₁ - 1) (c₂ - 1) (c₃ - 1) g, wtProj_mem _ _ _ _ _ _, ?_⟩
          have := wtProj_invPair_mul m₁ m₂ c₁ c₂ c₃ g
          rw [if_pos hge, ← hg, wtProj_eq_self hb.2] at this; exact this
        · have := wtProj_invPair_mul m₁ m₂ c₁ c₂ c₃
          rcases hbI with ⟨g, hg⟩
          have h := this g
          rw [if_neg hge, ← hg, wtProj_eq_self hb.2] at h; exact h
      exact (Submodule.Quotient.eq _).mpr hsub
    change mkQ ⟨p, hp⟩ ∈ Submodule.span ℂ (imgW : Set Q)
    rw [hmk_eq]
    suffices h : ∀ x ∈ spanHW c₁ c₂ c₃, (hx : x ∈ weightPoly m₁ m₂ c₁ c₂ c₃) →
        mkQ ⟨x, hx⟩ ∈ Submodule.span ℂ (imgW : Set Q) from h a ha ha_wt
    intro x hx
    refine Submodule.span_induction ?_
      (fun _ => by change mkQ 0 ∈ _; simp)
      (fun u v hu hv ihu ihv huv => by
        have h1 : u ∈ weightPoly m₁ m₂ c₁ c₂ c₃ :=
          Submodule.span_induction (fun _ h => by rcases h with ⟨_, _, hm⟩; exact hm) (Submodule.zero_mem _)
            (fun _ _ _ _ a b => Submodule.add_mem _ a b) (fun r _ _ a => Submodule.smul_mem _ r a) hu
        have h2 : v ∈ weightPoly m₁ m₂ c₁ c₂ c₃ :=
          Submodule.span_induction (fun _ h => by rcases h with ⟨_, _, hm⟩; exact hm) (Submodule.zero_mem _)
            (fun _ _ _ _ a b => Submodule.add_mem _ a b) (fun r _ _ a => Submodule.smul_mem _ r a) hv
        change mkQ (⟨u, h1⟩ + ⟨v, h2⟩) ∈ _
        rw [map_add]; exact Submodule.add_mem _ (ihu h1) (ihv h2))
      (fun r u hu ihu hru => by
        have h1 : u ∈ weightPoly m₁ m₂ c₁ c₂ c₃ :=
          Submodule.span_induction (fun _ h => by rcases h with ⟨_, _, hm⟩; exact hm) (Submodule.zero_mem _)
            (fun _ _ _ _ a b => Submodule.add_mem _ a b) (fun s _ _ a => Submodule.smul_mem _ s a) hu
        change mkQ (r • ⟨u, h1⟩) ∈ _
        rw [map_smul]; exact Submodule.smul_mem _ r (ihu h1)) hx
    rintro _ ⟨w, rfl, hwm⟩
    intro _
    by_cases h0 : applyWord w (hwv m₁ m₂) = 0
    · change mkQ ⟨applyWord w (hwv m₁ m₂), hwm⟩ ∈ _
      have : (⟨applyWord w (hwv m₁ m₂), hwm⟩ : weightPoly m₁ m₂ c₁ c₂ c₃) = 0 := Subtype.ext h0
      rw [this, map_zero]; exact Submodule.zero_mem _
    · by_cases hvalid : ∃ mask : Fin w.length → Bool,
          isValidRed m₁ (subword w (List.ofFn mask)) ∧
          isValidBlue m₂ (subword w (List.ofFn (fun i => !mask i)))
      · rcases hvalid with ⟨mask, hvr, hvb⟩
        have hok : w.count true ≤ m₁ + m₂ ∧ w.count false ≤ m₂ + w.count true := by
          by_contra hnot; exact h0 ((happly_wt w).2 hnot)
        have hcnt : w.count true = r₁ ∧ w.count false = r₂ := by
          have hw1 := (happly_wt w).1 hok
          obtain ⟨d, hd⟩ := support_nonempty.mpr h0
          have e1 := hwm d hd; have e2 := hw1 d hd
          unfold isWeightExp at e1 e2; omega
        have hlen_w : w.length = r₁ + r₂ := by
          have hc : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
            induction l with | nil => simp | cons c l ih => cases c <;> simp [ih] <;> omega
          have := hc w; omega
        let wF : Fin (r₁ + r₂) → Bool := fun i => w[i.1]'(by omega)
        let mF : Fin (r₁ + r₂) → Bool := fun i => mask ⟨i.1, by omega⟩
        have hof_w : List.ofFn wF = w := by
          apply List.ext_getElem <;> simp [wF, hlen_w]
        have hof_m : List.ofFn mF = List.ofFn mask := by
          apply List.ext_getElem <;> simp [mF, hlen_w]
        have hof_mn : List.ofFn (fun i => !mF i) = List.ofFn (fun i => !mask i) := by
          apply List.ext_getElem <;> simp [mF, hlen_w]
        have hmem_v : (wF, mF) ∈ validColoredWalks r₁ r₂ m₁ m₂ := by
          unfold validColoredWalks
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hof_w, hof_m, hof_mn]
          exact ⟨hcnt.1, hvr, hvb⟩
        refine Submodule.subset_span ?_
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨(wF, mF), hmem_v⟩, Finset.mem_attach _ _, by
          congr 1; exact Subtype.ext (by simp [hof_w])⟩)
      · exfalso; apply h0
        rw [applyWord_colored_expansion]
        refine Finset.sum_eq_zero fun mask _ => ?_
        by_cases hred : isValidRed m₁ (subword w (List.ofFn mask))
        · have hblue : ¬ isValidBlue m₂ (subword w (List.ofFn (fun i => !mask i))) :=
            fun h => hvalid ⟨mask, hred, h⟩
          rw [(applyWord_blue_shape m₂ _).1 hblue, mul_zero]
        · rw [(applyWord_red_shape m₁ _).1 hred, zero_mul]
  calc Module.finrank ℂ Q
      = Module.finrank ℂ (Submodule.span ℂ (imgW : Set Q)) := by rw [hspan_top, finrank_top]
    _ ≤ imgW.card := by simpa using finrank_span_le_card (imgW : Set Q)
    _ ≤ (validColoredWalks r₁ r₂ m₁ m₂).attach.card := Finset.card_image_le
    _ = (validColoredWalks r₁ r₂ m₁ m₂).card := Finset.card_attach

/-! ### Part 5: Ballot numbers, Catalan numbers, and colored-walk counts -/

private lemma ballotCount_rec (a b : ℕ) :
    ballotCount a b =
      if b > a then 0
      else if b = 0 then 1
      else ballotCount (a - 1) b + ballotCount a (b - 1) := by
  unfold ballotCount
  by_cases hba : b > a
  · rw [if_pos hba, if_neg (by omega)]
  · rw [if_neg hba, if_pos (by omega)]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · rw [if_neg hb0, if_pos (by omega)]
      by_cases heq : b = a
      · subst heq
        rw [if_neg (by omega), zero_add, if_pos (by omega)]
        rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · exact absurd rfl hb0
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
          by_cases hk0 : k = 0
          · subst hk0; decide
          · rw [if_pos (by omega), show k + 1 - 1 = k by omega,
              show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega,
              show k + 1 + k = 2 * k + 1 by omega]
            have h1 : (2 * k + 1 + 1).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
              Nat.choose_succ_succ (2 * k + 1) k
            have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
              have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
              rwa [show 2 * k + 1 - k = k + 1 by omega] at this
            have h2 : (2 * k + 1 + 1).choose k = (2 * k + 1).choose (k - 1) + (2 * k + 1).choose k := by
              have := Nat.choose_succ_succ (2 * k + 1) (k - 1)
              simp only [Nat.succ_eq_add_one] at this
              rwa [show k - 1 + 1 = k by omega] at this
            rw [h1, hsym, h2]; omega
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        have h1 : (a + b).choose b = (a - 1 + b).choose b + (a + (b - 1)).choose (b - 1) := by
          have := Nat.choose_succ_succ (a + b - 1) (b - 1)
          simp only [Nat.succ_eq_add_one] at this
          rw [show a + b - 1 + 1 = a + b by omega, show b - 1 + 1 = b by omega] at this
          rw [show a - 1 + b = a + b - 1 by omega, show a + (b - 1) = a + b - 1 by omega]
          omega
        by_cases hb1 : b = 1
        · subst hb1; simp; omega
        · rw [if_pos (by omega)]
          have h2 : (a + b).choose (b - 1) = (a - 1 + b).choose (b - 1) + (a + (b - 1)).choose (b - 1 - 1) := by
            have := Nat.choose_succ_succ (a + b - 1) (b - 1 - 1)
            simp only [Nat.succ_eq_add_one] at this
            rw [show a + b - 1 + 1 = a + b by omega, show b - 1 - 1 + 1 = b - 1 by omega] at this
            rw [show a - 1 + b = a + b - 1 by omega, show a + (b - 1) = a + b - 1 by omega]
            omega
          have hle_half : ∀ n k : ℕ, 2 * k + 1 ≤ n → n.choose k ≤ n.choose (k + 1) := fun n k hk => by
            have h := Nat.choose_succ_right_eq n k
            have hkn : k + 1 ≤ n - k := by omega
            nlinarith
          have hle1 : (a - 1 + b).choose (b - 1) ≤ (a - 1 + b).choose b := by
            have := hle_half (a - 1 + b) (b - 1) (by omega)
            rwa [show b - 1 + 1 = b by omega] at this
          have hle2 : (a + (b - 1)).choose (b - 1 - 1) ≤ (a + (b - 1)).choose (b - 1) := by
            have := hle_half (a + (b - 1)) (b - 1 - 1) (by omega)
            rwa [show b - 1 - 1 + 1 = b - 1 by omega] at this
          omega

private lemma ballotCount_diag (n : ℕ) : ballotCount n n = catalan n := by
  rw [catalan_eq_centralBinom_div]
  unfold ballotCount Nat.centralBinom
  rw [if_pos (le_refl n)]
  cases n with
  | zero => simp
  | succ k =>
    rw [if_pos (by omega), show k + 1 + (k + 1) = 2 * (k + 1) by omega,
      show k + 1 - 1 = k by omega]
    have hrel : (k + 2) * ((2 * (k + 1)).choose (k + 1) - (2 * (k + 1)).choose k) =
        (2 * (k + 1)).choose (k + 1) := by
      have hmul : (k + 1) * (2 * (k + 1)).choose (k + 1) = (k + 2) * (2 * (k + 1)).choose k := by
        have h := Nat.choose_succ_right_eq (2 * (k + 1)) k
        rw [show 2 * (k + 1) - k = k + 2 by omega] at h
        linarith
      have hle : (2 * (k + 1)).choose k ≤ (2 * (k + 1)).choose (k + 1) := by nlinarith
      zify [hle]; linarith
    exact (Nat.div_eq_of_eq_mul_right (by omega : 0 < k + 2) hrel.symm).symm

private lemma card_validRed_eq_ballot (a b : ℕ) :
    (validRedWalks a b a).card = ballotCount a b := by
  -- Induction on a + b using the exact last-step recurrence!
  suffices h : ∀ (N a b : ℕ), a + b = N → (validRedWalks a b a).card = ballotCount a b by
    exact h (a + b) a b rfl
  intro N
  induction N with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    unfold validRedWalks ballotCount
    simp [isValidRed]
  | succ N ih =>
    intro a b hN
    classical
    by_cases hba : b > a
    · rw [ballotCount_rec, if_pos hba, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      unfold validRedWalks at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hpref := hw.2.1 (a + b)
      rw [List.take_of_length_le (by simp)] at hpref
      have hlen : (List.ofFn w).count true + (List.ofFn w).count false = a + b := by
        have : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
          induction l with
          | nil => simp
          | cons c l ihl => cases c <;> simp [ihl] <;> omega
        rw [this, List.length_ofFn]
      omega
    · by_cases hb0 : b = 0
      · subst hb0
        rw [ballotCount_rec, if_neg hba, if_pos rfl]
        have hsing : validRedWalks a 0 a = {fun _ => true} := by
          ext w; unfold validRedWalks
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hct, _⟩
            funext i
            by_contra hf
            have hw : w i = false := by cases h : w i <;> simp_all
            have hcf : 1 ≤ (List.ofFn w).count false := by
              have hmem : false ∈ List.ofFn w := List.mem_ofFn.mpr ⟨i, hw⟩
              exact Nat.pos_of_ne_zero (fun hz => List.count_eq_zero.mp hz hmem)
            have hlen : (List.ofFn w).count true + (List.ofFn w).count false = a := by
              have : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
                induction l with
                | nil => simp
                | cons c l ihl => cases c <;> simp [ihl] <;> omega
              rw [this, List.length_ofFn, add_zero]
            omega
          · rintro rfl
            refine ⟨by simp, fun k => ?_, by simp⟩
            have hz : ((List.ofFn (fun _ : Fin (a + 0) => true)).take k).count false = 0 :=
              List.count_eq_zero.mpr fun hm => by
                have := List.mem_of_mem_take hm; simp at this
            omega
        rw [hsing, Finset.card_singleton]
      · rw [ballotCount_rec, if_neg hba, if_neg hb0]
        set S := validRedWalks a b a
        set ST := S.filter fun w => w ⟨a + b - 1, by omega⟩ = true
        set SF := S.filter fun w => w ⟨a + b - 1, by omega⟩ = false
        have hsplit : S.card = ST.card + SF.card := by
          have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ⟨a + b - 1, by omega⟩ = true)
          have hnf : (S.filter fun w => ¬ w ⟨a + b - 1, by omega⟩ = true) = SF := by
            ext w; simp [SF]
          rw [hnf] at h; exact h.symm
        have hcount_add : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
          induction l with
          | nil => simp
          | cons c l ihl => cases c <;> simp [ihl] <;> omega
        have hST : ST.card = ballotCount (a - 1) b := by
          rw [← ih (a - 1) b (by omega)]
          refine Finset.card_bij (fun w _ i => w ⟨i.1, by omega⟩) ?_ ?_ ?_
          · intro w hw
            simp only [ST, S, validRedWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hof : List.ofFn w = List.ofFn (fun i : Fin (a - 1 + b) => w ⟨i.1, by omega⟩) ++ [true] := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2
                by_cases hk : i < a - 1 + b
                · rw [List.getElem_append_left (by simp; exact hk)]; simp
                · have hi : i = a + b - 1 := by simp at h1; omega
                  subst hi; rw [List.getElem_append_right (by simp; omega)]; simp [hw.2]
            have hct : (List.ofFn (fun i : Fin (a - 1 + b) => w ⟨i.1, by omega⟩)).count true = a - 1 := by
              rw [hof] at hw; simp [List.count_append] at hw; omega
            refine ⟨hct, fun k => ?_, by omega⟩
            by_cases hk : k ≤ a - 1 + b
            · have := hw.1.2.1 k
              rw [hof, List.take_append_of_le_length (by simp; exact hk)] at this
              exact this
            · have := hw.1.2.1 (a - 1 + b)
              rw [hof, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at this
              rwa [List.take_of_length_le (by simp; omega)]
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [ST, Finset.mem_filter] at hw₁ hw₂
            funext i
            by_cases hk : i.1 < a - 1 + b
            · exact congrFun heq ⟨i.1, hk⟩
            · have hi : i = ⟨a + b - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
              rw [hi, hw₁.2, hw₂.2]
          · intro u hu
            unfold validRedWalks at hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            let w : Fin (a + b) → Bool := fun i => if h : i.1 < a - 1 + b then u ⟨i.1, h⟩ else true
            have hof : List.ofFn w = List.ofFn u ++ [true] := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2
                simp only [List.getElem_ofFn, w]
                by_cases hk : i < a - 1 + b
                · rw [dif_pos hk, List.getElem_append_left (by simp; exact hk)]; simp
                · have hi : i = a - 1 + b := by simp at h1; omega
                  subst hi; simp
            refine ⟨w, ?_, by funext i; simp [w, i.2]⟩
            simp only [ST, S, validRedWalks, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨by rw [hof]; simp [hu.1]; omega, fun k => ?_, by rw [hof]; simp [hu.1]; omega⟩,
              by simp [w]; omega⟩
            by_cases hk : k ≤ a - 1 + b
            · rw [hof, List.take_append_of_le_length (by simp; omega)]; exact hu.2.1 k
            · rw [hof, List.take_of_length_le (by simp; omega)]
              have := hu.2.1 (a - 1 + b)
              rw [List.take_of_length_le (by simp)] at this; simp; omega
        have hSF : SF.card = ballotCount a (b - 1) := by
          rw [← ih a (b - 1) (by omega)]
          refine Finset.card_bij (fun w _ i => w ⟨i.1, by omega⟩) ?_ ?_ ?_
          · intro w hw
            simp only [SF, S, validRedWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hof : List.ofFn w = List.ofFn (fun i : Fin (a + (b - 1)) => w ⟨i.1, by omega⟩) ++ [false] := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2
                by_cases hk : i < a + (b - 1)
                · rw [List.getElem_append_left (by simp; exact hk)]; simp
                · have hi : i = a + b - 1 := by simp at h1; omega
                  subst hi; rw [List.getElem_append_right (by simp; omega)]; simp [hw.2]
            have hct : (List.ofFn (fun i : Fin (a + (b - 1)) => w ⟨i.1, by omega⟩)).count true = a := by
              rw [hof] at hw; simp [List.count_append] at hw; exact hw.1.1
            refine ⟨hct, fun k => ?_, by omega⟩
            by_cases hk : k ≤ a + (b - 1)
            · have := hw.1.2.1 k
              rw [hof, List.take_append_of_le_length (by simp; exact hk)] at this
              exact this
            · have := hw.1.2.1 (a + (b - 1))
              rw [hof, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at this
              rwa [List.take_of_length_le (by simp; omega)]
          · intro w₁ hw₁ w₂ hw₂ heq
            simp only [SF, Finset.mem_filter] at hw₁ hw₂
            funext i
            by_cases hk : i.1 < a + (b - 1)
            · exact congrFun heq ⟨i.1, hk⟩
            · have hi : i = ⟨a + b - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.2; omega)
              rw [hi, hw₁.2, hw₂.2]
          · intro u hu
            unfold validRedWalks at hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            let w : Fin (a + b) → Bool := fun i => if h : i.1 < a + (b - 1) then u ⟨i.1, h⟩ else false
            have hof : List.ofFn w = List.ofFn u ++ [false] := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2
                simp only [List.getElem_ofFn, w]
                by_cases hk : i < a + (b - 1)
                · rw [dif_pos hk, List.getElem_append_left (by simp; exact hk)]; simp
                · have hi : i = a + (b - 1) := by simp at h1; omega
                  subst hi; simp
            refine ⟨w, ?_, by funext i; simp [w, i.2]⟩
            simp only [SF, S, validRedWalks, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨by rw [hof]; simp [hu.1], fun k => ?_, by rw [hof]; simp [hu.1]⟩,
              by simp [w]; omega⟩
            by_cases hk : k ≤ a + (b - 1)
            · rw [hof, List.take_append_of_le_length (by simp; omega)]; exact hu.2.1 k
            · rw [hof, List.take_of_length_le (by simp; omega)]
              have := hcount_add (List.ofFn u); simp [hu.1] at this ⊢; omega
        rw [hsplit, hST, hSF]

private lemma card_validRedWalks (r₁ r₂ m₁ : ℕ) :
    (validRedWalks r₁ r₂ m₁).card = if r₁ ≤ m₁ then ballotCount r₁ r₂ else 0 := by
  split_ifs with h
  · have heq : validRedWalks r₁ r₂ m₁ = validRedWalks r₁ r₂ r₁ := by
      ext w; unfold validRedWalks isValidRed
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hc, hp, _⟩ <;> exact ⟨hc, hp, by omega⟩
    rw [heq, card_validRed_eq_ballot]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; unfold validRedWalks isValidRed at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    omega

private lemma card_validBlueWalks (r₁ r₂ m₂ : ℕ) :
    (validBlueWalks r₁ r₂ m₂).card = if r₂ ≤ m₂ then ballotCount r₂ r₁ else 0 := by
  rw [← card_validRedWalks r₂ r₁ m₂]
  have hlen : r₁ + r₂ = r₂ + r₁ := Nat.add_comm r₁ r₂
  have hcount_add : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
    induction l with
    | nil => simp
    | cons c l ihl => cases c <;> simp [ihl] <;> omega
  have hmap_cnt : ∀ (l : List Bool), (l.map Bool.not).count true = l.count false ∧
      (l.map Bool.not).count false = l.count true := fun l => by
    induction l with
    | nil => simp
    | cons c l ih => cases c <;> simp [ih]
  refine Finset.card_bij (fun w _ i => !w (finCongr hlen.symm i)) ?_ ?_ ?_
  · intro w hw
    unfold validBlueWalks at hw; unfold validRedWalks
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hof : List.ofFn (fun i : Fin (r₂ + r₁) => !w (finCongr hlen.symm i)) = (List.ofFn w).map Bool.not := by
      apply List.ext_getElem <;> simp [hlen]
    rw [hof]
    have hct := (hmap_cnt (List.ofFn w)).1
    have hcf := (hmap_cnt (List.ofFn w)).2
    have hca := hcount_add (List.ofFn w); rw [List.length_ofFn] at hca
    have hbm := hw.2.2
    refine ⟨by omega, fun k => ?_, by omega⟩
    rw [← List.map_take]
    have := hmap_cnt ((List.ofFn w).take k)
    rw [this.1, this.2]; exact hw.2.1 k
  · intro w₁ _ w₂ _ heq
    funext i
    have := congrFun heq (finCongr hlen i)
    simp at this; exact this
  · intro u hu
    unfold validRedWalks at hu; unfold validBlueWalks
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨fun i => !u (finCongr hlen i), ?_, by funext i; simp⟩
    have hof : List.ofFn (fun i : Fin (r₁ + r₂) => !u (finCongr hlen i)) = (List.ofFn u).map Bool.not := by
      apply List.ext_getElem <;> simp [hlen]
    rw [hof]
    have hct := (hmap_cnt (List.ofFn u)).1
    have hcf := (hmap_cnt (List.ofFn u)).2
    have hca := hcount_add (List.ofFn u); rw [List.length_ofFn] at hca
    have hbm := hu.2.2
    refine ⟨by omega, fun k => ?_, by omega⟩
    rw [← List.map_take]
    have := hmap_cnt ((List.ofFn u).take k)
    rw [this.1, this.2]; exact hu.2.1 k

private lemma card_validColoredWalks (r₁ r₂ m₁ m₂ : ℕ) :
    (validColoredWalks r₁ r₂ m₁ m₂).card =
      ∑ r₁' ∈ Finset.range (min r₁ m₁ + 1),
        ∑ r₂' ∈ Finset.range (min r₂ r₁' + 1),
          if r₁ - r₁' ≤ r₂ - r₂' ∧ r₂ - r₂' ≤ m₂ then
            (r₁ + r₂).choose (r₁' + r₂') * ballotCount r₁' r₂' *
              ballotCount (r₂ - r₂') (r₁ - r₁')
          else 0 := by
  classical
  have hcount_add : ∀ l : List Bool, l.count true + l.count false = l.length := fun l => by
    induction l with
    | nil => simp
    | cons c l ihl => cases c <;> simp [ihl] <;> omega
  have hsub_len : ∀ {N : ℕ} (w mask : Fin N → Bool),
      (subword (List.ofFn w) (List.ofFn mask)).length = (Finset.univ.filter fun i : Fin N => mask i = true).card := by
    intro N w mask
    unfold subword
    have : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
        ((l₁.zip l₂).filterMap fun p => if p.2 then some p.1 else none).length = l₂.count true := by
      intro l₁ l₂ h
      induction l₁ generalizing l₂ with
      | nil => cases l₂ <;> simp at h ⊢
      | cons a l₁ ih =>
        cases l₂ with
        | nil => simp at h
        | cons b l₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          cases b <;> simp [ih l₂ h]
    rw [this _ _ (by simp)]
    rw [show (List.ofFn mask).count true = (Finset.univ.filter fun i : Fin N => mask i = true).card by
      rw [Finset.card_filter]
      have : ∀ {n : ℕ} (f : Fin n → Bool), (List.ofFn f).count true = ∑ i : Fin n, if f i = true then 1 else 0 := by
        intro n f; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
          cases f 0 <;> simp <;> omega
      exact this mask]
  -- Partition validColoredWalks by (mask, r₁' = count true in red)
  have hpart_mask : (validColoredWalks r₁ r₂ m₁ m₂).card =
      ∑ mask : Fin (r₁ + r₂) → Bool,
        ((validColoredWalks r₁ r₂ m₁ m₂).filter fun p => p.2 = mask).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro a _ b _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hfixed_mask : ∀ mask : Fin (r₁ + r₂) → Bool,
      let k := (Finset.univ.filter fun i : Fin (r₁ + r₂) => mask i = true).card
      ((validColoredWalks r₁ r₂ m₁ m₂).filter fun p => p.2 = mask).card =
        ∑ r₁' ∈ Finset.range (min r₁ m₁ + 1),
          if r₁' ≤ k ∧ k - r₁' ≤ min r₂ r₁' ∧ r₁ - r₁' ≤ r₂ - (k - r₁') ∧ r₂ - (k - r₁') ≤ m₂ then
            ballotCount r₁' (k - r₁') * ballotCount (r₂ - (k - r₁')) (r₁ - r₁')
          else 0 := by
    intro mask k
    let S := Finset.univ.filter fun i : Fin (r₁ + r₂) => mask i = true
    let Sc := Finset.univ.filter fun i : Fin (r₁ + r₂) => mask i = false
    have hcard_Sc : Sc.card = r₁ + r₂ - k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (r₁ + r₂)))) (p := fun i => mask i = true)
      have he : (Finset.univ.filter fun i : Fin (r₁ + r₂) => ¬ mask i = true) = Sc := by ext i; simp [Sc]
      rw [he, Finset.card_univ, Fintype.card_fin] at this; omega
    -- Helper: order-preserving equivalence between Fin S.card and S
    let eRed : Fin k ≃o S := S.orderIsoOfFin rfl
    let eBlue : Fin (r₁ + r₂ - k) ≃o Sc := Sc.orderIsoOfFin hcard_Sc
    have hsub_eq_filter : ∀ {N : ℕ} (f g : Fin N → Bool),
        subword (List.ofFn f) (List.ofFn g) = ((List.finRange N).filter fun i => g i).map f := by
      intro N f g; unfold subword
      have hzip : ∀ (l : List (Fin N)),
          ((l.map f).zip (l.map g)).filterMap (fun p => if p.2 then some p.1 else none) =
          (l.filter fun i => g i).map f := by
        intro l; induction l with
        | nil => simp
        | cons x l ih => cases h : g x <;> simp [h, ih]
      have hf : List.ofFn f = (List.finRange N).map f := by
        apply List.ext_getElem <;> simp
      have hg : List.ofFn g = (List.finRange N).map g := by
        apply List.ext_getElem <;> simp
      rw [hf, hg, hzip]
    have hsorted_eq : ∀ {N : ℕ} (T : Finset (Fin N)) (n : ℕ) (hn : T.card = n),
        (List.finRange N).filter (fun i => decide (i ∈ T)) =
        List.ofFn (fun j : Fin n => (T.orderIsoOfFin hn j).1) := by
      intro N T n hn
      have hp1 : ((List.finRange N).filter (fun i => decide (i ∈ T))).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange N).filter _
      have hp2 : (List.ofFn (fun j : Fin n => (T.orderIsoOfFin hn j).1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_ofFn]
        exact (T.orderIsoOfFin hn).strictMono hij
      have hnd1 : ((List.finRange N).filter (fun i => decide (i ∈ T))).Nodup :=
        hp1.imp ne_of_lt
      have hnd2 : (List.ofFn (fun j : Fin n => (T.orderIsoOfFin hn j).1)).Nodup :=
        hp2.imp ne_of_lt
      have hperm : ((List.finRange N).filter (fun i => decide (i ∈ T))).Perm
          (List.ofFn (fun j : Fin n => (T.orderIsoOfFin hn j).1)) := by
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro i
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
        constructor
        · intro hi; exact ⟨(T.orderIsoOfFin hn).symm ⟨i, hi⟩, by simp⟩
        · rintro ⟨j, rfl⟩; exact (T.orderIsoOfFin hn j).2
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (hp1.imp le_of_lt) (hp2.imp le_of_lt)
    have hsub_red : ∀ w : Fin (r₁ + r₂) → Bool,
        subword (List.ofFn w) (List.ofFn mask) = List.ofFn (fun j : Fin k => w (eRed j).1) := by
      intro w
      rw [hsub_eq_filter]
      have hfilt : (List.finRange (r₁ + r₂)).filter (fun i => mask i) =
          (List.finRange (r₁ + r₂)).filter (fun i => decide (i ∈ S)) := by
        congr 1; funext i; simp [S]
      rw [hfilt, hsorted_eq S k rfl]; apply List.ext_getElem <;> simp [eRed]
    have hsub_blue : ∀ w : Fin (r₁ + r₂) → Bool,
        subword (List.ofFn w) (List.ofFn (fun i => !mask i)) =
          List.ofFn (fun j : Fin (r₁ + r₂ - k) => w (eBlue j).1) := by
      intro w
      rw [hsub_eq_filter]
      have hfilt : (List.finRange (r₁ + r₂)).filter (fun i => !mask i) =
          (List.finRange (r₁ + r₂)).filter (fun i => decide (i ∈ Sc)) := by
        congr 1; funext i; simp [Sc]
      rw [hfilt, hsorted_eq Sc (r₁ + r₂ - k) hcard_Sc]; apply List.ext_getElem <;> simp [eBlue]
    have hcnt_split : ∀ w : Fin (r₁ + r₂) → Bool,
        (List.ofFn w).count true =
        (List.ofFn (fun j : Fin k => w (eRed j).1)).count true +
        (List.ofFn (fun j : Fin (r₁ + r₂ - k) => w (eBlue j).1)).count true := by
      intro w
      have hof_sum : ∀ {n : ℕ} (f : Fin n → Bool),
          (List.ofFn f).count true = (Finset.univ.filter fun i : Fin n => f i = true).card := by
        intro n f; rw [Finset.card_filter]
        induction n with
        | zero => simp
        | succ n ih => rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]; cases f 0 <;> simp <;> omega
      rw [hof_sum, hof_sum, hof_sum]
      have hR : (Finset.univ.filter fun j : Fin k => w (eRed j).1 = true).card =
          (S.filter fun i => w i = true).card :=
        Finset.card_bij (fun j _ => (eRed j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨(eRed j).2, (Finset.mem_filter.mp hj).2⟩)
          (fun a _ b _ h => eRed.injective (Subtype.ext h))
          (fun i hi => ⟨eRed.symm ⟨i, (Finset.mem_filter.mp hi).1⟩,
            by simp [(Finset.mem_filter.mp hi).2], by simp⟩)
      have hB : (Finset.univ.filter fun j : Fin (r₁ + r₂ - k) => w (eBlue j).1 = true).card =
          (Sc.filter fun i => w i = true).card :=
        Finset.card_bij (fun j _ => (eBlue j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨(eBlue j).2, (Finset.mem_filter.mp hj).2⟩)
          (fun a _ b _ h => eBlue.injective (Subtype.ext h))
          (fun i hi => ⟨eBlue.symm ⟨i, (Finset.mem_filter.mp hi).1⟩,
            by simp [(Finset.mem_filter.mp hi).2], by simp⟩)
      rw [hR, hB, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, Sc]
        cases mask i <;> simp
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, S, Sc] at h1 h2; rw [h1.1.2] at h2; cases h2.1.2
    have hpart_r1 : ((validColoredWalks r₁ r₂ m₁ m₂).filter fun p => p.2 = mask).card =
        ∑ r₁' ∈ Finset.range (min r₁ m₁ + 1),
          ((validColoredWalks r₁ r₂ m₁ m₂).filter fun p => p.2 = mask ∧
            (subword (List.ofFn p.1) (List.ofFn mask)).count true = r₁').card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hm⟩
          have hpv := (Finset.mem_filter.mp hp).2
          have h1 : (subword (List.ofFn p.1) (List.ofFn mask)).count true ≤ r₁ := by
            rw [hsub_red]; have := hcnt_split p.1; omega
          have h2 : (subword (List.ofFn p.1) (List.ofFn mask)).count true ≤ m₁ := by rw [← hm]; exact hpv.2.1.2
          exact ⟨_, by omega, hp, hm, rfl⟩
        · rintro ⟨_, _, hp, hm, _⟩; exact ⟨hp, hm⟩
      · intro a _ b _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hpart_r1]
    refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
    rw [Finset.mem_range] at hr₁'
    split_ifs with hcond
    · have hvr_c := card_validRedWalks r₁' (k - r₁') m₁
      rw [if_pos (by omega : r₁' ≤ m₁)] at hvr_c
      have hvb_c := card_validBlueWalks (r₁ - r₁') (r₂ - (k - r₁')) m₂
      rw [if_pos hcond.2.2.2] at hvb_c
      rw [← hvr_c, ← hvb_c, ← Finset.card_product]
      refine Finset.card_bij
        (fun p _ =>
          (fun j : Fin (r₁' + (k - r₁')) => p.1 (eRed ⟨j.1, by omega⟩).1,
           fun j : Fin ((r₁ - r₁') + (r₂ - (k - r₁'))) => p.1 (eBlue ⟨j.1, by omega⟩).1))
        ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, validColoredWalks, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hct, hvr, hvb⟩, hpm, hcr⟩
        rw [hpm] at hvr hvb
        rw [hsub_red] at hvr hcr
        rw [hsub_blue] at hvb
        have hlen_r : r₁' + (k - r₁') = k := by omega
        have hlen_b : (r₁ - r₁') + (r₂ - (k - r₁')) = r₁ + r₂ - k := by omega
        have hof_r : List.ofFn (fun j : Fin (r₁' + (k - r₁')) => p.1 (eRed ⟨j.1, by omega⟩).1) =
            List.ofFn (fun j : Fin k => p.1 (eRed j).1) := by
          apply List.ext_getElem <;> simp [hlen_r]
        have hof_b : List.ofFn (fun j : Fin ((r₁ - r₁') + (r₂ - (k - r₁'))) => p.1 (eBlue ⟨j.1, by omega⟩).1) =
            List.ofFn (fun j : Fin (r₁ + r₂ - k) => p.1 (eBlue j).1) := by
          apply List.ext_getElem <;> simp [hlen_b]
        rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · unfold validRedWalks; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hof_r]
          exact ⟨hcr, hvr⟩
        · unfold validBlueWalks; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hof_b]
          have := hcnt_split p.1; exact ⟨by omega, hvb⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        refine Prod.ext (funext fun i => ?_) (hp₁.2.1.trans hp₂.2.1.symm)
        by_cases hm : mask i = true
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          let j := eRed.symm ⟨i, hiS⟩
          have hj := congrFun heq.1 ⟨j.1, by omega⟩
          simpa [j] using hj
        · have hiSc : i ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : mask i <;> simp_all⟩
          let j := eBlue.symm ⟨i, hiSc⟩
          have hj := congrFun heq.2 ⟨j.1, by omega⟩
          simpa [j] using hj
      · rintro ⟨uR, uB⟩ huv
        rw [Finset.mem_product] at huv
        unfold validRedWalks validBlueWalks at huv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        let w : Fin (r₁ + r₂) → Bool := fun i =>
          if hm : mask i = true then
            uR ⟨(eRed.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩).1, by omega⟩
          else
            uB ⟨(eBlue.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : mask i <;> simp_all⟩⟩).1, by omega⟩
        have hlen_r : r₁' + (k - r₁') = k := by omega
        have hlen_b : (r₁ - r₁') + (r₂ - (k - r₁')) = r₁ + r₂ - k := by omega
        have hof_r : List.ofFn (fun j : Fin k => w (eRed j).1) = List.ofFn uR := by
          apply List.ext_getElem
          · simp [hlen_r]
          · intro i h1 h2
            simp only [List.getElem_ofFn, w]
            have hm : mask (eRed ⟨i, by simp at h1; exact h1⟩).1 = true := (Finset.mem_filter.mp (eRed _).2).2
            rw [dif_pos hm]; congr 1; apply Fin.ext; simp
        have hof_b : List.ofFn (fun j : Fin (r₁ + r₂ - k) => w (eBlue j).1) = List.ofFn uB := by
          apply List.ext_getElem
          · simp [hlen_b]
          · intro i h1 h2
            simp only [List.getElem_ofFn, w]
            have hm : mask (eBlue ⟨i, by simp at h1; exact h1⟩).1 ≠ true := by
              have := (Finset.mem_filter.mp (eBlue ⟨i, by simp at h1; exact h1⟩).2).2
              simp [this]
            rw [dif_neg hm]; congr 1; apply Fin.ext; simp
        refine ⟨(w, mask), ?_, ?_⟩
        · simp only [Finset.mem_filter, validColoredWalks, Finset.mem_univ, true_and, hsub_red, hsub_blue, hof_r, hof_b]
          have hct := hcnt_split w; rw [hof_r, hof_b] at hct
          refine ⟨⟨by omega, huv.1.2, huv.2.2⟩, ?_⟩
          exact huv.1.1
        · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
          · simp only [w]
            have hm : mask (eRed ⟨j.1, by omega⟩).1 = true := (Finset.mem_filter.mp (eRed _).2).2
            rw [dif_pos hm]; congr 1; apply Fin.ext; simp
          · simp only [w]
            have hm : mask (eBlue ⟨j.1, by omega⟩).1 ≠ true := by
              have := (Finset.mem_filter.mp (eBlue ⟨j.1, by omega⟩).2).2; simp [this]
            rw [dif_neg hm]; congr 1; apply Fin.ext; simp
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro ⟨w, m⟩ hp
      simp only [Finset.mem_filter, validColoredWalks, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hct, hvr, hvb⟩, hpm, hcr⟩
      rw [hpm] at hvr hvb
      have hrl : (subword (List.ofFn w) (List.ofFn mask)).length = k := hsub_len w mask
      have hca_r := hcount_add (subword (List.ofFn w) (List.ofFn mask))
      have hcard_c : (Finset.univ.filter fun i : Fin (r₁ + r₂) => (!mask i) = true).card = r₁ + r₂ - k := by
        convert hcard_Sc using 2; ext i; simp [Sc]
      have hbl : (subword (List.ofFn w) (List.ofFn (fun i => !mask i))).length = r₁ + r₂ - k := by
        rw [hsub_len, hcard_c]
      have hca_b := hcount_add (subword (List.ofFn w) (List.ofFn (fun i => !mask i)))
      have hcs := hcnt_split w
      rw [← hsub_red, ← hsub_blue] at hcs
      have hpr := hvr.1 k; rw [List.take_of_length_le (by omega)] at hpr
      have hpb := hvb.1 (r₁ + r₂ - k); rw [List.take_of_length_le (by omega)] at hpb
      have hbm := hvb.2
      have hk_le : k ≤ r₁ + r₂ := by
        have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
      have hrm := hvr.2
      omega
  rw [hpart_mask]
  simp_rw [hfixed_mask]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
  rw [Finset.mem_range] at hr₁'
  -- Group masks by k = |{i | mask i = true}|, which ranges over k = r₁' + r₂' for r₂' ≤ min r₂ r₁'
  have hgroup : (∑ mask : Fin (r₁ + r₂) → Bool,
      if r₁' ≤ (Finset.univ.filter fun i => mask i = true).card ∧
         (Finset.univ.filter fun i => mask i = true).card - r₁' ≤ min r₂ r₁' ∧
         r₁ - r₁' ≤ r₂ - ((Finset.univ.filter fun i => mask i = true).card - r₁') ∧
         r₂ - ((Finset.univ.filter fun i => mask i = true).card - r₁') ≤ m₂ then
        ballotCount r₁' ((Finset.univ.filter fun i => mask i = true).card - r₁') *
        ballotCount (r₂ - ((Finset.univ.filter fun i => mask i = true).card - r₁')) (r₁ - r₁')
      else 0) =
      ∑ r₂' ∈ Finset.range (min r₂ r₁' + 1),
        if r₁ - r₁' ≤ r₂ - r₂' ∧ r₂ - r₂' ≤ m₂ then
          (r₁ + r₂).choose (r₁' + r₂') * ballotCount r₁' r₂' *
            ballotCount (r₂ - r₂') (r₁ - r₁')
        else 0 := by
    have hpow : (∑ mask : Fin (r₁ + r₂) → Bool,
        if r₁' ≤ (Finset.univ.filter fun i => mask i = true).card ∧
           (Finset.univ.filter fun i => mask i = true).card - r₁' ≤ min r₂ r₁' ∧
           r₁ - r₁' ≤ r₂ - ((Finset.univ.filter fun i => mask i = true).card - r₁') ∧
           r₂ - ((Finset.univ.filter fun i => mask i = true).card - r₁') ≤ m₂ then
          ballotCount r₁' ((Finset.univ.filter fun i => mask i = true).card - r₁') *
          ballotCount (r₂ - ((Finset.univ.filter fun i => mask i = true).card - r₁')) (r₁ - r₁')
        else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin (r₁ + r₂))).powerset,
          if r₁' ≤ S.card ∧ S.card - r₁' ≤ min r₂ r₁' ∧
             r₁ - r₁' ≤ r₂ - (S.card - r₁') ∧ r₂ - (S.card - r₁') ≤ m₂ then
            ballotCount r₁' (S.card - r₁') * ballotCount (r₂ - (S.card - r₁')) (r₁ - r₁')
          else 0 :=
      Finset.sum_bij (fun mask _ => Finset.univ.filter fun i => mask i = true)
        (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun a _ b _ h => by
          funext i; have hi := Finset.ext_iff.mp h i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi <;> rfl)
        (fun S _ => ⟨fun i => decide (i ∈ S), Finset.mem_univ _, by ext i; simp⟩)
        (fun _ _ => rfl)
    rw [hpow]
    have hsp := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin (r₁ + r₂))))
      (f := fun c =>
        if r₁' ≤ c ∧ c - r₁' ≤ min r₂ r₁' ∧ r₁ - r₁' ≤ r₂ - (c - r₁') ∧ r₂ - (c - r₁') ≤ m₂ then
          ballotCount r₁' (c - r₁') * ballotCount (r₂ - (c - r₁')) (r₁ - r₁')
        else 0)
    rw [hsp, Finset.card_univ, Fintype.card_fin]
    refine (Finset.sum_bij_ne_zero (fun r₂' _ _ => r₁' + r₂') ?_ ?_ ?_ ?_).symm
    · intro r₂' hr₂' _; rw [Finset.mem_range] at hr₂' ⊢; omega
    · intro a _ _ b _ _ h; omega
    · intro k hk hne
      rw [Finset.mem_range] at hk
      split_ifs at hne with hc
      · refine ⟨k - r₁', Finset.mem_range.mpr (by omega), ?_, by omega⟩
        rw [if_pos ⟨hc.2.2.1, hc.2.2.2⟩]
        have hch : (r₁ + r₂).choose (r₁' + (k - r₁')) ≠ 0 := (Nat.choose_pos (by omega)).ne'
        rw [smul_eq_mul] at hne
        rw [mul_assoc]
        exact mul_ne_zero hch (right_ne_zero_of_mul hne)
      · simp at hne
    · intro r₂' hr₂' hne
      rw [Finset.mem_range] at hr₂'
      split_ifs at hne with hc
      · rw [smul_eq_mul, Nat.add_sub_cancel_left, if_pos hc, if_pos ⟨Nat.le_add_right _ _, by omega, hc.1, hc.2⟩]; ring
      · exact absurd rfl hne
  exact hgroup

end OMA.S_mo_450922_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_450922_c2.main := by
  refine ⟨fun n => catalan_eq_centralBinom_div n,
    ⟨OMA.S_mo_450922_c2.Proof.deriv_invPair_zero.1,
     OMA.S_mo_450922_c2.Proof.deriv_invPair_zero.2.1,
     OMA.S_mo_450922_c2.Proof.deriv_invPair_zero.2.2.1,
     OMA.S_mo_450922_c2.Proof.deriv_invPair_zero.2.2.2,
     OMA.S_mo_450922_c2.Proof.hwv_props,
     OMA.S_mo_450922_c2.Proof.derivY_weight_shift⟩,
    fun m₁ m₂ c₁ c₂ c₃ h =>
      ⟨(OMA.S_mo_450922_c2.Proof.finrank_Vwt_eq_std m₁ m₂ c₁ c₂ c₃).trans
          ((OMA.S_mo_450922_c2.Proof.card_stdExpSet_eq_kostka m₁ m₂ c₁ c₂ c₃).trans
            (OMA.S_mo_450922_c2.Proof.card_ssytSet_eq_kostka m₁ m₂ c₁ c₂ c₃).symm),
       OMA.S_mo_450922_c2.Proof.card_ssytSet_eq_kostka m₁ m₂ c₁ c₂ c₃,
       OMA.S_mo_450922_c2.Proof.kostka_symm_S3 m₁ m₂ c₁ c₂ c₃⟩,
    OMA.S_mo_450922_c2.Proof.total_dim_formula,
    fun m₁ m₂ w =>
      ⟨OMA.S_mo_450922_c2.Proof.applyWord_colored_expansion m₁ m₂ w,
       fun l => (OMA.S_mo_450922_c2.Proof.applyWord_red_shape m₁ l).1,
       fun l => (OMA.S_mo_450922_c2.Proof.applyWord_blue_shape m₂ l).1⟩,
    ⟨OMA.S_mo_450922_c2.Proof.ballotCount_diag,
     OMA.S_mo_450922_c2.Proof.card_validRedWalks,
     OMA.S_mo_450922_c2.Proof.card_validBlueWalks,
     OMA.S_mo_450922_c2.Proof.card_validColoredWalks,
     OMA.S_mo_450922_c2.Proof.span_colored_walks_bound⟩⟩
