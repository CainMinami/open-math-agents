import OMAStatements.S_mo_364423_c2

namespace OMA.S_mo_364423_c2.Proof

open Matrix MvPolynomial
open scoped BigOperators

/-! ### Part 0: Parent dot-product invariance and reverse direction -/

private lemma orth_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose * A = 1)
    (x y : Fin n → ℝ) :
    dotProduct (A.mulVec x) (A.mulVec y) = dotProduct x y := by
  calc dotProduct (A.mulVec x) (A.mulVec y)
      = dotProduct x ((A.transpose * A).mulVec y) := by
          simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          trans ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, A i j * x j * (A i l * y l)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = dotProduct x y := by rw [hA, one_mulVec]

private lemma isOrthInvariant_gramPoly (m n : ℕ) (i j : Fin m) :
    IsOrthInvariant m n (gramPoly m n i j) := by
  intro A hA v
  simp only [gramPoly, map_sum, map_mul, eval_X]
  exact orth_dot A hA (v i) (v j)

private lemma isOrthInvariant_of_mem_adjoin {m n : ℕ} {f : MvPolynomial (Fin m × Fin n) ℝ}
    (hf : f ∈ Algebra.adjoin ℝ {gramPoly m n i j | (i : Fin m) (j : Fin m)}) :
    IsOrthInvariant m n f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, rfl⟩
    exact isOrthInvariant_gramPoly m n i j
  | algebraMap r =>
    intro A hA v
    simp
  | add x y _ _ hx hy =>
    intro A hA v
    simp [hx A hA v, hy A hA v]
  | mul x y _ _ hx hy =>
    intro A hA v
    simp [hx A hA v, hy A hA v]

private lemma gramPoly_symm (m n : ℕ) (i j : Fin m) :
    gramPoly m n i j = gramPoly m n j i := by
  simp only [gramPoly]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private noncomputable abbrev gramSubalg (m n : ℕ) : Subalgebra ℝ (MvPolynomial (Fin m × Fin n) ℝ) :=
  Algebra.adjoin ℝ {gramPoly m n i j | (i : Fin m) (j : Fin m)}

private noncomputable def symEval (m n : ℕ) :
    MvPolynomial (Sym2 (Fin m)) ℝ →ₐ[ℝ] MvPolynomial (Fin m × Fin n) ℝ :=
  MvPolynomial.aeval (Sym2.lift ⟨gramPoly m n, gramPoly_symm m n⟩)

private lemma symEval_X (m n : ℕ) (i j : Fin m) :
    symEval m n (X s(i, j)) = gramPoly m n i j := by
  simp [symEval]

private lemma mem_adjoin_of_symEval {m n : ℕ} (Q : MvPolynomial (Sym2 (Fin m)) ℝ) :
    symEval m n Q ∈ gramSubalg m n := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simp only [symEval, aeval_C]
    exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p s hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    induction s using Sym2.ind with
    | _ i j =>
      rw [symEval_X]
      exact Algebra.subset_adjoin ⟨i, j, rfl⟩

/-! ### Part 1: Factorization of complex symmetric matrices of rank ≤ r -/

private lemma exists_nonisotropic_vec {k : ℕ} (S : Matrix (Fin k) (Fin k) ℂ) (hS : S.IsSymm)
    (hne : S ≠ 0) : ∃ u : Fin k → ℂ, dotProduct u (S.mulVec u) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  ext i j
  by_cases hij : i = j
  · subst hij
    have h := hall (Pi.single i 1)
    simpa [dotProduct, mulVec, Pi.single_apply] using h
  · have h := hall (Pi.single i 1 + Pi.single j 1)
    have hi := hall (Pi.single i 1)
    have hj := hall (Pi.single j 1)
    have hsij : S j i = S i j := congrFun (congrFun hS i) j
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hi, hj, zero_add, add_zero] at h
    have h1 : dotProduct (Pi.single i 1) (S.mulVec (Pi.single j 1)) = S i j := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have h2 : dotProduct (Pi.single j 1) (S.mulVec (Pi.single i 1)) = S j i := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [h1, h2, hsij] at h
    have : (2 : ℂ) * S i j = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

private lemma symm_factor_complex (k : ℕ) :
    ∀ (r : ℕ) (S : Matrix (Fin k) (Fin k) ℂ),
      S.IsSymm → Module.finrank ℂ (LinearMap.range S.mulVecLin) ≤ r →
      ∃ W : Matrix (Fin r) (Fin k) ℂ, W.transpose * W = S := by
  intro r
  induction r with
  | zero =>
    intro S _ hr
    refine ⟨0, ?_⟩
    ext i j
    have hbot : LinearMap.range S.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    have hmem : S.mulVec (Pi.single j 1) ∈ LinearMap.range S.mulVecLin := ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem i
    simpa [mulVec, Pi.single_apply] using this.symm
  | succ r ih =>
    intro S hS hr
    by_cases hzero : S = 0
    · exact ⟨0, by simp [hzero]⟩
    · obtain ⟨u, hu⟩ := exists_nonisotropic_vec S hS hzero
      obtain ⟨α, hα⟩ :=
        IsAlgClosed.exists_pow_nat_eq (dotProduct u (S.mulVec u)) (by norm_num : 0 < 2)
      have hα_ne : α ≠ 0 := by intro h; apply hu; simp [← hα, h]
      let ℓ : Fin k → ℂ := α⁻¹ • S.mulVec u
      let S' : Matrix (Fin k) (Fin k) ℂ := S - Matrix.vecMulVec ℓ ℓ
      have hS'_symm : S'.IsSymm := by
        ext i j
        have hsij : S j i = S i j := congrFun (congrFun hS i) j
        simp [S', Matrix.transpose_apply, Matrix.vecMulVec_apply, hsij, mul_comm]
      have hvv_mulVec : ∀ v : Fin k → ℂ,
          (Matrix.vecMulVec ℓ ℓ).mulVec v = (dotProduct ℓ v) • ℓ := by
        intro v; ext j
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hℓu : dotProduct ℓ u = α := by
        have hsym : dotProduct (S.mulVec u) u = dotProduct u (S.mulVec u) := dotProduct_comm _ _
        simp only [ℓ, smul_dotProduct, smul_eq_mul, hsym, ← hα, sq]
        field_simp
      have hS'u : S'.mulVec u = 0 := by
        simp only [S', sub_mulVec, hvv_mulVec, hℓu]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, ℓ, smul_eq_mul]
        field_simp
        ring
      have hrange_le : LinearMap.range S'.mulVecLin ≤ LinearMap.range S.mulVecLin := by
        rintro _ ⟨v, rfl⟩
        refine ⟨v - (α⁻¹ * dotProduct ℓ v) • u, ?_⟩
        change S.mulVec (v - (α⁻¹ * dotProduct ℓ v) • u) = S'.mulVec v
        simp only [S', sub_mulVec, hvv_mulVec, mulVec_sub, mulVec_smul]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, ℓ, smul_eq_mul]
        ring
      have hlt : LinearMap.range S'.mulVecLin < LinearMap.range S.mulVecLin := by
        refine lt_of_le_of_ne hrange_le ?_
        intro heq
        have hmem : S.mulVec u ∈ LinearMap.range S'.mulVecLin := by
          rw [heq]; exact ⟨u, rfl⟩
        rcases hmem with ⟨v, hv⟩
        have h0 : dotProduct u (S'.mulVec v) = 0 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hS'_symm.eq,
            show dotProduct (S'.mulVec u) v = 0 by rw [hS'u, zero_dotProduct]]
        exact hu (hv ▸ h0)
      have hr' : Module.finrank ℂ (LinearMap.range S'.mulVecLin) ≤ r := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨W', hW'⟩ := ih S' hS'_symm hr'
      let W : Matrix (Fin (r + 1)) (Fin k) ℂ := Matrix.of (Fin.cons ℓ W')
      refine ⟨W, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, W, Matrix.of_apply]
      have hij : (W'.transpose * W') i j = S' i j := congrFun (congrFun hW' i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
      change ℓ i * ℓ j + ∑ x : Fin r, W' x i * W' x j = S i j
      rw [hij]
      simp [S', Matrix.vecMulVec_apply]

/-! ### Part 2: Isotropic cancellation over ℂ -/

private lemma exists_complex_gram_zero {n k : ℕ} (hkn : k + 1 ≤ n) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (G' : Matrix (Fin k) (Fin k) ℂ) (hG' : G'.IsSymm) (hdet : G'.det ≠ 0)
    (g0 : Fin k → ℂ) (hquad : dotProduct g0 (G'.adjugate.mulVec g0) ≠ 0) :
    ∃ v : Fin (k + 1) → Fin n → ℂ,
      dotProduct (v 0) (v 0) = 0 ∧
      (∀ j : Fin k, dotProduct (v 0) (v j.succ) = g0 j) ∧
      (∀ i j : Fin k, dotProduct (v i.succ) (v j.succ) = G' i j) := by
  haveI : Invertible G'.det := invertibleOfNonzero hdet
  let Ginv : Matrix (Fin k) (Fin k) ℂ := G'⁻¹
  have hmulG : G' * Ginv = 1 := Matrix.mul_nonsing_inv G' (isUnit_iff_ne_zero.mpr hdet)
  have hGinv_eq : Ginv = G'.det⁻¹ • G'.adjugate := by
    simp [Ginv, Matrix.inv_def, Ring.inverse_eq_inv']
  let u : Fin k → ℂ := Ginv.mulVec g0
  have hGu : G'.mulVec u = g0 := by
    change G'.mulVec (Ginv.mulVec g0) = g0
    rw [mulVec_mulVec, hmulG, one_mulVec]
  set μ : ℂ := dotProduct g0 u
  have hμ_ne : μ ≠ 0 := by
    change dotProduct g0 (Ginv.mulVec g0) ≠ 0
    rw [hGinv_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hdet) hquad
  have hu_ne : u ≠ 0 := by intro h; apply hμ_ne; simp [μ, h]
  let H : Matrix (Fin k) (Fin k) ℂ := G' - μ⁻¹ • Matrix.vecMulVec g0 g0
  have hH_symm : H.IsSymm := by
    ext i j
    have hij : G' j i = G' i j := congrFun (congrFun hG' i) j
    simp [H, Matrix.transpose_apply, Matrix.vecMulVec_apply, hij, mul_comm]
  have hHu : H.mulVec u = 0 := by
    ext i
    simp only [H, sub_mulVec, smul_mulVec, hGu, mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    have hsum : ∑ j : Fin k, g0 i * g0 j * u j = g0 i * μ := by
      simp only [μ, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmul_sub : ∑ j : Fin k, (G' - μ⁻¹ • Matrix.vecMulVec g0 g0) i j * u j =
        G'.mulVec u i - μ⁻¹ * (∑ j : Fin k, g0 i * g0 j * u j) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum, mulVec, dotProduct]
    change ∑ j : Fin k, (G' - μ⁻¹ • Matrix.vecMulVec g0 g0) i j * u j = 0
    rw [hmul_sub, hGu, hsum]
    field_simp
    ring
  have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker H.mulVecLin) := by
    have hne : LinearMap.ker H.mulVecLin ≠ ⊥ := by
      intro hbot
      have : u ∈ LinearMap.ker H.mulVecLin := by simpa [LinearMap.mem_ker] using hHu
      rw [hbot, Submodule.mem_bot] at this
      exact hu_ne this
    exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
  have hrank_H : Module.finrank ℂ (LinearMap.range H.mulVecLin) ≤ n - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    omega
  obtain ⟨W, hW⟩ := symm_factor_complex k (n - 2) H hH_symm hrank_H
  let c : Fin k → ℂ := (2⁻¹ : ℂ) • g0
  let d : Fin k → ℂ := μ⁻¹ • c
  let v : Fin (k + 1) → Fin n → ℂ :=
    Fin.cons
      (fun a => if a.val = 0 then 1 else if a.val = 1 then Complex.I else 0)
      (fun j a =>
        if ha0 : a.val = 0 then c j + d j
        else if ha1 : a.val = 1 then -Complex.I * c j + Complex.I * d j
        else W ⟨a.val - 2, by have := a.isLt; omega⟩ j)
  have hsplit : ∀ (f : Fin n → ℂ),
      ∑ a : Fin n, f a = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ b : Fin (n - 2), f ⟨b.val + 2, by have := b.isLt; omega⟩ := by
    intro f
    let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
      (finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n)))
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, e, Equiv.trans_apply, finCongr_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    have h0 : Fin.cast (by omega : 2 + (n - 2) = n) (Fin.castAdd (n - 2) (0 : Fin 2)) =
        ⟨0, by omega⟩ := by ext; simp
    have h1 : Fin.cast (by omega : 2 + (n - 2) = n) (Fin.castAdd (n - 2) (1 : Fin 2)) =
        ⟨1, by omega⟩ := by ext; simp
    have hb : ∀ b : Fin (n - 2),
        Fin.cast (by omega : 2 + (n - 2) = n) (Fin.natAdd 2 b) =
        ⟨b.val + 2, by have := b.isLt; omega⟩ := by
      intro b; ext; simp [add_comm]
    rw [h0, h1]
    simp_rw [hb]
  refine ⟨v, ?_, ?_, ?_⟩
  · simp only [dotProduct, hsplit]
    simp [v, Complex.I_mul_I]
  · intro j
    simp only [dotProduct, hsplit]
    simp only [v, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, show ∀ b : Fin (n - 2), b.val + 2 ≠ 0 by omega,
      show ∀ b : Fin (n - 2), b.val + 2 ≠ 1 by omega, zero_mul, Finset.sum_const_zero, add_zero]
    have hI : Complex.I * (-Complex.I * c j + Complex.I * d j) = c j - d j := by
      calc Complex.I * (-Complex.I * c j + Complex.I * d j)
          = -(Complex.I * Complex.I) * c j + (Complex.I * Complex.I) * d j := by ring
        _ = c j - d j := by rw [Complex.I_mul_I]; ring
    simp only [↓reduceDIte, one_mul]
    rw [hI]
    dsimp only [c, d, Pi.smul_apply, smul_eq_mul]
    ring
  · intro i j
    simp only [dotProduct, hsplit]
    simp only [v, Fin.cons_succ, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, show ∀ b : Fin (n - 2), b.val + 2 ≠ 0 by omega,
      show ∀ b : Fin (n - 2), b.val + 2 ≠ 1 by omega,
      show ∀ b : Fin (n - 2), b.val + 2 - 2 = b.val by omega]
    have hpair : (c i + d i) * (c j + d j) +
        (-Complex.I * c i + Complex.I * d i) * (-Complex.I * c j + Complex.I * d j) =
        μ⁻¹ * g0 i * g0 j := by
      have hI2 : (-Complex.I * c i + Complex.I * d i) * (-Complex.I * c j + Complex.I * d j) =
          -(c i - d i) * (c j - d j) := by
        calc (-Complex.I * c i + Complex.I * d i) * (-Complex.I * c j + Complex.I * d j)
            = (Complex.I * Complex.I) * (c i - d i) * (c j - d j) := by ring
          _ = -(c i - d i) * (c j - d j) := by rw [Complex.I_mul_I]; ring
      rw [hI2]
      dsimp only [c, d, Pi.smul_apply, smul_eq_mul]
      ring
    have hWsum : ∑ b : Fin (n - 2), W b i * W b j = H i j := by
      have := congrFun (congrFun hW i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    simp only [↓reduceDIte]
    rw [hpair, hWsum]
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring

private lemma X_dvd_sub_zero_eval {σ : Type*} [DecidableEq σ] (s0 : σ)
    (Q : MvPolynomial σ ℝ) :
    X s0 ∣ Q - eval₂ MvPolynomial.C (fun s => if s = s0 then 0 else X s) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [eval₂_add, show p + q - (eval₂ _ _ p + eval₂ _ _ q) = (p - eval₂ _ _ p) + (q - eval₂ _ _ q)
      by ring]
    exact dvd_add hp hq
  | mul_X p s hp =>
    rw [eval₂_mul, eval₂_X]
    by_cases hs : s = s0
    · subst hs
      simp only [↓reduceIte, mul_zero, sub_zero]
      exact dvd_mul_left (X s) p
    · simp only [hs, ↓reduceIte]
      rw [show p * X s - eval₂ _ _ p * X s = (p - eval₂ _ _ p) * X s by ring]
      exact dvd_mul_of_dvd_left hp (X s)

private lemma cancel_gram00 {n m : ℕ} (hmn : m ≤ n) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (f : MvPolynomial (Fin m × Fin n) ℝ) :
    ∀ (M : ℕ) (Q : MvPolynomial (Sym2 (Fin m)) ℝ),
      symEval m n (X s((⟨0, by omega⟩ : Fin m), ⟨0, by omega⟩) ^ M) * f = symEval m n Q →
      ∃ Q₀ : MvPolynomial (Sym2 (Fin m)) ℝ, f = symEval m n Q₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hk : 1 ≤ k := by omega
  intro M
  induction M with
  | zero =>
    intro Q hQ
    exact ⟨Q, by simpa using hQ⟩
  | succ M ih =>
    intro Q hQ
    let s0 : Sym2 (Fin (k + 1)) := s(0, 0)
    let R : MvPolynomial (Sym2 (Fin (k + 1))) ℝ :=
      eval₂ MvPolynomial.C (fun s => if s = s0 then 0 else X s) Q
    have hdvd : X s0 ∣ Q - R := X_dvd_sub_zero_eval s0 Q
    have hR_zero : R = 0 := by
      -- Build detG and quadG in MvPolynomial (Sym2 (Fin (k + 1))) ℝ
      let Gmat : Matrix (Fin k) (Fin k) (MvPolynomial (Sym2 (Fin (k + 1))) ℝ) :=
        Matrix.of fun i j => X s(i.succ, j.succ)
      let g0vec : Fin k → MvPolynomial (Sym2 (Fin (k + 1))) ℝ :=
        fun j => X s(0, j.succ)
      let detG : MvPolynomial (Sym2 (Fin (k + 1))) ℝ := Gmat.det
      let quadG : MvPolynomial (Sym2 (Fin (k + 1))) ℝ :=
        dotProduct g0vec (Gmat.adjugate.mulVec g0vec)
      have hvanish : ∀ φ : Sym2 (Fin (k + 1)) → ℂ,
          eval₂ (algebraMap ℝ ℂ) φ (R * detG * quadG) = 0 := by
        intro φ
        change (eval₂Hom (algebraMap ℝ ℂ) φ) (R * detG * quadG) = 0
        rw [map_mul, map_mul]
        change eval₂ (algebraMap ℝ ℂ) φ R * eval₂ (algebraMap ℝ ℂ) φ detG *
          eval₂ (algebraMap ℝ ℂ) φ quadG = 0
        by_cases h1 : eval₂ (algebraMap ℝ ℂ) φ detG = 0
        · simp [h1]
        by_cases h2 : eval₂ (algebraMap ℝ ℂ) φ quadG = 0
        · simp [h2]
        have hG'_symm : (Matrix.of fun i j : Fin k => φ s(i.succ, j.succ)).IsSymm := by
          ext i j
          simp [Matrix.transpose_apply, Sym2.eq_swap]
        let G' : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => φ s(i.succ, j.succ)
        let g0 : Fin k → ℂ := fun j => φ s(0, j.succ)
        have hmap_det : eval₂ (algebraMap ℝ ℂ) φ detG = G'.det := by
          have h := RingHom.map_det (eval₂Hom (algebraMap ℝ ℂ) φ) Gmat
          have hmat : (eval₂Hom (algebraMap ℝ ℂ) φ).mapMatrix Gmat = G' := by
            ext i j; simp [G', Gmat, RingHom.mapMatrix_apply, Matrix.map_apply]
          rw [hmat] at h
          exact h
        have hmap_quad : eval₂ (algebraMap ℝ ℂ) φ quadG =
            dotProduct g0 (G'.adjugate.mulVec g0) := by
          have hadj : (eval₂Hom (algebraMap ℝ ℂ) φ).mapMatrix Gmat.adjugate = G'.adjugate := by
            have h := RingHom.map_adjugate (eval₂Hom (algebraMap ℝ ℂ) φ) Gmat
            have hmat : (eval₂Hom (algebraMap ℝ ℂ) φ).mapMatrix Gmat = G' := by
              ext i j; simp [G', Gmat, RingHom.mapMatrix_apply, Matrix.map_apply]
            change ((eval₂Hom (algebraMap ℝ ℂ) φ).mapMatrix Gmat.adjugate) = G'.adjugate
            rw [← hmat]
            exact h
          change (eval₂Hom (algebraMap ℝ ℂ) φ) (∑ i, g0vec i * ∑ j, Gmat.adjugate i j * g0vec j) =
            ∑ i, g0 i * ∑ j, G'.adjugate i j * g0 j
          simp only [map_sum, map_mul, eval₂Hom_X', g0vec, g0]
          refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          have := congrFun (congrFun hadj i) j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
          rw [this]
        have hdet_ne : G'.det ≠ 0 := by rwa [← hmap_det]
        have hquad_ne : dotProduct g0 (G'.adjugate.mulVec g0) ≠ 0 := by rwa [← hmap_quad]
        obtain ⟨v, hv0, hv0j, hvij⟩ :=
          exists_complex_gram_zero hmn hn hk G' hG'_symm hdet_ne g0 hquad_ne
        let ψ : Sym2 (Fin (k + 1)) → ℂ := fun s => if s = s0 then 0 else φ s
        have hR_eq : eval₂ (algebraMap ℝ ℂ) φ R = eval₂ (algebraMap ℝ ℂ) ψ Q := by
          dsimp only [R]
          have hgen : ∀ P : MvPolynomial (Sym2 (Fin (k + 1))) ℝ,
              eval₂ (algebraMap ℝ ℂ) φ (eval₂ MvPolynomial.C (fun s => if s = s0 then 0 else X s) P) =
              eval₂ (algebraMap ℝ ℂ) ψ P := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C r => simp
            | add a b ha hb => rw [eval₂_add, eval₂_add, eval₂_add, ha, hb]
            | mul_X a s ha =>
              rw [eval₂_mul, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, ha]
              congr 1; dsimp only [ψ]; split_ifs <;> simp
          exact hgen Q
        have hψ_gram : ∀ s : Sym2 (Fin (k + 1)),
            eval₂ (algebraMap ℝ ℂ) (fun p => v p.1 p.2) (symEval (k + 1) n (X s)) = ψ s := by
          intro s
          induction s using Sym2.ind with
          | _ i j =>
            rw [symEval_X]
            have hg_ev : eval₂ (algebraMap ℝ ℂ) (fun p => v p.1 p.2) (gramPoly (k + 1) n i j) =
                dotProduct (v i) (v j) := by
              simp [gramPoly, dotProduct, eval₂_sum, eval₂_mul, eval₂_X]
            rw [hg_ev]
            dsimp only [ψ]
            refine Fin.cases ?_ ?_ i
            · refine Fin.cases ?_ ?_ j
              · simp only [s0, ↓reduceIte]; exact hv0
              · intro j'
                have hne : s((0 : Fin (k + 1)), j'.succ) ≠ s0 := by
                  simp [s0, Sym2.eq_iff]
                simp only [hne, ↓reduceIte]
                exact hv0j j'
            · intro i'
              refine Fin.cases ?_ ?_ j
              · have hne : s(i'.succ, (0 : Fin (k + 1))) ≠ s0 := by
                  simp [s0, Sym2.eq_iff]
                have hsw : s(i'.succ, (0 : Fin (k + 1))) = s(0, i'.succ) := Sym2.eq_swap
                simp only [hne, ↓reduceIte, hsw]
                exact (dotProduct_comm _ _).trans (hv0j i')
              · intro j'
                have hne : s(i'.succ, j'.succ) ≠ s0 := by
                  simp [s0, Sym2.eq_iff]
                simp only [hne, ↓reduceIte]
                exact hvij i' j'
        have hQ_eval : eval₂ (algebraMap ℝ ℂ) ψ Q =
            eval₂ (algebraMap ℝ ℂ) (fun p => v p.1 p.2) (symEval (k + 1) n Q) := by
          have hgen : ∀ P : MvPolynomial (Sym2 (Fin (k + 1))) ℝ,
              eval₂ (algebraMap ℝ ℂ) ψ P =
              eval₂ (algebraMap ℝ ℂ) (fun p => v p.1 p.2) (symEval (k + 1) n P) := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C r => simp [symEval]
            | add a b ha hb => rw [eval₂_add, map_add, eval₂_add, ha, hb]
            | mul_X a s ha => rw [eval₂_mul, eval₂_X, map_mul, eval₂_mul, ha, hψ_gram]
          exact hgen Q
        have hLHS : eval₂ (algebraMap ℝ ℂ) (fun p => v p.1 p.2)
            (symEval (k + 1) n (X s0 ^ (M + 1)) * f) = 0 := by
          rw [eval₂_mul, map_pow, eval₂_pow, symEval_X]
          have : eval₂ (algebraMap ℝ ℂ) (fun p => v p.1 p.2) (gramPoly (k + 1) n 0 0) = 0 := by
            simpa [gramPoly, dotProduct, eval₂_sum, eval₂_mul, eval₂_X] using hv0
          simp [this]
        have hR0 : eval₂ (algebraMap ℝ ℂ) φ R = 0 := by
          rw [hR_eq, hQ_eval, ← hQ]
          exact hLHS
        simp [hR0]
      have hmap_zero : MvPolynomial.map (algebraMap ℝ ℂ) (R * detG * quadG) = 0 := by
        refine MvPolynomial.funext fun φ => ?_
        rw [map_zero, eval_map]
        exact hvanish φ
      have hprod_zero : R * detG * quadG = 0 :=
        (MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective)
          (by simpa using hmap_zero)
      let φ0f : Fin (k + 1) → Fin (k + 1) → ℝ := fun i j =>
        if i.val = 0 ∧ j.val = 0 then 0
        else if i.val = 0 ∧ j.val = 1 then 1
        else if i.val = 1 ∧ j.val = 0 then 1
        else if i.val = j.val then 1 else 0
      let φ0 : Sym2 (Fin (k + 1)) → ℝ :=
        Sym2.lift ⟨φ0f, fun i j => by
          dsimp only [φ0f]
          by_cases h1 : i.val = 0 ∧ j.val = 0
          · rcases h1 with ⟨hi, hj⟩; simp [hi, hj]
          · by_cases h2 : i.val = 0 ∧ j.val = 1
            · rcases h2 with ⟨hi, hj⟩; simp [hi, hj]
            · by_cases h3 : i.val = 1 ∧ j.val = 0
              · rcases h3 with ⟨hi, hj⟩; simp [hi, hj]
              · have h1' : ¬ (j.val = 0 ∧ i.val = 0) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
                have h2' : ¬ (j.val = 0 ∧ i.val = 1) := fun ⟨a, b⟩ => h3 ⟨b, a⟩
                have h3' : ¬ (j.val = 1 ∧ i.val = 0) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
                simp only [h1, h2, h3, h1', h2', h3', ↓reduceIte, eq_comm]⟩
      have hdetG_ne : detG ≠ 0 := by
        intro h
        have he := congrArg (MvPolynomial.eval φ0) h
        have hmat : (MvPolynomial.eval φ0).mapMatrix Gmat =
            (1 : Matrix (Fin k) (Fin k) ℝ) := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Gmat, Matrix.of_apply,
            eval_X, φ0, Sym2.lift_mk, φ0f, Fin.val_succ, Nat.succ_ne_zero, false_and, and_false,
            ↓reduceIte, Matrix.one_apply, Fin.ext_iff, Nat.succ_inj]
        have hmd := RingHom.map_det (MvPolynomial.eval φ0) Gmat
        rw [hmat, Matrix.det_one] at hmd
        change (MvPolynomial.eval φ0) detG = 1 at hmd
        rw [he] at hmd
        norm_num at hmd
      have hquadG_ne : quadG ≠ 0 := by
        intro h
        have he := congrArg (MvPolynomial.eval φ0) h
        have hmat : (MvPolynomial.eval φ0).mapMatrix Gmat =
            (1 : Matrix (Fin k) (Fin k) ℝ) := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Gmat, Matrix.of_apply,
            eval_X, φ0, Sym2.lift_mk, φ0f, Fin.val_succ, Nat.succ_ne_zero, false_and, and_false,
            ↓reduceIte, Matrix.one_apply, Fin.ext_iff, Nat.succ_inj]
        have hadj : (MvPolynomial.eval φ0).mapMatrix Gmat.adjugate = 1 := by
          have := RingHom.map_adjugate (MvPolynomial.eval φ0) Gmat
          rw [hmat, Matrix.adjugate_one] at this
          exact this
        have h1 : MvPolynomial.eval φ0 quadG = 1 := by
          change (MvPolynomial.eval φ0) (∑ i, g0vec i * ∑ j, Gmat.adjugate i j * g0vec j) = 1
          simp only [map_sum, map_mul, eval_X, g0vec]
          have hgi : ∀ i : Fin k, φ0 s(0, i.succ) = if i = ⟨0, hk⟩ then 1 else 0 := by
            intro i
            have h1 : (0 : Fin (k + 1)).val = 0 := rfl
            have h2 : i.succ.val = i.val + 1 := rfl
            have hne00 : ¬ ((0 : Fin (k + 1)).val = 0 ∧ i.succ.val = 0) := by omega
            have hne10 : ¬ ((0 : Fin (k + 1)).val = 1 ∧ i.succ.val = 0) := by omega
            have hne_eq : (0 : Fin (k + 1)).val ≠ i.succ.val := by omega
            simp only [φ0, Sym2.lift_mk, φ0f, hne00, hne10, hne_eq, ↓reduceIte, h1, true_and, h2]
            by_cases hi : i = ⟨0, hk⟩
            · subst hi; simp
            · have hi1 : i.val ≠ 0 := fun h => hi (Fin.ext h)
              simp [hi, hi1]
          simp_rw [hgi]
          have ha_ij : ∀ i j : Fin k,
              MvPolynomial.eval φ0 (Gmat.adjugate i j) = if i = j then 1 else 0 := by
            intro i j
            have hij := congrFun (congrFun hadj i) j
            simpa [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply] using hij
          simp_rw [ha_ij]
          simp
        rw [h1] at he
        norm_num at he
      rcases mul_eq_zero.mp hprod_zero with hRD | hQ0
      · exact (mul_eq_zero.mp hRD).resolve_right hdetG_ne
      · exact absurd hQ0 hquadG_ne
    rw [hR_zero, sub_zero] at hdvd
    obtain ⟨Q₁, hQ₁⟩ := hdvd
    have hcancel : symEval (k + 1) n (X s0 ^ M) * f = symEval (k + 1) n Q₁ := by
      have hg00_ne : gramPoly (k + 1) n 0 0 ≠ 0 := by
        intro h
        have he := congrArg (MvPolynomial.eval (fun p => if p = (0, ⟨0, by omega⟩) then (1 : ℝ) else 0)) h
        simp only [gramPoly, map_sum, map_mul, eval_X, map_zero, Prod.mk.injEq, true_and,
          mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at he
        norm_num at he
      have hmul : gramPoly (k + 1) n 0 0 * (symEval (k + 1) n (X s0 ^ M) * f) =
          gramPoly (k + 1) n 0 0 * symEval (k + 1) n Q₁ := by
        calc gramPoly (k + 1) n 0 0 * (symEval (k + 1) n (X s0 ^ M) * f)
            = symEval (k + 1) n (X s0 ^ (M + 1)) * f := by
                rw [pow_succ', map_mul, symEval_X, mul_assoc]
          _ = symEval (k + 1) n Q := hQ
          _ = symEval (k + 1) n (X s0 * Q₁) := by rw [hQ₁]
          _ = gramPoly (k + 1) n 0 0 * symEval (k + 1) n Q₁ := by rw [map_mul, symEval_X]
      exact mul_left_cancel₀ hg00_ne hmul
    exact ih Q₁ hcancel

/-! ### Part 3: Base case m ≤ n via Householder + induction on n -/

private lemma householder_to_e0 {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose * A = 1 ∧
      A.mulVec v = Real.sqrt (dotProduct v v) • Pi.single ⟨0, hn⟩ 1 := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  set t : ℝ := Real.sqrt (dotProduct v v)
  have hvv_pos : 0 < dotProduct v v := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j)) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  have ht_sq : t ^ 2 = dotProduct v v := Real.sq_sqrt hvv_pos.le
  let u : Fin n → ℝ := v - t • e0
  by_cases hu : u = 0
  · refine ⟨1, by simp, ?_⟩
    have : v = t • e0 := sub_eq_zero.mp hu
    simpa [one_mulVec] using this
  · have huu_pos : 0 < dotProduct u u := by
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j)) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    set c : ℝ := 2 / dotProduct u u
    let H : Matrix (Fin n) (Fin n) ℝ := 1 - c • Matrix.vecMulVec u u
    have hH_symm : H.transpose = H := by
      ext i j
      simp [H, Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
    have hvv_sq : (Matrix.vecMulVec u u) * (Matrix.vecMulVec u u) =
        dotProduct u u • Matrix.vecMulVec u u := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hH_orth : H.transpose * H = 1 := by
      rw [hH_symm]
      dsimp only [H]
      have hc : c ^ 2 * dotProduct u u = 2 * c := by
        dsimp only [c]; field_simp
      calc (1 - c • Matrix.vecMulVec u u) * (1 - c • Matrix.vecMulVec u u)
          = 1 - (2 * c) • Matrix.vecMulVec u u +
              (c ^ 2) • (Matrix.vecMulVec u u * Matrix.vecMulVec u u) := by
              rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one,
                smul_mul_smul_comm, two_mul, add_smul, ← sq]
              rw [one_mul]; abel
        _ = 1 - (2 * c) • Matrix.vecMulVec u u +
              (c ^ 2 * dotProduct u u) • Matrix.vecMulVec u u := by
              rw [hvv_sq, smul_smul]
        _ = 1 := by rw [hc]; abel
    have hH_v : H.mulVec v = t • e0 := by
      have huv : c * dotProduct u v = 1 := by
        have hdot : dotProduct u u = 2 * dotProduct u v := by
          have he0 : dotProduct e0 e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
          have h1 : dotProduct u u = dotProduct v v - 2 * t * dotProduct e0 v + t ^ 2 := by
            simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, he0, dotProduct_comm v e0]
            ring
          have h2 : dotProduct u v = dotProduct v v - t * dotProduct e0 v := by
            simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
          rw [h1, h2, ht_sq]; ring
        dsimp only [c]
        rw [hdot]
        have : dotProduct u v ≠ 0 := by intro h; linarith
        field_simp
      have hvv_mulVec : (Matrix.vecMulVec u u).mulVec v = dotProduct u v • u := by
        ext i
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp only [H, sub_mulVec, one_mulVec, smul_mulVec, hvv_mulVec, smul_smul, huv, one_smul]
      simp [u]
    exact ⟨H, hH_orth, hH_v⟩

private lemma even_poly_eq_comp_sq (P : Polynomial ℝ)
    (heven : ∀ t : ℝ, P.eval (-t) = P.eval t) :
    ∃ Q : Polynomial ℝ, ∀ t : ℝ, P.eval t = Q.eval (t ^ 2) := by
  have hPe : P.comp (-Polynomial.X) = P := by
    refine Polynomial.funext fun t => ?_
    simp [heven t]
  have hodd : ∀ k : ℕ, Odd k → P.coeff k = 0 := by
    intro k hk
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) hPe
    have hcomp_coeff : (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow, Polynomial.sum_comp]
      rw [Polynomial.finset_sum_coeff]
      simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hkP : k ∈ P.support
      · rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd hkP h
      · rw [Finset.sum_eq_zero (fun j hj => by
          have : j ≠ k := fun h => hkP (h ▸ hj)
          simp [this.symm])]
        have : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hkP
        simp [this]
    rw [hcomp_coeff, hk.neg_one_pow] at hc
    linarith
  let Q : Polynomial ℝ :=
    ∑ k ∈ P.support, Polynomial.C (P.coeff k) * Polynomial.X ^ (k / 2)
  refine ⟨Q, fun t => ?_⟩
  rw [Polynomial.eval_eq_sum]
  simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases he : Even k
  · rw [show 2 * (k / 2) = k from by obtain ⟨j, rfl⟩ := he; omega]
  · have := hodd k (Nat.not_even_iff_odd.mp he)
    simp [this]

private lemma orth_inv_of_le (n : ℕ) :
    ∀ (m : ℕ), m ≤ n → ∀ f : MvPolynomial (Fin m × Fin n) ℝ,
      IsOrthInvariant m n f → ∃ Q : MvPolynomial (Sym2 (Fin m)) ℝ, f = symEval m n Q := by
  induction n with
  | zero =>
    intro m hm f _
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    refine ⟨C (eval 0 f), ?_⟩
    refine MvPolynomial.funext fun v => ?_
    have hv : v = 0 := funext fun p => p.1.elim0
    subst hv
    simp [symEval]
  | succ n ih =>
    intro m hm f hf
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨C (eval 0 f), ?_⟩
      refine MvPolynomial.funext fun v => ?_
      have hv : v = 0 := funext fun p => p.1.elim0
      subst hv
      simp [symEval]
    by_cases hm1 : m = 1
    · subst hm1
      have hn1 : 1 ≤ n + 1 := by omega
      let P : Polynomial ℝ :=
        MvPolynomial.eval₂ Polynomial.C
          (fun p : Fin 1 × Fin (n + 1) => if p.2.val = 0 then Polynomial.X else 0) f
      have hP_eval : ∀ t : ℝ, P.eval t = eval (fun p => if p.2.val = 0 then t else 0) f := by
        intro t
        have hgen : ∀ g : MvPolynomial (Fin 1 × Fin (n + 1)) ℝ,
            Polynomial.eval t
              (MvPolynomial.eval₂ Polynomial.C
                (fun p : Fin 1 × Fin (n + 1) => if p.2.val = 0 then Polynomial.X else 0) g) =
            eval (fun p => if p.2.val = 0 then t else 0) g := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => rw [eval₂_add, Polynomial.eval_add, ha, hb, map_add]
          | mul_X a s ha =>
            rw [eval₂_mul, eval₂_X, Polynomial.eval_mul, ha, map_mul, eval_X]
            congr 1; split_ifs <;> simp
        exact hgen f
      have hP_even : ∀ t : ℝ, P.eval (-t) = P.eval t := by
        intro t
        rw [hP_eval, hP_eval]
        let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := -1
        have hA : A.transpose * A = 1 := by simp [A]
        have h := hf A hA (fun _ a => if a.val = 0 then t else 0)
        convert h using 1
        refine congrArg (fun g => eval g f) (funext fun p => ?_)
        simp only [A, neg_mulVec, one_mulVec, Pi.neg_apply]
        split_ifs <;> ring
      obtain ⟨Q1, hQ1⟩ := even_poly_eq_comp_sq P hP_even
      let Q : MvPolynomial (Sym2 (Fin 1)) ℝ := Q1.aeval (X s(0, 0))
      refine ⟨Q, ?_⟩
      refine MvPolynomial.funext fun v => ?_
      let w : Fin (n + 1) → ℝ := fun a => v (0, a)
      have heval_Q : eval v (symEval 1 (n + 1) Q) = Q1.eval (dotProduct w w) := by
        have hgen : ∀ R : Polynomial ℝ,
            eval v (symEval 1 (n + 1) (R.aeval (X s((0 : Fin 1), 0)))) = R.eval (dotProduct w w) := by
          intro R
          induction R using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial k r =>
            rw [Polynomial.aeval_monomial, map_mul, map_pow, symEval_X, map_mul, map_pow,
              Polynomial.eval_monomial]
            simp [gramPoly, dotProduct, w]
        exact hgen Q1
      rw [heval_Q]
      by_cases hw : w = 0
      · have h0 := hQ1 0
        rw [hP_eval] at h0
        have hv0 : v = fun p => if p.2.val = 0 then (0 : ℝ) else 0 := by
          ext ⟨i, a⟩
          have : i = 0 := Subsingleton.elim _ _
          subst this
          have hwa : w a = 0 := congrFun hw a
          simp [w] at hwa
          simp [hwa]
        have hd0 : dotProduct w w = 0 := by simp [hw]
        rw [hd0, ← show (0 : ℝ) ^ 2 = 0 by norm_num, ← h0, hv0]
      · obtain ⟨A, hA, hAw⟩ := householder_to_e0 hn1 w hw
        have h := hf A hA (fun _ => w)
        have h1 : eval (fun p => (A.mulVec w) p.2) f =
            eval (fun p => if p.2.val = 0 then Real.sqrt (dotProduct w w) else 0) f := by
          refine congrArg (fun g => eval g f) (funext fun ⟨i, a⟩ => ?_)
          rw [hAw, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases ha0 : a.val = 0
          · have : a = ⟨0, hn1⟩ := Fin.ext ha0
            rw [if_pos this, if_pos ha0, mul_one]
          · have : a ≠ ⟨0, hn1⟩ := fun heq => ha0 (congrArg Fin.val heq)
            rw [if_neg this, if_neg ha0, mul_zero]
        have h2 : eval (fun p => w p.2) f = eval v f := by
          refine congrArg (fun g => eval g f) (funext fun ⟨i, a⟩ => ?_)
          fin_cases i; rfl
        have hww_nn : 0 ≤ dotProduct w w :=
          Finset.sum_nonneg fun a _ => mul_self_nonneg (w a)
        rw [← h2, ← h, h1, ← hP_eval, hQ1, Real.sq_sqrt hww_nn]
    -- Now n + 1 ≥ 2 and 2 ≤ m ≤ n + 1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hn2 : 2 ≤ n + 1 := by omega
    have hm2 : 2 ≤ m' + 1 := by omega
    have hmn' : m' ≤ n := by omega
    -- Substitute v_0 = (T, 0), v_{j+1} = (S_j, W_j)
    let φ : Fin (m' + 1) × Fin (n + 1) →
        MvPolynomial (Fin (m' + 1)) (MvPolynomial (Fin m' × Fin n) ℝ) :=
      fun p =>
        Fin.cases
          (Fin.cases (X 0) (fun _ => 0) p.2)
          (fun j => Fin.cases (X j.succ) (fun a => C (X (j, a))) p.2)
          p.1
    let P : MvPolynomial (Fin (m' + 1)) (MvPolynomial (Fin m' × Fin n) ℝ) :=
      MvPolynomial.eval₂ (C.comp C) φ f
    have hstep : ∀ (s : Fin (m' + 1) → ℝ) (u : Fin m' → Fin n → ℝ),
        eval s (MvPolynomial.map (eval (fun p => u p.1 p.2)) P) =
        eval (fun p =>
          Fin.cases
            (Fin.cases (s 0) (fun _ => 0) p.2)
            (fun j => Fin.cases (s j.succ) (fun a => u j a) p.2) p.1) f := by
      intro s u
      have hgen : ∀ g : MvPolynomial (Fin (m' + 1) × Fin (n + 1)) ℝ,
          eval s (MvPolynomial.map (eval (fun p => u p.1 p.2)) (eval₂ (C.comp C) φ g)) =
          eval (fun p =>
            Fin.cases
              (Fin.cases (s 0) (fun _ => 0) p.2)
              (fun j => Fin.cases (s j.succ) (fun a => u j a) p.2) p.1) g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C r => simp
        | add a b ha hb => simp [eval₂_add, map_add, ha, hb]
        | mul_X a p ha =>
          rw [eval₂_mul, eval₂_X, map_mul, map_mul, ha, map_mul, eval_X]
          congr 1
          rcases p with ⟨i, b⟩
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ b <;> simp [φ]
          · intro j
            refine Fin.cases ?_ ?_ b <;> simp [φ]
      exact hgen f
    -- Each coefficient P.coeff α is O_n(ℝ)-invariant
    have hcoeff_inv : ∀ α : Fin (m' + 1) →₀ ℕ, IsOrthInvariant m' n (P.coeff α) := by
      intro α B hB w
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun a b =>
          Fin.cases
            (Fin.cases (1 : ℝ) (fun _ => 0) b)
            (fun a' => Fin.cases 0 (fun b' => B a' b') b)
            a
      have hA : A.transpose * A = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, A, Matrix.of_apply,
          Matrix.one_apply]
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · simp
          · intro b'; simp [Ne.symm (Fin.succ_ne_zero b')]
        · intro a'
          refine Fin.cases ?_ ?_ b
          · simp [Fin.succ_ne_zero a']
          · intro b'
            have := congrFun (congrFun hB a') b'
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
      let P1 : MvPolynomial (Fin (m' + 1)) ℝ :=
        MvPolynomial.map (eval (fun p => (B.mulVec (w p.1)) p.2)) P
      let P2 : MvPolynomial (Fin (m' + 1)) ℝ :=
        MvPolynomial.map (eval (fun p => w p.1 p.2)) P
      have hP_eq : P1 = P2 := by
        refine MvPolynomial.funext fun s => ?_
        dsimp only [P1, P2]
        rw [hstep s (fun i a => (B.mulVec (w i)) a), hstep s w]
        let v0 : Fin (m' + 1) → Fin (n + 1) → ℝ :=
          Fin.cases (Fin.cases (s 0) (fun _ => 0)) (fun j => Fin.cases (s j.succ) (fun a => w j a))
        have h := hf A hA v0
        have heq_fn : (fun p : Fin (m' + 1) × Fin (n + 1) =>
            Fin.cases (Fin.cases (s 0) (fun _ => 0) p.2)
              (fun j => Fin.cases (s j.succ) (fun a => (B.mulVec (w j)) a) p.2) p.1) =
            (fun p : Fin (m' + 1) × Fin (n + 1) => (A.mulVec (v0 p.1)) p.2) := by
          funext ⟨i, b⟩
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ b <;> simp [A, v0, mulVec, dotProduct, Fin.sum_univ_succ]
          · intro j
            refine Fin.cases ?_ ?_ b <;> simp [A, v0, mulVec, dotProduct, Fin.sum_univ_succ]
        rw [heq_fn, h]
        refine congrArg (fun g => eval g f) (funext fun ⟨i, b⟩ => ?_)
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases rfl (fun _ => rfl) b
        · intro j; refine Fin.cases rfl (fun _ => rfl) b
      have hca := congrArg (MvPolynomial.coeff α) hP_eq
      dsimp only [P1, P2] at hca
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hca
      exact hca
    -- Apply IH to each coefficient
    choose qα hqα using fun α => ih m' hmn' (P.coeff α) (hcoeff_inv α)
    -- Parity: odd total degree in s vanishes
    have hcoeff_odd : ∀ α : Fin (m' + 1) →₀ ℕ, Odd (α.sum fun _ c => c) → P.coeff α = 0 := by
      intro α hodd
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun a b =>
          Fin.cases
            (Fin.cases (-1 : ℝ) (fun _ => 0) b)
            (fun a' => Fin.cases 0 (fun b' => if a' = b' then 1 else 0) b)
            a
      have hA : A.transpose * A = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, A, Matrix.of_apply,
          Matrix.one_apply]
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · simp
          · intro b'; simp [Ne.symm (Fin.succ_ne_zero b')]
        · intro a'
          refine Fin.cases ?_ ?_ b
          · simp [Fin.succ_ne_zero a']
          · intro b'; simp [Fin.succ_inj, eq_comm]
      refine MvPolynomial.funext fun w => ?_
      rw [map_zero]
      let wu : Fin m' → Fin n → ℝ := fun j a => w (j, a)
      have hneg : ∀ s : Fin (m' + 1) → ℝ,
          eval (-s) (MvPolynomial.map (eval w) P) =
          eval s (MvPolynomial.map (eval w) P) := by
        intro s
        change eval (-s) (MvPolynomial.map (eval (fun p => wu p.1 p.2)) P) =
          eval s (MvPolynomial.map (eval (fun p => wu p.1 p.2)) P)
        rw [hstep, hstep]
        let v0 : Fin (m' + 1) → Fin (n + 1) → ℝ :=
          Fin.cases (Fin.cases (s 0) (fun _ => 0)) (fun j => Fin.cases (s j.succ) (fun a => wu j a))
        have h := hf A hA v0
        have heq_fn : (fun p : Fin (m' + 1) × Fin (n + 1) =>
            Fin.cases (Fin.cases ((-s) 0) (fun _ => 0) p.2)
              (fun j => Fin.cases ((-s) j.succ) (fun a => wu j a) p.2) p.1) =
            (fun p : Fin (m' + 1) × Fin (n + 1) => (A.mulVec (v0 p.1)) p.2) := by
          funext ⟨i, b⟩
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ b <;> simp [A, v0, mulVec, dotProduct, Fin.sum_univ_succ]
          · intro j
            refine Fin.cases ?_ ?_ b <;> simp [A, v0, mulVec, dotProduct, Fin.sum_univ_succ]
        rw [heq_fn, h]
        refine congrArg (fun g => eval g f) (funext fun ⟨i, b⟩ => ?_)
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases rfl (fun _ => rfl) b
        · intro j; refine Fin.cases rfl (fun _ => rfl) b
      have hPneg : MvPolynomial.map (eval w) P =
          MvPolynomial.eval₂ MvPolynomial.C (fun i => -X i)
            (MvPolynomial.map (eval w) P) := by
        refine MvPolynomial.funext fun s => ?_
        have h_ev : ∀ Q : MvPolynomial (Fin (m' + 1)) ℝ,
            eval s (MvPolynomial.eval₂ MvPolynomial.C (fun i => -X i) Q) = eval (-s) Q := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => simp [eval₂_add, ha, hb]
          | mul_X a i ha => simp [eval₂_mul, ha]
        rw [h_ev, hneg s]
      have hcoeff_neg : ∀ Q : MvPolynomial (Fin (m' + 1)) ℝ,
          coeff α (MvPolynomial.eval₂ MvPolynomial.C (fun i => -X i) Q) =
          (-1 : ℝ) ^ (α.sum fun _ c => c) * coeff α Q := by
        intro Q
        have h_eq : MvPolynomial.eval₂ MvPolynomial.C (fun i => -X i) Q =
            ∑ β ∈ Q.support, monomial β ((-1 : ℝ) ^ (β.sum fun _ c => c) * Q.coeff β) := by
          conv_lhs => rw [Q.as_sum, eval₂_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [eval₂_monomial]
          have : β.prod (fun i c => (-X i : MvPolynomial (Fin (m' + 1)) ℝ) ^ c) =
              C ((-1 : ℝ) ^ (β.sum fun _ c => c)) * monomial β 1 := by
            simp only [Finsupp.prod, Finsupp.sum, monomial_eq, map_one, one_mul]
            have hprod : ∏ i ∈ β.support, (-X i : MvPolynomial (Fin (m' + 1)) ℝ) ^ β i =
                ∏ i ∈ β.support, C ((-1 : ℝ) ^ β i) * X i ^ β i := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [show (-X i : MvPolynomial (Fin (m' + 1)) ℝ) = C (-1) * X i by simp,
                mul_pow, map_pow]
            rw [hprod, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
          rw [this, show C (Q.coeff β) * (C ((-1 : ℝ) ^ (β.sum fun _ c => c)) * monomial β 1) =
            C ((-1 : ℝ) ^ (β.sum fun _ c => c) * Q.coeff β) * monomial β 1 by
              rw [map_mul]; ring, C_mul_monomial, mul_one]
        rw [h_eq, coeff_sum]
        by_cases hα : α ∈ Q.support
        · simp [Finset.sum_ite_eq', hα, coeff_monomial]
        · have h0 : Q.coeff α = 0 := Finsupp.notMem_support_iff.mp hα
          simp [h0, coeff_monomial, hα]
      have hc := congrArg (MvPolynomial.coeff α) hPneg
      rw [hcoeff_neg, MvPolynomial.coeff_map, hodd.neg_one_pow] at hc
      change eval w (P.coeff α) = 0
      change eval w (P.coeff α) = -1 * eval w (P.coeff α) at hc
      linarith
    -- Build numerator Q ∈ MvPolynomial (Sym2 (Fin (m' + 1))) ℝ
    let degS (α : Fin (m' + 1) →₀ ℕ) : ℕ := α.sum fun _ c => c
    let degG (β : Sym2 (Fin m') →₀ ℕ) : ℕ := β.sum fun _ c => c
    let M : ℕ := 1 + P.support.sup (fun α => degS α + (qα α).support.sup degG)
    let liftG : Sym2 (Fin m') → MvPolynomial (Sym2 (Fin (m' + 1))) ℝ :=
      Sym2.lift ⟨fun i j =>
        X s(0, 0) * X s(i.succ, j.succ) - X s(0, i.succ) * X s(0, j.succ),
        fun i j => by dsimp only; rw [Sym2.eq_swap (a := i.succ), mul_comm (X s(0, i.succ))]⟩
    let Q : MvPolynomial (Sym2 (Fin (m' + 1))) ℝ :=
      ∑ α ∈ P.support,
        if Even (degS α) then
          (∏ j : Fin m', X s((0 : Fin (m' + 1)), j.succ) ^ (α j.succ)) *
          ∑ β ∈ (qα α).support,
            C ((qα α).coeff β) *
            X s((0 : Fin (m' + 1)), 0) ^ (M + α 0 - degS α / 2 - degG β) *
            ∏ s ∈ β.support, liftG s ^ (β s)
        else 0
    have hpoly_eq : symEval (m' + 1) (n + 1) (X s(0, 0) ^ M) * f = symEval (m' + 1) (n + 1) Q := by
      refine MvPolynomial.funext fun v => ?_
      let v0 : Fin (n + 1) → ℝ := fun a => v (0, a)
      by_cases hv0 : v0 = 0
      · have hg0 : eval v (gramPoly (m' + 1) (n + 1) 0 0) = 0 := by
          have hva : ∀ a, v (0, a) = 0 := congrFun hv0
          simp [gramPoly, hva]
        have hM_ne : M ≠ 0 := by dsimp [M]; omega
        rw [map_mul, map_pow, symEval_X, map_pow, hg0, zero_pow hM_ne, zero_mul]
        -- RHS also vanishes since every exponent of X s(0,0) is ≥ 1
        simp only [Q, map_sum]
        symm
        refine Finset.sum_eq_zero fun α hα => ?_
        split_ifs with hev
        · simp only [map_mul, map_sum]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β hβ => ?_)
          have hexp : 1 ≤ M + α 0 - degS α / 2 - degG β := by
            have hle2 : degS α + degG β ≤ P.support.sup (fun α => degS α + (qα α).support.sup degG) :=
              (Nat.add_le_add_left (Finset.le_sup (f := degG) hβ) _).trans
                (Finset.le_sup (f := fun α => degS α + (qα α).support.sup degG) hα)
            dsimp only [M]; omega
          have hpow0 : eval v (symEval (m' + 1) (n + 1) (X s(0, 0) ^
              (M + α 0 - degS α / 2 - degG β))) = 0 := by
            rw [map_pow, symEval_X, map_pow, hg0, zero_pow (by omega)]
          rw [hpow0]; ring
        · simp
      · obtain ⟨A, hA, hAv0⟩ := householder_to_e0 (by omega : 1 ≤ n + 1) v0 hv0
        set t : ℝ := Real.sqrt (dotProduct v0 v0)
        have hvv_pos : 0 < dotProduct v0 v0 := by
          obtain ⟨a, ha⟩ : ∃ a, v0 a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
          exact Finset.sum_pos' (fun b _ => mul_self_nonneg (v0 b))
            ⟨a, Finset.mem_univ _, mul_self_pos.mpr ha⟩
        have ht_pos : 0 < t := Real.sqrt_pos.mpr hvv_pos
        have ht_sq : t ^ 2 = dotProduct v0 v0 := Real.sq_sqrt hvv_pos.le
        let s : Fin (m' + 1) → ℝ := Fin.cons t (fun j => (A.mulVec (fun a => v (j.succ, a))) 0)
        let w : Fin m' → Fin n → ℝ := fun j a => (A.mulVec (fun b => v (j.succ, b))) a.succ
        have hfv : eval v f = eval s (MvPolynomial.map (eval (fun p => w p.1 p.2)) P) := by
          rw [hstep]
          have h := hf A hA (fun i a => v (i, a))
          rw [← h]
          refine congrArg (fun g => eval g f) (funext fun ⟨i, b⟩ => ?_)
          refine Fin.cases ?_ ?_ i
          · change (A.mulVec v0) b = Fin.cases t (fun _ => 0) b
            rw [hAv0]
            refine Fin.cases ?_ ?_ b <;> simp [Pi.single_apply, Fin.succ_ne_zero]
          · intro j
            refine Fin.cases ?_ ?_ b <;> simp [s, w]
        rw [map_mul, map_pow, symEval_X, hfv]
        have hg00 : eval v (gramPoly (m' + 1) (n + 1) 0 0) = t ^ 2 := by
          rw [ht_sq]; simp [gramPoly, dotProduct, v0]
        have hg0j : ∀ j : Fin m',
            eval v (gramPoly (m' + 1) (n + 1) 0 j.succ) = t * s j.succ := by
          intro j
          have hd := orth_dot A hA v0 (fun a => v (j.succ, a))
          rw [hAv0, smul_dotProduct, smul_eq_mul] at hd
          have h1 : dotProduct (Pi.single ⟨0, by omega⟩ 1) (A.mulVec fun a => v (j.succ, a)) = s j.succ := by
            simp [s, dotProduct, Pi.single_apply]
          rw [h1] at hd
          simpa [gramPoly, dotProduct, v0] using hd.symm
        have hwij : ∀ i j : Fin m',
            dotProduct (w i) (w j) * t ^ 2 =
            eval v (symEval (m' + 1) (n + 1) (liftG s(i, j))) := by
          intro i j
          have hd := orth_dot A hA (fun a => v (i.succ, a)) (fun a => v (j.succ, a))
          simp only [dotProduct, Fin.sum_univ_succ] at hd
          have hgi : eval v (gramPoly (m' + 1) (n + 1) 0 i.succ) = t * s i.succ := hg0j i
          have hgj : eval v (gramPoly (m' + 1) (n + 1) 0 j.succ) = t * s j.succ := hg0j j
          have hgg : eval v (gramPoly (m' + 1) (n + 1) i.succ j.succ) =
              dotProduct (fun a => v (i.succ, a)) (fun a => v (j.succ, a)) := by
            simp [gramPoly, dotProduct]
          simp only [liftG, Sym2.lift_mk, map_sub, map_mul, symEval_X, hg00, hgi, hgj, hgg]
          have hsub : dotProduct (w i) (w j) =
              dotProduct (fun a => v (i.succ, a)) (fun a => v (j.succ, a)) -
              s i.succ * s j.succ := by
            have h1 : dotProduct (w i) (w j) =
                ∑ a : Fin n, (A.mulVec fun b => v (i.succ, b)) a.succ *
                  (A.mulVec fun b => v (j.succ, b)) a.succ := rfl
            have h2 : s i.succ * s j.succ =
                (A.mulVec fun b => v (i.succ, b)) 0 *
                  (A.mulVec fun b => v (j.succ, b)) 0 := rfl
            rw [h1, h2]
            change _ = ∑ a : Fin (n + 1), v (i.succ, a) * v (j.succ, a) - _
            rw [Fin.sum_univ_succ]
            linarith
          rw [hsub]
          ring
        have hRHS : eval v (symEval (m' + 1) (n + 1) Q) =
            t ^ (2 * M) * eval s (MvPolynomial.map (eval (fun p => w p.1 p.2)) P) := by
          conv_rhs => rw [eval_eq']
          simp only [Q, map_sum, Finset.mul_sum]
          have hsup : (MvPolynomial.map (eval (fun p => w p.1 p.2)) P).support ⊆ P.support :=
            MvPolynomial.support_map_subset _ _
          rw [Finset.sum_subset hsup (fun α hα hnot => by
            have hc0 : (MvPolynomial.map (eval (fun p => w p.1 p.2)) P).coeff α = 0 :=
              not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hnot)
            simp [hc0])]
          refine Finset.sum_congr rfl fun α hα => ?_
          by_cases hev : Even (degS α)
          · simp only [hev, ↓reduceIte, map_mul, map_sum, map_pow, map_prod, symEval_X, hg00,
              hg0j, MvPolynomial.coeff_map]
            rw [hqα α]
            have hq_eval : eval (fun p => w p.1 p.2) (symEval m' n (qα α)) =
                ∑ β ∈ (qα α).support, (qα α).coeff β *
                  ∏ st ∈ β.support, (eval v (symEval (m' + 1) (n + 1) (liftG st)) / t ^ 2) ^ (β st) := by
              rw [show eval (fun p => w p.1 p.2) (symEval m' n (qα α)) =
                eval (fun st => Sym2.lift ⟨fun i j => dotProduct (w i) (w j),
                  fun i j => dotProduct_comm _ _⟩ st) (qα α) by
                induction (qα α) using MvPolynomial.induction_on with
                | C r => simp [symEval]
                | add a b ha hb => simp [ha, hb]
                | mul_X a st ha =>
                  simp only [map_mul, ha, eval_X]
                  induction st using Sym2.ind with
                  | _ i j => simp [symEval_X, gramPoly, dotProduct]]
              rw [eval_eq']
              refine Finset.sum_congr rfl fun β _ => congrArg _ ?_
              rw [← Finset.prod_subset (Finset.subset_univ β.support) fun st _ hnot => by
                simp [Finsupp.notMem_support_iff.mp hnot]]
              refine Finset.prod_congr rfl fun st _ => ?_
              induction st using Sym2.ind with
              | _ i j =>
                simp only [Sym2.lift_mk]
                rw [← hwij i j, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht_pos.ne')]
            rw [hq_eval]
            rw [show ∏ i : Fin (m' + 1), s i ^ α i =
              t ^ α 0 * ∏ j : Fin m', s j.succ ^ α j.succ by
                rw [Fin.prod_univ_succ]; simp [s]]
            have hprod_t : ∏ j : Fin m', (t * s j.succ) ^ α j.succ =
                t ^ (degS α - α 0) * ∏ j : Fin m', s j.succ ^ α j.succ := by
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              congr 2
              dsimp only [degS]
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
              omega
            rw [hprod_t]
            simp_rw [div_pow, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β hβ => ?_
            have hpow_prod : ∏ st ∈ β.support, t ^ (2 * β st) = t ^ (2 * degG β) := by
              rw [Finset.prod_pow_eq_pow_sum]
              congr 1
              dsimp only [degG, Finsupp.sum]
              rw [Finset.mul_sum]
            have hdiv_prod :
                ∏ st ∈ β.support, eval v (symEval (m' + 1) (n + 1) (liftG st)) ^ β st / (t ^ 2) ^ β st =
                (∏ st ∈ β.support, eval v (symEval (m' + 1) (n + 1) (liftG st)) ^ β st) / t ^ (2 * degG β) := by
              rw [Finset.prod_div_distrib]
              congr 1
              simp_rw [← pow_mul]
              exact hpow_prod
            rw [hdiv_prod]
            have hexp1 : degS α - α 0 + 2 * (M + α 0 - degS α / 2 - degG β) + 2 * degG β =
                2 * M + α 0 := by
              have hle1 : degS α + degG β ≤ P.support.sup (fun α => degS α + (qα α).support.sup degG) :=
                (Nat.add_le_add_left (Finset.le_sup (f := degG) hβ) _).trans
                  (Finset.le_sup (f := fun α => degS α + (qα α).support.sup degG) hα)
              have hα0_le : α 0 ≤ degS α := by
                dsimp only [degS]
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
                omega
              obtain ⟨h, hh⟩ := hev
              dsimp only [M]
              omega
            have ht_ne : t ≠ 0 := ht_pos.ne'
            have hmul_t :
                t ^ (degS α - α 0) * t ^ (2 * (M + α 0 - degS α / 2 - degG β)) =
                t ^ (2 * M) * t ^ α 0 / t ^ (2 * degG β) := by
              rw [← pow_add, eq_div_iff (pow_ne_zero _ ht_ne), ← pow_add, hexp1, pow_add]
            have hpow_ne : t ^ (2 * degG β) ≠ 0 := pow_ne_zero _ ht_ne
            have hCev : eval v (symEval (m' + 1) (n + 1) (C ((qα α).coeff β))) = (qα α).coeff β := by
              simp [symEval]
            rw [← pow_mul, hCev]
            field_simp [hpow_ne]
            have hpow_eq :
                t ^ (degS α - α 0) * t ^ (2 * (M + α 0 - degS α / 2 - degG β)) * t ^ (2 * degG β) =
                t ^ (2 * M) * t ^ α 0 := by
              rw [← pow_add, ← pow_add, hexp1, pow_add]
            calc ((t ^ (degS α - α 0) * ∏ j : Fin m', s j.succ ^ α j.succ) * (qα α).coeff β *
                    t ^ (2 * (M + α 0 - degS α / 2 - degG β)) *
                    ∏ x ∈ β.support, eval v (symEval (m' + 1) (n + 1) (liftG x)) ^ β x) *
                    t ^ (2 * degG β)
                = (t ^ (degS α - α 0) * t ^ (2 * (M + α 0 - degS α / 2 - degG β)) * t ^ (2 * degG β)) *
                    ((qα α).coeff β * (∏ j : Fin m', s j.succ ^ α j.succ) *
                      ∏ x ∈ β.support, eval v (symEval (m' + 1) (n + 1) (liftG x)) ^ β x) := by ring
              _ = (t ^ (2 * M) * t ^ α 0) *
                    ((qα α).coeff β * (∏ j : Fin m', s j.succ ^ α j.succ) *
                      ∏ x ∈ β.support, eval v (symEval (m' + 1) (n + 1) (liftG x)) ^ β x) := by
                  rw [hpow_eq]
              _ = _ := by ring
          · simp only [hev, ↓reduceIte, map_zero]
            have ho : Odd (degS α) := Nat.not_even_iff_odd.mp hev
            rw [MvPolynomial.coeff_map, hcoeff_odd α ho, map_zero, zero_mul, mul_zero]
        rw [map_pow, hg00, ← pow_mul, hRHS]
    exact cancel_gram00 hm hn2 hm2 f M Q hpoly_eq

/-! ### Part 4: Fischer inner product, polarization, Capelli identity, and main theorem -/

private noncomputable def polOp (m n : ℕ) (i j : Fin m) :
    MvPolynomial (Fin m × Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin m × Fin n) ℝ :=
  ∑ a : Fin n, (LinearMap.mulLeft ℝ (X (i, a))).comp (MvPolynomial.pderiv (j, a)).toLinearMap

private lemma polOp_apply (m n : ℕ) (i j : Fin m) (f : MvPolynomial (Fin m × Fin n) ℝ) :
    polOp m n i j f = ∑ a : Fin n, X (i, a) * pderiv (j, a) f := by
  simp [polOp]

private lemma polOp_C (m n : ℕ) (i j : Fin m) (r : ℝ) : polOp m n i j (C r) = 0 := by
  simp [polOp_apply]

private lemma polOp_X (m n : ℕ) (i j k : Fin m) (b : Fin n) :
    polOp m n i j (X (k, b)) = if j = k then X (i, b) else 0 := by
  simp only [polOp_apply, pderiv_X]
  by_cases hjk : j = k
  · subst hjk
    simp [Pi.single_apply, Prod.mk.injEq]
  · simp [Pi.single_apply, Prod.mk.injEq, hjk]

private lemma polOp_mul (m n : ℕ) (i j : Fin m) (f g : MvPolynomial (Fin m × Fin n) ℝ) :
    polOp m n i j (f * g) = polOp m n i j f * g + f * polOp m n i j g := by
  simp only [polOp_apply, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_congr rfl fun a _ => by ring

private lemma polOp_gramPoly (m n : ℕ) (i j k l : Fin m) :
    polOp m n i j (gramPoly m n k l) =
      (if j = k then gramPoly m n i l else 0) + (if j = l then gramPoly m n k i else 0) := by
  simp only [gramPoly, map_sum, polOp_mul, polOp_X, Finset.sum_add_distrib]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp [mul_comm]

private lemma polOp_mem_adjoin {m n : ℕ} (i j : Fin m) {f : MvPolynomial (Fin m × Fin n) ℝ}
    (hf : f ∈ gramSubalg m n) : polOp m n i j f ∈ gramSubalg m n := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, l, rfl⟩
    rw [polOp_gramPoly]
    refine Subalgebra.add_mem _ ?_ ?_
    · split_ifs
      · exact Algebra.subset_adjoin ⟨i, l, rfl⟩
      · exact Subalgebra.zero_mem _
    · split_ifs
      · exact Algebra.subset_adjoin ⟨k, i, rfl⟩
      · exact Subalgebra.zero_mem _
  | algebraMap r =>
    change polOp m n i j (C r) ∈ gramSubalg m n
    rw [polOp_C]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hxmem hymem hx hy =>
    rw [polOp_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx hymem) (Subalgebra.mul_mem _ hxmem hy)

private lemma polOp_orthInvariant {m n : ℕ} (i j : Fin m) {f : MvPolynomial (Fin m × Fin n) ℝ}
    (hf : IsOrthInvariant m n f) : IsOrthInvariant m n (polOp m n i j f) := by
  intro A hA v
  let gA : MvPolynomial (Fin m × Fin n) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) f
  have hgA_eq : gA = f := by
    refine MvPolynomial.funext fun u => ?_
    let uu : Fin m → Fin n → ℝ := fun i b => u (i, b)
    have hev : ∀ P : MvPolynomial (Fin m × Fin n) ℝ,
        eval u (eval₂ MvPolynomial.C (fun p : Fin m × Fin n => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) P) =
        eval (fun p : Fin m × Fin n => (A.mulVec (uu p.1)) p.2) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add x y hx hy => rw [eval₂_add, map_add, map_add, hx, hy]
      | mul_X x p hx =>
        rw [eval₂_mul, map_mul, map_mul, eval₂_X, eval_X, hx]
        congr 1
        simp [map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct, uu]
    exact (hev f).trans (hf A hA uu)
  have hchain : ∀ P : MvPolynomial (Fin m × Fin n) ℝ,
      eval (fun p : Fin m × Fin n => v p.1 p.2) (polOp m n i j
        (eval₂ MvPolynomial.C (fun p : Fin m × Fin n => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) P)) =
      eval (fun p : Fin m × Fin n => (A.mulVec (v p.1)) p.2) (polOp m n i j P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp [polOp_C]
    | add x y hx hy => rw [eval₂_add, map_add, map_add, map_add, map_add, hx, hy]
    | mul_X x p hx =>
      have hterm : eval₂ MvPolynomial.C (fun q : Fin m × Fin n => ∑ b : Fin n, C (A q.2 b) * X (q.1, b)) (X p) =
          ∑ b : Fin n, C (A p.2 b) * X (p.1, b) := eval₂_X _ _ _
      have hev_x : ∀ y : MvPolynomial (Fin m × Fin n) ℝ,
          eval (fun q : Fin m × Fin n => v q.1 q.2) (eval₂ MvPolynomial.C
            (fun q : Fin m × Fin n => ∑ b : Fin n, C (A q.2 b) * X (q.1, b)) y) =
          eval (fun q : Fin m × Fin n => (A.mulVec (v q.1)) q.2) y := by
        intro y
        induction y using MvPolynomial.induction_on with
        | C r => simp
        | add a b ha hb => rw [eval₂_add, map_add, map_add, ha, hb]
        | mul_X a q ha =>
          rw [eval₂_mul, map_mul, map_mul, eval₂_X, eval_X, ha]
          congr 1
          simp [map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct]
      rw [eval₂_mul, polOp_mul, map_add, map_mul, map_mul, hx, hev_x x,
        polOp_mul, map_add, map_mul, map_mul]
      congr 1
      · simp only [hterm, map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct]
      · congr 1
        rw [hterm, map_sum]
        simp only [polOp_mul, polOp_C, zero_mul, zero_add, map_sum, map_mul, eval_C, polOp_X]
        have hpx : polOp m n i j (X p) = if j = p.1 then X (i, p.2) else 0 :=
          polOp_X m n i j p.1 p.2
        rw [hpx]
        by_cases hjp : j = p.1
        · subst hjp
          simp only [↓reduceIte, eval_X, map_sum, map_mul, eval_C, mulVec, dotProduct]
        · simp [hjp, map_sum, map_mul, eval_C, eval_X]
  calc eval (fun p : Fin m × Fin n => (A.mulVec (v p.1)) p.2) (polOp m n i j f)
      = eval (fun p : Fin m × Fin n => v p.1 p.2) (polOp m n i j gA) := (hchain f).symm
    _ = eval (fun p : Fin m × Fin n => v p.1 p.2) (polOp m n i j f) := by rw [hgA_eq]

private noncomputable def fischer {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P Q : MvPolynomial σ ℝ) : ℝ :=
  ∑ α ∈ P.support, P.coeff α * Q.coeff α * ∏ s : σ, (Nat.factorial (α s) : ℝ)

private lemma fischer_eq_sum_sup {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P Q : MvPolynomial σ ℝ) (S : Finset (σ →₀ ℕ)) (hP : P.support ⊆ S) :
    fischer P Q = ∑ α ∈ S, P.coeff α * Q.coeff α * ∏ s : σ, (Nat.factorial (α s) : ℝ) :=
  Finset.sum_subset hP fun α _ hnot => by
    have h0 : P.coeff α = 0 := not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hnot)
    simp [h0]

private lemma fischer_symm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P Q : MvPolynomial σ ℝ) : fischer P Q = fischer Q P := by
  classical
  rw [fischer_eq_sum_sup P Q (P.support ∪ Q.support) Finset.subset_union_left,
      fischer_eq_sum_sup Q P (P.support ∪ Q.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun α _ => by ring

private lemma fischer_add_left {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P₁ P₂ Q : MvPolynomial σ ℝ) :
    fischer (P₁ + P₂) Q = fischer P₁ Q + fischer P₂ Q := by
  let S := P₁.support ∪ P₂.support
  rw [fischer_eq_sum_sup (P₁ + P₂) Q S (MvPolynomial.support_add),
      fischer_eq_sum_sup P₁ Q S Finset.subset_union_left,
      fischer_eq_sum_sup P₂ Q S Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_add]; ring

private lemma fischer_sum_left {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    (I : Finset ι) (P : ι → MvPolynomial σ ℝ) (Q : MvPolynomial σ ℝ) :
    fischer (∑ i ∈ I, P i) Q = ∑ i ∈ I, fischer (P i) Q := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [fischer]
  | insert a s ha ih => rw [Finset.sum_insert ha, fischer_add_left, ih, Finset.sum_insert ha]

private lemma fischer_self_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℝ) (h : fischer P P = 0) : P = 0 := by
  by_contra hne
  have hsup : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨α, hα⟩ := hsup
  have hpos : 0 < fischer P P := by
    refine Finset.sum_pos' (fun β _ => ?_) ⟨α, hα, ?_⟩
    · have hfac : 0 ≤ ∏ s : σ, (Nat.factorial (β s) : ℝ) :=
        Finset.prod_nonneg fun s _ => Nat.cast_nonneg _
      nlinarith [mul_self_nonneg (P.coeff β)]
    · have hfac : 0 < ∏ s : σ, (Nat.factorial (α s) : ℝ) :=
        Finset.prod_pos fun s _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hc : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      exact mul_pos (mul_self_pos.mpr hc) hfac
  linarith

private lemma fischer_mulX_pderiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (s0 : σ) (P Q : MvPolynomial σ ℝ) :
    fischer (X s0 * P) Q = fischer P (pderiv s0 Q) := by
  have hmon : ∀ (α : σ →₀ ℕ) (r : ℝ),
      fischer (X s0 * monomial α r) Q = fischer (monomial α r) (pderiv s0 Q) := by
    intro α r
    have hmul : X s0 * monomial α r = monomial (α + Finsupp.single s0 1) r := by
      rw [X, monomial_mul, one_mul, add_comm]
    rw [hmul]
    by_cases hr : r = 0
    · subst hr; simp [fischer]
    · have hsup1 : (monomial (α + Finsupp.single s0 1) r).support = {α + Finsupp.single s0 1} := by
        ext β; simp [MvPolynomial.mem_support_iff, coeff_monomial, hr, eq_comm]
      have hsup2 : (monomial α r).support = {α} := by
        ext β; simp [MvPolynomial.mem_support_iff, coeff_monomial, hr, eq_comm]
      simp only [fischer, hsup1, hsup2, Finset.sum_singleton, coeff_monomial, ↓reduceIte,
        coeff_pderiv]
      have hfac : ∏ s : σ, (Nat.factorial ((α + Finsupp.single s0 1 : σ →₀ ℕ) s) : ℝ) =
          ((α s0 + 1 : ℕ) : ℝ) * ∏ s : σ, (Nat.factorial (α s) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
            ← Finset.mul_prod_erase Finset.univ (fun s => (Nat.factorial (α s) : ℝ))
              (Finset.mem_univ s0)]
        have h1 : (α + Finsupp.single s0 1 : σ →₀ ℕ) s0 = α s0 + 1 := by simp
        have hrest : ∏ s ∈ Finset.univ.erase s0,
            (Nat.factorial ((α + Finsupp.single s0 1 : σ →₀ ℕ) s) : ℝ) =
            ∏ s ∈ Finset.univ.erase s0, (Nat.factorial (α s) : ℝ) :=
          Finset.prod_congr rfl fun s hs => by
            simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hs)]
        rw [h1, hrest, Nat.factorial_succ, Nat.cast_mul]
        ring
      rw [hfac]
      push_cast
      ring
  conv_lhs => rw [P.as_sum, Finset.mul_sum, fischer_sum_left]
  conv_rhs => rw [P.as_sum, fischer_sum_left]
  exact Finset.sum_congr rfl fun α _ => hmon α (P.coeff α)

private lemma fischer_polOp {m n : ℕ} (i j : Fin m)
    (P Q : MvPolynomial (Fin m × Fin n) ℝ) :
    fischer (polOp m n i j P) Q = fischer P (polOp m n j i Q) := by
  simp only [polOp_apply, fischer_sum_left]
  rw [fischer_symm P, fischer_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fischer_mulX_pderiv, fischer_symm, ← fischer_mulX_pderiv, fischer_symm]

private noncomputable def rowDeg {m n : ℕ} (α : (Fin m × Fin n) →₀ ℕ) (i : Fin m) : ℕ :=
  ∑ a : Fin n, α (i, a)

private lemma rowDeg_add {m n : ℕ} (α β : (Fin m × Fin n) →₀ ℕ) :
    rowDeg (α + β) = rowDeg α + rowDeg β := by
  ext i; simp [rowDeg, Finset.sum_add_distrib]

private noncomputable def rowHomogPart {m n : ℕ} (w : Fin m → ℕ)
    (f : MvPolynomial (Fin m × Fin n) ℝ) : MvPolynomial (Fin m × Fin n) ℝ :=
  ∑ α ∈ f.support, if rowDeg α = w then monomial α (f.coeff α) else 0

private lemma coeff_rowHomogPart {m n : ℕ} (w : Fin m → ℕ)
    (f : MvPolynomial (Fin m × Fin n) ℝ) (α : (Fin m × Fin n) →₀ ℕ) :
    (rowHomogPart w f).coeff α = if rowDeg α = w then f.coeff α else 0 := by
  simp only [rowHomogPart, coeff_sum]
  by_cases hα : α ∈ f.support
  · rw [Finset.sum_eq_single α]
    · split_ifs <;> simp [coeff_monomial]
    · intro β _ hne
      split_ifs <;> simp [coeff_monomial, hne]
    · intro h; exact absurd hα h
  · have h0 : f.coeff α = 0 := Finsupp.notMem_support_iff.mp hα
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro β hβ
      have hne : β ≠ α := fun h => hα (h ▸ hβ)
      split_ifs <;> simp [coeff_monomial, hne]

private lemma rowHomogPart_sum_eq {m n : ℕ} (f : MvPolynomial (Fin m × Fin n) ℝ) :
    ∑ w ∈ f.support.image rowDeg, rowHomogPart w f = f := by
  ext α
  rw [coeff_sum]
  simp_rw [coeff_rowHomogPart]
  by_cases hα : α ∈ f.support
  · have hmem : rowDeg α ∈ f.support.image rowDeg := Finset.mem_image_of_mem _ hα
    simp [Finset.sum_ite_eq', hmem]
  · have h0 : f.coeff α = 0 := Finsupp.notMem_support_iff.mp hα
    simp [h0]

private lemma scale_rows_eq {m n : ℕ} (t : Fin m → ℝ)
    (f : MvPolynomial (Fin m × Fin n) ℝ) :
    MvPolynomial.eval₂ MvPolynomial.C (fun p => C (t p.1) * X p) f =
    ∑ α ∈ f.support, monomial α ((∏ i : Fin m, t i ^ rowDeg α i) * f.coeff α) := by
  conv_lhs => rw [f.as_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval₂_monomial]
  have hprod : α.prod (fun p c => (C (t p.1) * X p : MvPolynomial (Fin m × Fin n) ℝ) ^ c) =
      C (∏ i : Fin m, t i ^ rowDeg α i) * monomial α 1 := by
    simp only [Finsupp.prod, monomial_eq, map_one, one_mul]
    have h1 : ∏ p ∈ α.support, (C (t p.1) * X p : MvPolynomial (Fin m × Fin n) ℝ) ^ α p =
        ∏ p ∈ α.support, C (t p.1 ^ α p) * X p ^ α p :=
      Finset.prod_congr rfl fun p _ => by rw [mul_pow, map_pow]
    rw [h1, Finset.prod_mul_distrib, ← map_prod]
    congr 2
    rw [show ∏ p ∈ α.support, t p.1 ^ α p = ∏ p : Fin m × Fin n, t p.1 ^ α p from
      Finset.prod_subset (Finset.subset_univ _) fun p _ hp => by
        simp [Finsupp.notMem_support_iff.mp hp],
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ∏ y : Fin n, t i ^ α (i, y) = t i ^ ∑ y : Fin n, α (i, y)
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, show C (f.coeff α) * (C (∏ i : Fin m, t i ^ rowDeg α i) * monomial α 1) =
    C ((∏ i : Fin m, t i ^ rowDeg α i) * f.coeff α) * monomial α 1 by rw [map_mul]; ring,
    C_mul_monomial, mul_one]

private lemma rowHomogPart_orthInvariant {m n : ℕ} (w : Fin m → ℕ)
    {f : MvPolynomial (Fin m × Fin n) ℝ} (hf : IsOrthInvariant m n f) :
    IsOrthInvariant m n (rowHomogPart w f) := by
  intro A hA v
  let gA : MvPolynomial (Fin m × Fin n) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) f
  have hscale : ∀ t : Fin m → ℝ,
      eval (fun p => t p.1 * v p.1 p.2)
        (MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) f) =
      eval (fun p => t p.1 * v p.1 p.2) f := by
    intro t
    have : ∀ P : MvPolynomial (Fin m × Fin n) ℝ,
        eval (fun p => t p.1 * v p.1 p.2)
          (MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) P) =
        eval (fun p => (A.mulVec (fun b => t p.1 * v p.1 b)) p.2) P := by
      intro P; induction P using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a p ha =>
        have h1 : eval (fun q : Fin m × Fin n => t q.1 * v q.1 q.2)
            (eval₂ MvPolynomial.C (fun q : Fin m × Fin n => ∑ b : Fin n, C (A q.2 b) * X (q.1, b)) (a * X p)) =
            eval (fun q : Fin m × Fin n => (A.mulVec (fun b => t q.1 * v q.1 b)) q.2) (a * X p) := by
          rw [eval₂_mul, map_mul, map_mul, eval₂_X, eval_X, ha]
          congr 1
          simp [map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct]
        exact h1
    exact (this f).trans (hf A hA (fun i b => t i * v i b))
  have hPeq : MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b))
      (rowHomogPart w f) = rowHomogPart w f := by
    have hcoeff_W : ∀ (g : MvPolynomial (Fin m × Fin n) ℝ),
        (MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p)) g).coeff
          (Finsupp.equivFunOnFinite.symm w) = rowHomogPart w g := by
      intro g
      conv_lhs => rw [g.as_sum]
      rw [eval₂_sum, coeff_sum]
      simp only [rowHomogPart]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [eval₂_monomial]
      have hprod : α.prod (fun p c => (X p.1 * C (X p) : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) ℝ)) ^ c) =
          monomial (Finsupp.equivFunOnFinite.symm (rowDeg α)) (monomial α 1) := by
        have h1 : α.prod (fun p c => (X p.1 * C (X p) : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) ℝ)) ^ c) =
            (∏ p ∈ α.support, X p.1 ^ α p) * C (∏ p ∈ α.support, X p ^ α p) := by
          simp only [Finsupp.prod]
          have : ∏ p ∈ α.support, (X p.1 * C (X p) : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) ℝ)) ^ α p =
              ∏ p ∈ α.support, X p.1 ^ α p * C (X p ^ α p) :=
            Finset.prod_congr rfl fun p _ => by rw [mul_pow, map_pow]
          rw [this, Finset.prod_mul_distrib, ← map_prod]
        rw [h1]
        have hX : ∏ p ∈ α.support, (X p.1 : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) ℝ)) ^ α p =
            monomial (Finsupp.equivFunOnFinite.symm (rowDeg α)) 1 := by
          rw [monomial_eq, map_one, one_mul,
            show ∏ p ∈ α.support, (X p.1 : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) ℝ)) ^ α p =
              ∏ p : Fin m × Fin n, X p.1 ^ α p from
              Finset.prod_subset (Finset.subset_univ _) fun p _ hp => by
                simp [Finsupp.notMem_support_iff.mp hp],
            Fintype.prod_prod_type]
          rw [show (Finsupp.equivFunOnFinite.symm (rowDeg α)).prod (fun i c =>
            (X i : MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin n) ℝ)) ^ c) =
            ∏ i : Fin m, X i ^ rowDeg α i by
              simp only [Finsupp.prod]
              exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
                simp [Finsupp.notMem_support_iff.mp hi]]
          exact Finset.prod_congr rfl fun i _ => by
            dsimp only []
            rw [Finset.prod_pow_eq_pow_sum]; rfl
        have hC : (∏ p ∈ α.support, (X p : MvPolynomial (Fin m × Fin n) ℝ) ^ α p) = monomial α 1 := by
          rw [monomial_eq, map_one, one_mul]; rfl
        rw [hX, hC, mul_comm, C_mul_monomial, mul_one]
      rw [hprod, show (C.comp C) (g.coeff α) * monomial (Finsupp.equivFunOnFinite.symm (rowDeg α)) (monomial α 1) =
        monomial (Finsupp.equivFunOnFinite.symm (rowDeg α)) (monomial α (g.coeff α)) by
          simp only [RingHom.comp_apply, C_mul_monomial, C_mul_monomial, mul_one]]
      rw [coeff_monomial]
      by_cases h1 : rowDeg α = w
      · have h1' : Finsupp.equivFunOnFinite.symm (rowDeg α) = Finsupp.equivFunOnFinite.symm w :=
          congrArg Finsupp.equivFunOnFinite.symm h1
        rw [if_pos h1', if_pos h1]
      · have h1' : Finsupp.equivFunOnFinite.symm (rowDeg α) ≠ Finsupp.equivFunOnFinite.symm w :=
          fun heq => h1 (by simpa using congrArg Finsupp.equivFunOnFinite heq)
        rw [if_neg h1', if_neg h1]
    have hmap_W_gen : ∀ g : MvPolynomial (Fin m × Fin n) ℝ,
        MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p))
          (MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) g) =
        MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (∑ b : Fin n, C (A p.2 b) * X (p.1, b))) g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp
      | add a b ha hb => rw [eval₂_add, eval₂_add, eval₂_add, ha, hb]
      | mul_X a p ha =>
        rw [eval₂_mul, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, ha, eval₂_sum]
        congr 1
        simp only [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    have hmap_W : MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p)) gA =
        MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (∑ b : Fin n, C (A p.2 b) * X (p.1, b))) f :=
      hmap_W_gen f
    have hcomp_W : MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (∑ b : Fin n, C (A p.2 b) * X (p.1, b))) f =
        MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p)) f := by
      let lhs := MvPolynomial.eval₂ (C.comp C)
        (fun p => X p.1 * C (∑ b : Fin n, C (A p.2 b) * X (p.1, b))) f
      let rhs := MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p)) f
      ext α β
      have hsub : ∀ u : Fin m → Fin n → ℝ,
          MvPolynomial.map (eval (fun p => u p.1 p.2)) lhs =
          MvPolynomial.map (eval (fun p => u p.1 p.2)) rhs := by
        intro u
        refine MvPolynomial.funext fun t => ?_
        have hl_gen : ∀ g : MvPolynomial (Fin m × Fin n) ℝ,
            eval t (MvPolynomial.map (eval (fun p => u p.1 p.2))
              (MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (∑ b : Fin n, C (A p.2 b) * X (p.1, b))) g)) =
            eval (fun p => (A.mulVec (fun b => t p.1 * u p.1 b)) p.2) g := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => rw [eval₂_add, map_add, map_add, map_add, ha, hb]
          | mul_X a p ha =>
            rw [eval₂_mul, eval₂_X, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
              map_mul, eval_X, eval_C, ha]
            congr 1
            simp only [map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        have hr_gen : ∀ g : MvPolynomial (Fin m × Fin n) ℝ,
            eval t (MvPolynomial.map (eval (fun p => u p.1 p.2))
              (MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p)) g)) =
            eval (fun p => t p.1 * u p.1 p.2) g := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => rw [eval₂_add, map_add, map_add, map_add, ha, hb]
          | mul_X a p ha =>
            rw [eval₂_mul, eval₂_X, map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
              map_mul, eval_X, eval_C, ha, map_mul, eval_X, eval_X]
        rw [hl_gen f, hr_gen f, hf A hA (fun i b => t i * u i b)]
      have hcoeff_eq : ∀ u : Fin m → Fin n → ℝ,
          eval (fun p => u p.1 p.2) (lhs.coeff α) = eval (fun p => u p.1 p.2) (rhs.coeff α) := by
        intro u
        have := congrArg (MvPolynomial.coeff α) (hsub u)
        simpa [MvPolynomial.coeff_map] using this
      exact congrArg (MvPolynomial.coeff β) (MvPolynomial.funext fun u => hcoeff_eq (fun i b => u (i, b)))
    have hrow_gA : rowHomogPart w gA = rowHomogPart w f := by
      rw [← hcoeff_W gA, hmap_W, hcomp_W, hcoeff_W f]
    have hgA_row : MvPolynomial.eval₂ MvPolynomial.C
        (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) (rowHomogPart w f) =
        rowHomogPart w gA := by
      rw [← hcoeff_W f, ← hcoeff_W gA, hmap_W]
      have : ∀ (P : MvPolynomial (Fin m × Fin n) ℝ),
          MvPolynomial.eval₂ MvPolynomial.C (fun p => ∑ b : Fin n, C (A p.2 b) * X (p.1, b))
            ((MvPolynomial.eval₂ (C.comp C) (fun p => X p.1 * C (X p)) P).coeff
              (Finsupp.equivFunOnFinite.symm w)) =
          (MvPolynomial.eval₂ (C.comp C)
            (fun p => X p.1 * C (∑ b : Fin n, C (A p.2 b) * X (p.1, b))) P).coeff
              (Finsupp.equivFunOnFinite.symm w) := by
        intro P
        let φA := MvPolynomial.eval₂Hom MvPolynomial.C
          (fun p : Fin m × Fin n => ∑ b : Fin n, C (A p.2 b) * X (p.1, b))
        change φA _ = _
        rw [← MvPolynomial.coeff_map (f := φA)]
        congr 1
        induction P using MvPolynomial.induction_on with
        | C r => simp [φA]
        | add a b ha hb => rw [eval₂_add, eval₂_add, map_add, ha, hb]
        | mul_X a p ha =>
          rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, map_mul, ha,
            MvPolynomial.map_X, MvPolynomial.map_C]
          congr 2
          simp [φA]
      exact this f
    rw [hgA_row, hrow_gA]
  have hev : ∀ P : MvPolynomial (Fin m × Fin n) ℝ,
      eval (fun p : Fin m × Fin n => v p.1 p.2)
        (MvPolynomial.eval₂ MvPolynomial.C (fun p : Fin m × Fin n => ∑ b : Fin n, C (A p.2 b) * X (p.1, b)) P) =
      eval (fun p : Fin m × Fin n => (A.mulVec (v p.1)) p.2) P := by
    intro P; induction P using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => rw [eval₂_add, map_add, map_add, ha, hb]
    | mul_X a p ha =>
      rw [eval₂_mul, map_mul, map_mul, eval₂_X, eval_X, ha]
      congr 1
      simp [map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct]
  rw [← hev (rowHomogPart w f), hPeq]

private lemma rowHomogPart_mem_adjoin {m n : ℕ} (w : Fin m → ℕ)
    {f : MvPolynomial (Fin m × Fin n) ℝ} (hf : f ∈ gramSubalg m n) :
    rowHomogPart w f ∈ gramSubalg m n := by
  have hmem_all : ∀ g ∈ gramSubalg m n, ∀ u : Fin m → ℕ, rowHomogPart u g ∈ gramSubalg m n := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨i, j, rfl⟩
      intro u
      have hconst : ∀ α ∈ (gramPoly m n i j).support,
          rowDeg α = (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
        intro α hα
        simp only [gramPoly, MvPolynomial.mem_support_iff, coeff_sum] at hα
        obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
        have hα_eq : α = Finsupp.single (i, a) 1 + Finsupp.single (j, a) 1 := by
          have := coeff_monomial α (Finsupp.single (i, a) 1 + Finsupp.single (j, a) 1) (1 : ℝ)
          rw [show X (i, a) * X (j, a) =
            monomial (Finsupp.single (i, a) 1 + Finsupp.single (j, a) 1) (1 : ℝ) by
              simp [X, monomial_mul]] at ha
          rw [coeff_monomial] at ha
          split_ifs at ha with heq
          · exact heq.symm
          · exact absurd rfl ha
        rw [hα_eq, rowDeg_add]
        ext k
        have hsum_single : ∀ r : Fin m,
            ∑ b : Fin n, (Finsupp.single (r, a) 1) (k, b) = if k = r then 1 else 0 := by
          intro r
          by_cases hkr : k = r
          · subst hkr
            rw [if_pos rfl, Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Finsupp.single_eq_of_ne (show (k, b) ≠ (k, a) by simp [hba])]
            · intro ha'; exact absurd (Finset.mem_univ a) ha'
          · rw [if_neg hkr]
            exact Finset.sum_eq_zero fun b _ =>
              Finsupp.single_eq_of_ne (show (k, b) ≠ (r, a) by simp [hkr])
        simp only [Pi.add_apply, rowDeg, hsum_single]
      by_cases hu : u = fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
      · have : rowHomogPart u (gramPoly m n i j) = gramPoly m n i j := by
          ext α; rw [coeff_rowHomogPart]
          by_cases hα : α ∈ (gramPoly m n i j).support
          · rw [hconst α hα, hu]; simp
          · have h0 : (gramPoly m n i j).coeff α = 0 :=
              not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hα)
            simp [h0]
        rw [this]; exact Algebra.subset_adjoin ⟨i, j, rfl⟩
      · have : rowHomogPart u (gramPoly m n i j) = 0 := by
          ext α; rw [coeff_rowHomogPart, coeff_zero]
          by_cases hα : α ∈ (gramPoly m n i j).support
          · rw [hconst α hα, if_neg (Ne.symm hu)]
          · have h0 : (gramPoly m n i j).coeff α = 0 :=
              not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hα)
            simp [h0]
        rw [this]; exact Subalgebra.zero_mem _
    | algebraMap r =>
      intro u
      by_cases hu : u = 0
      · subst hu
        have : rowHomogPart 0 (C r : MvPolynomial (Fin m × Fin n) ℝ) = C r := by
          ext α; rw [coeff_rowHomogPart]
          by_cases hα : α = 0
          · subst hα; have h0 : rowDeg (0 : (Fin m × Fin n) →₀ ℕ) = 0 := by ext i; simp [rowDeg]
            simp [h0]
          · simp [coeff_C, Ne.symm hα]
        change rowHomogPart 0 (C r : MvPolynomial (Fin m × Fin n) ℝ) ∈ gramSubalg m n
        rw [this]; exact Subalgebra.algebraMap_mem _ r
      · have : rowHomogPart u (C r : MvPolynomial (Fin m × Fin n) ℝ) = 0 := by
          ext α; rw [coeff_rowHomogPart, coeff_zero]
          by_cases hα : α = 0
          · subst hα; have h0 : rowDeg (0 : (Fin m × Fin n) →₀ ℕ) = 0 := by ext i; simp [rowDeg]
            simp [h0, Ne.symm hu]
          · simp [coeff_C, Ne.symm hα]
        change rowHomogPart u (C r : MvPolynomial (Fin m × Fin n) ℝ) ∈ gramSubalg m n
        rw [this]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy =>
      intro u
      have : rowHomogPart u (x + y) = rowHomogPart u x + rowHomogPart u y := by
        ext α; simp only [coeff_rowHomogPart, coeff_add]; split_ifs <;> simp
      rw [this]; exact Subalgebra.add_mem _ (hx u) (hy u)
    | mul x y _ _ hx hy =>
      intro u
      have hmul : rowHomogPart u (x * y) =
          ∑ w₁ ∈ x.support.image rowDeg, ∑ w₂ ∈ y.support.image rowDeg,
            if w₁ + w₂ = u then rowHomogPart w₁ x * rowHomogPart w₂ y else 0 := by
        ext α
        rw [coeff_rowHomogPart, coeff_sum]
        have hdecomp : x * y =
            ∑ w₁ ∈ x.support.image rowDeg, ∑ w₂ ∈ y.support.image rowDeg,
              rowHomogPart w₁ x * rowHomogPart w₂ y := by
          conv_lhs => rw [← rowHomogPart_sum_eq x, ← rowHomogPart_sum_eq y]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun w₁ _ => Finset.mul_sum _ _ _
        have hsupp_rh : ∀ (g : MvPolynomial (Fin m × Fin n) ℝ) (w₀ : Fin m → ℕ)
            (β : (Fin m × Fin n) →₀ ℕ), β ∈ (rowHomogPart w₀ g).support → rowDeg β = w₀ := by
          intro g w₀ β hβ
          rw [MvPolynomial.mem_support_iff, coeff_rowHomogPart] at hβ
          split_ifs at hβ with h
          · exact h
          · exact absurd rfl hβ
        have hprod_coeff : ∀ w₁ w₂,
            (rowHomogPart w₁ x * rowHomogPart w₂ y).coeff α =
              if rowDeg α = w₁ + w₂ then (rowHomogPart w₁ x * rowHomogPart w₂ y).coeff α else 0 := by
          intro w₁ w₂
          split_ifs with heq
          · rfl
          · rw [coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            by_contra hnz
            have h1 : ab.1 ∈ (rowHomogPart w₁ x).support :=
              MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
            have h2 : ab.2 ∈ (rowHomogPart w₂ y).support :=
              MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
            apply heq
            rw [← hsum_ab, rowDeg_add, hsupp_rh x w₁ ab.1 h1, hsupp_rh y w₂ ab.2 h2]
        conv_lhs => rw [hdecomp, coeff_sum]
        split_ifs with hu_eq
        · refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [coeff_sum, coeff_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [hprod_coeff w₁ w₂, hu_eq]
          by_cases hw : w₁ + w₂ = u
          · simp [hw]
          · simp [hw, Ne.symm hw]
        · refine (Finset.sum_eq_zero fun w₁ _ => ?_).symm
          rw [coeff_sum]
          refine Finset.sum_eq_zero fun w₂ _ => ?_
          split_ifs with hw
          · rw [hprod_coeff w₁ w₂, hw, if_neg hu_eq]
          · simp
      rw [hmul]
      refine Subalgebra.sum_mem _ fun w₁ _ => Subalgebra.sum_mem _ fun w₂ _ => ?_
      split_ifs
      · exact Subalgebra.mul_mem _ (hx w₁) (hy w₂)
      · exact Subalgebra.zero_mem _
  exact hmem_all f hf w

private lemma fischer_rowHomog_orth {m n : ℕ} (w : Fin m → ℕ)
    (P Q : MvPolynomial (Fin m × Fin n) ℝ) :
    fischer P (rowHomogPart w Q) = fischer (rowHomogPart w P) Q := by
  let S := P.support ∪ Q.support
  rw [fischer_eq_sum_sup P _ S Finset.subset_union_left,
      fischer_eq_sum_sup (rowHomogPart w P) Q S (by
        intro α hα; rw [MvPolynomial.mem_support_iff, coeff_rowHomogPart] at hα
        split_ifs at hα
        · exact Finset.mem_union_left _ (MvPolynomial.mem_support_iff.mpr hα)
        · exact absurd rfl hα)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [coeff_rowHomogPart]
  split_ifs <;> ring

private lemma polOp_rowDeg {m n : ℕ} (i j : Fin m) (w : Fin m → ℕ)
    (h : MvPolynomial (Fin m × Fin n) ℝ) (hh : ∀ α ∈ h.support, rowDeg α = w) :
    ∀ β ∈ (polOp m n i j h).support,
      ∀ k : Fin m, rowDeg β k =
        if i = j then w k
        else if k = i then w i + 1
        else if k = j then w j - 1
        else w k := by
  intro β hβ k
  rw [MvPolynomial.mem_support_iff, polOp_apply, coeff_sum] at hβ
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have h1 : coeff β (X (i, a) * pderiv (j, a) h) =
      if 1 ≤ β (i, a) then
        coeff (β - Finsupp.single (i, a) 1 + Finsupp.single (j, a) 1) h *
        (((β - Finsupp.single (i, a) 1 : (Fin m × Fin n) →₀ ℕ) (j, a) + 1 : ℕ) : ℝ)
      else 0 := by
    by_cases hb : 1 ≤ β (i, a)
    · simp only [hb, ↓reduceIte]
      have hX : coeff β (X (i, a) * pderiv (j, a) h) =
          coeff (β - Finsupp.single (i, a) 1) (pderiv (j, a) h) := by
        rw [mul_comm, X, coeff_mul_monomial', if_pos (Finsupp.single_le_iff.mpr hb), mul_one]
      rw [hX, coeff_pderiv, Nat.cast_add, Nat.cast_one]
    · simp only [hb, ↓reduceIte]
      rw [mul_comm, X, coeff_mul_monomial', if_neg]
      intro hle; apply hb; simpa using hle (i, a)
  rw [h1] at ha
  split_ifs at ha with hb
  · have hmem : β - Finsupp.single (i, a) 1 + Finsupp.single (j, a) 1 ∈ h.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul ha)
    have hdeg := congrFun (hh _ hmem) k
    have hsub_deg : rowDeg (β - Finsupp.single (i, a) 1) k +
        (if k = i then 1 else 0) = rowDeg β k := by
      dsimp only [rowDeg]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
            ← Finset.sum_erase_add _ (fun b => β (k, b)) (Finset.mem_univ a)]
        have hrest : ∑ b ∈ Finset.univ.erase a, ((β - Finsupp.single (k, a) 1 : (Fin m × Fin n) →₀ ℕ) (k, b)) =
            ∑ b ∈ Finset.univ.erase a, β (k, b) :=
          Finset.sum_congr rfl fun b hb => by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (show (k, b) ≠ (k, a) by
              simp [Finset.ne_of_mem_erase hb]), Nat.sub_zero]
        rw [hrest, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [hki, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun b _ => by
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (show (k, b) ≠ (i, a) by simp [hki])]
    have hadd_deg : rowDeg (β - Finsupp.single (i, a) 1 + Finsupp.single (j, a) 1) k =
        rowDeg (β - Finsupp.single (i, a) 1) k + (if k = j then 1 else 0) := by
      rw [rowDeg_add]
      have hsum_single : ∑ b : Fin n, (Finsupp.single (j, a) 1) (k, b) = if k = j then 1 else 0 := by
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl, Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Finsupp.single_eq_of_ne (show (k, b) ≠ (k, a) by simp [hba])]
          · intro ha'; exact absurd (Finset.mem_univ a) ha'
        · rw [if_neg hkj]
          exact Finset.sum_eq_zero fun b _ =>
            Finsupp.single_eq_of_ne (show (k, b) ≠ (j, a) by simp [hkj])
      exact congrArg (rowDeg (β - Finsupp.single (i, a) 1) k + ·) hsum_single
    rw [hadd_deg] at hdeg
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hki : k = i <;> simp_all <;> omega
    · simp only [hij, ↓reduceIte]
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte] at hsub_deg hdeg ⊢
        simp [hij] at hdeg; omega
      · by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte, hki, Ne.symm hij] at hsub_deg hdeg ⊢; omega
        · simp only [hki, hkj, ↓reduceIte] at hsub_deg hdeg ⊢; omega
  · exact absurd rfl ha

private lemma polOp_diag_homog {m n : ℕ} (i : Fin m) (w : Fin m → ℕ)
    (h : MvPolynomial (Fin m × Fin n) ℝ) (hh : ∀ α ∈ h.support, rowDeg α = w) :
    polOp m n i i h = (w i : ℝ) • h := by
  conv_lhs => rw [h.as_sum, map_sum]
  conv_rhs => rw [h.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hmon : ∀ (p : Fin m × Fin n),
      X p * pderiv p (monomial α (h.coeff α)) = (α p : ℝ) • monomial α (h.coeff α) := by
    intro p
    rw [pderiv_monomial, X, monomial_mul, one_mul]
    by_cases hp : α p = 0
    · simp [hp]
    · have : Finsupp.single p 1 + (α - Finsupp.single p 1) = α := by
        ext q; by_cases hq : q = p
        · subst hq; simp; omega
        · simp [Finsupp.single_eq_of_ne hq]
      rw [this]
      ext β; simp [coeff_monomial]; split_ifs <;> ring
  simp only [polOp_apply]
  simp_rw [hmon, ← Finset.sum_smul, ← Nat.cast_sum]
  congr 2
  exact congrFun (hh α hα) i

private lemma swapRow_action {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (f : MvPolynomial (Fin m × Fin n) ℝ) :
    let sw := MvPolynomial.rename (R := ℝ) (fun p : Fin m × Fin n => (σ p.1, p.2))
    (IsOrthInvariant m n f → IsOrthInvariant m n (sw f)) ∧
    (f ∈ gramSubalg m n → sw f ∈ gramSubalg m n) ∧
    (∀ P Q : MvPolynomial (Fin m × Fin n) ℝ, fischer (sw P) (sw Q) = fischer P Q) := by
  intro sw
  refine ⟨?_, ?_, ?_⟩
  · intro hf A hA v
    have hev : ∀ (u : Fin m → Fin n → ℝ) (g : MvPolynomial (Fin m × Fin n) ℝ),
        eval (fun p => u p.1 p.2) (sw g) = eval (fun p => u (σ p.1) p.2) g := by
      intro u g; simp [sw, eval_rename]; rfl
    rw [hev (fun i => A.mulVec (v i)) f, hev v f]
    exact hf A hA (fun i => v (σ i))
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨i, j, rfl⟩
      have : sw (gramPoly m n i j) = gramPoly m n (σ i) (σ j) := by
        simp [sw, gramPoly, map_sum, map_mul, rename_X]
      rw [this]; exact Algebra.subset_adjoin ⟨σ i, σ j, rfl⟩
    | algebraMap r =>
      change sw (C r) ∈ gramSubalg m n
      simp [sw]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  · intro P Q
    let e : (Fin m × Fin n) ≃ (Fin m × Fin n) :=
      Equiv.prodCongr σ (Equiv.refl (Fin n))
    have hsw_eq : sw = MvPolynomial.rename e := rfl
    have hcoeff : ∀ (g : MvPolynomial (Fin m × Fin n) ℝ) (α : (Fin m × Fin n) →₀ ℕ),
        (sw g).coeff (α.mapDomain e) = g.coeff α := by
      intro g α; rw [hsw_eq]; exact MvPolynomial.coeff_rename_mapDomain e e.injective g α
    have hsup : (sw P).support = P.support.image (Finsupp.mapDomain e) := by
      ext β
      rw [Finset.mem_image, MvPolynomial.mem_support_iff]
      constructor
      · intro hβ
        let α := β.mapDomain e.symm
        have hmap : α.mapDomain e = β := by
          ext p; simp [α, Finsupp.mapDomain_equiv_apply]
        refine ⟨α, ?_, hmap⟩
        rw [MvPolynomial.mem_support_iff, ← hcoeff P α, hmap]
        exact hβ
      · rintro ⟨α, hα, rfl⟩
        rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hα
    rw [fischer, hsup, Finset.sum_image (fun α₁ _ α₂ _ heq =>
      Finsupp.mapDomain_injective e.injective heq)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hcoeff P α, hcoeff Q α]
    congr 1
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [Finsupp.mapDomain_equiv_apply]

/-! ### Column-ordered Capelli identity -/

private noncomputable def capFactor (m n : ℕ) (p q : Fin m) (sh : ℕ) :
    MvPolynomial (Fin m × Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin m × Fin n) ℝ :=
  polOp m n p q + (if p = q then (sh : ℝ) else 0) • LinearMap.id

private noncomputable def capTerm (m n : ℕ) : ∀ (r : ℕ),
    (Fin r → Fin m) → (Fin r → Fin m) →
    MvPolynomial (Fin m × Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin m × Fin n) ℝ
  | 0, _, _ => LinearMap.id
  | r + 1, rows, cols =>
      (capFactor m n (rows 0) (cols 0) r).comp
        (capTerm m n r (rows ∘ Fin.succ) (cols ∘ Fin.succ))

private noncomputable def capOp (m n r : ℕ) (rows cols : Fin r → Fin m) :
    MvPolynomial (Fin m × Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin m × Fin n) ℝ :=
  ∑ σ : Equiv.Perm (Fin r),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) • capTerm m n r (rows ∘ σ) cols

private noncomputable def pderivProd (m n : ℕ) : ∀ (r : ℕ),
    (Fin r → Fin m) → (Fin r → Fin n) →
    MvPolynomial (Fin m × Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin m × Fin n) ℝ
  | 0, _, _ => LinearMap.id
  | r + 1, cols, α =>
      (MvPolynomial.pderiv (cols 0, α 0)).comp
        (pderivProd m n r (cols ∘ Fin.succ) (α ∘ Fin.succ))

private noncomputable def detX (m n r : ℕ) (rows : Fin r → Fin m) (α : Fin r → Fin n) :
    MvPolynomial (Fin m × Fin n) ℝ :=
  (Matrix.of fun i j : Fin r => X (rows i, α j)).det

private lemma polOp_detX {m n r : ℕ} (p q : Fin m) (rows : Fin r → Fin m) (α : Fin r → Fin n) :
    polOp m n p q (detX m n r rows α) =
    ∑ i : Fin r, if rows i = q then detX m n r (Function.update rows i p) α else 0 := by
  have hprod : ∀ (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r)),
      polOp m n p q (∏ i ∈ S, X (rows (σ i), α i)) =
      ∑ i ∈ S, (if rows (σ i) = q then X (p, α i) else 0) *
        ∏ j ∈ S.erase i, X (rows (σ j), α j) := by
    intro σ S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [show (1 : MvPolynomial (Fin m × Fin n) ℝ) = C 1 by simp, polOp_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, polOp_mul, polOp_X, ih, Finset.sum_insert ha,
        Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      · simp [eq_comm]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
        ring
  have hz : ∀ (u : ℤˣ) (g : MvPolynomial (Fin m × Fin n) ℝ),
      polOp m n p q (u • g) = ((u : ℤ) : ℝ) • polOp m n p q g := by
    intro u g
    rw [Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [detX, Matrix.det_apply, map_sum, Matrix.of_apply]
  trans ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      ∑ i : Fin r, (if rows (σ i) = q then X (p, α i) else 0) *
        ∏ j ∈ Finset.univ.erase i, X (rows (σ j), α j)
  · refine Finset.sum_congr rfl fun σ _ => by rw [hz, hprod σ Finset.univ]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  trans ∑ i : Fin r, ∑ σ : Equiv.Perm (Fin r),
      if rows (σ i) = q then
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∏ j : Fin r, X (Function.update rows (σ i) p (σ j), α j)
      else 0
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : σ j ≠ σ i := σ.injective.ne (Finset.ne_of_mem_erase hj)
      simp [Function.update_of_ne hne]
    · simp
  trans ∑ k : Fin r, ∑ σ : Equiv.Perm (Fin r),
      if rows k = q then
        ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∏ j : Fin r, X (Function.update rows k p (σ j), α j)
      else 0
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact Equiv.sum_comp σ (fun k => if rows k = q then
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ j : Fin r, X (Function.update rows k p (σ j), α j) else 0)
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · simp only [detX, Matrix.det_apply, Matrix.of_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  · simp

private def cycShift (r : ℕ) (a : Fin r) (d : ℕ) (ha : a.val + d < r) : Equiv.Perm (Fin r) where
  toFun i :=
    if h1 : i.val = a.val + d then a
    else if h2 : a.val ≤ i.val ∧ i.val < a.val + d then ⟨i.val + 1, by omega⟩
    else i
  invFun i :=
    if h1 : i.val = a.val then ⟨a.val + d, ha⟩
    else if h2 : a.val < i.val ∧ i.val ≤ a.val + d then ⟨i.val - 1, by have := i.isLt; omega⟩
    else i
  left_inv i := by
    ext
    have hi := i.isLt
    let fwd : Fin r → Fin r := fun x =>
      if h1 : x.val = a.val + d then a
      else if h2 : a.val ≤ x.val ∧ x.val < a.val + d then ⟨x.val + 1, by omega⟩
      else x
    let bwd : Fin r → Fin r := fun x =>
      if h1 : x.val = a.val then ⟨a.val + d, ha⟩
      else if h2 : a.val < x.val ∧ x.val ≤ a.val + d then ⟨x.val - 1, by have := x.isLt; omega⟩
      else x
    change (bwd (fwd i)).val = i.val
    by_cases h1 : i.val = a.val + d
    · have hf : fwd i = a := dif_pos h1
      rw [hf, show bwd a = ⟨a.val + d, ha⟩ from dif_pos rfl]
      exact h1.symm
    · by_cases h2 : a.val ≤ i.val ∧ i.val < a.val + d
      · have hf : fwd i = ⟨i.val + 1, by omega⟩ := by
          dsimp only [fwd]; rw [dif_neg h1, dif_pos h2]
        rw [hf]
        have hb : bwd ⟨i.val + 1, by omega⟩ = ⟨i.val + 1 - 1, by omega⟩ := by
          dsimp only [bwd]
          rw [dif_neg (show i.val + 1 ≠ a.val by omega),
              dif_pos (show a.val < i.val + 1 ∧ i.val + 1 ≤ a.val + d by omega)]
        rw [hb]; dsimp only []; omega
      · have hf : fwd i = i := by
          dsimp only [fwd]; rw [dif_neg h1, dif_neg h2]
        rw [hf]
        have hb : bwd i = i := by
          dsimp only [bwd]
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hb]
  right_inv i := by
    ext
    have hi := i.isLt
    let fwd : Fin r → Fin r := fun x =>
      if h1 : x.val = a.val + d then a
      else if h2 : a.val ≤ x.val ∧ x.val < a.val + d then ⟨x.val + 1, by omega⟩
      else x
    let bwd : Fin r → Fin r := fun x =>
      if h1 : x.val = a.val then ⟨a.val + d, ha⟩
      else if h2 : a.val < x.val ∧ x.val ≤ a.val + d then ⟨x.val - 1, by have := x.isLt; omega⟩
      else x
    change (fwd (bwd i)).val = i.val
    by_cases h1 : i.val = a.val
    · have hb : bwd i = ⟨a.val + d, ha⟩ := dif_pos h1
      rw [hb, show fwd ⟨a.val + d, ha⟩ = a from dif_pos rfl]
      exact h1.symm
    · by_cases h2 : a.val < i.val ∧ i.val ≤ a.val + d
      · have hb : bwd i = ⟨i.val - 1, by omega⟩ := by
          dsimp only [bwd]; rw [dif_neg h1, dif_pos h2]
        rw [hb]
        have hf : fwd ⟨i.val - 1, by omega⟩ = ⟨i.val - 1 + 1, by omega⟩ := by
          dsimp only [fwd]
          rw [dif_neg (show i.val - 1 ≠ a.val + d by omega),
              dif_pos (show a.val ≤ i.val - 1 ∧ i.val - 1 < a.val + d by omega)]
        rw [hf]; dsimp only []; omega
      · have hb : bwd i = i := by
          dsimp only [bwd]; rw [dif_neg h1, dif_neg h2]
        rw [hb]
        have hf : fwd i = i := by
          dsimp only [fwd]
          rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hf]

private lemma sign_cycShift (r : ℕ) (a : Fin r) :
    ∀ (d : ℕ) (ha : a.val + d < r),
      ((Equiv.Perm.sign (cycShift r a d ha) : ℤ) : ℝ) = (-1 : ℝ) ^ d := by
  intro d
  induction d with
  | zero =>
    intro ha
    have h1 : cycShift r a 0 ha = 1 := by
      ext i
      simp only [cycShift, Equiv.coe_fn_mk, Equiv.Perm.one_apply, add_zero]
      by_cases hi : i.val = a.val
      · rw [dif_pos hi]; exact hi.symm
      · have h2 : ¬ (a.val ≤ i.val ∧ i.val < a.val) := by omega
        rw [dif_neg hi, dif_neg h2]
    rw [h1]; simp
  | succ d ihd =>
    intro ha
    have hdecomp : cycShift r a (d + 1) ha =
        cycShift r a d (by omega) * Equiv.swap ⟨a.val + d, by omega⟩ ⟨a.val + d + 1, ha⟩ := by
      ext i
      have hi := i.isLt
      change (if h1 : i.val = a.val + (d + 1) then a
        else if h2 : a.val ≤ i.val ∧ i.val < a.val + (d + 1) then ⟨i.val + 1, by omega⟩
        else i).val = _
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases hs1 : i = ⟨a.val + d, by omega⟩
      · have hiv : i.val = a.val + d := congrArg Fin.val hs1
        rw [if_pos hs1]
        have h1 : i.val ≠ a.val + (d + 1) := by omega
        have h2 : a.val ≤ i.val ∧ i.val < a.val + (d + 1) := by omega
        rw [dif_neg h1, dif_pos h2]
        simp only [cycShift, Equiv.coe_fn_mk, Fin.val_mk]
        rw [dif_neg (by omega), dif_neg (by omega)]
        dsimp only []; omega
      · by_cases hs2 : i = ⟨a.val + d + 1, ha⟩
        · have hiv : i.val = a.val + d + 1 := congrArg Fin.val hs2
          rw [if_neg hs1, if_pos hs2]
          rw [dif_pos (by omega)]
          simp only [cycShift, Equiv.coe_fn_mk, Fin.val_mk, ↓reduceDIte]
        · have hne1 : i.val ≠ a.val + d := fun h => hs1 (Fin.ext h)
          have hne2 : i.val ≠ a.val + d + 1 := fun h => hs2 (Fin.ext h)
          rw [if_neg hs1, if_neg hs2]
          simp only [cycShift, Equiv.coe_fn_mk]
          by_cases h2 : a.val ≤ i.val ∧ i.val < a.val + d
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg hne1, dif_pos h2]
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg hne1, dif_neg h2]
    rw [hdecomp, map_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
      show ((Equiv.Perm.sign (cycShift r a d (by omega) : Equiv.Perm (Fin r)) * (-1 : ℤˣ) : ℤˣ) : ℤ) =
        -((Equiv.Perm.sign (cycShift r a d (by omega) : Equiv.Perm (Fin r)) : ℤ)) by
        push_cast; simp,
      Int.cast_neg, ihd (by omega), pow_succ]
    ring

private lemma capOp_expand {m n r : ℕ} (rows cols : Fin (r + 1) → Fin m)
    (f : MvPolynomial (Fin m × Fin n) ℝ) :
    capOp m n (r + 1) rows cols f =
    ∑ k : Fin (r + 1), ((-1 : ℝ) ^ k.val) •
      capFactor m n (rows k) (cols 0) r
        (capOp m n r (rows ∘ k.succAbove) (cols ∘ Fin.succ) f) := by
  simp only [capOp, capTerm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Function.comp_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  let mkP : Fin (r + 1) × Equiv.Perm (Fin r) → Equiv.Perm (Fin (r + 1)) :=
    fun ⟨k, τ⟩ => (cycShift (r + 1) 0 k.val (by rw [Fin.val_zero, zero_add]; exact k.isLt)).symm *
      Equiv.Perm.decomposeFin.symm (0, τ)
  have hmkP_zero : ∀ k τ, mkP (k, τ) 0 = k := by
    intro k τ
    ext
    simp only [mkP, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
      cycShift, Equiv.coe_fn_symm_mk, Fin.val_zero, ↓reduceDIte, Fin.val_mk, zero_add]
  have hmkP_succ : ∀ k τ (j : Fin r), mkP (k, τ) j.succ = k.succAbove (τ j) := by
    intro k τ j
    have hdj : Equiv.Perm.decomposeFin.symm (0, τ) j.succ = (τ j).succ := by
      simp [Equiv.Perm.decomposeFin_symm_apply_succ]
    ext
    have hτ := (τ j).isLt
    have hk := k.isLt
    have hcs : ∀ x : Fin (r + 1),
        (cycShift (r + 1) 0 k.val (by rw [Fin.val_zero, zero_add]; exact hk)).symm x =
          if x.val = 0 then k
          else if x.val ≤ k.val then ⟨x.val - 1, by have := x.isLt; omega⟩
          else x := by
      intro x
      simp only [cycShift, Equiv.coe_fn_symm_mk]
      have hx_lt := x.isLt
      by_cases hx0 : x.val = 0
      · rw [dif_pos (by simpa using hx0), if_pos hx0]; ext; simp
      · rw [dif_neg (by simpa using hx0), if_neg hx0]
        by_cases hxk : x.val ≤ k.val
        · rw [dif_pos (by simp only [Fin.val_zero, zero_add]; exact ⟨by omega, hxk⟩), if_pos hxk]
        · rw [dif_neg (by simp only [Fin.val_zero, zero_add]; intro h; exact hxk h.2), if_neg hxk]
    rw [show mkP (k, τ) j.succ =
        (cycShift (r + 1) 0 k.val (by rw [Fin.val_zero, zero_add]; exact hk)).symm (τ j).succ by
      simp only [mkP, Equiv.Perm.mul_apply, hdj], hcs]
    rw [if_neg (by simp : (τ j).succ.val ≠ 0)]
    by_cases h1 : (τ j).val < k.val
    · rw [if_pos (by simp; omega), Fin.succAbove,
        if_pos (by simp [Fin.lt_def, Fin.val_castSucc]; exact h1)]
      simp
    · rw [if_neg (by simp; omega), Fin.succAbove,
        if_neg (by simp [Fin.lt_def, Fin.val_castSucc]; omega)]
  have hmkP_inj : Function.Injective mkP := by
    rintro ⟨k₁, τ₁⟩ ⟨k₂, τ₂⟩ heq
    have hk : k₁ = k₂ := by
      have := congrArg (fun σ => σ 0) heq
      rwa [hmkP_zero, hmkP_zero] at this
    subst hk
    have hτ : τ₁ = τ₂ := by
      ext j
      have := congrArg (fun σ => σ j.succ) heq
      rw [hmkP_succ, hmkP_succ] at this
      exact congrArg Fin.val (Fin.succAbove_right_injective this)
    subst hτ; rfl
  have hmkP_bij : Function.Bijective mkP :=
    (Fintype.bijective_iff_injective_and_card mkP).mpr ⟨hmkP_inj, by
      simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]⟩
  let e : Fin (r + 1) × Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin (r + 1)) :=
    Equiv.ofBijective mkP hmkP_bij
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun τ _ => ?_
  have hsign : ((Equiv.Perm.sign (e (k, τ)) : ℤ) : ℝ) =
      (-1 : ℝ) ^ k.val * ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
    change ((Equiv.Perm.sign (mkP (k, τ)) : ℤ) : ℝ) = _
    dsimp only [mkP]
    have hinv : Equiv.Perm.sign (cycShift (r + 1) 0 k.val (by rw [Fin.val_zero, zero_add]; exact k.isLt)).symm =
        Equiv.Perm.sign (cycShift (r + 1) 0 k.val (by rw [Fin.val_zero, zero_add]; exact k.isLt)) :=
      Equiv.Perm.sign_inv _
    rw [map_mul, hinv, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul,
      Units.val_mul, Int.cast_mul, sign_cycShift]
  have h0 : e (k, τ) 0 = k := hmkP_zero k τ
  have hsucc : (e (k, τ)) ∘ Fin.succ = k.succAbove ∘ τ := funext fun j => hmkP_succ k τ j
  rw [hsign, h0, Function.comp_assoc, hsucc]
  rfl

private lemma det_update_cancel {m n r : ℕ} (k m0 : Fin (r + 1)) (hkm : k ≠ m0)
    (rows : Fin (r + 1) → Fin m) (β : Fin r → Fin n) :
    ((-1 : ℝ) ^ k.val) •
      ∑ i : Fin r, (if k.succAbove i = m0 then
        detX m n r (Function.update (rows ∘ k.succAbove) i (rows k)) β else 0) =
    (-((-1 : ℝ) ^ m0.val)) • detX m n r (rows ∘ m0.succAbove) β := by
  obtain ⟨p, hp⟩ : ∃ p : Fin r, k.succAbove p = m0 := by
    have hmem : m0 ∈ Set.range k.succAbove := by
      rw [Fin.range_succAbove]; exact Ne.symm hkm
    exact hmem
  rw [Finset.sum_eq_single p]
  · simp only [hp, ↓reduceIte]
    have hmat_perm : ∃ τ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) = -((-1 : ℝ) ^ (k.val + m0.val)) ∧
        ∀ i : Fin r, Function.update (rows ∘ k.succAbove) p (rows k) i =
          rows (m0.succAbove (τ i)) := by
      by_cases hlt : k < m0
      · have hkp : k.val < m0.val := hlt
        have hp_val : p.val = m0.val - 1 := by
          have := congrArg Fin.val hp
          rw [Fin.succAbove] at this
          split_ifs at this with h1
          · simp only [Fin.lt_def, Fin.val_castSucc] at h1; simp at this; omega
          · simp only [Fin.lt_def, Fin.val_castSucc] at h1; simp at this; omega
        let k' : Fin r := ⟨k.val, by omega⟩
        let d : ℕ := p.val - k'.val
        have hd : k'.val + d < r := by dsimp only [d, k']; omega
        let τ : Equiv.Perm (Fin r) := cycShift r k' d hd
        refine ⟨τ, ?_, fun i => ?_⟩
        · rw [sign_cycShift]
          have hpar : d + 2 * k.val + 1 = k.val + m0.val := by dsimp only [d, k']; omega
          have hneg1 : (-1 : ℝ) ^ (k.val + m0.val) = -((-1 : ℝ) ^ d) := by
            rw [← hpar, pow_succ, pow_add, pow_mul]; norm_num
          linarith
        · by_cases hip : i = p
          · subst hip
            simp only [Function.update_self, τ, cycShift, Equiv.coe_fn_mk]
            have hidx : i.val = k'.val + d := by change i.val = k.val + (i.val - k.val); omega
            rw [dif_pos hidx]
            congr 1; ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, k', Fin.val_mk]
            rw [if_pos hkp]; rfl
          · simp only [Function.update_of_ne hip, Function.comp_apply, τ, cycShift, Equiv.coe_fn_mk]
            have hip_ne : i.val ≠ k'.val + d := by
              intro h; apply hip; ext; dsimp only [d, k'] at h; omega
            rw [dif_neg hip_ne]
            congr 1; ext
            have hi_lt := i.isLt; have hk_lt := k.isLt; have hm_lt := m0.isLt; have hp_lt := p.isLt
            have hk'_val : k'.val = k.val := rfl
            have hd_val : d = p.val - k.val := rfl
            by_cases hmid : k'.val ≤ i.val ∧ i.val < k'.val + d
            · rw [dif_pos hmid]
              have hlt1 : k.val ≤ i.val := by omega
              have hlt2 : i.val < p.val := by omega
              have hca : ¬ i.castSucc < k := by simp [Fin.lt_def, Fin.val_castSucc]; omega
              have hcb : (⟨i.val + 1, by omega⟩ : Fin r).castSucc < m0 := by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_mk]; omega
              simp only [Fin.succAbove, if_neg hca, if_pos hcb, Fin.val_succ, Fin.val_castSucc, Fin.val_mk]
            · rw [dif_neg hmid]
              by_cases hlow : i.val < k.val
              · have hca : i.castSucc < k := by simp [Fin.lt_def, Fin.val_castSucc]; exact hlow
                have hcb : i.castSucc < m0 := by simp [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [Fin.succAbove, if_pos hca, if_pos hcb, Fin.val_castSucc]
              · have hhi : p.val < i.val := by omega
                have hca : ¬ i.castSucc < k := by simp [Fin.lt_def, Fin.val_castSucc]; omega
                have hcb : ¬ i.castSucc < m0 := by simp [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [Fin.succAbove, if_neg hca, if_neg hcb, Fin.val_succ]
      · have hgt : m0.val < k.val := by omega
        have hp_val : p.val = m0.val := by
          have := congrArg Fin.val hp
          rw [Fin.succAbove] at this
          split_ifs at this with h1
          · simp only [Fin.lt_def, Fin.val_castSucc] at h1; simp at this; omega
          · simp only [Fin.lt_def, Fin.val_castSucc] at h1; simp only [Fin.val_succ] at this; omega
        let k' : Fin r := ⟨k.val - 1, by omega⟩
        let d : ℕ := k'.val - p.val
        have hd : p.val + d < r := by dsimp only [d, k']; omega
        let τ : Equiv.Perm (Fin r) := (cycShift r p d hd).symm
        refine ⟨τ, ?_, fun i => ?_⟩
        · have hs : Equiv.Perm.sign τ = Equiv.Perm.sign (cycShift r p d hd) :=
            Equiv.Perm.sign_inv (cycShift r p d hd)
          rw [hs, sign_cycShift]
          have hpar : d + 2 * m0.val + 1 = k.val + m0.val := by dsimp only [d, k']; omega
          have hneg1 : (-1 : ℝ) ^ (k.val + m0.val) = -((-1 : ℝ) ^ d) := by
            rw [← hpar, pow_succ, pow_add, pow_mul]; norm_num
          linarith
        · by_cases hip : i = p
          · subst hip
            simp only [Function.update_self, τ, cycShift, Equiv.coe_fn_symm_mk]
            rw [dif_pos trivial]
            congr 1; ext
            have hk_lt := k.isLt; have hm_lt := m0.isLt; have hp_lt := i.isLt
            have hval_k : (⟨i.val + d, hd⟩ : Fin r).val = k.val - 1 := by
              change i.val + (k.val - 1 - i.val) = k.val - 1; omega
            have hcb : ¬ (⟨i.val + d, hd⟩ : Fin r).castSucc < m0 := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_mk]; omega
            simp only [Fin.succAbove, if_neg hcb, Fin.val_succ]
            change k.val = (⟨i.val + d, hd⟩ : Fin r).val + 1
            rw [hval_k]; omega
          · simp only [Function.update_of_ne hip, Function.comp_apply, τ, cycShift,
              Equiv.coe_fn_symm_mk]
            have hip_ne : i.val ≠ p.val := fun h => hip (Fin.ext h)
            rw [dif_neg hip_ne]
            congr 1; ext
            have hi_lt := i.isLt; have hk_lt := k.isLt; have hm_lt := m0.isLt; have hp_lt := p.isLt
            have hk'_val : k'.val = k.val - 1 := rfl
            have hd_val : d = k.val - 1 - p.val := rfl
            by_cases hmid : p.val < i.val ∧ i.val ≤ p.val + d
            · rw [dif_pos hmid]
              have hca : i.castSucc < k := by simp [Fin.lt_def, Fin.val_castSucc]; omega
              have hcb : ¬ (⟨i.val - 1, by omega⟩ : Fin r).castSucc < m0 := by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_mk]; omega
              simp only [Fin.succAbove, if_pos hca, if_neg hcb, Fin.val_castSucc, Fin.val_succ, Fin.val_mk]
              omega
            · rw [dif_neg hmid]
              by_cases hlow : i.val < m0.val
              · have hca : i.castSucc < k := by simp [Fin.lt_def, Fin.val_castSucc]; omega
                have hcb : i.castSucc < m0 := by simp [Fin.lt_def, Fin.val_castSucc]; exact hlow
                simp only [Fin.succAbove, if_pos hca, if_pos hcb, Fin.val_castSucc]
              · have hca : ¬ i.castSucc < k := by simp [Fin.lt_def, Fin.val_castSucc]; omega
                have hcb : ¬ i.castSucc < m0 := by simp [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [Fin.succAbove, if_neg hca, if_neg hcb, Fin.val_succ]
    obtain ⟨τ, hτs, hτeq⟩ := hmat_perm
    have hdet : detX m n r (Function.update (rows ∘ k.succAbove) p (rows k)) β =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) • detX m n r (rows ∘ m0.succAbove) β := by
      have : (Matrix.of fun i j : Fin r =>
          (X (Function.update (rows ∘ k.succAbove) p (rows k) i, β j) : MvPolynomial (Fin m × Fin n) ℝ)) =
          (Matrix.of fun i j : Fin r =>
          (X (rows (m0.succAbove i), β j) : MvPolynomial (Fin m × Fin n) ℝ)).submatrix τ id := by
        ext i j; simp [hτeq i]
      simp only [detX, this, Matrix.det_permute, Function.comp_apply, Units.smul_def,
        ← Int.cast_smul_eq_zsmul ℝ, Algebra.smul_def, map_intCast]
    rw [hdet, hτs, smul_smul]
    congr 1
    calc (-1 : ℝ) ^ k.val * -((-1 : ℝ) ^ (k.val + m0.val))
        = -(((-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val) * (-1 : ℝ) ^ m0.val) := by rw [pow_add]; ring
      _ = -((-1 : ℝ) ^ m0.val) := by
            rw [← pow_add, show k.val + k.val = 2 * k.val by omega, pow_mul]; norm_num
  · intro i _ hne
    have : k.succAbove i ≠ m0 := fun h => hne (Fin.succAbove_right_injective (h.trans hp.symm))
    simp [this]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma capOp_eq {m n : ℕ} :
    ∀ (r : ℕ) (rows cols : Fin r → Fin m),
      Function.Injective rows → Function.Injective cols →
      ∀ f : MvPolynomial (Fin m × Fin n) ℝ,
      capOp m n r rows cols f =
      ∑ α : Fin r → Fin n, detX m n r rows α * pderivProd m n r cols α f := by
  intro r
  induction r with
  | zero =>
    intro rows cols _ _ f
    simp [capOp, capTerm, detX, pderivProd]
  | succ r ih =>
    intro rows cols hri hci f
    rw [capOp_expand]
    have hIH : ∀ k : Fin (r + 1),
        capOp m n r (rows ∘ k.succAbove) (cols ∘ Fin.succ) f =
        ∑ β : Fin r → Fin n,
          detX m n r (rows ∘ k.succAbove) β * pderivProd m n r (cols ∘ Fin.succ) β f := by
      intro k
      exact ih _ _ (hri.comp Fin.succAbove_right_injective) (hci.comp (Fin.succ_injective r)) f
    simp_rw [hIH, capFactor, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sum, polOp_mul, Finset.smul_sum, Finset.sum_add_distrib]
    -- Separate the "D hits pderivProd" term (which gives the Laplace expansion) from the rest
    have hsplit_sum :
        ∑ k : Fin (r + 1), (-1 : ℝ) ^ k.val •
          ((∑ β : Fin r → Fin n, polOp m n (rows k) (cols 0) (detX m n r (rows ∘ k.succAbove) β) *
              pderivProd m n r (cols ∘ Fin.succ) β f +
            ∑ β : Fin r → Fin n, detX m n r (rows ∘ k.succAbove) β *
              polOp m n (rows k) (cols 0) (pderivProd m n r (cols ∘ Fin.succ) β f)) +
           ∑ β : Fin r → Fin n, (if rows k = cols 0 then (r : ℝ) else 0) •
              (detX m n r (rows ∘ k.succAbove) β * pderivProd m n r (cols ∘ Fin.succ) β f)) =
        (∑ k : Fin (r + 1), (-1 : ℝ) ^ k.val •
          ∑ β : Fin r → Fin n, detX m n r (rows ∘ k.succAbove) β *
            polOp m n (rows k) (cols 0) (pderivProd m n r (cols ∘ Fin.succ) β f)) +
        ∑ β : Fin r → Fin n,
          (∑ k : Fin (r + 1), ((-1 : ℝ) ^ k.val) •
            (polOp m n (rows k) (cols 0) (detX m n r (rows ∘ k.succAbove) β) +
              (if rows k = cols 0 then (r : ℝ) else 0) • detX m n r (rows ∘ k.succAbove) β)) *
          pderivProd m n r (cols ∘ Fin.succ) β f := by
      simp_rw [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      rw [show ∀ A B C : MvPolynomial (Fin m × Fin n) ℝ, (A + B) + C = B + (A + C) by
        intros; abel]
      congr 1
      rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    rw [hsplit_sum]
    have hcancel : ∀ β : Fin r → Fin n,
        ∑ k : Fin (r + 1), ((-1 : ℝ) ^ k.val) •
          (polOp m n (rows k) (cols 0) (detX m n r (rows ∘ k.succAbove) β) +
            (if rows k = cols 0 then (r : ℝ) else 0) • detX m n r (rows ∘ k.succAbove) β) = 0 := by
      intro β
      by_cases hmem : ∃ m0 : Fin (r + 1), rows m0 = cols 0
      · obtain ⟨m0, hm0⟩ := hmem
        have hterm : ∀ k : Fin (r + 1),
            ((-1 : ℝ) ^ k.val) •
              (polOp m n (rows k) (cols 0) (detX m n r (rows ∘ k.succAbove) β) +
                (if rows k = cols 0 then (r : ℝ) else 0) • detX m n r (rows ∘ k.succAbove) β) =
            if k = m0 then
              ((r : ℝ) * (-1 : ℝ) ^ m0.val) • detX m n r (rows ∘ m0.succAbove) β
            else
              (-((-1 : ℝ) ^ m0.val)) • detX m n r (rows ∘ m0.succAbove) β := by
          intro k
          rw [polOp_detX]
          simp_rw [Function.comp_apply, ← hm0, hri.eq_iff]
          by_cases hk : k = m0
          · subst hk
            simp only [↓reduceIte, Fin.succAbove_ne, Finset.sum_const_zero, zero_add, smul_smul]
            congr 1; ring
          · simp only [hk, ↓reduceIte, zero_smul, add_zero]
            exact det_update_cancel k m0 hk rows β
        simp_rw [hterm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0)]
        simp only [↓reduceIte]
        have hrest : ∑ k ∈ Finset.univ.erase m0,
            (if k = m0 then ((r : ℝ) * (-1 : ℝ) ^ m0.val) • detX m n r (rows ∘ m0.succAbove) β
             else (-((-1 : ℝ) ^ m0.val)) • detX m n r (rows ∘ m0.succAbove) β) =
            ∑ _k ∈ Finset.univ.erase m0,
              (-((-1 : ℝ) ^ m0.val)) • detX m n r (rows ∘ m0.succAbove) β :=
          Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m0),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, ← add_smul]
        convert zero_smul ℝ _
        ring
      · push Not at hmem
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [polOp_detX]
        simp [hmem]
    simp_rw [hcancel, zero_mul, Finset.sum_const_zero, add_zero]
    -- Remaining sum is Laplace expansion along column 0
    have hlap : ∀ α : Fin (r + 1) → Fin n,
        detX m n (r + 1) rows α =
        ∑ k : Fin (r + 1), ((-1 : ℝ) ^ k.val) •
          (X (rows k, α 0) * detX m n r (rows ∘ k.succAbove) (α ∘ Fin.succ)) := by
      intro α
      rw [detX, Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ((-1 : ℝ) ^ k.val) •
          (X (rows k, α 0) * detX m n r (rows ∘ k.succAbove) (α ∘ Fin.succ)) =
        C ((-1 : ℝ) ^ k.val) *
          (X (rows k, α 0) * detX m n r (rows ∘ k.succAbove) (α ∘ Fin.succ)) from
          Algebra.smul_def _ _]
      simp only [detX, Matrix.of_apply, Matrix.submatrix_apply, zsmul_eq_mul,
        map_pow, map_neg, map_one, Function.comp_apply, id_eq]
      rw [mul_assoc]
      rfl
    have heα_inj : Function.Injective (fun p : Fin n × (Fin r → Fin n) => Fin.cons (α := fun _ => Fin n) p.1 p.2) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      refine Prod.ext (by simpa using congrFun h 0) (funext fun j => ?_)
      simpa using congrFun h j.succ
    have heα_surj : Function.Surjective (fun p : Fin n × (Fin r → Fin n) => Fin.cons (α := fun _ => Fin n) p.1 p.2) :=
      fun α => ⟨(α 0, α ∘ Fin.succ), by ext i; refine Fin.cases rfl (fun _ => rfl) i⟩
    let eα : Fin n × (Fin r → Fin n) ≃ (Fin (r + 1) → Fin n) :=
      Equiv.ofBijective (fun p : Fin n × (Fin r → Fin n) => Fin.cons (α := fun _ => Fin n) p.1 p.2)
        ⟨heα_inj, heα_surj⟩
    have heα_apply : ∀ p, eα p = Fin.cons (α := fun _ => Fin n) p.1 p.2 := fun _ => rfl
    rw [← Equiv.sum_comp eα, Fintype.sum_prod_type]
    simp_rw [heα_apply, hlap, Finset.sum_mul]
    conv_lhs => simp only [polOp_apply, Finset.mul_sum, Finset.smul_sum]
    conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext k; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun a _ => ?_
    simp [pderivProd, smul_eq_mul, Function.comp_def]
    ring

private lemma capOp_eq_zero_of_gt {m n r : ℕ} (hnr : n < r)
    (rows cols : Fin r → Fin m) (hri : Function.Injective rows) (hci : Function.Injective cols)
    (f : MvPolynomial (Fin m × Fin n) ℝ) :
    capOp m n r rows cols f = 0 := by
  rw [capOp_eq r rows cols hri hci f]
  refine Finset.sum_eq_zero fun α _ => ?_
  have hnot : ¬ Function.Injective α := by
    intro hinj
    have := Fintype.card_le_of_injective α hinj
    simp at this
    omega
  obtain ⟨j₁, j₂, hαeq, hne⟩ := Function.not_injective_iff.mp hnot
  have hdet0 : detX m n r rows α = 0 := by
    refine Matrix.det_zero_of_column_eq hne ?_
    intro i; simp [hαeq]
  simp [hdet0]

private lemma capOp_highest_weight {m n r : ℕ} (hrm : r ≤ m) (w : Fin m → ℕ)
    (h : MvPolynomial (Fin m × Fin n) ℝ) (hh : ∀ α ∈ h.support, rowDeg α = w)
    (hhw : ∀ i j : Fin m, i < j → polOp m n i j h = 0) :
    capOp m n r (Fin.castLE hrm) (Fin.castLE hrm) h =
      (∏ j : Fin r, ((w (Fin.castLE hrm j) + (r - 1 - j.val) : ℕ) : ℝ)) • h := by
  have hdiag : ∀ (s : ℕ) (cols : Fin s → Fin m),
      capTerm m n s cols cols h =
        (∏ j : Fin s, ((w (cols j) + (s - 1 - j.val) : ℕ) : ℝ)) • h := by
    intro s
    induction s with
    | zero => intro cols; simp [capTerm]
    | succ s ihs =>
      intro cols
      rw [capTerm, LinearMap.comp_apply, ihs (cols ∘ Fin.succ), map_smul, capFactor,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, if_pos rfl,
        polOp_diag_homog (cols 0) w h hh, ← add_smul, smul_smul, Fin.prod_univ_succ]
      congr 1
      have h0 : ((w (cols 0) : ℝ) + (s : ℝ)) = ((w (cols 0) + (s + 1 - 1 - (0 : Fin (s + 1)).val) : ℕ) : ℝ) := by
        simp [Nat.cast_add]
      rw [h0, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : j.val < s := j.isLt
      simp only [Function.comp_apply, Fin.val_succ, Nat.add_sub_cancel]
      congr 1; omega
  have hzero_of_lt : ∀ (s : ℕ) (rows cols : Fin s → Fin m) (j : Fin s),
      rows j < cols j → (∀ i : Fin s, j < i → rows i = cols i) →
      capTerm m n s rows cols h = 0 := by
    intro s
    induction s with
    | zero => intro _ _ j; exact j.elim0
    | succ s ihs =>
      intro rows cols j
      refine Fin.cases ?_ ?_ j
      · intro hlt htail
        have heq_tail : rows ∘ Fin.succ = cols ∘ Fin.succ :=
          funext fun i => htail i.succ (Fin.succ_pos i)
        rw [capTerm, LinearMap.comp_apply, heq_tail, hdiag (cols ∘ Fin.succ |> fun _ => s) (cols ∘ Fin.succ),
          map_smul, capFactor, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          if_neg hlt.ne, zero_smul, add_zero, hhw (rows 0) (cols 0) hlt, smul_zero]
      · intro j' hlt htail
        rw [capTerm, LinearMap.comp_apply,
          ihs (rows ∘ Fin.succ) (cols ∘ Fin.succ) j' hlt
            (fun i hi => htail i.succ (Fin.succ_lt_succ_iff.mpr hi)),
          map_zero]
  simp only [capOp, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp [hdiag r (Fin.castLE hrm)]
  · intro σ _ hne
    have hne_set : (Finset.univ.filter fun j : Fin r => σ j ≠ j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; ext j
      have : j ∉ Finset.univ.filter fun j : Fin r => σ j ≠ j := by simp [hempty]
      exact congrArg Fin.val (by simpa using this)
    let jm := (Finset.univ.filter fun j : Fin r => σ j ≠ j).max' hne_set
    have hjm_ne : σ jm ≠ jm := (Finset.mem_filter.mp (Finset.max'_mem _ hne_set)).2
    have hjm_gt : ∀ j : Fin r, jm < j → σ j = j := by
      intro j hj
      by_contra hne'
      have hmem : j ∈ Finset.univ.filter fun j : Fin r => σ j ≠ j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      exact not_lt_of_ge (Finset.le_max' _ j hmem) hj
    have hjm_lt : σ jm < jm := by
      by_contra hge
      have hgt : jm < σ jm := lt_of_le_of_ne (not_lt.mp hge) hjm_ne.symm
      exact hjm_ne (σ.injective (hjm_gt (σ jm) hgt))
    rw [hzero_of_lt r ((Fin.castLE hrm) ∘ σ) (Fin.castLE hrm) jm hjm_lt
      (fun i hi => congrArg (Fin.castLE hrm) (hjm_gt i hi)), smul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma orth_inv_to_adjoin (n m : ℕ) (f : MvPolynomial (Fin m × Fin n) ℝ)
    (hf : IsOrthInvariant m n f) : f ∈ gramSubalg m n := by
  by_cases hmn : m ≤ n
  · obtain ⟨Q, rfl⟩ := orth_inv_of_le n m hmn f hf
    exact mem_adjoin_of_symEval Q
  -- m > n: Fischer orthogonal complement argument with Capelli identity
  by_contra hnot
  -- Decompose f into row-homogeneous parts; some row-homogeneous part is not in gramSubalg m n
  have hex_rh : ∃ w : Fin m → ℕ, rowHomogPart w f ∉ gramSubalg m n := by
    by_contra hall; push Not at hall
    apply hnot
    rw [← rowHomogPart_sum_eq f]
    exact Subalgebra.sum_mem _ fun w _ => hall w
  -- Fix a total degree d containing a bad polynomial
  obtain ⟨w0, hw0⟩ := hex_rh
  let d : ℕ := ∑ i : Fin m, w0 i
  let allW : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m => Finset.range (d + 1)).filter fun w => ∑ i : Fin m, w i = d
  let spanU : Submodule ℝ (MvPolynomial (Fin m × Fin n) ℝ) :=
    (gramSubalg m n).toSubmodule
  -- Build the finite-dimensional space of row-homogeneous degree-d O_n-invariants
  have hmem_allW : ∀ w : Fin m → ℕ, ∑ i : Fin m, w i = d → w ∈ allW := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hw⟩
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
    omega
  let Hspace : (w : Fin m → ℕ) → Submodule ℝ (MvPolynomial (Fin m × Fin n) ℝ) := fun w =>
    { carrier := {g | IsOrthInvariant m n g ∧ ∀ α ∈ g.support, rowDeg α = w}
      add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
        ⟨fun A hA v => by simp [ha1 A hA v, hb1 A hA v],
         fun α hα => by
           rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
           · exact ha2 α h
           · exact hb2 α h⟩
      zero_mem' := ⟨fun _ _ _ => by simp, fun _ h => by simp at h⟩
      smul_mem' := fun r {a} ⟨ha1, ha2⟩ =>
        ⟨fun A hA v => by simp [ha1 A hA v],
         fun α hα => ha2 α (MvPolynomial.support_smul hα)⟩ }
  -- Construct orthogonal projection onto U_w = gramSubalg ∩ H_w (finite-dimensional!)
  have hfin_w : ∀ w : Fin m → ℕ, Module.Finite ℝ (Hspace w) := by
    intro w
    let S : Finset ((Fin m × Fin n) →₀ ℕ) :=
      (Fintype.piFinset fun p : Fin m × Fin n => Finset.range (w p.1 + 1)).image
        (fun g => Finsupp.equivFunOnFinite.symm g)
    let spanS : Submodule ℝ (MvPolynomial (Fin m × Fin n) ℝ) :=
      Submodule.span ℝ ((fun α => monomial α (1 : ℝ)) '' (S : Set ((Fin m × Fin n) →₀ ℕ)))
    have hle : Hspace w ≤ spanS := by
      intro g ⟨_, hg2⟩
      rw [g.as_sum]
      refine Submodule.sum_mem _ fun α hα => ?_
      have hαS : α ∈ S := by
        refine Finset.mem_image.mpr ⟨fun p => α p, Fintype.mem_piFinset.mpr fun ⟨i, a⟩ =>
          Finset.mem_range.mpr ?_, by ext p; simp⟩
        have hle1 : α (i, a) ≤ rowDeg α i :=
          Finset.single_le_sum (fun b _ => Nat.zero_le (α (i, b))) (Finset.mem_univ a)
        have hrow := congrFun (hg2 α hα) i
        dsimp only []
        omega
      rw [show monomial α (g.coeff α) = g.coeff α • monomial α (1 : ℝ) by
        simp [monomial_eq, Algebra.smul_def]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hαS, rfl⟩)
    have hfinS : Module.Finite ℝ spanS := Module.Finite.span_of_finite ℝ (S.finite_toSet.image _)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  -- Define weightSet = {w ∈ allW | ∃ h ∈ Hspace w, h ≠ 0 ∧ ∀ P ∈ gramSubalg m n, fischer P h = 0}
  classical
  let badW : Finset (Fin m → ℕ) :=
    allW.filter fun w =>
      ∃ h : MvPolynomial (Fin m × Fin n) ℝ,
        h ∈ Hspace w ∧ h ≠ 0 ∧ ∀ P ∈ gramSubalg m n, fischer P h = 0
  have hbad_ne : badW.Nonempty := by
    refine ⟨w0, Finset.mem_filter.mpr ⟨hmem_allW w0 rfl, ?_⟩⟩
    let hw_part := rowHomogPart w0 f
    have hmemH : hw_part ∈ Hspace w0 :=
      ⟨rowHomogPart_orthInvariant w0 hf, fun α hα => by
        rw [MvPolynomial.mem_support_iff, coeff_rowHomogPart] at hα
        split_ifs at hα with h
        · exact h
        · exact absurd rfl hα⟩
    -- Take orthogonal projection of hw_part onto the finite-dimensional subspace U_{w0}
    let Uw : Submodule ℝ (Hspace w0) :=
      { carrier := {x | (x : MvPolynomial (Fin m × Fin n) ℝ) ∈ gramSubalg m n}
        add_mem' := fun hx hy => by
          change (_ + _) ∈ gramSubalg m n
          exact Subalgebra.add_mem _ hx hy
        zero_mem' := by change (0 : MvPolynomial (Fin m × Fin n) ℝ) ∈ gramSubalg m n; exact Subalgebra.zero_mem _
        smul_mem' := fun r x hx => by
          change r • x.1 ∈ gramSubalg m n
          rw [Algebra.smul_def]
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hx }
    letI : Module.Finite ℝ (Hspace w0) := hfin_w w0
    -- Elementary Gram-Schmidt orthogonal projection onto Uw (no typeclass diamonds!)
    have hf_smul_l : ∀ (r : ℝ) (P Q : MvPolynomial (Fin m × Fin n) ℝ),
        fischer (r • P) Q = r * fischer P Q := by
      intro r P Q
      by_cases hr : r = 0
      · subst hr; simp [fischer]
      · have hsup : (r • P).support = P.support := by
          ext α; simp [MvPolynomial.mem_support_iff, coeff_smul, hr]
        rw [fischer, hsup, fischer, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by simp [coeff_smul]; ring
    have hf_zero_l : ∀ (Q : MvPolynomial (Fin m × Fin n) ℝ), fischer 0 Q = 0 := by
      intro Q; simp [fischer]
    have hf_zero_r : ∀ (P : MvPolynomial (Fin m × Fin n) ℝ), fischer P 0 = 0 := by
      intro P; rw [fischer_symm, hf_zero_l]
    have hf_sub_r : ∀ (P Q R : MvPolynomial (Fin m × Fin n) ℝ),
        fischer P (Q - R) = fischer P Q - fischer P R := by
      intro P Q R
      rw [show Q - R = Q + (-1 : ℝ) • R by simp [sub_eq_add_neg],
        fischer_symm P (Q + _), fischer_add_left, fischer_symm Q P,
        hf_smul_l, fischer_symm R P]
      ring
    have hf_sum_l : ∀ (s : ℕ) (g : Fin s → MvPolynomial (Fin m × Fin n) ℝ)
        (Q : MvPolynomial (Fin m × Fin n) ℝ),
        fischer (∑ i : Fin s, g i) Q = ∑ i : Fin s, fischer (g i) Q := by
      intro s
      induction s with
      | zero => intro g Q; simp [hf_zero_l]
      | succ s ihs =>
        intro g Q
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, fischer_add_left, ihs]
    have hf_sum_r : ∀ (s : ℕ) (P : MvPolynomial (Fin m × Fin n) ℝ)
        (g : Fin s → MvPolynomial (Fin m × Fin n) ℝ),
        fischer P (∑ i : Fin s, g i) = ∑ i : Fin s, fischer P (g i) := by
      intro s P g
      rw [fischer_symm, hf_sum_l]
      exact Finset.sum_congr rfl fun i _ => fischer_symm _ _
    have hgs : ∀ (s : ℕ) (v : Fin s → Uw),
        ∃ e : Fin s → Uw,
          (∀ i j : Fin s, i ≠ j → fischer (e i).1.1 (e j).1.1 = 0) ∧
          Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range e) := by
      intro s
      induction s with
      | zero => intro v; exact ⟨v, fun i => i.elim0, by simp⟩
      | succ s ihs =>
        intro v
        obtain ⟨e', he'_orth, he'_span⟩ := ihs (v ∘ Fin.castSucc)
        let c : Fin s → ℝ := fun i =>
          if fischer (e' i).1.1 (e' i).1.1 = 0 then 0
          else fischer (e' i).1.1 (v (Fin.last s)).1.1 / fischer (e' i).1.1 (e' i).1.1
        let w : Uw := v (Fin.last s) - ∑ i : Fin s, c i • e' i
        let e : Fin (s + 1) → Uw := Fin.snoc e' w
        have hw_orth : ∀ k : Fin s, fischer (e' k).1.1 w.1.1 = 0 := by
          intro k
          have hwc : w.1.1 = (v (Fin.last s)).1.1 - ∑ i : Fin s, c i • (e' i).1.1 := by
            simp [w]
          rw [hwc, hf_sub_r, hf_sum_r, Finset.sum_eq_single k]
          · rw [fischer_symm (e' k).1.1 (c k • (e' k).1.1), hf_smul_l]
            by_cases h0 : fischer (e' k).1.1 (e' k).1.1 = 0
            · have hk0 : (e' k).1.1 = 0 := fischer_self_eq_zero _ h0
              simp [c, h0, hk0, hf_zero_l]
            · simp [c, h0, div_mul_cancel₀ _ h0]
          · intro i _ hik
            rw [fischer_symm (e' k).1.1 (c i • (e' i).1.1), hf_smul_l,
              fischer_symm (e' i).1.1 (e' k).1.1, he'_orth k i hik.symm, mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        refine ⟨e, ?_, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases ?_ ?_ j
            · intro h; exact absurd rfl h
            · intro j' _
              simp only [e, Fin.snoc_last, Fin.snoc_castSucc]
              rw [fischer_symm]; exact hw_orth j'
          · intro i'
            refine Fin.lastCases ?_ ?_ j
            · intro _
              simp only [e, Fin.snoc_last, Fin.snoc_castSucc]
              exact hw_orth i'
            · intro j' hij
              simp only [e, Fin.snoc_castSucc]
              exact he'_orth i' j' (fun heq => hij (congrArg Fin.castSucc heq))
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          refine Fin.lastCases ?_ ?_ i
          · have hv_eq : v (Fin.last s) = w + ∑ k : Fin s, c k • e' k := by
              dsimp only [w]; exact (sub_add_cancel (v (Fin.last s)) (∑ k : Fin s, c k • e' k)).symm
            rw [hv_eq]
            refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
            · exact Submodule.subset_span ⟨Fin.last s, by simp [e]⟩
            · exact Submodule.subset_span ⟨k.castSucc, by simp [e]⟩
          · intro i'
            have hmem1 : v i'.castSucc ∈ Submodule.span ℝ (Set.range (v ∘ Fin.castSucc)) :=
              Submodule.subset_span ⟨i', rfl⟩
            have hmem2 := he'_span hmem1
            refine Submodule.span_mono ?_ hmem2
            rintro _ ⟨k, rfl⟩
            exact ⟨k.castSucc, by simp [e]⟩
    haveI : Module.Finite ℝ Uw := Module.Finite.of_injective Uw.subtype Subtype.val_injective
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℝ) (M := Uw)
    let vS : Fin S.card → Uw := fun i => (S.equivFin.symm i).1
    have hvS_range : Set.range vS = (S : Set Uw) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
      · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp [vS]⟩
    obtain ⟨e, he_orth, he_span⟩ := hgs S.card vS
    let x0 : Hspace w0 := ⟨hw_part, hmemH⟩
    let c : Fin S.card → ℝ := fun i =>
      if fischer (e i).1.1 (e i).1.1 = 0 then 0
      else fischer (e i).1.1 x0.1 / fischer (e i).1.1 (e i).1.1
    let u0 : Uw := ∑ i : Fin S.card, c i • e i
    let h := x0.1 - u0.1.1
    have hh_mem : h ∈ Hspace w0 := (Hspace w0).sub_mem hmemH u0.1.2
    refine ⟨h, hh_mem, ?_, ?_⟩
    · intro h0
      apply hw0
      have : hw_part = u0.1.1 := sub_eq_zero.mp h0
      rw [show rowHomogPart w0 f = hw_part from rfl, this]
      exact u0.2
    · intro P hP
      have hrow_h : rowHomogPart w0 h = h := by
        ext α
        rw [coeff_rowHomogPart]
        by_cases hα : α ∈ h.support
        · rw [if_pos (hh_mem.2 α hα)]
        · have h0 : h.coeff α = 0 := not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hα)
          simp [h0]
      rw [← hrow_h, fischer_rowHomog_orth]
      have hPw : rowHomogPart w0 P ∈ gramSubalg m n := rowHomogPart_mem_adjoin w0 hP
      have hPwH : rowHomogPart w0 P ∈ Hspace w0 :=
        ⟨rowHomogPart_orthInvariant w0 (isOrthInvariant_of_mem_adjoin hP), fun α hα => by
          rw [MvPolynomial.mem_support_iff, coeff_rowHomogPart] at hα
          split_ifs at hα with h1
          · exact h1
          · exact absurd rfl hα⟩
      let y0 : Uw := ⟨⟨rowHomogPart w0 P, hPwH⟩, hPw⟩
      have hy_mem : y0 ∈ Submodule.span ℝ (Set.range e) :=
        he_span (by rw [hvS_range, hS]; trivial)
      suffices ∀ y : Uw, y ∈ Submodule.span ℝ (Set.range e) → fischer y.1.1 h = 0 from
        this y0 hy_mem
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨k, rfl⟩
        have hhc : h = x0.1 - ∑ i : Fin S.card, c i • (e i).1.1 := by
          simp [h, u0]
        rw [hhc, hf_sub_r, hf_sum_r, Finset.sum_eq_single k]
        · rw [fischer_symm (e k).1.1 (c k • (e k).1.1), hf_smul_l]
          by_cases h0 : fischer (e k).1.1 (e k).1.1 = 0
          · have hk0 : (e k).1.1 = 0 := fischer_self_eq_zero _ h0
            simp [c, h0, hk0, hf_zero_l]
          · simp [c, h0, div_mul_cancel₀ _ h0]
        · intro i _ hik
          rw [fischer_symm (e k).1.1 (c i • (e i).1.1), hf_smul_l,
            fischer_symm (e i).1.1 (e k).1.1, he_orth k i hik.symm, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      | zero => exact hf_zero_l h
      | add z₁ z₂ _ _ hz₁ hz₂ =>
        change fischer (z₁.1.1 + z₂.1.1) h = 0
        rw [fischer_add_left, hz₁, hz₂, add_zero]
      | smul r z _ hz =>
        change fischer (r • z.1.1) h = 0
        rw [hf_smul_l, hz, mul_zero]
  -- Pick lex-maximal w ∈ badW using Lex (Fin m → ℕ)
  obtain ⟨w, hw_mem, hw_max⟩ :=
    badW.exists_max_image (fun u : Fin m → ℕ => toLex u) hbad_ne
  obtain ⟨h, hH, hne, hperp⟩ := (Finset.mem_filter.mp hw_mem).2
  have hw_sum : ∑ i : Fin m, w i = d := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_mem).1).2
  -- w is antitone: otherwise swap rows i and j to get a strictly larger weight in badW
  have hw_anti : ∀ i j : Fin m, i < j → w j ≤ w i := by
    intro i j hij
    by_contra hlt; push Not at hlt
    let σ := Equiv.swap i j
    let sw := MvPolynomial.rename (R := ℝ) (fun p : Fin m × Fin n => (σ p.1, p.2))
    let w' : Fin m → ℕ := w ∘ σ
    have hw'_sum : ∑ k : Fin m, w' k = d := by
      dsimp only [w', Function.comp_apply]; rw [Equiv.sum_comp σ]; exact hw_sum
    have hsw_bad : w' ∈ badW := by
      refine Finset.mem_filter.mpr ⟨hmem_allW w' hw'_sum, sw h, ?_, ?_, ?_⟩
      · refine ⟨(swapRow_action σ h).1 hH.1, fun β hβ => ?_⟩
        let e : (Fin m × Fin n) ≃ (Fin m × Fin n) := Equiv.prodCongr σ (Equiv.refl (Fin n))
        have hmem_e : β.mapDomain e.symm ∈ h.support := by
          rw [MvPolynomial.mem_support_iff] at hβ ⊢
          have hc := MvPolynomial.coeff_rename_mapDomain e e.injective h (β.mapDomain e.symm)
          have hmap : (β.mapDomain e.symm).mapDomain e = β := by
            ext p; simp [Finsupp.mapDomain_equiv_apply]
          rw [hmap] at hc; rwa [← hc]
        ext k
        have hd := congrFun (hH.2 _ hmem_e) (σ k)
        dsimp only [w', Function.comp_apply, rowDeg] at hd ⊢
        rw [← hd]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.mapDomain_equiv_apply]
        simp [e, σ]
      · intro h0
        apply hne
        exact fischer_self_eq_zero h (by rw [← (swapRow_action σ h).2.2 h h, h0]; simp [fischer])
      · intro P hP
        have hinv_sw := (swapRow_action σ P).2.2
        have hP' : sw P ∈ gramSubalg m n := (swapRow_action σ P).2.1 hP
        have hsw2_gen : ∀ R : MvPolynomial (Fin m × Fin n) ℝ, sw (sw R) = R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C r => simp [sw]
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a p ha => simp [sw, map_mul, rename_X, σ, ha]
        rw [← hsw2_gen P, (swapRow_action σ (sw P)).2.2 (sw P) h]
        exact hperp (sw P) hP'
    have hgt : toLex w < toLex w' := by
      refine ⟨i, fun k hk => ?_, ?_⟩
      · have hki : k ≠ i := hk.ne
        have hkj : k ≠ j := (hk.trans hij).ne
        simp [w', σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
      · simp [w', σ, hlt]
    exact not_lt_of_ge (hw_max w' hsw_bad) hgt
  -- Highest weight: polOp i j h = 0 for all i < j
  have hhw : ∀ i j : Fin m, i < j → polOp m n i j h = 0 := by
    intro i j hij
    by_contra hnz
    let w' : Fin m → ℕ := fun k => if k = i then w i + 1 else if k = j then w j - 1 else w k
    have hwj_pos : 1 ≤ w j := by
      by_contra h0; push Not at h0
      have hj0 : w j = 0 := by omega
      apply hnz
      rw [polOp_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hp0 : pderiv (j, a) h = 0 := by
        rw [h.as_sum, map_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        have hα0 : α (j, a) = 0 := by
          have := Finset.single_le_sum (fun b _ => Nat.zero_le (α (j, b))) (Finset.mem_univ a)
          have hdj := congrFun (hH.2 α hα) j
          change ∑ b : Fin n, α (j, b) = w j at hdj
          omega
        simp [pderiv_monomial, hα0]
      simp [hp0]
    have hw'_sum : ∑ k : Fin m, w' k = d := by
      have hsum_eq : ∑ k : Fin m, w' k = ∑ k : Fin m, w k := by
        rw [← Finset.add_sum_erase Finset.univ w' (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ w' (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩),
            ← Finset.add_sum_erase _ w (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, w' k =
            ∑ k ∈ (Finset.univ.erase i).erase j, w k :=
          Finset.sum_congr rfl fun k hk => by
            have hkj := Finset.ne_of_mem_erase hk
            have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [w', hki, hkj]
        simp only [w', ↓reduceIte, hij.ne', hrest]
        omega
      rw [hsum_eq, hw_sum]
    have hD_bad : w' ∈ badW := by
      refine Finset.mem_filter.mpr ⟨hmem_allW w' hw'_sum, polOp m n i j h, ?_, hnz, ?_⟩
      · refine ⟨polOp_orthInvariant i j hH.1, fun β hβ => funext fun k => ?_⟩
        have := polOp_rowDeg i j w h hH.2 β hβ k
        simpa [w', hij.ne] using this
      · intro P hP
        rw [fischer_symm, fischer_polOp, fischer_symm]
        exact hperp (polOp m n j i P) (polOp_mem_adjoin j i hP)
    have hgt : toLex w < toLex w' := by
      refine ⟨i, fun k hk => ?_, ?_⟩
      · simp [w', hk.ne, (hk.trans hij).ne]
      · simp [w']
    exact not_lt_of_ge (hw_max w' hD_bad) hgt
  -- Case split on w ⟨n, _⟩ = 0 vs ≥ 1
  have hnm1 : n + 1 ≤ m := by omega
  by_cases hwn : w ⟨n, by omega⟩ = 0
  · -- h uses only rows 0..n-1: apply m ≤ n theorem to restricted polynomial!
    have hzero_hi : ∀ α ∈ h.support, ∀ i : Fin m, n ≤ i.val → ∀ a : Fin n, α (i, a) = 0 := by
      intro α hα i hi a
      have hwi : w i = 0 := by
        by_cases heq : i = ⟨n, by omega⟩
        · rw [heq]; exact hwn
        · have hne_n : i.val ≠ n := fun h => heq (Fin.ext h)
          have := hw_anti ⟨n, by omega⟩ i (by show n < i.val; omega)
          omega
      have := Finset.single_le_sum (fun b _ => Nat.zero_le (α (i, b))) (Finset.mem_univ a)
      have hd := congrFun (hH.2 α hα) i
      change ∑ b : Fin n, α (i, b) = w i at hd
      omega
    let h' : MvPolynomial (Fin n × Fin n) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C
        (fun p : Fin m × Fin n => if hp : p.1.val < n then X (⟨p.1.val, hp⟩, p.2) else 0) h
    have hh'_inv : IsOrthInvariant n n h' := by
      intro A hA v
      let v' : Fin m → Fin n → ℝ := fun i a => if hi : i.val < n then v ⟨i.val, hi⟩ a else 0
      have hev : ∀ u : Fin n → Fin n → ℝ,
          eval (fun p => u p.1 p.2) h' =
          eval (fun p => if hi : p.1.val < n then u ⟨p.1.val, hi⟩ p.2 else 0) h := by
        intro u
        have hgen : ∀ g : MvPolynomial (Fin m × Fin n) ℝ,
            eval (fun p => u p.1 p.2) (MvPolynomial.eval₂ MvPolynomial.C
              (fun p : Fin m × Fin n => if hp : p.1.val < n then X (⟨p.1.val, hp⟩, p.2) else 0) g) =
            eval (fun p => if hi : p.1.val < n then u ⟨p.1.val, hi⟩ p.2 else 0) g := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C r => simp
          | add a b ha hb => rw [eval₂_add, map_add, map_add, ha, hb]
          | mul_X a p ha =>
            rw [eval₂_mul, eval₂_X, map_mul, map_mul, ha, eval_X]
            congr 1; split_ifs <;> simp
        exact hgen h
      rw [hev (fun i a => (A.mulVec (v i)) a), hev v]
      have hinv := hH.1 A hA v'
      exact (congrArg (fun g => eval g h) (funext fun ⟨i, a⟩ => by
        dsimp only [v']
        split_ifs <;> simp [mulVec, dotProduct])).trans hinv
    obtain ⟨Q', hQ'⟩ := orth_inv_of_le n n le_rfl h' hh'_inv
    let Q : MvPolynomial (Sym2 (Fin m)) ℝ :=
      MvPolynomial.eval₂ MvPolynomial.C
        (fun s => X (Sym2.map (Fin.castLE (by omega : n ≤ m)) s)) Q'
    have hlift_eq : symEval m n Q = h := by
      have h1 : MvPolynomial.rename (fun p : Fin n × Fin n => (Fin.castLE (by omega : n ≤ m) p.1, p.2)) h' = h := by
        refine MvPolynomial.funext fun v => ?_
        have hl : eval v (MvPolynomial.rename (fun p : Fin n × Fin n => (Fin.castLE (by omega : n ≤ m) p.1, p.2)) h') =
            eval (fun p => if hp : p.1.val < n then v (p.1, p.2) else 0) h := by
          rw [eval_rename]
          have hgen : ∀ g : MvPolynomial (Fin m × Fin n) ℝ,
              eval (v ∘ fun p : Fin n × Fin n => (Fin.castLE (by omega : n ≤ m) p.1, p.2))
                (MvPolynomial.eval₂ MvPolynomial.C
                  (fun p : Fin m × Fin n => if hp : p.1.val < n then X (⟨p.1.val, hp⟩, p.2) else 0) g) =
              eval (fun p => if hp : p.1.val < n then v (p.1, p.2) else 0) g := by
            intro g
            induction g using MvPolynomial.induction_on with
            | C r => simp
            | add a b ha hb => rw [eval₂_add, map_add, map_add, ha, hb]
            | mul_X a p ha =>
              rw [eval₂_mul, eval₂_X, map_mul, map_mul, ha, eval_X]
              congr 1; split_ifs <;> simp
          exact hgen h
        rw [hl, h.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        simp only [eval_monomial, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun ⟨i, a⟩ hia => ?_
        have hi : i.val < n := by
          by_contra hge
          exact Finsupp.mem_support_iff.mp hia (hzero_hi α hα i (by omega) a)
        simp [hi]
      have h2 : symEval m n Q =
          MvPolynomial.rename (fun p : Fin n × Fin n => (Fin.castLE (by omega : n ≤ m) p.1, p.2)) (symEval n n Q') := by
        have hgen : ∀ R : MvPolynomial (Sym2 (Fin n)) ℝ,
            symEval m n (MvPolynomial.eval₂ MvPolynomial.C
              (fun s => X (Sym2.map (Fin.castLE (by omega : n ≤ m)) s)) R) =
            MvPolynomial.rename (fun p : Fin n × Fin n => (Fin.castLE (by omega : n ≤ m) p.1, p.2)) (symEval n n R) := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C r => simp [symEval]
          | add a b ha hb => rw [eval₂_add, map_add, map_add, map_add, ha, hb]
          | mul_X a s ha =>
            rw [eval₂_mul, eval₂_X, map_mul, map_mul, map_mul, ha]
            congr 1
            induction s using Sym2.ind with
            | _ i j =>
              simp [Sym2.map_mk, symEval_X, gramPoly, map_sum, map_mul, rename_X]
        exact hgen Q'
      rw [h2, ← hQ', h1]
    have hmemU : h ∈ gramSubalg m n := hlift_eq ▸ mem_adjoin_of_symEval Q
    exact hne (fischer_self_eq_zero h (hperp h hmemU))
  · -- w ⟨n, _⟩ ≥ 1: apply the (n+1) × (n+1) Capelli operator!
    have hcap0 := capOp_eq_zero_of_gt (by omega : n < n + 1)
      (Fin.castLE hnm1) (Fin.castLE hnm1)
      (Fin.castLE_injective hnm1) (Fin.castLE_injective hnm1) h
    have hcap_hw := capOp_highest_weight hnm1 w h hH.2 hhw
    rw [hcap0] at hcap_hw
    have hcoef_pos : 0 < ∏ j : Fin (n + 1), ((w (Fin.castLE hnm1 j) + (n + 1 - 1 - j.val) : ℕ) : ℝ) := by
      refine Finset.prod_pos fun j _ => Nat.cast_pos.mpr ?_
      have hj : w ⟨n, by omega⟩ ≤ w (Fin.castLE hnm1 j) := by
        by_cases heq : j = ⟨n, by omega⟩
        · subst heq; rfl
        · exact hw_anti (Fin.castLE hnm1 j) ⟨n, by omega⟩
            (by show j.val < n; have := j.isLt; have hjne : j.val ≠ n := fun h => heq (Fin.ext h); omega)
      omega
    exact hne ((smul_eq_zero.mp hcap_hw.symm).resolve_left hcoef_pos.ne')

end OMA.S_mo_364423_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_364423_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n A hA x y
    exact OMA.S_mo_364423_c2.Proof.orth_dot A hA x y
  · intro n m f
    exact ⟨OMA.S_mo_364423_c2.Proof.orth_inv_to_adjoin n m f,
      OMA.S_mo_364423_c2.Proof.isOrthInvariant_of_mem_adjoin⟩
