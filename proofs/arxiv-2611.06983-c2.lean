import OMAStatements.S_arxiv_2611_06983_c2

open scoped BigOperators Matrix
open OMA.S_arxiv_2611_06983_c2

/-! ### Part 3 helpers: Gram matrix, dual basis, and collapse identity -/

private lemma gramMatrix_isSymm {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) :
    (gramMatrix f b)ᵀ = gramMatrix f b := by
  ext i j; simp [gramMatrix, mul_comm]

private lemma gramMatrix_inv_isSymm {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) :
    ((gramMatrix f b)⁻¹)ᵀ = (gramMatrix f b)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gramMatrix_isSymm]

private lemma gramMatrix_isUnit {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (hf : IsFrobenius f)
    (b : Module.Basis ι ℂ A) : IsUnit (gramMatrix f b) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hnotinj : ¬ Function.Injective (Matrix.mulVecLin (gramMatrix f b)) := by
    intro hinj
    have hsurj : Function.Surjective (Matrix.mulVecLin (gramMatrix f b)) :=
      LinearMap.injective_iff_surjective.mp hinj
    let eqv := LinearEquiv.ofBijective (Matrix.mulVecLin (gramMatrix f b)) ⟨hinj, hsurj⟩
    let N : Matrix ι ι ℂ := fun i j => eqv.symm (Pi.single j 1) i
    have hMN : gramMatrix f b * N = 1 := by
      ext i j
      have h1 : (gramMatrix f b).mulVec (eqv.symm (Pi.single j 1)) = Pi.single j 1 :=
        eqv.apply_symm_apply (Pi.single j 1)
      have := congrFun h1 i
      rw [Matrix.mul_apply, Matrix.one_apply]
      change (∑ x, gramMatrix f b i x * eqv.symm (Pi.single j 1) x) = if i = j then 1 else 0
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using this
    have h1 : (gramMatrix f b).det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hdet, zero_mul] at h1
    exact zero_ne_one h1
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨v, w, hvw, hne⟩ := hnotinj
  let u : ι → ℂ := v - w
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne
  have hu_mv : (gramMatrix f b).mulVec u = 0 := by
    dsimp only [u]; rw [Matrix.mulVec_sub, sub_eq_zero]; exact hvw
  let a : A := ∑ j, u j • b j
  have ha_zero : a = 0 := hf a fun y => by
    have hy : y = ∑ i, b.repr y i • b i := (b.sum_repr y).symm
    rw [hy, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    have hrow : f (a * b i) = ((gramMatrix f b).mulVec u) i := by
      dsimp only [a, Matrix.mulVec, dotProduct, gramMatrix]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (b j) (b i), mul_comm (u j)]
    rw [hrow, hu_mv, Pi.zero_apply, mul_zero]
  refine hu_ne (funext fun j => ?_)
  have := congrArg (fun x => b.repr x j) ha_zero
  dsimp only [a] at this
  simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.zero_apply] at this
  exact this

private lemma part3 {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (hf : IsFrobenius f)
    (b : Module.Basis ι ℂ A) :
    IsUnit (gramMatrix f b) ∧
    IsDual f b (fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j) ∧
    (∀ a : A, a = ∑ i, ∑ j, (f (a * b i) * (gramMatrix f b)⁻¹ i j) • b j) ∧
    (∀ a c : A,
      ∑ i, ∑ j, f (a * b i) * (gramMatrix f b)⁻¹ i j * f (b j * c) = f (a * c)) := by
  have hu : IsUnit (gramMatrix f b) := gramMatrix_isUnit f hf b
  have hmul : gramMatrix f b * (gramMatrix f b)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hinv_sym := gramMatrix_inv_isSymm f b
  have hdual : IsDual f b (fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j) := by
    intro i j
    rw [Finset.mul_sum, map_sum]
    have hcalc : ∑ k, f (b i * ((gramMatrix f b)⁻¹ j k • b k)) =
        (gramMatrix f b * (gramMatrix f b)⁻¹) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      have hsym : (gramMatrix f b)⁻¹ j k = (gramMatrix f b)⁻¹ k j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym k) j
      rw [hsym, mul_comm]; rfl
    rw [hcalc, hmul, Matrix.one_apply]
  have hexp : ∀ a : A, a = ∑ i, ∑ j, (f (a * b i) * (gramMatrix f b)⁻¹ i j) • b j := by
    intro a
    refine sub_eq_zero.mp (hf _ fun y => ?_)
    have hy : y = ∑ k, b.repr y k • b k := (b.sum_repr y).symm
    rw [hy, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    suffices f ((a - ∑ i, ∑ j, (f (a * b i) * (gramMatrix f b)⁻¹ i j) • b j) * b k) = 0 by
      rw [this, mul_zero]
    rw [sub_mul, map_sub, sub_eq_zero]
    simp_rw [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
    have hsum : ∑ i, ∑ j, f (a * b i) * (gramMatrix f b)⁻¹ i j * f (b j * b k) =
        ∑ i, f (a * b i) * ((gramMatrix f b)⁻¹ * gramMatrix f b) i k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc]; rfl
    rw [hsum, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
    simp [Matrix.one_apply]
  have hcol : ∀ a c : A,
      ∑ i, ∑ j, f (a * b i) * (gramMatrix f b)⁻¹ i j * f (b j * c) = f (a * c) := by
    intro a c
    conv_rhs => rw [hexp a]
    simp_rw [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  exact ⟨hu, hdual, hexp, hcol⟩

/-! ### Part 1 helpers: Lemma 3.9 (`lem:euler`) -/

private lemma isDual_imp_isFrobenius {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A)
    (hd : IsDual f b d) : IsFrobenius f := by
  intro a ha
  have hrepr : ∀ j, b.repr a j = 0 := fun j => by
    have h1 : f (a * d j) = b.repr a j := by
      conv_lhs => rw [← b.sum_repr a]
      rw [Finset.sum_mul, map_sum]
      have hsum_i : ∀ i : ι, f ((b.repr a i • b i) * d j) = if i = j then b.repr a i else 0 :=
        fun i => by rw [smul_mul_assoc, map_smul, smul_eq_mul, hd i j]; split_ifs <;> ring
      simp_rw [hsum_i]; simp
    rw [← h1, ha (d j)]
  rw [← b.sum_repr a]
  exact Finset.sum_eq_zero fun j _ => by rw [hrepr j, zero_smul]

private lemma isDual_repr_d {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A)
    (hd : IsDual f b d) (a : A) :
    a = ∑ i, f (a * d i) • b i := by
  conv_lhs => rw [← b.sum_repr a]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_rhs => rw [← b.sum_repr a]
  rw [Finset.sum_mul, map_sum]
  have hsum_j : ∀ j : ι, f ((b.repr a j • b j) * d i) = if j = i then b.repr a j else 0 :=
    fun j => by rw [smul_mul_assoc, map_smul, smul_eq_mul, hd j i]; split_ifs <;> ring
  simp_rw [hsum_j]; simp

private lemma isDual_repr_b {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A)
    (hd : IsDual f b d) (a : A) :
    a = ∑ i, f (a * b i) • d i := by
  refine sub_eq_zero.mp (isDual_imp_isFrobenius f b d hd _ fun y => ?_)
  conv_lhs => rw [← b.sum_repr y]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  suffices f ((a - ∑ i, f (a * b i) • d i) * b k) = 0 by rw [this, mul_zero]
  rw [sub_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum]
  have hterm : ∀ i, f ((f (a * b i) • d i) * b k) = if k = i then f (a * b i) else 0 := fun i => by
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (d i) (b k), hd k i]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

private lemma euler_indep {A ι κ : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A) (hd : IsDual f b d)
    (c : Module.Basis κ ℂ A) (g : κ → A) (hcg : IsDual f c g) :
    euler b d = euler c g := by
  dsimp only [euler]
  have hsum : ∑ i, b i * d i =
      ∑ i, (∑ k, f (b i * g k) • c k) * (∑ l, f (d i * c l) • g l) :=
    Finset.sum_congr rfl fun i _ => by
      rw [← isDual_repr_d f c g hcg (b i), ← isDual_repr_b f c g hcg (d i)]
  rw [hsum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  have hstep1 : ∑ k, ∑ i, ∑ l, (f (b i * g k) * f (d i * c l)) • (c k * g l) =
      ∑ k, ∑ l, (∑ i, f (b i * g k) * f (d i * c l)) • (c k * g l) :=
    Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul ..).symm
  rw [hstep1]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ∀ l, ∑ i, f (b i * g k) * f (d i * c l) = if l = k then 1 else 0 := fun l => by
    have hc_exp : c l = ∑ i, f (c l * d i) • b i := isDual_repr_d f b d hd (c l)
    calc ∑ i, f (b i * g k) * f (d i * c l)
        = f ((∑ i, f (c l * d i) • b i) * g k) := by
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (c l) (d i), mul_comm]
      _ = f (c l * g k) := by rw [← hc_exp]
      _ = if l = k then 1 else 0 := hcg l k
  simp_rw [hinner, ite_smul, one_smul, zero_smul]
  simp

private lemma local_finite_split {A : Type*} [CommRing A] [Algebra ℂ A]
    [Module.Finite ℂ A] [IsLocalRing A] (a : A) :
    ∃ c : ℂ, a - algebraMap ℂ A c ∈ IsLocalRing.maximalIdeal A := by
  let m := IsLocalRing.maximalIdeal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  let ā : A ⧸ m := Ideal.Quotient.mk m a
  haveI : Module.Finite ℂ (A ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ m).toLinearMap Ideal.Quotient.mk_surjective
  have hint : IsIntegral ℂ ā := Algebra.IsIntegral.isIntegral ā
  let p : Polynomial ℂ := minpoly ℂ ā
  have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact_mod_cast hp_pos.ne')
  have hdvd : Polynomial.X - Polynomial.C c ∣ p := Polynomial.dvd_iff_isRoot.mpr hc
  obtain ⟨q, hq⟩ := hdvd
  have hunit_q : IsUnit q := by
    rcases (minpoly.irreducible hint).isUnit_or_isUnit hq with h1 | h2
    · exfalso
      have := Polynomial.natDegree_eq_zero_of_isUnit h1
      rw [Polynomial.natDegree_X_sub_C] at this
      omega
    · exact h2
  obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp hunit_q
  have hu1 : u = 1 := by
    have hlc : p.leadingCoeff = 1 := minpoly.monic hint
    rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C,
      Polynomial.leadingCoeff_C, one_mul] at hlc
    exact hlc
  subst hu1
  rw [map_one, mul_one] at hq
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  have haev : Polynomial.aeval ā p = 0 := minpoly.aeval ℂ ā
  rw [hq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  exact haev

private lemma local_finite_mem_max_nilpotent {A : Type*} [CommRing A] [Algebra ℂ A]
    [Module.Finite ℂ A] [IsLocalRing A] {y : A} (hy : y ∈ IsLocalRing.maximalIdeal A) :
    IsNilpotent y := by
  let d := Module.finrank ℂ A
  let f : ℕ → Module.End ℂ A := fun k => Algebra.lmul ℂ A (y ^ k)
  have hmono : ∀ k, LinearMap.ker (f k) ≤ LinearMap.ker (f (k + 1)) := by
    intro k v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change y ^ (k + 1) * v = 0
    rw [pow_succ', mul_assoc, show y ^ k * v = 0 from hv, mul_zero]
  have hstab : ∃ k ≤ d, LinearMap.ker (f k) = LinearMap.ker (f (k + 1)) := by
    by_contra hno
    push_neg at hno
    have hlt : ∀ k ≤ d, Module.finrank ℂ (LinearMap.ker (f k)) <
        Module.finrank ℂ (LinearMap.ker (f (k + 1))) := fun k hk =>
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono k) (hno k hk))
    have hbound : ∀ k ≤ d + 1, k ≤ Module.finrank ℂ (LinearMap.ker (f k)) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hlt k (by omega)
        omega
    have htop := hbound (d + 1) le_rfl
    have hle : Module.finrank ℂ (LinearMap.ker (f (d + 1))) ≤ d :=
      Submodule.finrank_le _
    omega
  obtain ⟨k, _, hk⟩ := hstab
  have h2k : ∀ j, LinearMap.ker (f (k + j)) = LinearMap.ker (f k) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      refine le_antisymm ?_ ?_
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        have h1 : y ^ j * v ∈ LinearMap.ker (f (k + 1)) := by
          rw [LinearMap.mem_ker]
          change y ^ (k + 1) * (y ^ j * v) = 0
          rw [← mul_assoc, ← pow_add, show k + 1 + j = k + (j + 1) by omega]
          exact hv
        rw [← hk, LinearMap.mem_ker] at h1
        have h2 : v ∈ LinearMap.ker (f (k + j)) := by
          rw [LinearMap.mem_ker]
          change y ^ (k + j) * v = 0
          rw [pow_add, mul_assoc]
          exact h1
        exact ih ▸ h2
      · intro v hv
        have : ∀ m, LinearMap.ker (f k) ≤ LinearMap.ker (f (k + m)) := fun m => by
          induction m with
          | zero => simp
          | succ m ihm => exact ihm.trans (hmono (k + m))
        exact this (j + 1) hv
  have hinf : LinearMap.ker (f k) ⊓ LinearMap.range (f k) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hker, w, rfl⟩
    change f k (f k w) = 0 at hker
    have hw : w ∈ LinearMap.ker (f (k + k)) := by
      rw [LinearMap.mem_ker]
      change y ^ (k + k) * w = 0
      rw [pow_add, mul_assoc]
      exact hker
    rw [h2k k, LinearMap.mem_ker] at hw
    exact hw
  have hcompl : IsCompl (LinearMap.ker (f k)) (LinearMap.range (f k)) := by
    refine ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (f k)) (LinearMap.range (f k))
    rw [hinf, finrank_bot, add_zero] at hsup
    rw [hsup]
    exact (add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker (f k))
  have h1 : (1 : A) ∈ LinearMap.ker (f k) ⊔ LinearMap.range (f k) := by
    rw [codisjoint_iff.mp hcompl.2]; trivial
  rw [Submodule.mem_sup] at h1
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := h1
  have horth : e₁ * e₂ = 0 := by
    have hmem_k : e₁ * e₂ ∈ LinearMap.ker (f k) := by
      rw [LinearMap.mem_ker] at he₁ ⊢
      change y ^ k * (e₁ * e₂) = 0
      rw [← mul_assoc, show y ^ k * e₁ = 0 from he₁, zero_mul]
    have hmem_r : e₁ * e₂ ∈ LinearMap.range (f k) := by
      obtain ⟨w, hw⟩ := he₂
      refine ⟨e₁ * w, ?_⟩
      change y ^ k * (e₁ * w) = e₁ * e₂
      rw [← hw]; change y ^ k * (e₁ * w) = e₁ * (y ^ k * w); ring
    exact ((Submodule.eq_bot_iff _).mp hinf) (e₁ * e₂) ⟨hmem_k, hmem_r⟩
  have he₁_id : e₁ * e₁ = e₁ := by
    have := congrArg (e₁ * ·) hsum; rw [mul_one, mul_add, horth, add_zero] at this; exact this
  have he₂_id : e₂ * e₂ = e₂ := by
    have := congrArg (· * e₂) hsum; rw [one_mul, add_mul, horth, zero_add] at this; exact this
  have hne_u : e₂ = 0 := by
    by_contra h2
    have hunit2 : IsUnit e₂ := by
      by_contra hnu2
      have h1e : IsUnit e₁ := by
        rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h1u | h2u
        · exact h1u
        · exact absurd h2u hnu2
      exact h2 (h1e.mul_right_eq_zero.mp horth)
    have h1eq : e₁ = 0 := hunit2.mul_left_eq_zero.mp horth
    rw [h1eq, zero_add] at hsum
    have hmem_r : (1 : A) ∈ LinearMap.range (f k) := hsum ▸ he₂
    obtain ⟨w, hw⟩ := hmem_r
    change y ^ k * w = 1 at hw
    have hyk_mem : y ^ k ∈ IsLocalRing.maximalIdeal A := by
      rcases k with _ | k
      · rw [pow_zero] at hw
        have hker0 : LinearMap.ker (f 0) = ⊥ := by ext z; simp [f]
        have hy_nu : ¬ IsUnit y := fun hu =>
          (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ hy hu)
        have hinj : Function.Injective (Algebra.lmul ℂ A y) := by
          intro u v huv
          have hmem : u - v ∈ LinearMap.ker (f 1) := by
            rw [LinearMap.mem_ker]; change y ^ 1 * (u - v) = 0
            rw [pow_one, mul_sub]; exact sub_eq_zero.mpr huv
          rw [← hk, hker0, Submodule.mem_bot] at hmem
          exact sub_eq_zero.mp hmem
        obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
        exact absurd (isUnit_iff_exists_inv.mpr ⟨z, hz⟩) hy_nu
      · exact Ideal.pow_mem_of_mem _ hy (k + 1) (Nat.succ_pos k)
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hyk_mem (isUnit_iff_exists_inv.mpr ⟨w, hw⟩))
  rw [hne_u, add_zero] at hsum
  refine ⟨k, ?_⟩
  rw [LinearMap.mem_ker] at he₁
  rw [hsum] at he₁
  change y ^ k * 1 = 0 at he₁
  simpa using he₁

private lemma part1 {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (d : ι → A)
    (hd : IsDual f b d) :
    let e := euler b d
    (∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℂ A)
      (g : κ → A), IsDual f c g → e = euler c g) ∧
    (∀ a : A, f (e * a) = Algebra.trace ℂ A a) ∧
    f e = Module.finrank ℂ A ∧
    (∀ [IsLocalRing A],
      {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
        (Submodule.span ℂ {e} : Set A) ∧
      (¬ Nonempty (A ≃ₐ[ℂ] ℂ) → e ∈ IsLocalRing.maximalIdeal A ∧ e ^ 2 = 0)) := by
  dsimp only
  have hf : IsFrobenius f := isDual_imp_isFrobenius f b d hd
  have htrace : ∀ a : A, f (euler b d * a) = Algebra.trace ℂ A a := by
    intro a
    haveI : Module.Finite ℂ A := Module.Finite.of_basis b
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    dsimp only [euler]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change f (b i * d i * a) = b.repr (a * b i) i
    have h1 : f ((a * b i) * d i) = b.repr (a * b i) i := by
      conv_lhs => rw [← b.sum_repr (a * b i)]
      rw [Finset.sum_mul, map_sum]
      have hterm : ∀ j : ι, f ((b.repr (a * b i) j • b j) * d i) = if j = i then b.repr (a * b i) j else 0 :=
        fun j => by rw [smul_mul_assoc, map_smul, smul_eq_mul, hd j i]; split_ifs <;> ring
      simp_rw [hterm]; simp
    rw [← h1]; congr 1; ring
  have hfe : f (euler b d) = Module.finrank ℂ A := by
    haveI : Module.Finite ℂ A := Module.Finite.of_basis b
    have := htrace 1
    rw [mul_one] at this
    rw [this, Algebra.trace_apply, show Algebra.lmul ℂ A 1 = LinearMap.id by ext; simp,
      LinearMap.trace_id]
  have hloc : ∀ [IsLocalRing A],
      {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
        (Submodule.span ℂ {euler b d} : Set A) ∧
      (¬ Nonempty (A ≃ₐ[ℂ] ℂ) → euler b d ∈ IsLocalRing.maximalIdeal A ∧ euler b d ^ 2 = 0) := by
    intro _
    haveI : Module.Finite ℂ A := Module.Finite.of_basis b
    have he_soc : euler b d ∈ socle (A := A) := by
      intro y hy
      refine hf _ fun a => ?_
      rw [mul_assoc, htrace (y * a)]
      have hnil : IsNilpotent (y * a) := local_finite_mem_max_nilpotent (Ideal.mul_mem_right a _ hy)
      have hlnil : IsNilpotent (Algebra.lmul ℂ A (y * a)) := by
        obtain ⟨k, hk⟩ := hnil
        refine ⟨k, ?_⟩
        ext z
        have hpow : ∀ n, ((Algebra.lmul ℂ A (y * a)) ^ n) z = (y * a) ^ n * z := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Module.End.mul_apply, ih]
            change (y * a) * ((y * a) ^ n * z) = (y * a) ^ (n + 1) * z
            rw [← mul_assoc, ← pow_succ']
        rw [hpow k, hk, zero_mul]; rfl
      exact (LinearMap.isNilpotent_trace_of_isNilpotent hlnil).eq_zero
    have hfe_ne : f (euler b d) ≠ 0 := by
      rw [hfe]
      have hpos : 0 < Module.finrank ℂ A := Module.finrank_pos
      exact_mod_cast hpos.ne'
    have hsoc_eq : {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
        (Submodule.span ℂ {euler b d} : Set A) := by
      ext x
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      constructor
      · intro hx
        refine ⟨f x / f (euler b d), ?_⟩
        refine (sub_eq_zero.mp (hf _ fun a => ?_)).symm
        obtain ⟨c, hc⟩ := local_finite_split a
        have ha : a = algebraMap ℂ A c + (a - algebraMap ℂ A c) := by abel
        have hxe : x * a = c • x := by
          rw [ha, mul_add, hx _ hc, add_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        have hee : euler b d * a = c • euler b d := by
          rw [ha, mul_add, he_soc _ hc, add_zero, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        rw [sub_mul, smul_mul_assoc, hxe, hee, map_sub, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp [hfe_ne]; ring
      · rintro ⟨c, rfl⟩ y hy
        rw [smul_mul_assoc, he_soc y hy, smul_zero]
    refine ⟨hsoc_eq, fun hne => ?_⟩
    have hm_ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
      intro hbot
      refine hne ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨?_, ?_⟩).symm⟩
      · exact RingHom.injective (algebraMap ℂ A)
      · intro a
        obtain ⟨c, hc⟩ := local_finite_split (A := A) a
        rw [hbot, Submodule.mem_bot, sub_eq_zero] at hc
        exact ⟨c, hc.symm⟩
    have hmem : euler b d ∈ IsLocalRing.maximalIdeal A := by
      by_contra hnm
      have hunit : IsUnit (euler b d) := by
        rw [← IsLocalRing.notMem_maximalIdeal]; exact hnm
      obtain ⟨y, hym, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
      exact hyne (hunit.mul_right_eq_zero.mp (he_soc y hym))
    exact ⟨hmem, by rw [sq]; exact he_soc _ hmem⟩
  exact ⟨fun c g hcg => euler_indep f b d hd c g hcg, htrace, hfe, hloc⟩

/-! ### Part 2 helpers: Proposition 3.7 (`prop:local`) -/

private structure Corner {A : Type*} [CommRing A] [Algebra ℂ A] (e : A) (he : e * e = e) where
  val : A
  prop : val * e = val

private lemma Corner.ext' {A : Type*} [CommRing A] [Algebra ℂ A] {e : A} {he : e * e = e}
    {x y : Corner e he} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance cornerCommRing {A : Type*} [CommRing A] [Algebra ℂ A] (e : A) (he : e * e = e) :
    CommRing (Corner e he) where
  add x y := ⟨x.val + y.val, by rw [add_mul, x.prop, y.prop]⟩
  zero := ⟨0, zero_mul e⟩
  neg x := ⟨-x.val, by rw [neg_mul, x.prop]⟩
  sub x y := ⟨x.val - y.val, by rw [sub_mul, x.prop, y.prop]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_mul_assoc, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_mul_assoc, x.prop]⟩
  mul x y := ⟨x.val * y.val, by rw [mul_assoc, y.prop]⟩
  one := ⟨e, he⟩
  add_assoc a b c := Corner.ext' (add_assoc a.val b.val c.val)
  zero_add a := Corner.ext' (zero_add a.val)
  add_zero a := Corner.ext' (add_zero a.val)
  neg_add_cancel a := Corner.ext' (neg_add_cancel a.val)
  add_comm a b := Corner.ext' (add_comm a.val b.val)
  sub_eq_add_neg a b := Corner.ext' (sub_eq_add_neg a.val b.val)
  nsmul_zero a := Corner.ext' (zero_nsmul a.val)
  nsmul_succ n a := Corner.ext' (succ_nsmul a.val n)
  zsmul_zero' a := Corner.ext' (zero_zsmul a.val)
  zsmul_succ' n a := Corner.ext' (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Corner.ext' (SubNegMonoid.zsmul_neg' n a.val)
  mul_assoc a b c := Corner.ext' (mul_assoc a.val b.val c.val)
  one_mul a := Corner.ext' (by change e * a.val = a.val; rw [mul_comm]; exact a.prop)
  mul_one a := Corner.ext' a.prop
  left_distrib a b c := Corner.ext' (mul_add a.val b.val c.val)
  right_distrib a b c := Corner.ext' (add_mul a.val b.val c.val)
  zero_mul a := Corner.ext' (zero_mul a.val)
  mul_zero a := Corner.ext' (mul_zero a.val)
  mul_comm a b := Corner.ext' (mul_comm a.val b.val)

private instance cornerAlgebra {A : Type*} [CommRing A] [Algebra ℂ A] (e : A) (he : e * e = e) :
    Algebra ℂ (Corner e he) where
  algebraMap :=
    { toFun := fun c => ⟨c • e, by rw [smul_mul_assoc, he]⟩
      map_one' := Corner.ext' (one_smul ℂ e)
      map_mul' := fun c d => Corner.ext' (by
        change (c * d) • e = (c • e) * (d • e)
        rw [smul_mul_smul_comm, he])
      map_zero' := Corner.ext' (zero_smul ℂ e)
      map_add' := fun c d => Corner.ext' (add_smul c d e) }
  smul c x := ⟨c • x.val, by rw [smul_mul_assoc, x.prop]⟩
  commutes' _ _ := mul_comm _ _
  smul_def' c x := Corner.ext' (by
    change c • x.val = (c • e) * x.val
    rw [smul_mul_assoc, mul_comm e x.val, x.prop])

private lemma corner_isUnit_iff {A : Type*} [CommRing A] [Algebra ℂ A] {e : A} {he : e * e = e}
    (x : Corner e he) : IsUnit x ↔ IsCornerUnit e x.val := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    exact ⟨v.val, v.prop, congrArg Corner.val huv⟩
  · rintro ⟨y, hy, hxy⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨y, hy⟩, Corner.ext' hxy⟩

private lemma corner_isLocalRing_iff {A : Type*} [CommRing A] [Algebra ℂ A] {e : A} {he : e * e = e} :
    IsLocalRing (Corner e he) ↔ IsLocalCorner e := by
  constructor
  · intro hloc
    have hne : e ≠ 0 := fun h0 => by
      have : (1 : Corner e he) = 0 := Corner.ext' h0
      exact one_ne_zero this
    refine ⟨hne, fun x y hx hy hnx hny => ?_⟩
    have hx' : ¬ IsUnit (⟨x, hx⟩ : Corner e he) := mt (corner_isUnit_iff _).mp hnx
    have hy' : ¬ IsUnit (⟨y, hy⟩ : Corner e he) := mt (corner_isUnit_iff _).mp hny
    have hsum : ¬ IsUnit (⟨x, hx⟩ + ⟨y, hy⟩ : Corner e he) :=
      IsLocalRing.isUnit_or_isUnit_of_isUnit_add |> fun h => by
        intro hu; rcases h hu with h1 | h2
        · exact hx' h1
        · exact hy' h2
    exact mt (corner_isUnit_iff (⟨x, hx⟩ + ⟨y, hy⟩ : Corner e he)).mpr hsum
  · rintro ⟨hne, hadd⟩
    haveI : Nontrivial (Corner e he) :=
      ⟨⟨1, 0, fun h => hne (congrArg Corner.val h)⟩⟩
    exact IsLocalRing.of_nonunits_add fun x y hx hy => by
      have h1 : ¬ IsCornerUnit e x.val := mt (corner_isUnit_iff x).mpr hx
      have h2 : ¬ IsCornerUnit e y.val := mt (corner_isUnit_iff y).mpr hy
      exact mt (corner_isUnit_iff (x + y)).mp (hadd x.val y.val x.prop y.prop h1 h2)

private lemma isPrimitive_of_isLocalCorner {A : Type*} [CommRing A] [Algebra ℂ A]
    {e : A} (he : e * e = e) (hloc : IsLocalCorner e) : IsPrimitiveIdempotent e := by
  haveI : IsLocalRing (Corner e he) := corner_isLocalRing_iff.mpr hloc
  refine ⟨hloc.1, he, fun e₁ e₂ h1 h2 h12 hsum => ?_⟩
  have he₁e : e₁ * e = e₁ := by rw [← hsum, mul_add, h1, h12, add_zero]
  have he₂e : e₂ * e = e₂ := by rw [← hsum, mul_add, mul_comm e₂ e₁, h12, h2, zero_add]
  have hu : IsUnit (⟨e₁, he₁e⟩ + ⟨e₂, he₂e⟩ : Corner e he) := by
    have : (⟨e₁, he₁e⟩ + ⟨e₂, he₂e⟩ : Corner e he) = 1 := Corner.ext' hsum
    rw [this]; exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hu1 | hu2
  · right
    have hmul : (⟨e₁, he₁e⟩ : Corner e he) * ⟨e₂, he₂e⟩ = 0 := Corner.ext' h12
    exact congrArg Corner.val (hu1.mul_right_eq_zero.mp hmul)
  · left
    have hmul : (⟨e₁, he₁e⟩ : Corner e he) * ⟨e₂, he₂e⟩ = 0 := Corner.ext' h12
    exact congrArg Corner.val (hu2.mul_left_eq_zero.mp hmul)

private lemma exists_nontrivial_idem_or_isLocal {A : Type*} [CommRing A] [Algebra ℂ A]
    [Module.Finite ℂ A] [Nontrivial A] :
    IsLocalRing A ∨
      ∃ e₁ e₂ : A, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧
        e₁ * e₂ = 0 ∧ e₁ + e₂ = 1 := by
  by_cases hall : ∀ x : A, ¬ IsUnit x → IsNilpotent x
  · left
    exact IsLocalRing.of_nonunits_add fun x y hx hy hu =>
      by
        have hnil : IsNilpotent (x + y) := (Commute.all x y).isNilpotent_add (hall x hx) (hall y hy)
        obtain ⟨k, hk⟩ := hnil
        have huk : IsUnit ((x + y) ^ k) := hu.pow k
        rw [hk] at huk
        exact not_isUnit_zero huk
  · right
    push_neg at hall
    obtain ⟨x, hnu, hnn⟩ := hall
    let d := Module.finrank ℂ A
    let f : ℕ → Module.End ℂ A := fun k => Algebra.lmul ℂ A (x ^ k)
    have hmono : ∀ k, LinearMap.ker (f k) ≤ LinearMap.ker (f (k + 1)) := by
      intro k v hv
      rw [LinearMap.mem_ker] at hv ⊢
      change x ^ (k + 1) * v = 0
      rw [pow_succ', mul_assoc, show x ^ k * v = 0 from hv, mul_zero]
    have hstab : ∃ k ≤ d, LinearMap.ker (f k) = LinearMap.ker (f (k + 1)) := by
      by_contra hno; push_neg at hno
      have hbound : ∀ k ≤ d + 1, k ≤ Module.finrank ℂ (LinearMap.ker (f k)) := by
        intro k hk; induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have h1 := ih (by omega)
          have h2 := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (hmono k) (hno k (by omega)))
          omega
      have := hbound (d + 1) le_rfl
      have := Submodule.finrank_le (LinearMap.ker (f (d + 1)))
      omega
    obtain ⟨k, _, hk⟩ := hstab
    have h2k : ∀ j, LinearMap.ker (f (k + j)) = LinearMap.ker (f k) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        refine le_antisymm ?_ ?_
        · intro v hv
          rw [LinearMap.mem_ker] at hv
          have h1 : x ^ j * v ∈ LinearMap.ker (f (k + 1)) := by
            rw [LinearMap.mem_ker]; change x ^ (k + 1) * (x ^ j * v) = 0
            rw [← mul_assoc, ← pow_add, show k + 1 + j = k + (j + 1) by omega]; exact hv
          rw [← hk, LinearMap.mem_ker] at h1
          have h2 : v ∈ LinearMap.ker (f (k + j)) := by
            rw [LinearMap.mem_ker]; change x ^ (k + j) * v = 0; rw [pow_add, mul_assoc]; exact h1
          exact ih ▸ h2
        · intro v hv
          have : ∀ m, LinearMap.ker (f k) ≤ LinearMap.ker (f (k + m)) := fun m => by
            induction m with
            | zero => simp
            | succ m ihm => exact ihm.trans (hmono (k + m))
          exact this (j + 1) hv
    have hinf : LinearMap.ker (f k) ⊓ LinearMap.range (f k) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro v ⟨hker, w, rfl⟩
      change f k (f k w) = 0 at hker
      have hw : w ∈ LinearMap.ker (f (k + k)) := by
        rw [LinearMap.mem_ker]; change x ^ (k + k) * w = 0; rw [pow_add, mul_assoc]; exact hker
      rw [h2k k, LinearMap.mem_ker] at hw
      exact hw
    have hcompl : IsCompl (LinearMap.ker (f k)) (LinearMap.range (f k)) := by
      refine ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr ?_⟩
      apply Submodule.eq_top_of_finrank_eq
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (f k)) (LinearMap.range (f k))
      rw [hinf, finrank_bot, add_zero] at hsup
      rw [hsup]
      exact (add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker (f k))
    have h1 : (1 : A) ∈ LinearMap.ker (f k) ⊔ LinearMap.range (f k) := by
      rw [codisjoint_iff.mp hcompl.2]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := h1
    have horth : e₁ * e₂ = 0 := by
      have hm1 : e₁ * e₂ ∈ LinearMap.ker (f k) := by
        rw [LinearMap.mem_ker] at he₁ ⊢
        change x ^ k * (e₁ * e₂) = 0
        rw [← mul_assoc, show x ^ k * e₁ = 0 from he₁, zero_mul]
      have hm2 : e₁ * e₂ ∈ LinearMap.range (f k) := by
        obtain ⟨w, hw⟩ := he₂
        refine ⟨e₁ * w, ?_⟩
        change x ^ k * (e₁ * w) = e₁ * e₂
        rw [← hw]; change x ^ k * (e₁ * w) = e₁ * (x ^ k * w); ring
      exact ((Submodule.eq_bot_iff _).mp hinf) _ ⟨hm1, hm2⟩
    have h1i : e₁ * e₁ = e₁ := by
      have := congrArg (e₁ * ·) hsum; rw [mul_one, mul_add, horth, add_zero] at this; exact this
    have h2i : e₂ * e₂ = e₂ := by
      have := congrArg (· * e₂) hsum; rw [one_mul, add_mul, horth, zero_add] at this; exact this
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      have hker0 : LinearMap.ker (f 0) = ⊥ := by ext z; simp [f]
      rw [hker0] at hk
      have hinj : Function.Injective (Algebra.lmul ℂ A x) := by
        intro u v huv
        have : u - v ∈ LinearMap.ker (f 1) := by
          rw [LinearMap.mem_ker]; change x ^ 1 * (u - v) = 0
          rw [pow_one, mul_sub]; change Algebra.lmul ℂ A x u - Algebra.lmul ℂ A x v = 0
          exact sub_eq_zero.mpr huv
        rw [← hk, Submodule.mem_bot] at this
        exact sub_eq_zero.mp this
      obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
      exact hnu (isUnit_iff_exists_inv.mpr ⟨z, hz⟩)
    have h1ne : e₁ ≠ 0 := fun h0 => by
      rw [h0, zero_add] at hsum
      obtain ⟨w, hw⟩ := hsum ▸ he₂
      change x ^ k * w = 1 at hw
      have hxk : x * (x ^ (k - 1) * w) = 1 := by
        rw [← mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]; exact hw
      exact hnu (isUnit_iff_exists_inv.mpr ⟨x ^ (k - 1) * w, hxk⟩)
    have h2ne : e₂ ≠ 0 := fun h0 => by
      rw [h0, add_zero] at hsum
      rw [hsum, LinearMap.mem_ker] at he₁
      change x ^ k * 1 = 0 at he₁
      exact hnn ⟨k, by simpa using he₁⟩
    exact ⟨e₁, e₂, h1ne, h2ne, h1i, h2i, horth, hsum⟩

private lemma local_decomp_exists :
    ∀ (n : ℕ) {A : Type*} [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A],
      Module.finrank ℂ A ≤ n →
      ∃ (s : ℕ) (e : Fin s → A),
        (∀ i, IsPrimitiveIdempotent (e i)) ∧
        (∑ i, e i = 1) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i, IsLocalCorner (e i)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A _ _ _ hfin
    by_cases hnt : Nontrivial A
    · rcases exists_nontrivial_idem_or_isLocal (A := A) with hloc | ⟨e₁, e₂, h1ne, h2ne, h1i, h2i, horth, hsum⟩
      · refine ⟨1, fun _ => 1, ?_, by simp, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
        · intro _; refine isPrimitive_of_isLocalCorner (mul_one 1) ?_
          have hlc : IsLocalCorner (1 : A) := by
            refine ⟨one_ne_zero, fun x y _ _ hnx hny hnu => ?_⟩
            have hx' : ¬ IsUnit x := fun hu => hnx ⟨(hu.unit⁻¹ : Aˣ), mul_one _, hu.mul_val_inv⟩
            have hy' : ¬ IsUnit y := fun hu => hny ⟨(hu.unit⁻¹ : Aˣ), mul_one _, hu.mul_val_inv⟩
            obtain ⟨z, _, hxz⟩ := hnu
            have huxy : IsUnit (x + y) := isUnit_iff_exists_inv.mpr ⟨z, hxz⟩
            rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add huxy with hx | hy
            · exact hx' hx
            · exact hy' hy
          exact hlc
        · intro _
          refine ⟨one_ne_zero, fun x y _ _ hnx hny hnu => ?_⟩
          have hx' : ¬ IsUnit x := fun hu => hnx ⟨(hu.unit⁻¹ : Aˣ), mul_one _, hu.mul_val_inv⟩
          have hy' : ¬ IsUnit y := fun hu => hny ⟨(hu.unit⁻¹ : Aˣ), mul_one _, hu.mul_val_inv⟩
          obtain ⟨z, _, hxz⟩ := hnu
          rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (isUnit_iff_exists_inv.mpr ⟨z, hxz⟩) with hx | hy
          · exact hx' hx
          · exact hy' hy
      · let C₁ := Corner e₁ h1i
        let C₂ := Corner e₂ h2i
        let eqv : A ≃ₗ[ℂ] C₁ × C₂ :=
          { toFun := fun a => (⟨a * e₁, by rw [mul_assoc, h1i]⟩, ⟨a * e₂, by rw [mul_assoc, h2i]⟩)
            map_add' := fun a b => Prod.ext (Corner.ext' (add_mul a b e₁)) (Corner.ext' (add_mul a b e₂))
            map_smul' := fun c a => Prod.ext (Corner.ext' (smul_mul_assoc c a e₁)) (Corner.ext' (smul_mul_assoc c a e₂))
            invFun := fun p => p.1.val + p.2.val
            left_inv := fun a => by dsimp; rw [← mul_add, hsum, mul_one]
            right_inv := fun ⟨x, y⟩ => Prod.ext
              (Corner.ext' (by
                dsimp; rw [add_mul, x.prop, ← y.prop, mul_assoc, mul_comm e₂ e₁, horth, mul_zero, add_zero]))
              (Corner.ext' (by
                dsimp; rw [add_mul, y.prop, ← x.prop, mul_assoc, horth, mul_zero, zero_add])) }
        haveI : Module.Finite ℂ C₁ := Module.Finite.of_surjective (LinearMap.fst ℂ C₁ C₂ |>.comp eqv.toLinearMap)
          (Prod.fst_surjective.comp eqv.surjective)
        haveI : Module.Finite ℂ C₂ := Module.Finite.of_surjective (LinearMap.snd ℂ C₁ C₂ |>.comp eqv.toLinearMap)
          (Prod.snd_surjective.comp eqv.surjective)
        haveI : Nontrivial C₁ := ⟨⟨1, 0, fun h => h1ne (congrArg Corner.val h)⟩⟩
        haveI : Nontrivial C₂ := ⟨⟨1, 0, fun h => h2ne (congrArg Corner.val h)⟩⟩
        have hdim : Module.finrank ℂ C₁ + Module.finrank ℂ C₂ = Module.finrank ℂ A := by
          rw [← Module.finrank_prod]; exact eqv.symm.finrank_eq
        have hd1_pos : 0 < Module.finrank ℂ C₁ := Module.finrank_pos
        have hd2_pos : 0 < Module.finrank ℂ C₂ := Module.finrank_pos
        obtain ⟨s₁, f₁, hp₁, hs₁, ho₁, hl₁⟩ := ih (Module.finrank ℂ C₁) (by omega) (A := C₁) le_rfl
        obtain ⟨s₂, f₂, hp₂, hs₂, ho₂, hl₂⟩ := ih (Module.finrank ℂ C₂) (by omega) (A := C₂) le_rfl
        let e : Fin (s₁ + s₂) → A := Fin.append (fun i => (f₁ i).val) (fun j => (f₂ j).val)
        have hmul12 : ∀ (x : C₁) (y : C₂), x.val * y.val = 0 := fun x y => by
          rw [← x.prop, ← y.prop]
          calc x.val * e₁ * (y.val * e₂) = x.val * y.val * (e₁ * e₂) := by ring
            _ = 0 := by rw [horth, mul_zero]
        have hloc_lift : ∀ {e₀ : A} (he₀ : e₀ * e₀ = e₀) (u : Corner e₀ he₀),
            IsLocalCorner u → IsLocalCorner u.val := by
          intro e₀ he₀ u hu
          refine ⟨fun h0 => hu.1 (Corner.ext' h0), fun x y hx hy hnx hny hnu => ?_⟩
          have hxe₀ : x * e₀ = x := by rw [← hx, mul_assoc, u.prop]
          have hye₀ : y * e₀ = y := by rw [← hy, mul_assoc, u.prop]
          have hnx' : ¬ IsCornerUnit u ⟨x, hxe₀⟩ := fun ⟨z, hz, hxz⟩ =>
            hnx ⟨z.val, congrArg Corner.val hz, congrArg Corner.val hxz⟩
          have hny' : ¬ IsCornerUnit u ⟨y, hye₀⟩ := fun ⟨z, hz, hyz⟩ =>
            hny ⟨z.val, congrArg Corner.val hz, congrArg Corner.val hyz⟩
          obtain ⟨z, hz, hxz⟩ := hnu
          have hze₀ : z * e₀ = z := by rw [← hz, mul_assoc, u.prop]
          exact hu.2 ⟨x, hxe₀⟩ ⟨y, hye₀⟩ (Corner.ext' hx) (Corner.ext' hy) hnx' hny'
            ⟨⟨z, hze₀⟩, Corner.ext' hz, Corner.ext' hxz⟩
        refine ⟨s₁ + s₂, e, ?_, ?_, ?_, ?_⟩
        · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simp only [e, Fin.append_left]
            exact isPrimitive_of_isLocalCorner (congrArg Corner.val (hp₁ i).2.1) (hloc_lift h1i (f₁ i) (hl₁ i))
          · simp only [e, Fin.append_right]
            exact isPrimitive_of_isLocalCorner (congrArg Corner.val (hp₂ j).2.1) (hloc_lift h2i (f₂ j) (hl₂ j))
        · rw [Fin.sum_univ_add]
          simp only [e, Fin.append_left, Fin.append_right]
          have hsum1 : ∑ i : Fin s₁, (f₁ i).val = e₁ := by
            have h := congrArg Corner.val hs₁
            have hc : ∀ (t : Finset (Fin s₁)), (∑ i ∈ t, f₁ i).val = ∑ i ∈ t, (f₁ i).val := by
              intro t; induction t using Finset.cons_induction with
              | empty => rfl
              | cons a t ha iht => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f₁ a).val + ·) iht
            rw [hc Finset.univ] at h; exact h
          have hsum2 : ∑ j : Fin s₂, (f₂ j).val = e₂ := by
            have h := congrArg Corner.val hs₂
            have hc : ∀ (t : Finset (Fin s₂)), (∑ j ∈ t, f₂ j).val = ∑ j ∈ t, (f₂ j).val := by
              intro t; induction t using Finset.cons_induction with
              | empty => rfl
              | cons a t ha iht => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f₂ a).val + ·) iht
            rw [hc Finset.univ] at h; exact h
          rw [hsum1, hsum2, hsum]
        · intro k₁ k₂ hk
          revert hk
          refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) k₁
          · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) k₂
            · intro hk; simp only [e, Fin.append_left]
              have : i₁ ≠ i₂ := fun h => hk (congrArg (Fin.castAdd s₂) h)
              exact congrArg Corner.val (ho₁ i₁ i₂ this)
            · intro _; simp only [e, Fin.append_left, Fin.append_right]
              exact hmul12 (f₁ i₁) (f₂ j₂)
          · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) k₂
            · intro _; simp only [e, Fin.append_left, Fin.append_right, mul_comm]
              exact hmul12 (f₁ i₂) (f₂ j₁)
            · intro hk; simp only [e, Fin.append_right]
              have : j₁ ≠ j₂ := fun h => hk (congrArg (Fin.natAdd s₁) h)
              exact congrArg Corner.val (ho₂ j₁ j₂ this)
        · intro k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simp only [e, Fin.append_left]; exact hloc_lift h1i (f₁ i) (hl₁ i)
          · simp only [e, Fin.append_right]; exact hloc_lift h2i (f₂ j) (hl₂ j)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨0, Fin.elim0, fun i => i.elim0, Subsingleton.elim _ _, fun i => i.elim0, fun i => i.elim0⟩

private lemma primitive_idem_split_unique {A : Type*} [CommRing A]
    {s s' : ℕ} (e : Fin s → A) (e' : Fin s' → A)
    (hpe : ∀ i, IsPrimitiveIdempotent (e i)) (hse : ∑ i, e i = 1)
    (hoe : ∀ i j, i ≠ j → e i * e j = 0)
    (hpe' : ∀ j, IsPrimitiveIdempotent (e' j)) (hse' : ∑ j, e' j = 1)
    (hoe' : ∀ j₁ j₂, j₁ ≠ j₂ → e' j₁ * e' j₂ = 0) :
    ∃ σ : Fin s' ≃ Fin s, ∀ j, e' j = e (σ j) := by
  have hmatch : ∀ j : Fin s', ∃ i : Fin s, e' j = e i := by
    intro j
    have hsplit : ∀ (t : Finset (Fin s)),
        (∑ i ∈ t, e' j * e i) * (∑ i ∈ t, e' j * e i) = ∑ i ∈ t, e' j * e i := by
      intro t; induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha iht =>
        rw [Finset.sum_cons, mul_add, add_mul, add_mul, iht]
        have hsq : (e' j * e a) * (e' j * e a) = e' j * e a := by
          calc (e' j * e a) * (e' j * e a) = (e' j * e' j) * (e a * e a) := by ring
            _ = e' j * e a := by rw [(hpe' j).2.1, (hpe a).2.1]
        have hcr : (e' j * e a) * (∑ i ∈ t, e' j * e i) = 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i hi => ?_
          have hne : a ≠ i := fun h => ha (h ▸ hi)
          calc (e' j * e a) * (e' j * e i) = (e' j * e' j) * (e a * e i) := by ring
            _ = 0 := by rw [hoe a i hne, mul_zero]
        rw [hsq, hcr, mul_comm (∑ i ∈ t, e' j * e i) (e' j * e a), hcr, zero_add, add_zero]
    have hsome : ∃ i ∈ (Finset.univ : Finset (Fin s)), e' j * e i = e' j := by
      have htot : ∀ (t : Finset (Fin s)),
          (∑ i ∈ t, e' j * e i) = e' j → ∃ i ∈ t, e' j * e i = e' j := by
        intro t; induction t using Finset.cons_induction with
        | empty =>
          intro h0; simp at h0; exact absurd h0.symm (hpe' j).1
        | cons a t ha iht =>
          intro ht
          rw [Finset.sum_cons] at ht
          have ha_id : (e' j * e a) * (e' j * e a) = e' j * e a := by
            calc _ = (e' j * e' j) * (e a * e a) := by ring
              _ = _ := by rw [(hpe' j).2.1, (hpe a).2.1]
          have horth : (e' j * e a) * (∑ i ∈ t, e' j * e i) = 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i hi => ?_
            have hne : a ≠ i := fun h => ha (h ▸ hi)
            calc _ = (e' j * e' j) * (e a * e i) := by ring
              _ = 0 := by rw [hoe a i hne, mul_zero]
          rcases (hpe' j).2.2 (e' j * e a) (∑ i ∈ t, e' j * e i) ha_id (hsplit t) horth ht with h1 | h2
          · rw [h1, zero_add] at ht
            obtain ⟨i, hi, heq⟩ := iht ht
            exact ⟨i, Finset.mem_cons_of_mem hi, heq⟩
          · rw [h2, add_zero] at ht
            exact ⟨a, Finset.mem_cons_self a t, ht⟩
      exact htot Finset.univ (by rw [← Finset.mul_sum, hse, mul_one])
    obtain ⟨i, _, hi⟩ := hsome
    refine ⟨i, ?_⟩
    have hrest_id : (e i - e' j) * (e i - e' j) = e i - e' j := by
      have : e' j * e i = e' j := hi
      calc (e i - e' j) * (e i - e' j) = e i * e i - 2 * (e' j * e i) + e' j * e' j := by ring
        _ = e i - 2 * e' j + e' j := by rw [(hpe i).2.1, this, (hpe' j).2.1]
        _ = e i - e' j := by ring
    have horth : e' j * (e i - e' j) = 0 := by
      rw [mul_sub, hi, (hpe' j).2.1, sub_self]
    have hadd : e' j + (e i - e' j) = e i := by abel
    rcases (hpe i).2.2 (e' j) (e i - e' j) (hpe' j).2.1 hrest_id horth hadd with h1 | h2
    · exact absurd h1 (hpe' j).1
    · exact sub_eq_zero.mp h2 |>.symm
  choose f hf using hmatch
  have hfinj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    have h0 : e' j₁ * e' j₂ = 0 := hoe' j₁ j₂ hne
    rw [hf j₁, hf j₂, heq, (hpe (f j₂)).2.1] at h0
    exact (hpe (f j₂)).1 h0
  have hfsurj : Function.Surjective f := by
    intro i
    by_contra hni
    push_neg at hni
    have h0 : e i = e i * 1 := (mul_one _).symm
    rw [← hse', Finset.mul_sum] at h0
    have hsum0 : ∑ j : Fin s', e i * e' j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hf j]; exact hoe i (f j) (hni j).symm
    rw [hsum0] at h0
    exact (hpe i).1 h0
  exact ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, hf⟩

private lemma part2 {A : Type*} [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] :
    (∃ (s : ℕ) (e : Fin s → A),
      (∀ i, IsPrimitiveIdempotent (e i)) ∧
      (∑ i, e i = 1) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, IsLocalCorner (e i)) ∧
      (∀ (s' : ℕ) (e' : Fin s' → A),
        (∀ j, IsPrimitiveIdempotent (e' j)) →
        (∑ j, e' j = 1) →
        (∀ j₁ j₂, j₁ ≠ j₂ → e' j₁ * e' j₂ = 0) →
        ∃ σ : Fin s' ≃ Fin s, ∀ j, e' j = e (σ j)) ∧
      (∀ (f : A →ₗ[ℂ] ℂ), IsFrobenius f →
        (∀ i j, i ≠ j → ∀ a b : A, f ((a * e i) * (b * e j)) = 0) ∧
        (∀ i, ∀ a : A, a * e i = a → (∀ b : A, b * e i = b → f (a * b) = 0) → a = 0))) ∧
    (∀ [IsLocalRing A] (f : A →ₗ[ℂ] ℂ), IsFrobenius f →
      Module.finrank ℂ (socle (A := A)) = 1 ∧
      (¬ Nonempty (A ≃ₐ[ℂ] ℂ) →
        (socle (A := A) : Set A) ⊆ (IsLocalRing.maximalIdeal A : Set A))) := by
  constructor
  · obtain ⟨s, e, hpe, hse, hoe, hle⟩ := local_decomp_exists (Module.finrank ℂ A) (A := A) le_rfl
    refine ⟨s, e, hpe, hse, hoe, hle, ?_, ?_⟩
    · intro s' e' hpe' hse' hoe'
      exact primitive_idem_split_unique e e' hpe hse hoe hpe' hse' hoe'
    · intro f hf
      refine ⟨fun i j hij a b => ?_, fun i a ha h0 => ?_⟩
      · have hzero : (a * e i) * (b * e j) = 0 := by
          calc (a * e i) * (b * e j) = (a * b) * (e i * e j) := by ring
            _ = 0 := by rw [hoe i j hij, mul_zero]
        rw [hzero, map_zero]
      · refine hf a fun b => ?_
        have hmul : a * b = a * (b * e i) := by
          calc a * b = (a * e i) * b := by rw [ha]
            _ = a * (b * e i) := by ring
        rw [hmul]
        exact h0 (b * e i) (by rw [mul_assoc, (hpe i).2.1])
  · intro _ f hf
    let b := Module.finBasis ℂ A
    obtain ⟨_, hd, _, _⟩ := part3 f hf b
    have hp1 := part1.{_, _, 0} f b _ hd
    have hloc := hp1.2.2.2
    have hfe_ne : f (euler b (fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j)) ≠ 0 := by
      rw [hp1.2.2.1]
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := A)).ne'
    have he_ne : euler b (fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j) ≠ 0 :=
      fun h0 => hfe_ne (by rw [h0, map_zero])
    have hsoc : socle (A := A) = Submodule.span ℂ {euler b (fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j)} :=
      SetLike.ext' hloc.1
    refine ⟨by rw [hsoc, finrank_span_singleton he_ne], fun hne => ?_⟩
    intro x hx
    change x ∈ {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} at hx
    rw [hloc.1] at hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hloc.2 hne).1

/-! ### Part 4 helpers: Example 4.4 (`ex:contractions`) -/

private lemma part4 {A ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (hf : IsFrobenius f)
    (b : Module.Basis ι ℂ A) :
    let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
    graphEval loopGraph f b = f (euler b d) ∧
    graphEval loopGraph f b = (Module.finrank ℂ A : ℂ) ∧
    graphEval thetaGraph f b = f (euler b d ^ 2) ∧
    (∀ [IsLocalRing A], ¬ Nonempty (A ≃ₐ[ℂ] ℂ) → graphEval thetaGraph f b = 0) := by
  dsimp only
  let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
  obtain ⟨_, hd, _, hcol⟩ := part3 f hf b
  have hp1 := part1.{_, _, 0} f b d hd
  have hinv_sym := gramMatrix_inv_isSymm f b
  have heuler_eq : euler b d = ∑ i, ∑ j, (gramMatrix f b)⁻¹ i j • (b i * b j) := by
    dsimp only [euler, d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  have hloop : graphEval loopGraph f b = f (euler b d) := by
    dsimp only [graphEval]
    have hedges : Finset.univ.image (fun h : Fin 2 => s(h, loopGraph.flip h)) = {s((0 : Fin 2), 1)} := by
      ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl⟩; fin_cases h
        · rfl
        · exact Sym2.eq_swap
      · rintro rfl; exact ⟨0, rfl⟩
    have hfilt : Finset.univ.filter (fun h : Fin 2 => loopGraph.vtx h = ()) = {0, 1} := by
      ext h; fin_cases h <;> simp [loopGraph]
    simp only [Fintype.prod_unique, hedges, Finset.prod_singleton, hfilt,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    let eqv : (ι × ι) ≃ (Fin 2 → ι) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun κ => (κ 0, κ 1)
        left_inv := fun _ => rfl
        right_inv := fun κ => by ext i; fin_cases i <;> rfl }
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    rw [heuler_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : ∏ h ∈ Finset.univ.filter (fun _ : Fin 2 => True), b (eqv (i, j) h) = b i * b j := by
      rw [Finset.filter_true, Fin.prod_univ_two]; rfl
    rw [hp, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hloop_dim : graphEval loopGraph f b = (Module.finrank ℂ A : ℂ) := by
    rw [hloop, hp1.2.2.1]
  have htheta : graphEval thetaGraph f b = f (euler b d ^ 2) := by
    dsimp only [graphEval]
    have hedges : Finset.univ.image (fun h : Fin 6 => s(h, thetaGraph.flip h)) =
        {s((0 : Fin 6), 1), s((2 : Fin 6), 3), s((4 : Fin 6), 5)} := by
      ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl⟩; fin_cases h
        · left; rfl
        · left; exact Sym2.eq_swap
        · right; left; rfl
        · right; left; exact Sym2.eq_swap
        · right; right; rfl
        · right; right; exact Sym2.eq_swap
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨4, rfl⟩
    have hfilt0 : Finset.univ.filter (fun h : Fin 6 => thetaGraph.vtx h = 0) = {0, 2, 4} := by
      ext h; fin_cases h <;> simp [thetaGraph]
    have hfilt1 : Finset.univ.filter (fun h : Fin 6 => thetaGraph.vtx h = 1) = {1, 3, 5} := by
      ext h; fin_cases h <;> simp [thetaGraph]
    have hprod_e : ∀ κ : Fin 6 → ι,
        (∏ e ∈ ({s((0 : Fin 6), 1), s((2 : Fin 6), 3), s((4 : Fin 6), 5)} : Finset (Sym2 (Fin 6))),
          Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (κ h₁) (κ h₂), by
            intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym (κ h₂)) (κ h₁)⟩ e) =
        (gramMatrix f b)⁻¹ (κ 0) (κ 1) * (gramMatrix f b)⁻¹ (κ 2) (κ 3) * (gramMatrix f b)⁻¹ (κ 4) (κ 5) := by
      intro κ
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      change (gramMatrix f b)⁻¹ (κ 0) (κ 1) * ((gramMatrix f b)⁻¹ (κ 2) (κ 3) * (gramMatrix f b)⁻¹ (κ 4) (κ 5)) = _
      ring
    simp_rw [Fin.prod_univ_two, hfilt0, hfilt1, hedges, hprod_e,
      Finset.prod_insert (by decide : (0 : Fin 6) ∉ ({2, 4} : Finset (Fin 6))),
      Finset.prod_insert (by decide : (2 : Fin 6) ∉ ({4} : Finset (Fin 6))),
      Finset.prod_singleton,
      Finset.prod_insert (by decide : (1 : Fin 6) ∉ ({3, 5} : Finset (Fin 6))),
      Finset.prod_insert (by decide : (3 : Fin 6) ∉ ({5} : Finset (Fin 6))),
      Finset.prod_singleton]
    let eqv : ((ι × ι) × (ι × ι) × (ι × ι)) ≃ (Fin 6 → ι) :=
      { toFun := fun ⟨⟨i, p⟩, ⟨j, q⟩, ⟨k, r⟩⟩ => ![i, p, j, q, k, r]
        invFun := fun κ => ((κ 0, κ 1), (κ 2, κ 3), (κ 4, κ 5))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun κ => by ext t; fin_cases t <;> rfl }
    rw [← eqv.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    change ∑ i, ∑ p, ∑ j, ∑ q, ∑ k, ∑ r,
        (f (b i * (b j * b k)) * f (b p * (b q * b r))) *
        ((gramMatrix f b)⁻¹ i p * (gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r) = _
    have hstep1 : ∀ j q k r,
        ∑ i, ∑ p, (f (b i * (b j * b k)) * f (b p * (b q * b r))) *
          ((gramMatrix f b)⁻¹ i p * (gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r) =
        f ((b j * b k) * (b q * b r)) * ((gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r) := by
      intro j q k r
      have := hcol (b j * b k) (b q * b r)
      calc _ = (∑ i, ∑ p, f ((b j * b k) * b i) * (gramMatrix f b)⁻¹ i p * f (b p * (b q * b r))) *
              ((gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [mul_comm (b i) (b j * b k)]; ring
        _ = _ := by rw [this]
    have hreord :
        ∑ i, ∑ p, ∑ j, ∑ q, ∑ k, ∑ r,
          (f (b i * (b j * b k)) * f (b p * (b q * b r))) *
          ((gramMatrix f b)⁻¹ i p * (gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r) =
        ∑ j, ∑ q, ∑ k, ∑ r, ∑ i, ∑ p,
          (f (b i * (b j * b k)) * f (b p * (b q * b r))) *
          ((gramMatrix f b)⁻¹ i p * (gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r) := by
      calc _ = ∑ i, ∑ j, ∑ p, ∑ q, ∑ k, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ p, ∑ q, ∑ k, ∑ r, _ := Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ q, ∑ p, ∑ k, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ q, ∑ i, ∑ p, ∑ k, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ q, ∑ i, ∑ k, ∑ p, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ q, ∑ k, ∑ i, ∑ p, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ q, ∑ k, ∑ i, ∑ r, ∑ p, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j, ∑ q, ∑ k, ∑ r, ∑ i, ∑ p, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord]
    simp_rw [hstep1]
    rw [sq, heuler_eq]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    calc ∑ j, ∑ q, ∑ k, ∑ r, f (b j * b k * (b q * b r)) * ((gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r)
        = ∑ j, ∑ k, ∑ q, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ q, ∑ k, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ q, ∑ k, ∑ r, (gramMatrix f b)⁻¹ j q * (gramMatrix f b)⁻¹ k r * f (b j * b q * (b k * b r)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun r _ => by rw [show b j * b k * (b q * b r) = b j * b q * (b k * b r) by ring, mul_comm]
  have htheta0 : ∀ [IsLocalRing A], ¬ Nonempty (A ≃ₐ[ℂ] ℂ) → graphEval thetaGraph f b = 0 := by
    intro _ hne
    rw [htheta, (hp1.2.2.2.2 hne).2, map_zero]
  exact ⟨hloop, hloop_dim, htheta, htheta0⟩

/-! ### Part 5 helpers: Lemma 4.5 (`lem:graph`) -/

private lemma halfEdge_orient {V H : Type*} [Fintype H] [DecidableEq H]
    (Γ : HalfEdgeGraph V H) :
    ∃ (E : Finset H),
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, s(e₁, Γ.flip e₁) = s(e₂, Γ.flip e₂) → e₁ = e₂) ∧
      (E.image (fun e => s(e, Γ.flip e)) = Finset.univ.image (fun h => s(h, Γ.flip h))) ∧
      (∀ h : H, h ∈ E ∨ Γ.flip h ∈ E) ∧
      (∀ h : H, ¬ (h ∈ E ∧ Γ.flip h ∈ E)) ∧
      Fintype.card H = 2 * E.card ∧
      Γ.edgeCount = E.card := by
  let idx := Fintype.equivFin H
  let E : Finset H := Finset.univ.filter (fun h => (idx h).val < (idx (Γ.flip h)).val)
  have hmem_or : ∀ h : H, h ∈ E ∨ Γ.flip h ∈ E := fun h => by
    have hne : (idx h).val ≠ (idx (Γ.flip h)).val := fun heq =>
      Γ.flip_ne h (idx.injective (Fin.ext heq)).symm
    rcases lt_or_gt_of_ne hne with h1 | h2
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Γ.flip_inv]; exact h2⟩
  have hmem_not : ∀ h : H, ¬ (h ∈ E ∧ Γ.flip h ∈ E) := fun h ⟨h1, h2⟩ => by
    have l1 := (Finset.mem_filter.mp h1).2
    have l2 := (Finset.mem_filter.mp h2).2
    rw [Γ.flip_inv] at l2; omega
  have hinj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, s(e₁, Γ.flip e₁) = s(e₂, Γ.flip e₂) → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd ⟨h2, h1⟩ (hmem_not e₂)
  have himg : E.image (fun e => s(e, Γ.flip e)) = Finset.univ.image (fun h => s(h, Γ.flip h)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, _, rfl⟩; exact ⟨e, rfl⟩
    · rintro ⟨h, rfl⟩
      rcases hmem_or h with h1 | h2
      · exact ⟨h, h1, rfl⟩
      · exact ⟨Γ.flip h, h2, by rw [Γ.flip_inv, Sym2.eq_swap]⟩
  have hcard : Fintype.card H = 2 * E.card := by
    let eqv : (E × Bool) ≃ H :=
      { toFun := fun ⟨e, b⟩ => if b then Γ.flip e.val else e.val
        invFun := fun h =>
          if hh : h ∈ E then (⟨h, hh⟩, false)
          else (⟨Γ.flip h, (hmem_or h).resolve_left hh⟩, true)
        left_inv := fun ⟨⟨e, he⟩, b⟩ => by
          cases b
          · simp [he]
          · change (if hh : Γ.flip e ∈ E then _ else _) = _
            rw [dif_neg (show Γ.flip e ∉ E from fun hf => hmem_not e ⟨he, hf⟩)]
            exact Prod.ext (Subtype.ext (Γ.flip_inv e)) rfl
        right_inv := fun h => by
          by_cases hh : h ∈ E
          · simp [hh]
          · simp only [hh, dite_false, if_true]
            exact Γ.flip_inv h }
    have := Fintype.card_congr eqv
    simp [Fintype.card_prod, Fintype.card_coe, mul_comm] at this
    exact this.symm
  refine ⟨E, hinj, himg, hmem_or, hmem_not, hcard, ?_⟩
  dsimp only [HalfEdgeGraph.edgeCount]
  rw [hcard, Nat.mul_div_right _ two_pos]

private lemma graphEval_sym2_lift {A V H ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A)
    (Γ : HalfEdgeGraph V H) (κ : H → ι) (h : H) :
    Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (κ h₁) (κ h₂), by
      intro h₁ h₂
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (gramMatrix_inv_isSymm f b) (κ h₂)) (κ h₁)⟩ s(h, Γ.flip h) =
    (gramMatrix f b)⁻¹ (κ h) (κ (Γ.flip h)) := rfl

private lemma graphEval_one_vertex {A V H ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (f : A →ₗ[ℂ] ℂ) (b : Module.Basis ι ℂ A) (Γ : HalfEdgeGraph V H)
    (hcard1 : Fintype.card V = 1) :
    let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
    graphEval Γ f b = f (euler b d ^ Γ.edgeCount) := by
  dsimp only
  let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
  have huniq : ∃ v₀ : V, ∀ v : V, v = v₀ := Fintype.card_eq_one_iff.mp hcard1
  letI : Unique V := ⟨⟨Classical.choose huniq⟩, Classical.choose_spec huniq⟩
  obtain ⟨E, hinj, himg, hmem_or, hmem_not, _, hedge⟩ := halfEdge_orient Γ
  rw [hedge]
  let eqv : (E → ι × ι) ≃ (H → ι) :=
    { toFun := fun φ h =>
        if hh : h ∈ E then (φ ⟨h, hh⟩).1
        else (φ ⟨Γ.flip h, (hmem_or h).resolve_left hh⟩).2
      invFun := fun κ e => (κ e.val, κ (Γ.flip e.val))
      left_inv := fun φ => funext fun ⟨e, he⟩ => by
        ext
        · simp [he]
        · change (if hh : Γ.flip e ∈ E then _ else _) = _
          rw [dif_neg (show Γ.flip e ∉ E from fun hf => hmem_not e ⟨he, hf⟩)]
          exact congrArg (fun x => (φ x).2) (Subtype.ext (Γ.flip_inv e))
      right_inv := fun κ => funext fun h => by
        by_cases hh : h ∈ E
        · simp [hh]
        · change (if hh' : h ∈ E then _ else _) = _
          rw [dif_neg hh]; exact congrArg κ (Γ.flip_inv h) }
  dsimp only [graphEval]
  simp only [Fintype.prod_unique,
    show Finset.univ.filter (fun h => Γ.vtx h = default) = Finset.univ by
      ext h; simp [Subsingleton.elim (Γ.vtx h) default]]
  rw [← eqv.sum_comp]
  have hprod_v : ∀ φ : E → ι × ι,
      ∏ h : H, b (eqv φ h) = ∏ e : E, b (φ e).1 * b (φ e).2 := fun φ => by
    let heqv : (E × Bool) ≃ H :=
      { toFun := fun ⟨e, fl⟩ => if fl then Γ.flip e.val else e.val
        invFun := fun h =>
          if hh : h ∈ E then (⟨h, hh⟩, false)
          else (⟨Γ.flip h, (hmem_or h).resolve_left hh⟩, true)
        left_inv := fun ⟨⟨e, he⟩, fl⟩ => by
          cases fl
          · simp [he]
          · change (if hh : Γ.flip e ∈ E then _ else _) = _
            rw [dif_neg (show Γ.flip e ∉ E from fun hf => hmem_not e ⟨he, hf⟩)]
            exact Prod.ext (Subtype.ext (Γ.flip_inv e)) rfl
        right_inv := fun h => by
          by_cases hh : h ∈ E
          · simp [hh]
          · simp only [hh, dite_false, if_true]
            exact Γ.flip_inv h }
    rw [← heqv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
    rw [Fintype.prod_bool]
    have h1 : eqv φ (heqv (⟨e, he⟩, false)) = (φ ⟨e, he⟩).1 := by
      dsimp only [heqv, eqv, Equiv.coe_fn_mk]; simp [he]
    have h2 : eqv φ (heqv (⟨e, he⟩, true)) = (φ ⟨e, he⟩).2 := by
      dsimp only [heqv, eqv, Equiv.coe_fn_mk]
      rw [if_pos rfl, dif_neg (show Γ.flip e ∉ E from fun hf => hmem_not e ⟨he, hf⟩)]
      exact congrArg (fun x => (φ x).2) (Subtype.ext (Γ.flip_inv e))
    rw [h1, h2, mul_comm]
  have hprod_e : ∀ φ : E → ι × ι,
      ∏ e ∈ Finset.univ.image (fun h : H => s(h, Γ.flip h)),
        Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (eqv φ h₁) (eqv φ h₂), by
          intro h₁ h₂; simpa [Matrix.transpose_apply] using
            congrFun (congrFun (gramMatrix_inv_isSymm f b) _) _⟩ e =
      ∏ e : E, (gramMatrix f b)⁻¹ (φ e).1 (φ e).2 := fun φ => by
    rw [← himg, Finset.prod_image hinj, ← Finset.prod_attach E]
    refine Finset.prod_congr rfl fun ⟨e, he⟩ _ => ?_
    rw [graphEval_sym2_lift]
    have h1 : eqv φ e = (φ ⟨e, he⟩).1 := by
      dsimp only [eqv, Equiv.coe_fn_mk]; rw [dif_pos he]
    have h2 : eqv φ (Γ.flip e) = (φ ⟨e, he⟩).2 := by
      dsimp only [eqv, Equiv.coe_fn_mk]
      rw [dif_neg (show Γ.flip e ∉ E from fun hf => hmem_not e ⟨he, hf⟩)]
      exact congrArg (fun x => (φ x).2) (Subtype.ext (Γ.flip_inv e))
    rw [h1, h2]
  simp_rw [hprod_v, hprod_e]
  have heuler_eq : euler b d = ∑ p : ι × ι, (gramMatrix f b)⁻¹ p.1 p.2 • (b p.1 * b p.2) := by
    rw [Fintype.sum_prod_type]
    dsimp only [euler, d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  have hprod_smul : ∀ (s : Finset E) (c : E → ℂ) (g : E → A),
      ∏ e ∈ s, c e • g e = (∏ e ∈ s, c e) • (∏ e ∈ s, g e) := by
    intro s c g; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ih, smul_mul_smul_comm]
  rw [show E.card = Fintype.card E from (Fintype.card_coe E).symm,
    ← Finset.card_univ, ← Finset.prod_const, heuler_eq,
    Fintype.prod_sum, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [hprod_smul Finset.univ, map_smul, smul_eq_mul, mul_comm]

private lemma graphEval_contract_edge {A V H ι : Type*} [CommRing A] [Algebra ℂ A]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (f : A →ₗ[ℂ] ℂ) (hf : IsFrobenius f) (b : Module.Basis ι ℂ A)
    (Γ : HalfEdgeGraph V H) (h₀ : H) (hne : Γ.vtx h₀ ≠ Γ.vtx (Γ.flip h₀)) :
    let v₁ := Γ.vtx h₀
    let v₂ := Γ.vtx (Γ.flip h₀)
    let V' := {v : V // v ≠ v₂}
    let H' := {h : H // h ≠ h₀ ∧ h ≠ Γ.flip h₀}
    let Γ' : HalfEdgeGraph V' H' :=
      { vtx := fun h => ⟨if Γ.vtx h.val = v₂ then v₁ else Γ.vtx h.val,
          by split_ifs with hv; exact hne; exact hv⟩
        flip := fun h => ⟨Γ.flip h.val,
          ⟨fun h1 => h.property.2 (by rw [← Γ.flip_inv h.val, h1]),
           fun h2 => h.property.1 (by rw [← Γ.flip_inv h.val, h2, Γ.flip_inv])⟩⟩
        flip_inv := fun h => Subtype.ext (Γ.flip_inv h.val)
        flip_ne := fun h heq => Γ.flip_ne h.val (congrArg Subtype.val heq) }
    graphEval Γ f b = graphEval Γ' f b := by
  dsimp only
  let v₁ := Γ.vtx h₀
  let v₂ := Γ.vtx (Γ.flip h₀)
  let V' := {v : V // v ≠ v₂}
  let H' := {h : H // h ≠ h₀ ∧ h ≠ Γ.flip h₀}
  let Γ' : HalfEdgeGraph V' H' :=
    { vtx := fun h => ⟨if Γ.vtx h.val = v₂ then v₁ else Γ.vtx h.val,
        by split_ifs with hv; exact hne; exact hv⟩
      flip := fun h => ⟨Γ.flip h.val,
        ⟨fun h1 => h.property.2 (by rw [← Γ.flip_inv h.val, h1]),
         fun h2 => h.property.1 (by rw [← Γ.flip_inv h.val, h2, Γ.flip_inv])⟩⟩
      flip_inv := fun h => Subtype.ext (Γ.flip_inv h.val)
      flip_ne := fun h heq => Γ.flip_ne h.val (congrArg Subtype.val heq) }
  obtain ⟨_, _, _, hcol⟩ := part3 f hf b
  have hinv_sym := gramMatrix_inv_isSymm f b
  have hne_h : h₀ ≠ Γ.flip h₀ := (Γ.flip_ne h₀).symm
  let eqv : ((H' → ι) × ι × ι) ≃ (H → ι) :=
    { toFun := fun ⟨κ', i, j⟩ h =>
        if h1 : h = h₀ then i
        else if h2 : h = Γ.flip h₀ then j
        else κ' ⟨h, h1, h2⟩
      invFun := fun κ => (fun h => κ h.val, κ h₀, κ (Γ.flip h₀))
      left_inv := fun ⟨κ', i, j⟩ => by
        refine Prod.ext (funext fun ⟨h, h1, h2⟩ => by simp [h1, h2]) ?_
        refine Prod.ext (by simp) (by simp [hne_h.symm])
      right_inv := fun κ => funext fun h => by
        dsimp only
        by_cases h1 : h = h₀
        · rw [dif_pos h1, h1]
        · by_cases h2 : h = Γ.flip h₀
          · rw [dif_neg h1, dif_pos h2, h2]
          · rw [dif_neg h1, dif_neg h2] }
  by_cases hι : IsEmpty ι
  · have hzeroA : ∀ a : A, a = 0 := fun a => by
      have := b.sum_repr a
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact this.symm
    have hfz : ∀ a : A, f a = 0 := fun a => by rw [hzeroA a, map_zero]
    have hL : graphEval Γ f b = 0 := by
      dsimp only [graphEval]
      exact Finset.sum_eq_zero fun κ _ => by
        have h0 : ∏ v : V, f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (κ h)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v₁) (hfz _)
        rw [h0, zero_mul]
    have hR : graphEval Γ' f b = 0 := by
      dsimp only [graphEval]
      exact Finset.sum_eq_zero fun κ _ => by
        have h0 : ∏ v : V', f (∏ h ∈ Finset.univ.filter (fun h => Γ'.vtx h = v), b (κ h)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨v₁, hne⟩) (hfz _)
        rw [h0, zero_mul]
    rw [hL, hR]
  rw [not_isEmpty_iff] at hι
  letI : Nonempty ι := hι
  dsimp only [graphEval]
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun κ' _ => ?_
  rw [Fintype.sum_prod_type]
  -- Split vertex products into v₁, v₂, and the rest
  have hv1_mem : v₁ ∈ Finset.univ.erase v₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  let S₁ : Finset H' := Finset.univ.filter (fun h => Γ.vtx h.val = v₁)
  let S₂ : Finset H' := Finset.univ.filter (fun h => Γ.vtx h.val = v₂)
  let a₁ : A := ∏ h ∈ S₁, b (κ' h)
  let a₂ : A := ∏ h ∈ S₂, b (κ' h)
  have hterm : ∀ i j : ι,
      (∏ v : V, f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (eqv (κ', i, j) h))) *
      (∏ e ∈ Finset.univ.image (fun h : H => s(h, Γ.flip h)),
        Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (eqv (κ', i, j) h₁) (eqv (κ', i, j) h₂), by
          intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym _) _⟩ e) =
      (f (a₁ * b i) * (gramMatrix f b)⁻¹ i j * f (b j * a₂)) *
      ((∏ v ∈ (Finset.univ.erase v₂).erase v₁,
        f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (eqv (κ', i, j) h))) *
       (∏ e ∈ Finset.univ.image (fun h : H' => s(h, Γ'.flip h)),
        Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (κ' h₁) (κ' h₂), by
          intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym _) _⟩ e)) := by
    intro i j
    have hpv : (∏ v : V, f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (eqv (κ', i, j) h))) =
        f (a₂ * b j) * f (a₁ * b i) *
        ∏ v ∈ (Finset.univ.erase v₂).erase v₁,
          f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (eqv (κ', i, j) h)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₂),
          ← Finset.mul_prod_erase (Finset.univ.erase v₂) _ hv1_mem, ← mul_assoc]
      congr 1; congr 1
      · congr 1
        have hf2 : Finset.univ.filter (fun h => Γ.vtx h = v₂) =
            insert (Γ.flip h₀) (S₂.image Subtype.val) := by
          ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, S₂]
          constructor
          · intro hv
            by_cases hh : h = Γ.flip h₀
            · exact Or.inl hh
            · have hh0 : h ≠ h₀ := fun h0 => by rw [h0] at hv; exact hne hv
              exact Or.inr ⟨⟨h, hh0, hh⟩, hv, rfl⟩
          · rintro (rfl | ⟨⟨h', _, _⟩, hv, rfl⟩)
            · rfl
            · exact hv
        rw [hf2, Finset.prod_insert (by simp [S₂]), Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [mul_comm, show eqv (κ', i, j) (Γ.flip h₀) = j by simp [eqv, hne_h.symm]]
        congr 1; refine Finset.prod_congr rfl fun ⟨h', h1, h2⟩ _ => ?_
        simp [eqv, h1, h2]
      · congr 1
        have hf1 : Finset.univ.filter (fun h => Γ.vtx h = v₁) =
            insert h₀ (S₁.image Subtype.val) := by
          ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, S₁]
          constructor
          · intro hv
            by_cases hh : h = h₀
            · exact Or.inl hh
            · have hh1 : h ≠ Γ.flip h₀ := fun h1 => hne (hv.symm.trans (h1 ▸ rfl))
              exact Or.inr ⟨⟨h, hh, hh1⟩, hv, rfl⟩
          · rintro (rfl | ⟨⟨h', _, _⟩, hv, rfl⟩)
            · rfl
            · exact hv
        rw [hf1, Finset.prod_insert (by simp [S₁]), Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [mul_comm, show eqv (κ', i, j) h₀ = i by simp [eqv]]
        congr 1; refine Finset.prod_congr rfl fun ⟨h', h1, h2⟩ _ => ?_
        simp [eqv, h1, h2]
    have hpe : (∏ e ∈ Finset.univ.image (fun h : H => s(h, Γ.flip h)),
        Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (eqv (κ', i, j) h₁) (eqv (κ', i, j) h₂), by
          intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym _) _⟩ e) =
        (gramMatrix f b)⁻¹ i j *
        ∏ e ∈ Finset.univ.image (fun h : H' => s(h, Γ'.flip h)),
          Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (κ' h₁) (κ' h₂), by
            intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym _) _⟩ e := by
      let emb : Sym2 H' ↪ Sym2 H :=
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      have himg_eq : Finset.univ.image (fun h : H => s(h, Γ.flip h)) =
          insert s(h₀, Γ.flip h₀) ((Finset.univ.image (fun h : H' => s(h, Γ'.flip h))).map emb) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h, rfl⟩
          by_cases h1 : h = h₀
          · subst h1; exact Or.inl rfl
          · by_cases h2 : h = Γ.flip h₀
            · subst h2; exact Or.inl (by rw [Γ.flip_inv, Sym2.eq_swap])
            · exact Or.inr ⟨s(⟨h, h1, h2⟩, Γ'.flip ⟨h, h1, h2⟩), ⟨⟨h, h1, h2⟩, rfl⟩, rfl⟩
        · rintro (rfl | ⟨y, ⟨h', rfl⟩, rfl⟩)
          · exact ⟨h₀, rfl⟩
          · exact ⟨h'.val, rfl⟩
      have hnotmem : s(h₀, Γ.flip h₀) ∉
          (Finset.univ.image (fun h : H' => s(h, Γ'.flip h))).map emb := by
        simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
          emb, Function.Embedding.coeFn_mk, not_exists, not_and]
        rintro _ ⟨h', _, rfl⟩ heq
        change s(h'.val, Γ.flip h'.val) = s(h₀, Γ.flip h₀) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact h'.property.1 ha
        · exact h'.property.2 ha
      rw [himg_eq, Finset.prod_insert hnotmem, Finset.prod_map]
      congr 1
      · change (gramMatrix f b)⁻¹ (eqv (κ', i, j) h₀) (eqv (κ', i, j) (Γ.flip h₀)) = _
        simp [eqv, hne_h.symm]
      · refine Finset.prod_congr rfl fun y hy => ?_
        obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hy
        change (gramMatrix f b)⁻¹ (eqv (κ', i, j) h'.val) (eqv (κ', i, j) (Γ.flip h'.val)) =
          (gramMatrix f b)⁻¹ (κ' h') (κ' (Γ'.flip h'))
        have hf' := (Γ'.flip h').property
        have hv' : (Γ'.flip h').val = Γ.flip h'.val := rfl
        dsimp only [eqv, Equiv.coe_fn_mk]
        rw [dif_neg h'.property.1, dif_neg h'.property.2, dif_neg hf'.1, dif_neg hf'.2]
    rw [hpv, hpe, mul_comm a₂ (b j)]; ring
  simp_rw [hterm]
  have hpull : ∀ (c : ℂ),
      (∑ i, ∑ j, (f (a₁ * b i) * (gramMatrix f b)⁻¹ i j * f (b j * a₂)) * c) = f (a₁ * a₂) * c := by
    intro c
    simp_rw [← Finset.sum_mul, hcol a₁ a₂]
  have hrest_eq : ∀ (i j : ι),
      ∏ v ∈ (Finset.univ.erase v₂).erase v₁,
        f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v), b (eqv (κ', i, j) h)) =
      ∏ v ∈ (Finset.univ.erase v₂).erase v₁,
        f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v),
          b (eqv (κ', Classical.arbitrary ι, Classical.arbitrary ι) h)) := by
    intro i j
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv1 : v ≠ v₁ := (Finset.mem_erase.mp hv).1
    have hv2 : v ≠ v₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    congr 1; refine Finset.prod_congr rfl fun h hh => ?_
    have hvh : Γ.vtx h = v := (Finset.mem_filter.mp hh).2
    have h1 : h ≠ h₀ := fun heq => hv1 (hvh.symm.trans (heq ▸ rfl))
    have h2 : h ≠ Γ.flip h₀ := fun heq => hv2 (hvh.symm.trans (heq ▸ rfl))
    simp [eqv, h1, h2]
  simp_rw [hrest_eq, ← mul_assoc]
  have hpull2 : ∀ (c₁ c₂ : ℂ),
      (∑ i, ∑ j, f (a₁ * b i) * (gramMatrix f b)⁻¹ i j * f (b j * a₂) * c₁ * c₂) =
      f (a₁ * a₂) * c₁ * c₂ := by
    intro c₁ c₂
    calc _ = (∑ i, ∑ j, f (a₁ * b i) * (gramMatrix f b)⁻¹ i j * f (b j * a₂)) * c₁ * c₂ := by
          simp_rw [Finset.sum_mul]
      _ = f (a₁ * a₂) * c₁ * c₂ := by rw [hcol a₁ a₂]
  rw [hpull2]
  have hprod_v' :
      ∏ v : V', f (∏ h ∈ Finset.univ.filter (fun h => Γ'.vtx h = v), b (κ' h)) =
      f (a₁ * a₂) *
      ∏ v ∈ (Finset.univ.erase v₂).erase v₁,
        f (∏ h ∈ Finset.univ.filter (fun h => Γ.vtx h = v),
          b (eqv (κ', Classical.arbitrary ι, Classical.arbitrary ι) h)) := by
    let v₁' : V' := ⟨v₁, hne⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₁')]
    congr 1
    · congr 1
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun h _ h1 h2 => hne (h1.symm.trans h2)
      have hunion : Finset.univ.filter (fun h => Γ'.vtx h = v₁') = S₁ ∪ S₂ := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
          Subtype.ext_iff, Γ', v₁']
        split_ifs with hv
        · exact ⟨fun _ => Or.inr hv, fun _ => Subtype.ext (by simp [hv])⟩
        · exact ⟨fun h1 => Or.inl (by simpa [hv] using congrArg Subtype.val h1),
            fun h1 => h1.elim (fun ha => Subtype.ext (by simpa [hv] using ha)) (fun h2 => absurd h2 hv)⟩
      rw [hunion, Finset.prod_union hdisj]
    · refine Finset.prod_bij (fun v _ => v.val)
        (fun v hv => by
          have hv1 : v.val ≠ v₁ := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
          exact Finset.mem_erase.mpr ⟨hv1, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => by
          have hv1 := (Finset.mem_erase.mp hv).1
          have hv2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          exact ⟨⟨v, hv2⟩, Finset.mem_erase.mpr ⟨fun h => hv1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
        (fun v hv => by
          have hv1 : v.val ≠ v₁ := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
          congr 1
          refine Finset.prod_bij (fun h _ => h.val)
            (fun h hh => by
              have := congrArg Subtype.val (Finset.mem_filter.mp hh).2
              dsimp [Γ'] at this; split_ifs at this with h2
              · exact absurd this.symm hv1
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun h hh => by
              have hvh := (Finset.mem_filter.mp hh).2
              have h1 : h ≠ h₀ := fun heq => hv1 (hvh.symm.trans (heq ▸ rfl))
              have h2 : h ≠ Γ.flip h₀ := fun heq => v.property (hvh.symm.trans (heq ▸ rfl))
              exact ⟨⟨h, h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                apply Subtype.ext; dsimp [Γ']; rw [if_neg (by rw [hvh]; exact v.property), hvh]⟩, rfl⟩)
            (fun h hh => by
              simp [eqv, h.property.1, h.property.2]))
  rw [hprod_v', mul_assoc]

private lemma graph_connected_eval :
    ∀ (n : ℕ) {A ι V H : Type*} [CommRing A] [Algebra ℂ A]
      [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
      (f : A →ₗ[ℂ] ℂ) (_ : IsFrobenius f) (b : Module.Basis ι ℂ A)
      (Γ : HalfEdgeGraph V H) (_ : Fintype.card V = n)
      (_ : ∀ v : V, 2 ≤ Γ.deg v) (_ : IsConnectedGraph Γ),
      let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
      Fintype.card V ≤ Γ.edgeCount ∧
      graphEval Γ f b = f (euler b d ^ (Γ.edgeCount - Fintype.card V + 1)) := by
  intro n
  induction n with
  | zero =>
    intro A ι V H _ _ _ _ _ _ _ _ _ _ _ Γ hcard _ hconn
    exact absurd (Fintype.card_pos_iff.mpr hconn.1) (by omega)
  | succ n ih =>
    intro A ι V H _ _ _ _ _ _ _ _ f hf b Γ hcard hdeg hconn
    dsimp only
    let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
    have hsum_deg : 2 * Γ.edgeCount = ∑ v : V, Γ.deg v := by
      obtain ⟨_, _, _, _, _, hcardH, hedge⟩ := halfEdge_orient Γ
      rw [hedge, ← hcardH]
      dsimp only [HalfEdgeGraph.deg]
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset H))
        (t := (Finset.univ : Finset V)) (f := Γ.vtx) (fun _ _ => Finset.mem_univ _)
      rw [← Finset.card_univ, this]
    have hle : Fintype.card V ≤ Γ.edgeCount := by
      have : 2 * Fintype.card V ≤ ∑ v : V, Γ.deg v := by
        calc 2 * Fintype.card V = ∑ _ : V, 2 := by simp [mul_comm]
          _ ≤ ∑ v : V, Γ.deg v := Finset.sum_le_sum fun v _ => hdeg v
      omega
    rcases n with _ | m
    · exact ⟨hle, by rw [hcard, show Γ.edgeCount - 1 + 1 = Γ.edgeCount by omega]; exact graphEval_one_vertex f b Γ hcard⟩
    · haveI : Nonempty V := hconn.1
      have hne_pair : ∃ v₁ v₂ : V, v₁ ≠ v₂ := by
        by_contra hno; push Not at hno
        haveI : Subsingleton V := ⟨hno⟩
        have := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton V)
        omega
      obtain ⟨u₀, w₀, huw⟩ := hne_pair
      have hcross : ∃ h₀ : H, Γ.vtx h₀ ≠ Γ.vtx (Γ.flip h₀) := by
        have haux : ∀ u w : V, Relation.ReflTransGen (graphAdj Γ) u w → u ≠ w →
            ∃ h₀ : H, Γ.vtx h₀ ≠ Γ.vtx (Γ.flip h₀) := by
          intro u w hpath
          induction hpath with
          | refl => intro h; exact absurd rfl h
          | @tail x y _ hstep ihp =>
            obtain ⟨h, hx, hy⟩ := hstep
            intro huy
            by_cases hxy : x = y
            · exact ihp (by rwa [hxy])
            · exact ⟨h, by rw [hx, hy]; exact hxy⟩
        exact haux u₀ w₀ (hconn.2 u₀ w₀) huw
      obtain ⟨h₀, hne_h0⟩ := hcross
      let v₁ := Γ.vtx h₀
      let v₂ := Γ.vtx (Γ.flip h₀)
      let V' := {v : V // v ≠ v₂}
      let H' := {h : H // h ≠ h₀ ∧ h ≠ Γ.flip h₀}
      let Γ' : HalfEdgeGraph V' H' :=
        { vtx := fun h => ⟨if Γ.vtx h.val = v₂ then v₁ else Γ.vtx h.val,
            by split_ifs with hv; exact hne_h0; exact hv⟩
          flip := fun h => ⟨Γ.flip h.val,
            ⟨fun h1 => h.property.2 (by rw [← Γ.flip_inv h.val, h1]),
             fun h2 => h.property.1 (by rw [← Γ.flip_inv h.val, h2, Γ.flip_inv])⟩⟩
          flip_inv := fun h => Subtype.ext (Γ.flip_inv h.val)
          flip_ne := fun h heq => Γ.flip_ne h.val (congrArg Subtype.val heq) }
      have hcardV' : Fintype.card V' = m + 1 := by
        have h1 : Fintype.card V' = (Finset.univ.erase v₂).card := by
          refine Fintype.card_of_subtype (Finset.univ.erase v₂) ?_
          intro v; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v₂), Finset.card_univ]
        omega
      have hcardH' : Fintype.card H' = Fintype.card H - 2 := by
        have hne_pair_h : h₀ ≠ Γ.flip h₀ := (Γ.flip_ne h₀).symm
        have hc : (Finset.univ.filter (fun h : H => ¬ (h ≠ h₀ ∧ h ≠ Γ.flip h₀))).card = 2 := by
          have : Finset.univ.filter (fun h : H => ¬ (h ≠ h₀ ∧ h ≠ Γ.flip h₀)) = {h₀, Γ.flip h₀} := by
            ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [this, Finset.card_pair hne_pair_h]
        have h1 : Fintype.card H' = (Finset.univ.filter (fun h : H => h ≠ h₀ ∧ h ≠ Γ.flip h₀)).card :=
          Fintype.card_subtype _
        have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
          (p := fun h : H => h ≠ h₀ ∧ h ≠ Γ.flip h₀)
        rw [Finset.card_univ, hc] at h2
        omega
      have hedge' : Γ'.edgeCount = Γ.edgeCount - 1 := by
        obtain ⟨_, _, _, _, _, hcardH, hedge⟩ := halfEdge_orient Γ
        dsimp only [HalfEdgeGraph.edgeCount]
        rw [hcardH', hcardH]
        omega
      have hdeg' : ∀ v : V', 2 ≤ Γ'.deg v := by
        intro v
        dsimp only [HalfEdgeGraph.deg]
        by_cases hv : v.val = v₁
        · let S₁ : Finset H := (Finset.univ.filter (fun h => Γ.vtx h = v₁)).erase h₀
          let S₂ : Finset H := (Finset.univ.filter (fun h => Γ.vtx h = v₂)).erase (Γ.flip h₀)
          have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun h h1 h2 =>
            hne_h0 ((Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2)
          have hc1 : 1 ≤ S₁.card := by
            have h1 := Finset.card_erase_of_mem (s := Finset.univ.filter (fun h => Γ.vtx h = v₁))
              (a := h₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, rfl⟩)
            have h2 := hdeg v₁; dsimp [HalfEdgeGraph.deg] at h2
            dsimp [S₁]; omega
          have hc2 : 1 ≤ S₂.card := by
            have h1 := Finset.card_erase_of_mem (s := Finset.univ.filter (fun h => Γ.vtx h = v₂))
              (a := Γ.flip h₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ (Γ.flip h₀), rfl⟩)
            have h2 := hdeg v₂; dsimp [HalfEdgeGraph.deg] at h2
            dsimp [S₂]; omega
          have hbij : (S₁ ∪ S₂).card = (Finset.univ.filter (fun h => Γ'.vtx h = v)).card := by
            refine Finset.card_bij (fun h hh => ⟨h, by
                rcases Finset.mem_union.mp hh with h1 | h2
                · exact ⟨(Finset.mem_erase.mp h1).1, fun heq => hne_h0
                    ((Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2.symm.trans (heq ▸ rfl))⟩
                · exact ⟨fun heq => by
                    have hv2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2
                    rw [heq] at hv2; exact hne_h0 hv2,
                    (Finset.mem_erase.mp h2).1⟩⟩)
              (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
                dsimp [Γ']; rw [hv]; rcases Finset.mem_union.mp hh with h1 | h2
                · rw [if_neg (by rw [(Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2]; exact hne_h0)]
                  exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2
                · rw [if_pos (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2])⟩)
              (fun _ _ _ _ heq => congrArg Subtype.val heq)
              (fun h hh => by
                have hvh := congrArg Subtype.val (Finset.mem_filter.mp hh).2
                dsimp [Γ'] at hvh; rw [hv] at hvh
                by_cases h2 : Γ.vtx h.val = v₂
                · exact ⟨h.val, Finset.mem_union_right _ (Finset.mem_erase.mpr
                    ⟨h.property.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩), Subtype.ext rfl⟩
                · rw [if_neg h2] at hvh
                  exact ⟨h.val, Finset.mem_union_left _ (Finset.mem_erase.mpr
                    ⟨h.property.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvh⟩⟩), Subtype.ext rfl⟩)
          rw [← hbij, Finset.card_union_of_disjoint hdisj]; omega
        · have hbij : (Finset.univ.filter (fun h => Γ.vtx h = v.val)).card =
              (Finset.univ.filter (fun h => Γ'.vtx h = v)).card :=
            Finset.card_bij (fun h hh => ⟨h,
                ⟨fun heq => hv ((Finset.mem_filter.mp hh).2.symm.trans (heq ▸ rfl)),
                 fun heq => v.property ((Finset.mem_filter.mp hh).2.symm.trans (heq ▸ rfl))⟩⟩)
              (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
                dsimp [Γ']; rw [if_neg (by rw [(Finset.mem_filter.mp hh).2]; exact v.property)]
                exact (Finset.mem_filter.mp hh).2)⟩)
              (fun _ _ _ _ heq => congrArg Subtype.val heq)
              (fun h hh => by
                have hvh := congrArg Subtype.val (Finset.mem_filter.mp hh).2
                dsimp [Γ'] at hvh; split_ifs at hvh with h2
                · exact absurd hvh.symm hv
                · exact ⟨h.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvh⟩, Subtype.ext rfl⟩)
          rw [← hbij]; exact hdeg v.val
      have hconn' : IsConnectedGraph Γ' := by
        refine ⟨⟨⟨v₁, hne_h0⟩⟩, fun a b => ?_⟩
        have hmerge : ∀ x y : V, Relation.ReflTransGen (graphAdj Γ) x y →
            Relation.ReflTransGen (graphAdj Γ')
              ⟨if x = v₂ then v₁ else x, by split_ifs with h; exact hne_h0; exact h⟩
              ⟨if y = v₂ then v₁ else y, by split_ifs with h; exact hne_h0; exact h⟩ := by
          intro x y hxy
          induction hxy with
          | refl => exact Relation.ReflTransGen.refl
          | @tail p q _ hstep ihp =>
            obtain ⟨h, hp, hq⟩ := hstep
            by_cases h1 : h = h₀
            · subst h1
              have hp1 : p = v₁ := hp.symm
              have hq2 : q = v₂ := hq.symm
              have hgoal := ihp
              convert hgoal using 1
              apply Subtype.ext; dsimp
              rw [hq2, hp1, if_pos rfl, if_neg hne_h0]
            · by_cases h2 : h = Γ.flip h₀
              · subst h2
                have hp2 : p = v₂ := hp.symm
                have hq1 : q = v₁ := by rw [Γ.flip_inv] at hq; exact hq.symm
                have hgoal := ihp
                convert hgoal using 1
                apply Subtype.ext; dsimp
                rw [hq1, hp2, if_neg hne_h0, if_pos rfl]
              · refine ihp.tail ⟨⟨h, h1, h2⟩, ?_, ?_⟩
                · apply Subtype.ext; dsimp [Γ']; rw [hp]
                · apply Subtype.ext; dsimp [Γ']; rw [hq]
        have := hmerge a.val b.val (hconn.2 a.val b.val)
        simpa [a.property, b.property] using this
      have ⟨_, hrec⟩ := ih f hf b Γ' hcardV' hdeg' hconn'
      refine ⟨hle, ?_⟩
      rw [graphEval_contract_edge f hf b Γ h₀ hne_h0, hrec, hedge', hcardV', hcard]
      congr 2; omega

private lemma part5 {A ι V H : Type*} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
    (f : A →ₗ[ℂ] ℂ) (hf : IsFrobenius f) (b : Module.Basis ι ℂ A)
    (Γ : HalfEdgeGraph V H) (hdeg : ∀ v : V, 2 ≤ Γ.deg v) :
    let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
    (IsConnectedGraph Γ →
      Fintype.card V ≤ Γ.edgeCount ∧
      graphEval Γ f b = f (euler b d ^ (Γ.edgeCount - Fintype.card V + 1)) ∧
      (∀ [IsLocalRing A], ¬ Nonempty (A ≃ₐ[ℂ] ℂ) →
        (∃ v : V, 2 < Γ.deg v) → graphEval Γ f b = 0)) ∧
    (∀ [Fintype (graphComp Γ)],
      graphEval Γ f b =
        ∏ c : graphComp Γ,
          letI := Classical.propDecidable
          graphEval (Γ.restrictComp c) f b) := by
  dsimp only
  let d : ι → A := fun i => ∑ j, (gramMatrix f b)⁻¹ i j • b j
  have hinv_sym := gramMatrix_inv_isSymm f b
  constructor
  · intro hconn
    obtain ⟨hle, heval⟩ := graph_connected_eval (Fintype.card V) f hf b Γ rfl hdeg hconn
    refine ⟨hle, heval, ?_⟩
    intro _ hne ⟨v₀, hv₀⟩
    obtain ⟨_, _, _, _, _, hcardH, hedge⟩ := halfEdge_orient Γ
    have hsum_deg : 2 * Γ.edgeCount = ∑ v : V, Γ.deg v := by
      rw [hedge, ← hcardH]
      dsimp only [HalfEdgeGraph.deg]
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset H))
        (t := (Finset.univ : Finset V)) (f := Γ.vtx) (fun _ _ => Finset.mem_univ _)
      rw [← Finset.card_univ, this]
    have hgt : 2 * Fintype.card V < ∑ v : V, Γ.deg v := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      have hrest : ∑ v ∈ Finset.univ.erase v₀, 2 ≤ ∑ v ∈ Finset.univ.erase v₀, Γ.deg v :=
        Finset.sum_le_sum fun v _ => hdeg v
      have hcard_er : (Finset.univ.erase v₀).card + 1 = Fintype.card V := by
        haveI : Nonempty V := hconn.1
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
        exact Nat.sub_add_cancel Fintype.card_pos
      simp [mul_comm] at hrest
      omega
    have hexp_ge2 : 2 ≤ Γ.edgeCount - Fintype.card V + 1 := by omega
    obtain ⟨_, hd, _, _⟩ := part3 f hf b
    have he2 : euler b d ^ 2 = 0 := ((part1.{_, _, 0} f b d hd).2.2.2.2 hne).2
    rw [heval, show Γ.edgeCount - Fintype.card V + 1 = 2 + (Γ.edgeCount - Fintype.card V - 1) by omega,
      pow_add, he2, zero_mul, map_zero]
  · intro _
    symm
    let compOf : H → graphComp Γ := fun h => Quot.mk _ (Γ.vtx h)
    letI : DecidableEq (graphComp Γ) := Classical.decEq _
    letI : ∀ c : graphComp Γ, DecidablePred (fun v : V => Quot.mk _ v = c) := fun _ => Classical.decPred _
    letI : ∀ c : graphComp Γ, DecidablePred (fun h : H => Quot.mk _ (Γ.vtx h) = c) := fun _ => Classical.decPred _
    let eqvκ : (∀ c : graphComp Γ, {h : H // Quot.mk _ (Γ.vtx h) = c} → ι) ≃ (H → ι) :=
      { toFun := fun φ h => φ (compOf h) ⟨h, rfl⟩
        invFun := fun κ c h => κ h.val
        left_inv := fun φ => funext fun c => funext fun ⟨h, hh⟩ => by subst hh; rfl
        right_inv := fun κ => funext fun h => rfl }
    have hcomp_eq : ∀ c : graphComp Γ,
        (letI := Classical.propDecidable; graphEval (Γ.restrictComp c) f b) =
        ∑ κ : ({h : H // Quot.mk _ (Γ.vtx h) = c} → ι),
          (∏ v : {v : V // Quot.mk _ v = c},
            f (∏ h ∈ Finset.univ.filter (fun h => (Γ.restrictComp c).vtx h = v), b (κ h))) *
          (∏ e ∈ Finset.univ.image (fun h : {h : H // Quot.mk _ (Γ.vtx h) = c} => s(h, (Γ.restrictComp c).flip h)),
            Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (κ h₁) (κ h₂), by
              intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym _) _⟩ e) := by
      intro c
      dsimp only [graphEval]
      refine Finset.sum_congr (by ext κ; simp) fun κ _ => ?_
      congr 1
      · refine Finset.prod_congr (by ext v; simp) fun v _ => ?_
        congr 1; refine Finset.prod_congr (by ext h; simp) fun _ _ => rfl
      · refine Finset.prod_congr (by ext e; simp) fun e _ => ?_
        refine Sym2.ind (fun h₁ h₂ => ?_) e
        have hmat : ∀ (d₁ d₂ : DecidableEq ι),
            @Inv.inv (Matrix ι ι ℂ) (@Matrix.inv ι ℂ _ d₁ Complex.commRing) (gramMatrix f b) =
            @Inv.inv (Matrix ι ι ℂ) (@Matrix.inv ι ℂ _ d₂ Complex.commRing) (gramMatrix f b) :=
          fun d₁ d₂ => by cases Subsingleton.elim d₁ d₂; rfl
        exact congrFun (congrFun (hmat _ _) (κ h₁)) (κ h₂)
    simp_rw [hcomp_eq]
    rw [Finset.prod_univ_sum]
    have hpi_eq : (Fintype.piFinset fun c : graphComp Γ =>
        (Finset.univ : Finset ({h : H // Quot.mk _ (Γ.vtx h) = c} → ι))) = Finset.univ := by
      ext φ; simp
    rw [hpi_eq]
    conv_rhs => dsimp only [graphEval]; rw [← eqvκ.sum_comp]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have heqv_eq : ∀ {c : graphComp Γ} (x : {h : H // Quot.mk _ (Γ.vtx h) = c}),
        eqvκ φ x.val = φ c x := fun ⟨x, hx⟩ => by
      dsimp only [eqvκ, Equiv.coe_fn_mk, compOf]; subst hx; rfl
    rw [Finset.prod_mul_distrib]
    congr 1
    · let eqvV : (Σ c : graphComp Γ, {v : V // Quot.mk _ v = c}) ≃ V :=
        Equiv.sigmaFiberEquiv (fun v : V => Quot.mk _ v)
      rw [← eqvV.prod_comp, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun v _ => ?_
      congr 1
      refine Finset.prod_bij (fun h _ => h.val)
        (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Subtype.val (Finset.mem_filter.mp hh).2⟩)
        (fun _ _ _ _ heq => Subtype.ext heq)
        (fun h hh => by
          have hv : Γ.vtx h = v.val := (Finset.mem_filter.mp hh).2
          exact ⟨⟨h, (congrArg (Quot.mk _) hv).trans v.property⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hv⟩, rfl⟩)
        (fun h _ => by rw [heqv_eq h])
    · have hdisj_e : ∀ c₁ c₂ : graphComp Γ, c₁ ≠ c₂ →
          Disjoint
            ((Finset.univ.image (fun h : H => s(h, Γ.flip h))).filter (fun e =>
              ∃ h : H, e = s(h, Γ.flip h) ∧ compOf h = c₁))
            ((Finset.univ.image (fun h : H => s(h, Γ.flip h))).filter (fun e =>
              ∃ h : H, e = s(h, Γ.flip h) ∧ compOf h = c₂)) := by
        intro c₁ c₂ hne
        refine Finset.disjoint_filter.mpr fun e _ ⟨h₁, he1, hc1⟩ ⟨h₂, he2, hc2⟩ => hne ?_
        rw [he1, Sym2.eq_iff] at he2
        rcases he2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hc1.symm.trans hc2
        · have hadj : Relation.ReflTransGen (graphAdj Γ) (Γ.vtx h₂) (Γ.vtx (Γ.flip h₂)) :=
            Relation.ReflTransGen.single ⟨h₂, rfl, rfl⟩
          exact hc1.symm.trans ((Quot.sound hadj).symm.trans hc2)
      let gEdge : graphComp Γ → Finset (Sym2 H) := fun c =>
        (Finset.univ.image (fun h : H => s(h, Γ.flip h))).filter (fun e =>
          ∃ h : H, e = s(h, Γ.flip h) ∧ compOf h = c)
      let valE : Sym2 H → ℂ := Sym2.lift ⟨fun h₁ h₂ => (gramMatrix f b)⁻¹ (eqvκ φ h₁) (eqvκ φ h₂), by
        intro h₁ h₂; simpa [Matrix.transpose_apply] using congrFun (congrFun hinv_sym _) _⟩
      have hbiUnion : Finset.univ.image (fun h : H => s(h, Γ.flip h)) = Finset.univ.biUnion gEdge := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, gEdge, Finset.mem_filter]
        constructor
        · intro he
          obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp he
          exact ⟨compOf h, he, h, rfl, rfl⟩
        · rintro ⟨_, he, _⟩; exact he
      rw [hbiUnion, Finset.prod_biUnion (fun c₁ _ c₂ _ hne => hdisj_e c₁ c₂ hne)]
      refine Finset.prod_congr rfl fun c _ => ?_
      refine Finset.prod_bij (fun e _ => Sym2.map Subtype.val e)
        (fun e he => by
          obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h.val, Finset.mem_univ _, rfl⟩, h.val, rfl, h.property⟩)
        (fun _ _ _ _ heq => Sym2.map.injective Subtype.val_injective heq)
        (fun e he => by
          obtain ⟨h, rfl, hc⟩ := (Finset.mem_filter.mp he).2
          exact ⟨s(⟨h, hc⟩, (Γ.restrictComp c).flip ⟨h, hc⟩),
            Finset.mem_image.mpr ⟨⟨h, hc⟩, Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun e he => by
          obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp he
          change (gramMatrix f b)⁻¹ (φ c h) (φ c ((Γ.restrictComp c).flip h)) =
            (gramMatrix f b)⁻¹ (eqvκ φ h.val) (eqvκ φ (Γ.flip h.val))
          rw [heqv_eq h]
          exact congrArg ((gramMatrix f b)⁻¹ (φ c h)) (heqv_eq ((Γ.restrictComp c).flip h)).symm)

/-! ### Part 6 helpers: Lemma 6.15 (`lem:orthogonal-basic`) -/

private lemma part6 {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (hB : IsQuadForm B) :
    (∀ X : Submodule ℂ L,
      orthComp B (orthComp B X) = X ∧
      Module.finrank ℂ X + Module.finrank ℂ (orthComp B X) = Module.finrank ℂ L ∧
      (X ⊓ orthComp B X = ⊥ →
        IsCompl X (orthComp B X) ∧
        (∀ x : X, (∀ y : X, restrictForm B X x y = 0) → x = 0) ∧
        (∀ x : orthComp B X,
          (∀ y : orthComp B X, restrictForm B (orthComp B X) x y = 0) → x = 0))) ∧
    (∀ X : LieIdeal ℂ L,
      (∀ a ∈ X, ∀ x ∈ orthComp B X.toSubmodule, ⁅a, x⁆ = 0) ∧
      (∀ a : L, ∀ x ∈ orthComp B X.toSubmodule, ⁅a, x⁆ ∈ orthComp B X.toSubmodule)) ∧
    ((centerIdeal L).toSubmodule =
      orthComp B (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L).toSubmodule) ∧
    (∀ X : LieIdeal ℂ L, X.toSubmodule ⊓ orthComp B X.toSubmodule = ⊥ →
      let Y := orthCompIdeal B hB.2.1 X
      IsCompl X.toSubmodule Y.toSubmodule ∧
      (∀ x ∈ X, ∀ y ∈ Y, ⁅x, y⁆ = 0) ∧
      IsQuadForm (restrictFormIdeal B X) ∧
      IsQuadForm (restrictFormIdeal B Y)) ∧
    (∀ X : LieIdeal ℂ L, X.toSubmodule ≤ orthComp B X.toSubmodule →
      let Y := orthCompIdeal B hB.2.1 X
      let Xsub : LieIdeal ℂ Y := X.comap Y.incl
      (∀ x ∈ X, ∀ y ∈ X, ⁅x, y⁆ = 0) ∧
      X.toSubmodule ≤ Y.toSubmodule ∧
      ∃ Bq : (Y ⧸ Xsub) →ₗ[ℂ] (Y ⧸ Xsub) →ₗ[ℂ] ℂ,
        (∀ x y : Y,
          Bq (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) = B x.val y.val) ∧
        IsQuadForm Bq) := by
  obtain ⟨hsym, hinv, hnd⟩ := hB
  have hB_inj : Function.Injective B := by
    intro x y hxy
    refine sub_eq_zero.mp (hnd (x - y) fun z => ?_)
    rw [map_sub, LinearMap.sub_apply, hxy, sub_self]
  let hB_equiv : L ≃ₗ[ℂ] Module.Dual ℂ L :=
    LinearEquiv.ofBijective B ⟨hB_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm |>.mp hB_inj⟩
  have hdim_sum : ∀ X : Submodule ℂ L,
      Module.finrank ℂ X + Module.finrank ℂ (orthComp B X) = Module.finrank ℂ L := by
    intro X
    let res : L →ₗ[ℂ] Module.Dual ℂ X := (Submodule.dualRestrict X).comp B
    have hker : LinearMap.ker res = orthComp B X := by
      ext x; simp [res, orthComp, LinearMap.mem_ker, LinearMap.ext_iff]
    have hsurj : Function.Surjective res := by
      obtain ⟨Y, hXY⟩ := Submodule.exists_isCompl X
      intro φ
      refine ⟨hB_equiv.symm (φ.comp (Submodule.linearProjOfIsCompl X Y hXY)), ?_⟩
      refine LinearMap.ext fun ⟨x, hx⟩ => ?_
      change B (hB_equiv.symm (φ.comp (Submodule.linearProjOfIsCompl X Y hXY))) x = φ ⟨x, hx⟩
      have h1 := hB_equiv.apply_symm_apply (φ.comp (Submodule.linearProjOfIsCompl X Y hXY))
      have hproj : Submodule.linearProjOfIsCompl X Y hXY x = ⟨x, hx⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hXY ⟨x, hx⟩
      have h3 : B (hB_equiv.symm (φ.comp (Submodule.linearProjOfIsCompl X Y hXY))) =
          hB_equiv (hB_equiv.symm (φ.comp (Submodule.linearProjOfIsCompl X Y hXY))) := rfl
      have h4 : (B (hB_equiv.symm (φ.comp (Submodule.linearProjOfIsCompl X Y hXY)))) x =
          φ (Submodule.linearProjOfIsCompl X Y hXY x) :=
        LinearMap.congr_fun (h3.trans h1) x
      exact h4.trans (congrArg φ hproj)
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
    exact hrn
  have hdouble : ∀ X : Submodule ℂ L, orthComp B (orthComp B X) = X := by
    intro X
    have hle : X ≤ orthComp B (orthComp B X) := fun x hx y hy => by
      rw [hsym]; exact hy x hx
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have h1 := hdim_sum X
    have h2 := hdim_sum (orthComp B X)
    omega
  have hpart1 : ∀ X : Submodule ℂ L,
      orthComp B (orthComp B X) = X ∧
      Module.finrank ℂ X + Module.finrank ℂ (orthComp B X) = Module.finrank ℂ L ∧
      (X ⊓ orthComp B X = ⊥ →
        IsCompl X (orthComp B X) ∧
        (∀ x : X, (∀ y : X, restrictForm B X x y = 0) → x = 0) ∧
        (∀ x : orthComp B X,
          (∀ y : orthComp B X, restrictForm B (orthComp B X) x y = 0) → x = 0)) := by
    intro X
    refine ⟨hdouble X, hdim_sum X, fun hinf => ?_⟩
    have hcompl : IsCompl X (orthComp B X) := by
      refine ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr ?_⟩
      apply Submodule.eq_top_of_finrank_eq
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq X (orthComp B X)
      rw [hinf, finrank_bot, add_zero] at hsup
      rw [hsup, hdim_sum X]
    refine ⟨hcompl, fun x hx => ?_, fun x hx => ?_⟩
    · apply Subtype.ext
      have hmem : x.val ∈ X ⊓ orthComp B X := ⟨x.property, fun y hy => hx ⟨y, hy⟩⟩
      rwa [hinf, Submodule.mem_bot] at hmem
    · apply Subtype.ext
      have hxX : x.val ∈ X := by
        have hmem2 : x.val ∈ orthComp B (orthComp B X) := fun y hy => hx ⟨y, hy⟩
        rwa [hdouble X] at hmem2
      have hmem : x.val ∈ X ⊓ orthComp B X := ⟨hxX, x.property⟩
      rwa [hinf, Submodule.mem_bot] at hmem
  have hpart2 : ∀ X : LieIdeal ℂ L,
      (∀ a ∈ X, ∀ x ∈ orthComp B X.toSubmodule, ⁅a, x⁆ = 0) ∧
      (∀ a : L, ∀ x ∈ orthComp B X.toSubmodule, ⁅a, x⁆ ∈ orthComp B X.toSubmodule) := by
    intro X
    refine ⟨fun a ha x hx => ?_, fun a x hx => (orthCompIdeal B hinv X).lie_mem hx⟩
    refine hnd ⁅a, x⁆ fun z => ?_
    rw [hsym ⁅a, x⁆ z, ← hinv z a x, hsym ⁅z, a⁆ x]
    exact hx ⁅z, a⁆ (X.lie_mem ha)
  have hpart3 : (centerIdeal L).toSubmodule =
      orthComp B (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L).toSubmodule := by
    ext x
    constructor
    · intro hx w hw
      have hle : (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L) ≤
          orthCompIdeal B hinv (centerIdeal L) := by
        rw [LieSubmodule.lie_le_iff]
        intro a _ c _ y hy
        rw [hsym ⁅a, c⁆ y, ← hinv y a c, hy a, map_zero, LinearMap.zero_apply]
      rw [hsym]; exact hle hw x hx
    · intro hx w
      refine hnd ⁅x, w⁆ fun z => ?_
      rw [hinv x w z]
      exact hx ⁅w, z⁆ (LieSubmodule.lie_mem_lie (by trivial : w ∈ (⊤ : LieIdeal ℂ L)) (by trivial : z ∈ (⊤ : LieIdeal ℂ L)))
  have hpart4 : ∀ X : LieIdeal ℂ L, X.toSubmodule ⊓ orthComp B X.toSubmodule = ⊥ →
      let Y := orthCompIdeal B hinv X
      IsCompl X.toSubmodule Y.toSubmodule ∧
      (∀ x ∈ X, ∀ y ∈ Y, ⁅x, y⁆ = 0) ∧
      IsQuadForm (restrictFormIdeal B X) ∧
      IsQuadForm (restrictFormIdeal B Y) := by
    intro X hinf
    obtain ⟨hcompl, hndX, hndY⟩ := (hpart1 X.toSubmodule).2.2 hinf
    refine ⟨hcompl, (hpart2 X).1,
      ⟨fun x y => hsym x.val y.val, fun x y z => hinv x.val y.val z.val, hndX⟩,
      ⟨fun x y => hsym x.val y.val, fun x y z => hinv x.val y.val z.val, hndY⟩⟩
  have hpart5 : ∀ X : LieIdeal ℂ L, X.toSubmodule ≤ orthComp B X.toSubmodule →
      let Y := orthCompIdeal B hinv X
      let Xsub : LieIdeal ℂ Y := X.comap Y.incl
      (∀ x ∈ X, ∀ y ∈ X, ⁅x, y⁆ = 0) ∧
      X.toSubmodule ≤ Y.toSubmodule ∧
      ∃ Bq : (Y ⧸ Xsub) →ₗ[ℂ] (Y ⧸ Xsub) →ₗ[ℂ] ℂ,
        (∀ x y : Y,
          Bq (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) = B x.val y.val) ∧
        IsQuadForm Bq := by
    intro X hiso
    let Y := orthCompIdeal B hinv X
    let Xsub : LieIdeal ℂ Y := X.comap Y.incl
    have hab : ∀ x ∈ X, ∀ y ∈ X, ⁅x, y⁆ = 0 := fun x hx y hy =>
      (hpart2 X).1 x hx y (hiso hy)
    have hwell_r : ∀ (x : Y), Xsub.toSubmodule ≤ LinearMap.ker ((B x.val).comp Y.toSubmodule.subtype) := by
      intro x y hy
      rw [LinearMap.mem_ker]
      exact x.property y.val hy
    let B1 : Y →ₗ[ℂ] (Y ⧸ Xsub) →ₗ[ℂ] ℂ :=
      { toFun := fun x => Xsub.toSubmodule.liftQ ((B x.val).comp Y.toSubmodule.subtype) (hwell_r x)
        map_add' := fun x₁ x₂ => by
          refine LinearMap.ext fun q => ?_
          induction q using Submodule.Quotient.induction_on with | H y =>
          change B (x₁.val + x₂.val) y.val = B x₁.val y.val + B x₂.val y.val
          simp [map_add]
        map_smul' := fun c x => by
          refine LinearMap.ext fun q => ?_
          induction q using Submodule.Quotient.induction_on with | H y =>
          change B (c • x.val) y.val = c * B x.val y.val
          simp [map_smul] }
    have hwell_l : Xsub.toSubmodule ≤ LinearMap.ker B1 := by
      intro x hx
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun q => ?_
      induction q using Submodule.Quotient.induction_on with | H y =>
      change B x.val y.val = 0
      rw [hsym]; exact y.property x.val hx
    let Bq : (Y ⧸ Xsub) →ₗ[ℂ] (Y ⧸ Xsub) →ₗ[ℂ] ℂ := Xsub.toSubmodule.liftQ B1 hwell_l
    have hBq_mk : ∀ x y : Y,
        Bq (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) = B x.val y.val :=
      fun x y => by
        show (Xsub.toSubmodule.liftQ B1 hwell_l (Submodule.Quotient.mk x)) (Submodule.Quotient.mk y) = B x.val y.val
        rfl
    refine ⟨hab, hiso, Bq, hBq_mk, ?_, ?_, ?_⟩
    · intro p q
      induction p using Submodule.Quotient.induction_on with | H x =>
      induction q using Submodule.Quotient.induction_on with | H y =>
      exact hsym x.val y.val
    · intro p q r
      induction p using Submodule.Quotient.induction_on with | H x =>
      induction q using Submodule.Quotient.induction_on with | H y =>
      induction r using Submodule.Quotient.induction_on with | H z =>
      exact hinv x.val y.val z.val
    · intro p hp
      induction p using Submodule.Quotient.induction_on with | H x =>
      have hx_mem : x.val ∈ orthComp B (orthComp B X.toSubmodule) := fun y hy => by
        exact hp (LieSubmodule.Quotient.mk ⟨y, hy⟩)
      rw [hdouble X.toSubmodule] at hx_mem
      exact (Submodule.Quotient.mk_eq_zero Xsub.toSubmodule).mpr hx_mem
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06983_c2.main :=
  ⟨fun f b d hd => part1 f b d hd,
   part2,
   fun f hf b => part3 f hf b,
   fun f hf b => part4 f hf b,
   fun f hf b Γ hdeg => part5 f hf b Γ hdeg,
   fun B hB => part6 B hB⟩
