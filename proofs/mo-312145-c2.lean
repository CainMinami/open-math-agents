import OMAStatements.S_mo_312145_c2

open Polynomial PowerSeries BigOperators

namespace OMA_mo_312145_c2_aux

open OMA.S_mo_312145_c2

/-! ## Section 1: Parent example and general commutative-ring characterization -/

lemma geom_mul_one_sub {A : Type*} [CommRing A] (a : A) :
    (PowerSeries.mk fun n => a ^ n) * ((1 - Polynomial.C a * Polynomial.X : Polynomial A) : PowerSeries A) = 1 := by
  ext n
  have hcast : ((1 - Polynomial.C a * Polynomial.X : Polynomial A) : PowerSeries A) =
      1 - PowerSeries.C a * PowerSeries.X := by
    simp
  rw [hcast, mul_sub, mul_one, ← mul_assoc]
  have hmulX : ∀ (g : PowerSeries A) (m : ℕ),
      PowerSeries.coeff m (g * PowerSeries.X) = if 1 ≤ m then PowerSeries.coeff (m - 1) g else 0 := by
    intro g m
    simpa [pow_one] using PowerSeries.coeff_mul_X_pow' g 1 m
  cases n with
  | zero =>
    rw [map_sub, hmulX]
    simp
  | succ k =>
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k),
      hmulX, if_pos (Nat.succ_le_succ (Nat.zero_le k)), Nat.succ_sub_one, mul_comm _ (PowerSeries.C a),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, pow_succ', sub_self]

lemma parent_example (A : Type) [CommRing A] [Nontrivial A] :
    ∃ f : PowerSeries A, (∃ p : Polynomial A, f * (p : PowerSeries A) = 1) ∧
      ¬ ∀ k : ℕ, 1 ≤ k → IsNilpotent (PowerSeries.coeff k f) := by
  refine ⟨PowerSeries.mk fun _ => (1 : A), ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · simpa using geom_mul_one_sub (1 : A)
  · intro hall
    have h1 : IsNilpotent (1 : A) := by simpa using hall 1 le_rfl
    obtain ⟨m, hm⟩ := h1
    rw [one_pow] at hm
    exact one_ne_zero hm

lemma coeff_mul_poly {A : Type*} [CommRing A] (f : PowerSeries A) (p : Polynomial A) (n : ℕ) :
    PowerSeries.coeff n (f * (p : PowerSeries A)) =
      ∑ i ∈ Finset.range (min p.natDegree n + 1),
        p.coeff i * PowerSeries.coeff (n - i) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have heq : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i f * PowerSeries.coeff (n - i) (p : PowerSeries A) =
      ∑ i ∈ Finset.range (n + 1),
        p.coeff i * PowerSeries.coeff (n - i) f := by
    rw [← Finset.sum_range_reflect (fun i =>
      PowerSeries.coeff i f * PowerSeries.coeff (n - i) (p : PowerSeries A)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : n + 1 - 1 - i = n - i := by omega
    have h2 : n - (n - i) = i := by omega
    rw [h1, h2, Polynomial.coeff_coe, mul_comm]
  rw [heq]
  apply (Finset.sum_subset (Finset.range_mono (by omega)) _).symm
  intro i hi hni
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hgt : p.natDegree < i := by
    have := Finset.mem_range.not.mp hni
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

lemma hasPolyInverse_iff_rec {A : Type*} [CommRing A] (f : PowerSeries A) :
    HasPolyInverse A f ↔
      ∃ (d : ℕ) (c : Fin (d + 1) → A),
        c 0 * PowerSeries.coeff 0 f = 1 ∧
        ∀ n : ℕ, 1 ≤ n →
          ∑ i : Fin (d + 1),
            (if i.val ≤ n then c i * PowerSeries.coeff (n - i.val) f else 0) = 0 := by
  have hsum_conv : ∀ (d n : ℕ) (c : Fin (d + 1) → A),
      ∑ i : Fin (d + 1), (if i.val ≤ n then c i * PowerSeries.coeff (n - i.val) f else 0) =
        ∑ i ∈ Finset.range (min d n + 1),
          (if h : i < d + 1 then c ⟨i, h⟩ * PowerSeries.coeff (n - i) f else 0) := by
    intro d n c
    calc ∑ i : Fin (d + 1), (if i.val ≤ n then c i * PowerSeries.coeff (n - i.val) f else 0)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val ≤ n),
            c i * PowerSeries.coeff (n - i.val) f := by
          rw [Finset.sum_filter]
      _ = ∑ i ∈ Finset.range (min d n + 1),
            (if h : i < d + 1 then c ⟨i, h⟩ * PowerSeries.coeff (n - i) f else 0) := by
          refine Finset.sum_nbij (fun i => i.val) ?_ ?_ ?_ ?_
          · intro i hi
            have := (Finset.mem_filter.mp hi).2
            exact Finset.mem_range.mpr (by omega)
          · intro i _ j _ hij; exact Fin.ext hij
          · intro j hj
            have hlt := Finset.mem_range.mp hj
            refine ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            change j ≤ n; omega
          · intro i _
            rw [dif_pos i.isLt]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.natDegree, fun i => p.coeff i.val, ?_, ?_⟩
    · have h0 := congr_arg (PowerSeries.coeff 0) hp
      rw [coeff_mul_poly, PowerSeries.coeff_one, if_pos rfl] at h0
      simpa using h0
    · intro n hn
      have h := congr_arg (PowerSeries.coeff n) hp
      rw [coeff_mul_poly, PowerSeries.coeff_one, if_neg (by omega)] at h
      rw [hsum_conv]
      convert h using 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < p.natDegree + 1 := by have := Finset.mem_range.mp hi; omega
      rw [dif_pos hilt]
  · rintro ⟨d, c, hc0, hrec⟩
    let p : Polynomial A := ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
    have hp_deg : p.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
    have hp_coeff : ∀ i : ℕ, p.coeff i = if h : i < d + 1 then c ⟨i, h⟩ else 0 := by
      intro i
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases h : i < d + 1
      · rw [dif_pos h]
        rw [Finset.sum_eq_single ⟨i, h⟩]
        · simp
        · intro j _ hj; simp [show i ≠ j.val from fun he => hj (Fin.ext he.symm)]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : i ≠ j.val := by omega
        simp [this]
    refine ⟨p, ?_⟩
    ext n
    rw [coeff_mul_poly]
    have hsub : ∑ i ∈ Finset.range (min p.natDegree n + 1),
        p.coeff i * PowerSeries.coeff (n - i) f =
        ∑ i : Fin (d + 1), (if i.val ≤ n then c i * PowerSeries.coeff (n - i.val) f else 0) := by
      rw [hsum_conv]
      have h1 : ∑ i ∈ Finset.range (min p.natDegree n + 1), p.coeff i * PowerSeries.coeff (n - i) f =
          ∑ i ∈ Finset.range (min d n + 1), p.coeff i * PowerSeries.coeff (n - i) f := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i hi hni
        have hi_le : i ≤ min d n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hgt : p.natDegree < i := by have := Finset.mem_range.not.mp hni; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [h1]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < d + 1 := by have := Finset.mem_range.mp hi; omega
      rw [hp_coeff, dif_pos hilt, dif_pos hilt]
    rw [hsub]
    cases n with
    | zero =>
      simpa [PowerSeries.coeff_one] using hc0
    | succ k =>
      simpa [PowerSeries.coeff_one] using hrec (k + 1) (Nat.succ_pos k)

lemma poly_inv_unique {A : Type*} [CommRing A] (f : PowerSeries A) (p q : Polynomial A)
    (hp : f * (p : PowerSeries A) = 1) (hq : f * (q : PowerSeries A) = 1) : p = q := by
  have heq : (p : PowerSeries A) = (q : PowerSeries A) := by
    calc (p : PowerSeries A) = (p : PowerSeries A) * 1 := (mul_one _).symm
      _ = (p : PowerSeries A) * (f * (q : PowerSeries A)) := by rw [hq]
      _ = (f * (p : PowerSeries A)) * (q : PowerSeries A) := by ring
      _ = 1 * (q : PowerSeries A) := by rw [hp]
      _ = (q : PowerSeries A) := one_mul _
  ext n
  simpa [Polynomial.coeff_coe] using congr_arg (PowerSeries.coeff n) heq

lemma isUnit_of_hasPolyInverse {A : Type*} [CommRing A] {f : PowerSeries A}
    (hf : HasPolyInverse A f) : IsUnit f ∧ IsUnit (PowerSeries.coeff 0 f) := by
  obtain ⟨p, hp⟩ := hf
  have huf : IsUnit f := isUnit_iff_exists_inv.mpr ⟨(p : PowerSeries A), hp⟩
  have huc : IsUnit (PowerSeries.constantCoeff f) :=
    PowerSeries.isUnit_iff_constantCoeff.mp huf
  exact ⟨huf, by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using huc⟩

lemma isUnit_poly_coe_iff {A : Type*} [CommRing A] (p : Polynomial A) :
    IsUnit (p : PowerSeries A) ↔ IsUnit (p.coeff 0) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe]

lemma poly_hasPolyInverse_iff {A : Type*} [CommRing A] (p : Polynomial A) :
    HasPolyInverse A (p : PowerSeries A) ↔
      IsUnit p ∧ IsUnit (p.coeff 0) ∧ ∀ k : ℕ, 1 ≤ k → IsNilpotent (p.coeff k) := by
  constructor
  · rintro ⟨q, hq⟩
    have hmul : p * q = 1 := by
      ext n
      have h := congr_arg (PowerSeries.coeff n) hq
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe, PowerSeries.coeff_one] at h
      simpa [Polynomial.coeff_one] using h
    have hup : IsUnit p := isUnit_iff_exists_inv.mpr ⟨q, hmul⟩
    have hch := Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hup
    exact ⟨hup, hch.1, fun k hk => hch.2 k (by omega)⟩
  · rintro ⟨hup, _, _⟩
    obtain ⟨u, rfl⟩ := hup
    exact ⟨(u⁻¹ : (Polynomial A)ˣ).val, by
      rw [← Polynomial.coe_mul, Units.mul_inv, Polynomial.coe_one]⟩

/-! ## Section 2: Field characterization — Kronecker Hankel rank and exact divisibility -/

lemma det_ne_zero_of_linearIndependent_seq_clean {K : Type*} [Field K] {k : ℕ}
    (v : Fin k → (ℕ → K)) (hli : LinearIndependent K v) :
    ∃ cols : Fin k → ℕ, (Matrix.of fun i j => v i (cols j)).det ≠ 0 := by
  classical
  let colVec : ℕ → (Fin k → K) := fun j i => v i j
  let W : Submodule K (Fin k → K) := Submodule.span K (Set.range colVec)
  have hW : W = ⊤ := by
    by_contra hne
    have hnt : Nontrivial ((Fin k → K) ⧸ W) :=
      Submodule.Quotient.nontrivial_iff.mpr hne
    let bQ := Module.Basis.ofVectorSpace K ((Fin k → K) ⧸ W)
    have hneQ : Nonempty (Module.Basis.ofVectorSpaceIndex K ((Fin k → K) ⧸ W)) := by
      by_contra hempty
      have := not_nonempty_iff.mp hempty
      have : Subsingleton ((Fin k → K) ⧸ W) := bQ.repr.toEquiv.subsingleton
      exact not_subsingleton _ this
    let idx0 := Classical.choice hneQ
    let φ : (Fin k → K) →ₗ[K] K := (bQ.coord idx0).comp W.mkQ
    have hφ_ne : φ ≠ 0 := by
      intro h0
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective W (bQ idx0)
      have := congr_arg (fun f : (Fin k → K) →ₗ[K] K => f z) h0
      simp [φ, hz, bQ.coord_apply, Finsupp.single_eq_same] at this
    let c : Fin k → K := fun i => φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      ext i
      have hy : (Pi.single i (1 : K) : Fin k → K) = Pi.single i 1 := rfl
      have := congr_fun hc0 i
      exact this
    have hdep : ∑ i : Fin k, c i • v i = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hmem : colVec j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hzero : φ (colVec j) = 0 := by
        have hmk : W.mkQ (colVec j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
        simp [φ, hmk]
      have hdecomp : colVec j = ∑ i : Fin k, v i j • Pi.single i (1 : K) := by
        ext i; simp [colVec, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hzero
      convert hzero using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hci := Fintype.linearIndependent_iff.mp hli c hdep
    apply hc_ne; ext i; exact hci i
  have hsp : ⊤ ≤ Submodule.span K (Set.range colVec) := by rw [← hW]
  obtain ⟨I, hI_sub, hI_sp, hI_li⟩ := exists_linearIndependent K (Set.range colVec)
  have hI_top : Submodule.span K I = ⊤ := eq_top_iff.mpr (hsp.trans hI_sp.ge)
  let B : Module.Basis I K (Fin k → K) :=
    Module.Basis.mk hI_li (by rw [Subtype.range_coe]; exact hI_top.ge)
  have : Finite I := Module.Finite.finite_basis B
  have : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = k := by
    have := Module.finrank_eq_card_basis B
    simpa [Module.finrank_pi] using this.symm
  let e : Fin k ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hpick : ∀ j : Fin k, ∃ m : ℕ, colVec m = (e j).val := fun j => hI_sub (e j).property
  choose cols hcols using hpick
  refine ⟨cols, ?_⟩
  let A : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => v i (cols j)
  have hli_cols : LinearIndependent K A.col := by
    have heq : A.col = fun j : Fin k => (e j).val := by
      ext j i
      have := congr_fun (hcols j) i
      simpa [A, colVec, Matrix.col_apply] using this
    rw [heq]
    exact hI_li.comp e e.injective
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hsum : ∑ j : Fin k, w j • A.col j = 0 := by
      ext i
      have := congr_fun hw i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using this
    have hw0 := Fintype.linearIndependent_iff.mp hli_cols w hsum
    ext j; exact hw0 j
  have hbij : Function.Bijective (Matrix.mulVecLin A) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eA := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  let Bmat : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => eA.symm (Pi.single j 1) i
  have hAB : A * Bmat = 1 := by
    ext i j
    have h : (eA (eA.symm (Pi.single j (1 : K)))) i = (Pi.single j (1 : K) : Fin k → K) i :=
      congr_fun (eA.apply_symm_apply (Pi.single j (1 : K))) i
    change ∑ x : Fin k, A i x * eA.symm (Pi.single j 1) x = (1 : Matrix (Fin k) (Fin k) K) i j
    change ∑ x : Fin k, A i x * eA.symm (Pi.single j 1) x = (Pi.single j (1 : K) : Fin k → K) i at h
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  intro hdet
  have h1 : (A * Bmat).det = 1 := by rw [hAB, Matrix.det_one]
  rw [Matrix.det_mul, hdet, zero_mul] at h1
  exact zero_ne_one h1

lemma rational_backward {K : Type*} [Field K] (f : PowerSeries K)
    (r N : ℕ) (hdet : ∀ rows cols : Fin (r + 1) → ℕ,
      (hankelSubmatrix f (r + 1) N rows cols).det = 0) :
    ∃ p q : Polynomial K, p.coeff 0 ≠ 0 ∧ f * (p : PowerSeries K) = (q : PowerSeries K) := by
    classical
    let S : Fin (r + 1) → (ℕ → K) := fun i j => PowerSeries.coeff (N + i.val + j) f
    have hnot_li : ¬ LinearIndependent K S := by
      intro hli
      obtain ⟨cols, hne⟩ := det_ne_zero_of_linearIndependent_seq_clean S hli
      exact hne (hdet (fun i => i.val) cols)
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨c, hc_sum, i₀, hci₀⟩ := hnot_li
    let supp : Finset (Fin (r + 1)) := Finset.univ.filter fun i => c i ≠ 0
    have hsupp_ne : supp.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci₀⟩⟩
    let k : Fin (r + 1) := supp.max' hsupp_ne
    have hk_ne : c k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
    have hc_gt : ∀ i : Fin (r + 1), k < i → c i = 0 := by
      intro i hi
      by_contra hne
      have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact not_lt_of_ge (Finset.le_max' supp i hmem) hi
    let p : Polynomial K := ∑ i ∈ Finset.range (k.val + 1),
      Polynomial.C (c ⟨k.val - i, by omega⟩) * Polynomial.X ^ i
    have hp_coeff : ∀ i : ℕ, p.coeff i = if h : i ≤ k.val then c ⟨k.val - i, by omega⟩ else 0 := by
      intro i
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases h : i ≤ k.val
      · rw [dif_pos h, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun j hj => ?_
        have : i ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [this]
    have hp0 : p.coeff 0 ≠ 0 := by
      rw [hp_coeff, dif_pos (Nat.zero_le _)]
      simpa using hk_ne
    have hp_deg : p.natDegree ≤ k.val := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    let M : ℕ := N + k.val
    let q : Polynomial K := ∑ n ∈ Finset.range M,
      Polynomial.C (PowerSeries.coeff n (f * (p : PowerSeries K))) * Polynomial.X ^ n
    refine ⟨p, q, hp0, ?_⟩
    ext n
    rw [Polynomial.coeff_coe]
    by_cases hn : n < M
    · simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro habs; exact absurd (Finset.mem_range.mpr hn) habs
    · have hq0 : q.coeff n = 0 := by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        refine Finset.sum_eq_zero fun j hj => ?_
        have : n ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [this]
      rw [hq0, coeff_mul_poly]
      have hj_val : n - M = n - (N + k.val) := rfl
      have hsum_zero : ∑ i : Fin (r + 1), c i * PowerSeries.coeff (N + i.val + (n - M)) f = 0 := by
        have := congr_fun hc_sum (n - M)
        simpa [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have h1 : ∑ i ∈ Finset.range (min p.natDegree n + 1),
          p.coeff i * PowerSeries.coeff (n - i) f =
          ∑ i ∈ Finset.range (k.val + 1),
            c ⟨k.val - i, by omega⟩ * PowerSeries.coeff (n - i) f := by
        have hsub : ∑ i ∈ Finset.range (min p.natDegree n + 1),
            p.coeff i * PowerSeries.coeff (n - i) f =
            ∑ i ∈ Finset.range (k.val + 1), p.coeff i * PowerSeries.coeff (n - i) f := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i hi hni
          have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hgt : p.natDegree < i := by have := Finset.mem_range.not.mp hni; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        rw [hsub]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hp_coeff, dif_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [h1]
      rw [← Finset.sum_range_reflect (fun i =>
        c ⟨k.val - i, by omega⟩ * PowerSeries.coeff (n - i) f) (k.val + 1)]
      have h2 : ∑ i ∈ Finset.range (k.val + 1),
          c ⟨k.val - (k.val + 1 - 1 - i), by omega⟩ *
            PowerSeries.coeff (n - (k.val + 1 - 1 - i)) f =
          ∑ i : Fin (r + 1), c i * PowerSeries.coeff (N + i.val + (n - M)) f := by
        calc ∑ i ∈ Finset.range (k.val + 1),
              c ⟨k.val - (k.val + 1 - 1 - i), by omega⟩ *
                PowerSeries.coeff (n - (k.val + 1 - 1 - i)) f
            = ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ k.val),
                c i * PowerSeries.coeff (N + i.val + (n - M)) f := by
              refine Finset.sum_nbij (fun i => ⟨min i r, by omega⟩) ?_ ?_ ?_ ?_
              · intro i hi
                have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                change min i r ≤ k.val; omega
              · intro i hi j hj hij
                have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hj_le : j ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have := congr_arg Fin.val hij
                dsimp at this; omega
              · intro j hj
                have hj_le : j.val ≤ k.val := (Finset.mem_filter.mp hj).2
                exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext (show min j.val r = j.val by omega)⟩
              · intro i hi
                have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hidx : (⟨k.val - (k.val + 1 - 1 - i), by omega⟩ : Fin (r + 1)) =
                    ⟨min i r, by omega⟩ := Fin.ext (show k.val - (k.val + 1 - 1 - i) = min i r by omega)
                have harg : n - (k.val + 1 - 1 - i) = N + min i r + (n - M) := by omega
                rw [hidx, harg]
          _ = ∑ i : Fin (r + 1), c i * PowerSeries.coeff (N + i.val + (n - M)) f := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro i _ hni
              have hgt : k < i := by
                have := (Finset.mem_filter.not.mp hni)
                push Not at this
                exact Fin.lt_def.mpr (this (Finset.mem_univ i))
              rw [hc_gt i hgt, zero_mul]
      rw [h2, hsum_zero]

lemma rational_forward_clean {K : Type*} [Field K] (f : PowerSeries K)
    (p q : Polynomial K) (hp0 : p.coeff 0 ≠ 0) (hpq : f * (p : PowerSeries K) = (q : PowerSeries K)) :
    ∃ r N : ℕ, ∀ rows cols : Fin (r + 1) → ℕ,
      (hankelSubmatrix f (r + 1) N rows cols).det = 0 := by
  let r : ℕ := p.natDegree
  let N : ℕ := q.natDegree + 1
  let S : ℕ → (ℕ → K) := fun t j => PowerSeries.coeff (N + t + j) f
  let gen : Fin r → (ℕ → K) := fun i => S i.val
  let U : Submodule K (ℕ → K) := Submodule.span K (Set.range gen)
  have hmem_U : ∀ t : ℕ, S t ∈ U := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < r
      · exact Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩
      · have htr : r ≤ t := Nat.le_of_not_lt ht
        have hstep : S t = -(p.coeff 0)⁻¹ • ∑ i ∈ Finset.range r,
            p.coeff (i + 1) • S (t - (i + 1)) := by
          ext j
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          have hm : q.natDegree < N + t + j := by omega
          have h := congr_arg (PowerSeries.coeff (N + t + j)) hpq
          rw [coeff_mul_poly, Polynomial.coeff_coe,
            Polynomial.coeff_eq_zero_of_natDegree_lt hm,
            min_eq_left (by omega : r ≤ N + t + j), Finset.sum_range_succ'] at h
          have heq : ∑ i ∈ Finset.range r, p.coeff (i + 1) * PowerSeries.coeff (N + t + j - (i + 1)) f =
              ∑ i ∈ Finset.range r, p.coeff (i + 1) * S (t - (i + 1)) j := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hir : i < r := Finset.mem_range.mp hi
            have hidx : N + t + j - (i + 1) = N + (t - (i + 1)) + j := by omega
            change p.coeff (i + 1) * PowerSeries.coeff (N + t + j - (i + 1)) f =
              p.coeff (i + 1) * PowerSeries.coeff (N + (t - (i + 1)) + j) f
            rw [hidx]
          rw [heq] at h
          simp only [Nat.sub_zero] at h
          have hS : PowerSeries.coeff (N + t + j) f = S t j := rfl
          rw [hS] at h
          have hmul : p.coeff 0 * S t j = -∑ i ∈ Finset.range r, p.coeff (i + 1) * S (t - (i + 1)) j := by
            linear_combination h
          calc S t j = (p.coeff 0)⁻¹ * (p.coeff 0 * S t j) := by
                rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
            _ = (p.coeff 0)⁻¹ * (-∑ i ∈ Finset.range r, p.coeff (i + 1) * S (t - (i + 1)) j) := by
                rw [hmul]
            _ = -((p.coeff 0)⁻¹ * ∑ i ∈ Finset.range r, p.coeff (i + 1) * S (t - (i + 1)) j) := by
                ring
            _ = -(p.coeff 0)⁻¹ * ∑ i ∈ Finset.range r, p.coeff (i + 1) * S (t - (i + 1)) j := by
                rw [neg_mul]
        rw [hstep]
        refine Submodule.smul_mem U _ (Submodule.sum_mem U fun i hi => ?_)
        have hir : i < r := Finset.mem_range.mp hi
        exact Submodule.smul_mem U _ (ih (t - (i + 1)) (by omega))
  refine ⟨r, N, fun rows cols => ?_⟩
  classical
  let w : Fin (r + 1) → U := fun i => ⟨S (rows i), hmem_U (rows i)⟩
  let sgen : Finset (ℕ → K) := Finset.univ.image gen
  have hU_eq : U = Submodule.span K (sgen : Set (ℕ → K)) := by
    simp [U, sgen]
  have : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range gen)
  have hnot_li : ¬ LinearIndependent K w := by
    intro hli
    have hfr_le : Module.finrank K U ≤ r := by
      calc Module.finrank K U
          = Module.finrank K (Submodule.span K (sgen : Set (ℕ → K))) := by rw [hU_eq]
        _ ≤ sgen.card := by simpa using finrank_span_le_card (sgen : Set (ℕ → K))
        _ ≤ Fintype.card (Fin r) := Finset.card_image_le
        _ = r := Fintype.card_fin r
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  have hnot_li_rows : ¬ LinearIndependent K (fun i : Fin (r + 1) => hankelSubmatrix f (r + 1) N rows cols i) := by
    intro hli
    apply hnot_li
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli c
    ext j
    have hj := congr_fun (congr_arg Subtype.val hc) (cols j)
    simpa [w, S, hankelSubmatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hnot_li_rows

lemma hasPolyInverse_iff_rat_dvd {K : Type*} [Field K] (f : PowerSeries K) :
    HasPolyInverse K f ↔
      ∃ p q : Polynomial K, p.coeff 0 ≠ 0 ∧
        f * (p : PowerSeries K) = (q : PowerSeries K) ∧ q ∣ p := by
  constructor
  · rintro ⟨p, hp⟩
    have hp0 : p.coeff 0 ≠ 0 := by
      have h0 := congr_arg (PowerSeries.coeff 0) hp
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one] at h0
      have hc0 : PowerSeries.constantCoeff (p : PowerSeries K) = p.coeff 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe]
      rw [hc0] at h0
      exact right_ne_zero_of_mul_eq_one h0
    exact ⟨p, 1, hp0, by simpa using hp, one_dvd p⟩
  · rintro ⟨p, q, hp0, hpq, r, hr⟩
    have hq0 : q.coeff 0 ≠ 0 := by
      have h0 := congr_arg (fun g : Polynomial K => g.coeff 0) hr
      rw [Polynomial.mul_coeff_zero] at h0
      exact left_ne_zero_of_mul (h0 ▸ hp0)
    have hq_ne : (q : PowerSeries K) ≠ 0 := by
      intro hz
      have := congr_arg (PowerSeries.coeff 0) hz
      rw [Polynomial.coeff_coe, map_zero] at this
      exact hq0 this
    have hmul : (q : PowerSeries K) * (f * (r : PowerSeries K)) = (q : PowerSeries K) * 1 := by
      rw [mul_one, ← mul_assoc, mul_comm (q : PowerSeries K) f, mul_assoc,
        ← Polynomial.coe_mul, ← hr, hpq]
    exact ⟨r, mul_left_cancel₀ hq_ne hmul⟩

/-! ## Section 3: Partial-fraction closed form for distinct roots -/

lemma distinct_roots_inv {K : Type*} [Field K] (d : ℕ) (hd : 1 ≤ d)
    (c : K) (hc : c ≠ 0) (lam : Fin d → K)
    (hinj : Function.Injective lam) (hne : ∀ j : Fin d, lam j ≠ 0) :
    let p : Polynomial K :=
      Polynomial.C c * ∏ j : Fin d, (1 - Polynomial.C (lam j) * Polynomial.X)
    let f : PowerSeries K :=
      PowerSeries.mk fun n =>
        c⁻¹ * ∑ j : Fin d,
          lam j ^ (n + d - 1) * (∏ l ∈ Finset.univ.erase j, (lam j - lam l))⁻¹
    f * (p : PowerSeries K) = 1 ∧ HasPolyInverse K f := by
  intro p f
  classical
  let w : Fin d → K := fun j =>
    lam j ^ (d - 1) * (∏ l ∈ Finset.univ.erase j, (lam j - lam l))⁻¹
  have hf_eq : f = PowerSeries.C c⁻¹ *
      ∑ j : Fin d, PowerSeries.C (w j) * PowerSeries.mk (fun n => lam j ^ n) := by
    ext n
    simp only [f, w, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : n + d - 1 = (d - 1) + n := by omega
    rw [hexp, pow_add]
    ring
  let Q : Polynomial K :=
    ∑ j : Fin d, Polynomial.C (w j) * ∏ l ∈ Finset.univ.erase j, (1 - Polynomial.C (lam l) * Polynomial.X)
  have hfp : f * (p : PowerSeries K) = (Q : PowerSeries K) := by
    rw [hf_eq]
    have hcoe_prod : ∀ (s : Finset (Fin d)) (g : Fin d → Polynomial K),
        ((∏ i ∈ s, g i : Polynomial K) : PowerSeries K) = ∏ i ∈ s, (g i : PowerSeries K) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.coe_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
    have hcoe_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Polynomial K),
        ((∑ i ∈ s, g i : Polynomial K) : PowerSeries K) = ∑ i ∈ s, (g i : PowerSeries K) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.coe_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]
    have hp_coe : (p : PowerSeries K) =
        PowerSeries.C c * ∏ j : Fin d, ((1 - Polynomial.C (lam j) * Polynomial.X : Polynomial K) : PowerSeries K) := by
      rw [show p = Polynomial.C c * ∏ j : Fin d, (1 - Polynomial.C (lam j) * Polynomial.X) from rfl,
        Polynomial.coe_mul, Polynomial.coe_C, hcoe_prod]
    rw [hp_coe]
    have hcc : PowerSeries.C c⁻¹ * PowerSeries.C c = (1 : PowerSeries K) := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have hmul_eq : PowerSeries.C c⁻¹ * (∑ j : Fin d, PowerSeries.C (w j) * PowerSeries.mk (fun n => lam j ^ n)) *
        (PowerSeries.C c * ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K)) =
        (PowerSeries.C c⁻¹ * PowerSeries.C c) *
          ∑ j : Fin d, PowerSeries.C (w j) *
            (PowerSeries.mk (fun n => lam j ^ n) *
              ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K)) := by
      calc PowerSeries.C c⁻¹ * (∑ j : Fin d, PowerSeries.C (w j) * PowerSeries.mk (fun n => lam j ^ n)) *
              (PowerSeries.C c * ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K))
          = (PowerSeries.C c⁻¹ * PowerSeries.C c) *
              ((∑ j : Fin d, PowerSeries.C (w j) * PowerSeries.mk (fun n => lam j ^ n)) *
                ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K)) := by ring
        _ = (PowerSeries.C c⁻¹ * PowerSeries.C c) *
              ∑ j : Fin d, PowerSeries.C (w j) *
                (PowerSeries.mk (fun n => lam j ^ n) *
                  ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K)) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    calc PowerSeries.C c⁻¹ * (∑ j : Fin d, PowerSeries.C (w j) * PowerSeries.mk (fun n => lam j ^ n)) *
            (PowerSeries.C c * ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K))
        = (PowerSeries.C c⁻¹ * PowerSeries.C c) *
            ∑ j : Fin d, PowerSeries.C (w j) *
              (PowerSeries.mk (fun n => lam j ^ n) *
                ∏ l : Fin d, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K)) := hmul_eq
      _ = ∑ j : Fin d, PowerSeries.C (w j) *
            ∏ l ∈ Finset.univ.erase j, ((1 - Polynomial.C (lam l) * Polynomial.X : Polynomial K) : PowerSeries K) := by
          rw [hcc, one_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← mul_assoc (PowerSeries.mk _), geom_mul_one_sub (lam j), one_mul]
      _ = (Q : PowerSeries K) := by
          rw [show Q = ∑ j : Fin d, Polynomial.C (w j) *
            ∏ l ∈ Finset.univ.erase j, (1 - Polynomial.C (lam l) * Polynomial.X) from rfl, hcoe_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coe_mul, Polynomial.coe_C, hcoe_prod]
  have hQ_eq : Q = 1 := by
    have hdeg_Q : Q.natDegree < d := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => ?_⟩
      calc (Polynomial.C (w j) *
              ∏ l ∈ Finset.univ.erase j, (1 - Polynomial.C (lam l) * Polynomial.X)).natDegree
          ≤ (∏ l ∈ Finset.univ.erase j, (1 - Polynomial.C (lam l) * Polynomial.X)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ∑ l ∈ Finset.univ.erase j, (1 - Polynomial.C (lam l) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _l ∈ Finset.univ.erase j, 1 := by
            refine Finset.sum_le_sum fun l _ => ?_
            calc (1 - Polynomial.C (lam l) * Polynomial.X).natDegree
                ≤ max (1 : Polynomial K).natDegree (Polynomial.C (lam l) * Polynomial.X).natDegree :=
                  Polynomial.natDegree_sub_le _ _
              _ ≤ 1 := by
                  simp [Polynomial.natDegree_one]
                  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le)
        _ = (Finset.univ.erase j).card := by simp
        _ = d - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        _ < d := by omega
    have hdeg_sub : (Q - 1).natDegree < d := by
      refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
      exact max_lt hdeg_Q (by simp; omega)
    have hroots : ∀ m : Fin d, (Q - 1).eval (lam m)⁻¹ = 0 := by
      intro m
      rw [Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
      rw [Finset.sum_eq_single m]
      · have hprod_eq : ∏ l ∈ Finset.univ.erase m, (1 - lam l * (lam m)⁻¹) =
            (∏ l ∈ Finset.univ.erase m, (lam m - lam l)) * ((lam m)⁻¹) ^ (d - 1) := by
          have hterm : ∀ l ∈ Finset.univ.erase m,
              1 - lam l * (lam m)⁻¹ = (lam m - lam l) * (lam m)⁻¹ := fun l _ => by
            field_simp [hne m]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
        have hden_ne : ∏ l ∈ Finset.univ.erase m, (lam m - lam l) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l hl =>
            sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hl).symm)
        rw [hprod_eq]
        dsimp [w]
        have hpow : lam m ^ (d - 1) * ((lam m)⁻¹) ^ (d - 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (hne m), one_pow]
        calc lam m ^ (d - 1) * (∏ l ∈ Finset.univ.erase m, (lam m - lam l))⁻¹ *
              ((∏ l ∈ Finset.univ.erase m, (lam m - lam l)) * ((lam m)⁻¹) ^ (d - 1))
            = (lam m ^ (d - 1) * ((lam m)⁻¹) ^ (d - 1)) *
              ((∏ l ∈ Finset.univ.erase m, (lam m - lam l))⁻¹ *
                ∏ l ∈ Finset.univ.erase m, (lam m - lam l)) := by ring
          _ = 1 * 1 := by rw [hpow, inv_mul_cancel₀ hden_ne]
          _ = 1 := mul_one 1
      · intro j _ hjm
        have hm_mem : m ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩
        have h0 : ∏ l ∈ Finset.univ.erase j, (1 - lam l * (lam m)⁻¹) = 0 :=
          Finset.prod_eq_zero hm_mem (by rw [mul_inv_cancel₀ (hne m), sub_self])
        rw [h0, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ m) habs
    have hsub0 : Q - 1 = 0 := by
      by_contra hne_sub
      let roots : Finset K := Finset.univ.image (fun m : Fin d => (lam m)⁻¹)
      have hcard : roots.card = d := by
        rw [Finset.card_image_of_injective _ (fun a b h => hinj (inv_injective h)),
          Finset.card_fin]
      have hsub_roots : roots ⊆ (Q - 1).roots.toFinset := by
        intro x hx
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne_sub).mpr (hroots m))
      have hle : d ≤ (Q - 1).natDegree := by
        calc d = roots.card := hcard.symm
          _ ≤ (Q - 1).roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ (Q - 1).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Q - 1).natDegree := Polynomial.card_roots' _
      omega
    exact sub_eq_zero.mp hsub0
  have h1 : f * (p : PowerSeries K) = 1 := by rw [hfp, hQ_eq, Polynomial.coe_one]
  exact ⟨h1, ⟨p, h1⟩⟩

end OMA_mo_312145_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_312145_c2.main := by
  open OMA_mo_312145_c2_aux in
  refine ⟨parent_example, ?_, ?_, ?_⟩
  · intro A _
    refine ⟨hasPolyInverse_iff_rec, poly_inv_unique,
      fun _ hf => isUnit_of_hasPolyInverse hf, isUnit_poly_coe_iff,
      poly_hasPolyInverse_iff, fun f g hf hg =>
        ⟨(OMA.S_mo_312145_c2.polyInvSubmonoid A).mul_mem hf hg,
         (OMA.S_mo_312145_c2.polyInvSubmonoid A).one_mem⟩⟩
  · intro K _ f
    refine ⟨⟨?_, ?_⟩, hasPolyInverse_iff_rat_dvd f⟩
    · rintro ⟨p, q, hp0, hpq⟩
      exact rational_forward_clean f p q hp0 hpq
    · rintro ⟨r, N, hdet⟩
      exact rational_backward f r N hdet
  · intro K _ d hd c hc lam hinj hne
    exact distinct_roots_inv d hd c hc lam hinj hne
