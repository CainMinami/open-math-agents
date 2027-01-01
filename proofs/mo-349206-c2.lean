import OMAStatements.S_mo_349206_c2

open OMA.S_mo_349206_c2

namespace OMA.P_mo_349206_c2

open Matrix Polynomial BigOperators
open scoped NNReal RealInnerProductSpace

/-! ### Section 0: Diagonal, rank-one, and characteristic-polynomial helpers -/

private lemma diag_sqrt_mul_self {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    Matrix.diagonal (fun i => Real.sqrt (p i)) * Matrix.diagonal (fun i => Real.sqrt (p i)) =
      Matrix.diagonal p := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  exact Real.mul_self_sqrt (hp i).le

private lemma diag_inv_mul_self {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
        Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) =
      Matrix.diagonal (fun i => (p i)⁻¹) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [← mul_inv, Real.mul_self_sqrt (hp i).le]

private lemma diag_sqrt_mul_inv {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    Matrix.diagonal (fun i => Real.sqrt (p i)) *
        Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℝ) (n := Fin n) using 1
  congr 1; funext i
  exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hp i))

private lemma diag_inv_mul_sqrt {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
        Matrix.diagonal (fun i => Real.sqrt (p i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (α := ℝ) (n := Fin n) using 1
  congr 1; funext i
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hp i))

private lemma diag_inv_vecMulVec {n : ℕ} {p : Fin n → ℝ} (b : Fin n → ℝ) :
    Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) * Matrix.vecMulVec b b *
        Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) =
      Matrix.vecMulVec (fun i => b i / Real.sqrt (p i)) (fun i => b i / Real.sqrt (p i)) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, div_eq_mul_inv]
  ring

private lemma vecMulVec_eq_rep {n : ℕ} (u v : Fin n → ℝ) :
    Matrix.vecMulVec u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply]

private lemma det_one_add_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq_rep]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow u v

private lemma det_one_sub_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    (1 - Matrix.vecMulVec u v).det = 1 - v ⬝ᵥ u := by
  have h : (1 - Matrix.vecMulVec u v : Sq n) = 1 + Matrix.vecMulVec (-u) v := by
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [h, det_one_add_vecMulVec, dotProduct_neg]; ring

private lemma dot_self_div_sqrt {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (b : Fin n → ℝ) :
    (fun i => b i / Real.sqrt (p i)) ⬝ᵥ (fun i => b i / Real.sqrt (p i)) =
      ∑ i, b i ^ 2 / p i := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt (hp i).le, sq]

private lemma sum_sq_div_eq_dot {n : ℕ} {p : Fin n → ℝ} (b : Fin n → ℝ) :
    ∑ i, b i ^ 2 / p i = b ⬝ᵥ (Matrix.diagonal (fun i => (p i)⁻¹) *ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma sum_sq_div_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (b : Fin n → ℝ) :
    0 ≤ ∑ i, b i ^ 2 / p i :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i).le

private lemma sum_sq_div_pos_iff {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (b : Fin n → ℝ) :
    0 < ∑ i, b i ^ 2 / p i ↔ b ≠ 0 := by
  constructor
  · intro h hb
    subst hb
    simp at h
  · intro hb
    have hne : ∃ i, b i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hb (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (hp j).le)
      ⟨i, Finset.mem_univ i, div_pos (sq_pos_of_ne_zero hi) (hp i)⟩

private lemma charpoly_vecMulVec {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    (Matrix.vecMulVec u u).charpoly = Polynomial.X ^ (n - 1) *
      (Polynomial.X - Polynomial.C (u ⬝ᵥ u)) := by
  have hmul : Polynomial.X * (Matrix.vecMulVec u u).charpoly =
      Polynomial.X * (Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (u ⬝ᵥ u))) := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_C]
      congr 1
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      have hmat : (Polynomial.evalRingHom t).mapMatrix (Matrix.charmatrix (Matrix.vecMulVec u u)) =
          t • (1 - Matrix.vecMulVec (fun i => t⁻¹ * u i) u) := by
        ext i j
        change (Polynomial.evalRingHom t) (Matrix.charmatrix (Matrix.vecMulVec u u) i j) = _
        by_cases hij : i = j
        · subst hij
          simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
          field_simp [ht]
        · simp [hij, Matrix.charmatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
          field_simp [ht]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, det_one_sub_vecMulVec]
      have hdot : u ⬝ᵥ (fun i => t⁻¹ * u i) = t⁻¹ * (u ⬝ᵥ u) := by
        simp [dotProduct, Finset.mul_sum]; congr 1; funext i; ring
      rw [hdot]
      have hpow : t ^ n = t ^ (n - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hpow]
      field_simp [ht]
  exact mul_left_cancel₀ Polynomial.X_ne_zero hmul

private lemma charpoly_eval_eq_det {n : ℕ} (A : Sq n) (t : ℝ) :
    A.charpoly.eval t = (t • (1 : Sq n) - A).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  change (Polynomial.evalRingHom t) (Matrix.charmatrix A i j) = _
  by_cases hij : i = j <;> simp [hij, Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]

private lemma charpoly_add_const_one {n : ℕ} (A : Sq n) (c : ℝ) :
    (c • (1 : Sq n) + A).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  apply Polynomial.funext; intro t
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    charpoly_eval_eq_det, charpoly_eval_eq_det]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply] <;> ring

private lemma charpoly_one_add_vecMulVec {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) :
    (1 + Matrix.vecMulVec u u).charpoly =
      (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 + u ⬝ᵥ u)) := by
  have h1 : (1 + Matrix.vecMulVec u u : Sq n) = (1 : ℝ) • 1 + Matrix.vecMulVec u u := by
    simp
  rw [h1, charpoly_add_const_one, charpoly_vecMulVec hn u]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sub_comp,
    Polynomial.C_comp, map_one, map_add]
  ring

private lemma charpoly_one_sub_vecMulVec {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    (1 - Matrix.vecMulVec v v).charpoly =
      (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 - v ⬝ᵥ v)) := by
  have hmul : (Polynomial.X - 1) * (1 - Matrix.vecMulVec v v).charpoly =
      (Polynomial.X - 1) *
        ((Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 - v ⬝ᵥ v))) := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 1
    · simp [ht]
    · have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_C]
      congr 1
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      have hmat : (Polynomial.evalRingHom t).mapMatrix (Matrix.charmatrix (1 - Matrix.vecMulVec v v)) =
          (t - 1) • (1 + Matrix.vecMulVec (fun i => (t - 1)⁻¹ * v i) v) := by
        ext i j
        change (Polynomial.evalRingHom t) (Matrix.charmatrix (1 - Matrix.vecMulVec v v) i j) = _
        by_cases hij : i = j
        · subst hij
          simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
          field_simp [ht1]; ring
        · simp [hij, Matrix.charmatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
          field_simp [ht1]
      rw [hmat, Matrix.det_smul, Fintype.card_fin, det_one_add_vecMulVec]
      have hdot : v ⬝ᵥ (fun i => (t - 1)⁻¹ * v i) = (t - 1)⁻¹ * (v ⬝ᵥ v) := by
        simp [dotProduct, Finset.mul_sum]; congr 1; funext i; ring
      rw [hdot]
      have hpow : (t - 1) ^ n = (t - 1) ^ (n - 1) * (t - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hpow]
      field_simp [ht1]
      ring
  have hne : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  exact mul_left_cancel₀ hne hmul

private lemma posSemidef_vecMulVec_self {n : ℕ} (u : Fin n → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have h : star x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact sq_nonneg _

private lemma posSemidef_eq_vecMulVec_of_charpoly {n : ℕ} {D : Sq n} (hD : D.PosSemidef)
    (hcp : 0 < n → D.charpoly = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C D.trace)) :
    ∃ u : Fin n → ℝ, D = Matrix.vecMulVec u u := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hH : D.IsHermitian := hD.isHermitian
    have hnonneg : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hD.eigenvalues_nonneg i
    have hsum : ∑ i, hH.eigenvalues i = D.trace := by
      have hc := hH.charpoly_eq
      have htr : D.trace = ∑ i, hH.eigenvalues i := by
        exact hH.trace_eq_sum_eigenvalues
      exact htr.symm
    have hroots : (Finset.univ.val.map hH.eigenvalues) =
        Multiset.replicate (n - 1) (0 : ℝ) + {D.trace} := by
      have h1 := hH.roots_charpoly_eq_eigenvalues
      rw [hcp hn_pos] at h1
      have hne1 : (Polynomial.X ^ (n - 1) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have hne2 : (Polynomial.X - Polynomial.C D.trace : ℝ[X]) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero _
      rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_pow,
        Polynomial.roots_X_sub_C] at h1
      have hmap : (Finset.univ.val.map hH.eigenvalues) = (List.ofFn hH.eigenvalues : Multiset ℝ) := by
        rw [Fin.univ_def, List.ofFn_eq_map]; rfl
      rw [hmap]
      simpa [Multiset.nsmul_singleton] using h1.symm
    -- At most one eigenvalue is nonzero; pick that index (or 0 if all zero).
    have hex : ∃ k : Fin n, ∀ i : Fin n, i ≠ k → hH.eigenvalues i = 0 := by
      by_cases hall : ∀ i, hH.eigenvalues i = 0
      · exact ⟨⟨0, hn_pos⟩, fun i _ => hall i⟩
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        refine ⟨k, fun i hik => ?_⟩
        by_contra hi
        have hcnt_le : ((Finset.univ.filter (fun j : Fin n => hH.eigenvalues j = 0)).card) ≤ n - 2 := by
          have hsub : ({k, i} : Finset (Fin n)) ⊆
              Finset.univ.filter (fun j : Fin n => hH.eigenvalues j ≠ 0) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hj with rfl | rfl <;> assumption
          have h2 : 2 ≤ (Finset.univ.filter (fun j : Fin n => ¬ hH.eigenvalues j = 0)).card := by
            calc 2 = ({k, i} : Finset (Fin n)).card := (Finset.card_pair hik.symm).symm
              _ ≤ _ := Finset.card_le_card hsub
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun j => hH.eigenvalues j = 0)
          simp only [Finset.card_univ, Fintype.card_fin] at htot
          omega
        have hcnt_eq : (Finset.univ.filter (fun j : Fin n => hH.eigenvalues j = 0)).card =
            (Finset.univ.val.map hH.eigenvalues).count 0 := by
          rw [Multiset.count_eq_card_filter_eq]
          simp [Finset.card_def, Multiset.filter_map, Function.comp_def, eq_comm]
        have hcnt_ge : n - 1 ≤ (Finset.univ.val.map hH.eigenvalues).count 0 := by
          rw [hroots, Multiset.count_add, Multiset.count_replicate_self]
          omega
        omega
    obtain ⟨k, hk⟩ := hex
    let v : Fin n → ℝ := fun i => (hH.eigenvectorBasis k).ofLp i
    refine ⟨fun i => Real.sqrt (hH.eigenvalues k) * v i, ?_⟩
    conv_lhs => rw [hH.spectral_theorem]
    ext i j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.star_apply,
      Matrix.diagonal_apply, Matrix.vecMulVec_apply, Function.comp_apply, RCLike.ofReal_real_eq_id,
      id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul]
    have hsum_k : ∑ x : Fin n,
        (hH.eigenvectorUnitary : Sq n) i x * (hH.eigenvalues x * (hH.eigenvectorUnitary : Sq n) j x) =
        (hH.eigenvectorUnitary : Sq n) i k * (hH.eigenvalues k * (hH.eigenvectorUnitary : Sq n) j k) := by
      refine Finset.sum_eq_single k (fun x _ hx => by simp [hk x hx]) (fun h => absurd (Finset.mem_univ k) h)
    calc ∑ x : Fin n, (hH.eigenvectorUnitary : Sq n) i x * hH.eigenvalues x *
            (star (hH.eigenvectorUnitary : Sq n)) x j
        = ∑ x : Fin n, (hH.eigenvectorUnitary : Sq n) i x *
            (hH.eigenvalues x * (hH.eigenvectorUnitary : Sq n) j x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              change _ = _; simp [Matrix.star_apply, mul_assoc]
      _ = (hH.eigenvectorUnitary : Sq n) i k *
            (hH.eigenvalues k * (hH.eigenvectorUnitary : Sq n) j k) := hsum_k
      _ = (Real.sqrt (hH.eigenvalues k) * v i) * (Real.sqrt (hH.eigenvalues k) * v j) := by
            have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) = hH.eigenvalues k :=
              Real.mul_self_sqrt (hnonneg k)
            have hi : (hH.eigenvectorUnitary : Sq n) i k = v i := rfl
            have hj : (hH.eigenvectorUnitary : Sq n) j k = v j := rfl
            rw [hi, hj]
            calc v i * (hH.eigenvalues k * v j)
                = hH.eigenvalues k * (v i * v j) := by ring
              _ = (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) * (v i * v j) := by
                    rw [hsq]
              _ = (Real.sqrt (hH.eigenvalues k) * v i) * (Real.sqrt (hH.eigenvalues k) * v j) := by
                    ring

private lemma charpoly_sub_const_one {n : ℕ} (A : Sq n) (c : ℝ) :
    (A - c • (1 : Sq n)).charpoly = A.charpoly.comp (Polynomial.X + Polynomial.C c) := by
  have h : A - c • (1 : Sq n) = (-c) • (1 : Sq n) + A := by
    ext i j; simp [sub_eq_add_neg, add_comm]
  rw [h, charpoly_add_const_one]
  simp [sub_eq_add_neg]

private lemma charpoly_const_one_sub {n : ℕ} (A : Sq n) (c : ℝ) :
    (c • (1 : Sq n) - A).charpoly =
      Polynomial.C ((-1 : ℝ) ^ n) * A.charpoly.comp (Polynomial.C c - Polynomial.X) := by
  apply Polynomial.funext; intro t
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, charpoly_eval_eq_det, charpoly_eval_eq_det]
  have hm : t • (1 : Sq n) - (c • 1 - A) = -((c - t) • (1 : Sq n) - A) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply] <;> ring
  rw [hm, Matrix.det_neg, Fintype.card_fin]

private lemma isSymm_iff_isHermitian_real {n : ℕ} (M : Sq n) :
    M.IsSymm ↔ M.IsHermitian := by
  simp [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### Section 1: Parent cone-membership characterization -/

private lemma sum_diag_single {n : ℕ} (p : Fin n → ℝ) :
    ∑ i : Fin n, p i • Matrix.diagonal (Pi.single i (1 : ℝ)) = Matrix.diagonal p := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc
    simp [Pi.single_apply]
  · simp [hrc]

private lemma sum_generator_some {n : ℕ} (A : Sq n) (b p : Fin n → ℝ) :
    ∑ i : Fin n, p i • generator A b (some i) =
      A.transpose * Matrix.diagonal p * A - Matrix.diagonal p := by
  have hterm : ∀ i : Fin n, p i • generator A b (some i) =
      A.transpose * (p i • Matrix.diagonal (Pi.single i (1 : ℝ))) * A -
        p i • Matrix.diagonal (Pi.single i (1 : ℝ)) := by
    intro i
    change p i • (A.transpose * Matrix.diagonal (Pi.single i (1 : ℝ)) * A -
      Matrix.diagonal (Pi.single i (1 : ℝ))) = _
    ext r c
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_diag_single]

private lemma part1_parent (n : ℕ) (A : Sq n) (b : Fin n → ℝ) :
    InS n A b ↔
      -(∑ i, generator A b i) ∈ Submodule.span ℝ≥0 (Set.range (generator A b)) := by
  constructor
  · rintro ⟨p, hp, hpeq⟩
    let M : ℝ := 1 + ∑ i : Fin n, (p i)⁻¹
    have hM_ge1 : 1 ≤ M := by
      have : 0 ≤ ∑ i : Fin n, (p i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp i).le
      linarith
    have hMp_ge1 : ∀ i : Fin n, 1 ≤ M * p i := by
      intro i
      have h1 : (p i)⁻¹ ≤ ∑ j : Fin n, (p j)⁻¹ :=
        Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hp j).le) (Finset.mem_univ i)
      have h2 : (p i)⁻¹ ≤ M := by linarith
      calc 1 = (p i)⁻¹ * p i := (inv_mul_cancel₀ (hp i).ne').symm
        _ ≤ M * p i := mul_le_mul_of_nonneg_right h2 (hp i).le
    let c : Option (Fin n) → ℝ≥0 := fun
      | none => ⟨M - 1, sub_nonneg.mpr hM_ge1⟩
      | some i => ⟨M * p i - 1, sub_nonneg.mpr (hMp_ge1 i)⟩
    have hsum : ∑ o : Option (Fin n), c o • generator A b o = -(∑ o : Option (Fin n), generator A b o) := by
      have hzero : ∑ o : Option (Fin n), ((1 : ℝ) + (c o : ℝ)) • generator A b o = 0 := by
        rw [Fintype.sum_option]
        have hnone : (1 : ℝ) + (c none : ℝ) = M := by change 1 + (M - 1) = M; ring
        have hsome : ∀ i : Fin n, (1 : ℝ) + (c (some i) : ℝ) = M * p i :=
          fun i => by change 1 + (M * p i - 1) = M * p i; ring
        rw [hnone]
        simp_rw [hsome, mul_smul, ← Finset.smul_sum, sum_generator_some, hpeq]
        simp [generator]
      calc ∑ o : Option (Fin n), c o • generator A b o
          = ∑ o : Option (Fin n), ((1 : ℝ) + (c o : ℝ)) • generator A b o -
              ∑ o : Option (Fin n), generator A b o := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun o _ => ?_
                change ((c o : ℝ)) • generator A b o = _
                rw [add_smul, one_smul]; abel
        _ = -(∑ o : Option (Fin n), generator A b o) := by rw [hzero, zero_sub]
    rw [← hsum]
    exact Submodule.sum_mem _ fun o _ =>
      Submodule.smul_mem _ (c o) (Submodule.subset_span ⟨o, rfl⟩)
  · intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hzero : ∑ o : Option (Fin n), ((1 : ℝ) + (c o : ℝ)) • generator A b o = 0 := by
      have : ∑ o : Option (Fin n), ((c o : ℝ)) • generator A b o =
          -(∑ o : Option (Fin n), generator A b o) := hc
      calc ∑ o : Option (Fin n), ((1 : ℝ) + (c o : ℝ)) • generator A b o
          = ∑ o : Option (Fin n), generator A b o +
              ∑ o : Option (Fin n), (c o : ℝ) • generator A b o := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun o _ => by rw [add_smul, one_smul]
        _ = 0 := by rw [this, add_neg_cancel]
    rw [Fintype.sum_option, sum_generator_some] at hzero
    have h0_pos : 0 < (1 : ℝ) + (c none : ℝ) := by positivity
    refine ⟨fun i => ((1 : ℝ) + (c (some i) : ℝ)) / ((1 : ℝ) + (c none : ℝ)),
      fun i => div_pos (by positivity) h0_pos, ?_⟩
    have heq : A.transpose * Matrix.diagonal (fun i => (1 : ℝ) + (c (some i) : ℝ)) * A -
        Matrix.diagonal (fun i => (1 : ℝ) + (c (some i) : ℝ)) =
        ((1 : ℝ) + (c none : ℝ)) • Matrix.vecMulVec b b := by
      simp only [generator, smul_neg] at hzero
      exact eq_of_sub_eq_zero (by rw [← hzero]; abel)
    have hsc := congrArg (fun X => ((1 : ℝ) + (c none : ℝ))⁻¹ • X) heq
    rw [smul_smul, inv_mul_cancel₀ h0_pos.ne', one_smul] at hsc
    convert hsc using 1
    ext r c'
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, div_eq_inv_mul, Finset.sum_mul, mul_sub, Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
    · by_cases h : r = c' <;> simp [h] <;> ring

/-! ### Section 2: Stiemke / Farkas dual certificate -/

private lemma cone_caratheodory {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (g : ι → V) {x : V} (hx : x ∈ Submodule.span ℝ≥0 (Set.range g)) :
    ∃ (t : Finset ι) (c : ι → ℝ),
      LinearIndependent ℝ (fun i : t => g i) ∧
      (∀ i ∈ t, 0 ≤ c i) ∧
      ∑ i ∈ t, c i • g i = x := by
  classical
  have hmem : ∃ s : Finset ι, ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ ∑ i ∈ s, c i • g i = x := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨Finset.univ, fun i => (c i : ℝ), fun i _ => (c i).2, hc⟩
  have hex_k : ∃ k : ℕ, ∃ s : Finset ι, s.card = k ∧
      ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ ∑ i ∈ s, c i • g i = x := by
    obtain ⟨s, c, hc, hsum⟩ := hmem
    exact ⟨s.card, s, rfl, c, hc, hsum⟩
  let k0 := Nat.find hex_k
  obtain ⟨s, hs_card, c, hc_nn, hsum⟩ := Nat.find_spec hex_k
  have hmin : ∀ s' : Finset ι, (∃ c' : ι → ℝ, (∀ i ∈ s', 0 ≤ c' i) ∧ ∑ i ∈ s', c' i • g i = x) →
      s.card ≤ s'.card := by
    intro s' hs'
    rw [hs_card]
    exact Nat.find_min' hex_k ⟨s', rfl, hs'⟩
  have hc_pos : ∀ i ∈ s, 0 < c i := by
    intro i hi
    refine lt_of_le_of_ne (hc_nn i hi) ?_
    intro h0
    have hlt : (s.erase i).card < s.card := Finset.card_erase_lt_of_mem hi
    have hle := hmin (s.erase i) ⟨c, fun j hj => hc_nn j (Finset.mem_of_mem_erase hj), by
      have := Finset.add_sum_erase s (fun j => c j • g j) hi
      rw [← h0, zero_smul, zero_add] at this
      exact this.trans hsum⟩
    omega
  refine ⟨s, c, ?_, hc_nn, hsum⟩
  rw [Fintype.linearIndependent_iff]
  intro d hd
  by_contra hne
  push Not at hne
  obtain ⟨j1, hj1⟩ := hne
  have hex_d : ∃ d' : s → ℝ, (∃ j : s, 0 < d' j) ∧ ∑ j : s, d' j • g j = 0 := by
    by_cases hp : ∃ j : s, 0 < d j
    · exact ⟨d, hp, hd⟩
    · push Not at hp
      refine ⟨fun j => -d j, ⟨j1, neg_pos.mpr (lt_of_le_of_ne (hp j1) hj1)⟩, ?_⟩
      simp_rw [neg_smul, Finset.sum_neg_distrib, hd, neg_zero]
  obtain ⟨d', ⟨jp, hjp⟩, hd'⟩ := hex_d
  let Spos : Finset s := Finset.univ.filter fun j => 0 < d' j
  have hSpos_ne : Spos.Nonempty := ⟨jp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩⟩
  obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image Spos (fun j => c j / d' j) hSpos_ne
  have hd0_pos : 0 < d' j0 := (Finset.mem_filter.mp hj0_mem).2
  let α : ℝ := c j0 / d' j0
  have hα_pos : 0 < α := div_pos (hc_pos j0.1 j0.2) hd0_pos
  let c' : ι → ℝ := fun i => if h : i ∈ s then c i - α * d' ⟨i, h⟩ else 0
  have hc'_nn : ∀ i ∈ s.erase j0.1, 0 ≤ c' i := by
    intro i hi
    have his : i ∈ s := Finset.mem_of_mem_erase hi
    simp only [c', dif_pos his]
    by_cases hdi : 0 < d' ⟨i, his⟩
    · have hmin_i : α ≤ c i / d' ⟨i, his⟩ :=
        hj0_min ⟨i, his⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩)
      have := (le_div_iff₀ hdi).mp hmin_i
      linarith
    · push Not at hdi
      have : α * d' ⟨i, his⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hdi
      linarith [hc_nn i his]
  have hc'_j0 : c' j0.1 = 0 := by
    simp only [c', dif_pos j0.2, α, div_mul_cancel₀ _ hd0_pos.ne', sub_self]
  have hsum' : ∑ i ∈ s.erase j0.1, c' i • g i = x := by
    have h1 : ∑ i ∈ s, c' i • g i = x := by
      have hsub : ∑ i ∈ s, c' i • g i =
          ∑ i ∈ s, c i • g i - α • ∑ j : s, d' j • g j := by
        rw [Finset.smul_sum, ← Finset.sum_attach s (fun i => c' i • g i),
          ← Finset.sum_attach s (fun i => c i • g i), Finset.univ_eq_attach,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [c', dif_pos j.2, smul_smul, sub_smul]
      rw [hsub, hd', smul_zero, sub_zero, hsum]
    have := Finset.add_sum_erase s (fun i => c' i • g i) j0.2
    rw [hc'_j0, zero_smul, zero_add] at this
    exact this.trans h1
  have hlt := Finset.card_erase_lt_of_mem j0.2
  have hle := hmin (s.erase j0.1) ⟨c', hc'_nn, hsum'⟩
  omega

private lemma isClosed_span_nnreal_range {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
    (g : ι → V) :
    IsClosed (Submodule.span ℝ≥0 (Set.range g) : Set V) := by
  classical
  let T : Finset (Finset ι) := (Finset.univ : Finset ι).powerset.filter
    (fun (t : Finset ι) => LinearIndependent ℝ (fun i : ↥t => g i.1))
  have heq : (Submodule.span ℝ≥0 (Set.range g) : Set V) =
      ⋃ (t : Finset ι) (_ : t ∈ T),
        (fun c : ↥t → ℝ => ∑ i : ↥t, c i • g i.1) '' {c : ↥t → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, T,
      Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro hx
      obtain ⟨t, c, hli, hnn, hsum⟩ := cone_caratheodory g hx
      refine ⟨t, hli, fun i => c i.1, fun i => hnn i.1 i.2, ?_⟩
      simpa [← Finset.sum_attach t (fun i => c i • g i)] using hsum
    · rintro ⟨t, _, c, hnn, hsum⟩
      rw [← hsum]
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.smul_mem (Submodule.span ℝ≥0 (Set.range g)) (⟨c i, hnn i⟩ : ℝ≥0)
        (Submodule.subset_span ⟨i.1, rfl⟩)
  rw [heq]
  refine T.finite_toSet.isClosed_biUnion fun (t : Finset ι) ht => ?_
  have hli : LinearIndependent ℝ (fun i : ↥t => g i.1) := (Finset.mem_filter.mp ht).2
  let f : (↥t → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => ∑ i : ↥t, c i • g i.1
      map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hli) c hc
    exact funext h0
  let e : (↥t → ℝ) ≃ₗ[ℝ] LinearMap.range f := LinearEquiv.ofInjective f hfinj
  let ce : (↥t → ℝ) ≃L[ℝ] LinearMap.range f := e.toContinuousLinearEquiv
  have hpos_closed : IsClosed {c : ↥t → ℝ | ∀ i, 0 ≤ c i} := by
    rw [show {c : ↥t → ℝ | ∀ i, 0 ≤ c i} = ⋂ i : ↥t, {c : ↥t → ℝ | 0 ≤ c i} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have himg_closed_sub : IsClosed (ce '' {c : ↥t → ℝ | ∀ i, 0 ≤ c i}) :=
    ce.toHomeomorph.isClosed_image.mpr hpos_closed
  have hrange_closed : IsClosed (LinearMap.range f : Set V) :=
    Submodule.closed_of_finiteDimensional _
  have himg_eq : f '' {c : ↥t → ℝ | ∀ i, 0 ≤ c i} =
      Subtype.val '' (ce '' {c : ↥t → ℝ | ∀ i, 0 ≤ c i}) := by
    ext v; simp [ce, e]
  change IsClosed (f '' {c : ↥t → ℝ | ∀ i, 0 ≤ c i})
  rw [himg_eq]
  exact hrange_closed.isClosedEmbedding_subtypeVal.isClosedMap _ himg_closed_sub

private lemma farkas_cone {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
    (g : ι → V) (x : V) :
    x ∈ Submodule.span ℝ≥0 (Set.range g) ∨
      ∃ y : V, (∀ i, 0 ≤ ⟪y, g i⟫) ∧ ⟪y, x⟫ < 0 := by
  by_cases hx : x ∈ Submodule.span ℝ≥0 (Set.range g)
  · exact Or.inl hx
  · right
    have hconv : Convex ℝ (Submodule.span ℝ≥0 (Set.range g) : Set V) := by
      intro a ha b hb u v hu hv _
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨u, hu⟩ : ℝ≥0) ha)
        (Submodule.smul_mem _ (⟨v, hv⟩ : ℝ≥0) hb)
    have hcl : IsClosed (Submodule.span ℝ≥0 (Set.range g) : Set V) :=
      isClosed_span_nnreal_range g
    obtain ⟨φ, r, hlt, hgt⟩ := geometric_hahn_banach_point_closed hconv hcl hx
    have hr_neg : r < 0 := by simpa using hgt 0 (Submodule.zero_mem _)
    let y : V := (InnerProductSpace.toDual ℝ V).symm φ
    refine ⟨y, ?_, ?_⟩
    · intro i
      have hy_eq : ⟪y, g i⟫ = φ (g i) := by simp [y]
      rw [hy_eq]
      by_contra hneg
      push Not at hneg
      let t : ℝ := (r - 1) / φ (g i)
      have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
      have hm : t • g i ∈ (Submodule.span ℝ≥0 (Set.range g) : Set V) :=
        Submodule.smul_mem (Submodule.span ℝ≥0 (Set.range g)) (⟨t, ht⟩ : ℝ≥0)
          (Submodule.subset_span ⟨i, rfl⟩)
      have := hgt (t • g i) hm
      rw [map_smul, smul_eq_mul, show t * φ (g i) = r - 1 from div_mul_cancel₀ _ hneg.ne] at this
      linarith
    · have hy_eq : ⟪y, x⟫ = φ x := by simp [y]
      rw [hy_eq]
      linarith

private lemma stiemke {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
    (g : ι → V) :
    (∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i • g i = 0) ↔
      ¬ ∃ y : V, (∀ i, 0 ≤ ⟪y, g i⟫) ∧ (∃ i, 0 < ⟪y, g i⟫) := by
  constructor
  · rintro ⟨w, hw, hsum⟩ ⟨y, hnn, k, hk⟩
    have h0 : ⟪y, ∑ i, w i • g i⟫ = 0 := by rw [hsum, inner_zero_right]
    rw [inner_sum] at h0
    have hpos : 0 < ∑ i, ⟪y, w i • g i⟫ :=
      Finset.sum_pos' (fun i _ => by rw [real_inner_smul_right]; exact mul_nonneg (hw i).le (hnn i))
        ⟨k, Finset.mem_univ k, by rw [real_inner_smul_right]; exact mul_pos (hw k) hk⟩
    linarith
  · intro hno
    have hall : ∀ k : ι, -g k ∈ Submodule.span ℝ≥0 (Set.range g) := by
      intro k
      rcases farkas_cone g (-g k) with hm | ⟨y, hnn, hlt⟩
      · exact hm
      · exfalso
        rw [inner_neg_right] at hlt
        exact hno ⟨y, hnn, k, by linarith⟩
    choose c hc using fun k =>
      (Submodule.mem_span_range_iff_exists_fun ℝ≥0).mp (hall k)
    refine ⟨fun i => 1 + ∑ k : ι, (c k i : ℝ), fun i => by
      have : 0 ≤ ∑ k : ι, (c k i : ℝ) := Finset.sum_nonneg fun k _ => (c k i).2
      linarith, ?_⟩
    calc ∑ i, (1 + ∑ k : ι, (c k i : ℝ)) • g i
        = ∑ i, g i + ∑ i, ∑ k, (c k i : ℝ) • g i := by
            simp_rw [add_smul, one_smul, Finset.sum_add_distrib, Finset.sum_smul]
      _ = ∑ k, g k + ∑ k, ∑ i, (c k i : ℝ) • g i := by
            rw [Finset.sum_comm]
      _ = ∑ k, (g k + ∑ i, (c k i : ℝ) • g i) := by rw [Finset.sum_add_distrib]
      _ = ∑ k, (g k + (-g k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            simpa only [NNReal.smul_def] using hc k
      _ = 0 := by simp

private noncomputable def matToEucl {n : ℕ} (M : Sq n) : EuclideanSpace ℝ (Fin n × Fin n) :=
  (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm (fun p => M p.1 p.2)

private lemma inner_matToEucl {n : ℕ} (X Y : Sq n) :
    ⟪matToEucl X, matToEucl Y⟫ = (X.transpose * Y).trace := by
  simp only [matToEucl, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  change ∑ p : Fin n × Fin n, Y p.1 p.2 * X p.1 p.2 = ∑ j : Fin n, ∑ i : Fin n, X i j * Y i j
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma trace_symm_part {n : ℕ} (Y G : Sq n) (hG : G.IsSymm) :
    let Ys := (2 : ℝ)⁻¹ • (Y + Y.transpose)
    (Ys.transpose * G).trace = (Y.transpose * G).trace := by
  intro Ys
  have hYs : Ys.transpose = Ys := by
    ext i j; simp [Ys, Matrix.transpose_apply, add_comm]
  rw [hYs]
  have ht : (Y * G).trace = (Y.transpose * G).trace := by
    calc (Y * G).trace = (Y * G).transpose.trace := (Matrix.trace_transpose _).symm
      _ = (G.transpose * Y.transpose).trace := by rw [Matrix.transpose_mul]
      _ = (G * Y.transpose).trace := by rw [hG.eq]
      _ = (Y.transpose * G).trace := Matrix.trace_mul_comm _ _
  simp only [Ys, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, ht]
  ring

private lemma generator_isSymm {n : ℕ} (A : Sq n) (b : Fin n → ℝ) (o : Option (Fin n)) :
    (generator A b o).IsSymm := by
  cases o with
  | none =>
      ext i j; simp [generator, Matrix.vecMulVec_apply, mul_comm]
  | some i =>
      ext r c
      simp only [generator, Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.diagonal_apply]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      · by_cases hrc : r = c
        · subst hrc; simp
        · simp [hrc, Ne.symm hrc]

private lemma trace_mul_gen_some {n : ℕ} (Y A : Sq n) (i : Fin n) :
    (Y.transpose * (A.transpose * Matrix.diagonal (Pi.single i (1 : ℝ)) * A -
        Matrix.diagonal (Pi.single i (1 : ℝ)))).trace =
      (A * Y.transpose * A.transpose - Y.transpose) i i := by
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_apply]
  congr 1
  · calc (Y.transpose * (A.transpose * Matrix.diagonal (Pi.single i (1 : ℝ)) * A)).trace
        = ((Y.transpose * A.transpose) * (Matrix.diagonal (Pi.single i (1 : ℝ)) * A)).trace := by
            simp [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (Pi.single i (1 : ℝ)) * A) * (Y.transpose * A.transpose)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (Pi.single i (1 : ℝ)) * (A * Y.transpose * A.transpose)).trace := by
            simp [Matrix.mul_assoc]
      _ = (A * Y.transpose * A.transpose) i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply]
  · calc (Y.transpose * Matrix.diagonal (Pi.single i (1 : ℝ))).trace
        = (Matrix.diagonal (Pi.single i (1 : ℝ)) * Y.transpose).trace := Matrix.trace_mul_comm _ _
      _ = Y.transpose i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, Pi.single_apply]

private lemma trace_mul_gen_none {n : ℕ} (Y : Sq n) (b : Fin n → ℝ) :
    (Y.transpose * (-Matrix.vecMulVec b b)).trace = -(b ⬝ᵥ (Y.transpose *ᵥ b)) := by
  simp only [Matrix.mul_neg, Matrix.trace_neg]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply]; ring

private lemma part2_stiemke (n : ℕ) (A : Sq n) (b : Fin n → ℝ) :
    ¬ InS n A b ↔
      ∃ Y : Sq n, Y.IsSymm ∧
        (∀ i, 0 ≤ (A * Y * A.transpose - Y) i i) ∧
        b ⬝ᵥ (Y *ᵥ b) ≤ 0 ∧
        ((∃ i, 0 < (A * Y * A.transpose - Y) i i) ∨ b ⬝ᵥ (Y *ᵥ b) < 0) := by
  have hS_iff : InS n A b ↔
      ∃ w : Option (Fin n) → ℝ, (∀ o, 0 < w o) ∧ ∑ o, w o • generator A b o = 0 := by
    constructor
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨fun | none => 1 | some i => p i, fun o => by cases o <;> simp [hp], ?_⟩
      rw [Fintype.sum_option, sum_generator_some, hpeq]
      simp [generator]
    · rintro ⟨w, hw, hsum⟩
      rw [Fintype.sum_option, sum_generator_some] at hsum
      have hw0 : 0 < w none := hw none
      refine ⟨fun i => w (some i) / w none, fun i => div_pos (hw (some i)) hw0, ?_⟩
      have heq : A.transpose * Matrix.diagonal (fun i => w (some i)) * A -
          Matrix.diagonal (fun i => w (some i)) = w none • Matrix.vecMulVec b b := by
        simp only [generator, smul_neg] at hsum
        exact eq_of_sub_eq_zero (by rw [← hsum]; abel)
      have hsc := congrArg (fun X => (w none)⁻¹ • X) heq
      rw [smul_smul, inv_mul_cancel₀ hw0.ne', one_smul] at hsc
      convert hsc using 1
      ext r c
      simp [Matrix.mul_apply, Matrix.diagonal_apply, div_eq_inv_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, smul_eq_mul, mul_sub, mul_assoc, mul_left_comm, mul_comm]
  have hS_eucl : InS n A b ↔
      ∃ w : Option (Fin n) → ℝ, (∀ o, 0 < w o) ∧ ∑ o, w o • matToEucl (generator A b o) = 0 := by
    rw [hS_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    constructor
    · intro h; ext ⟨i, j⟩
      have hij := congrFun (congrFun h i) j
      simp only [Fintype.sum_option, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply] at hij
      simp only [Fintype.sum_option, matToEucl, WithLp.ofLp_add, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply]
      exact hij
    · intro h; ext i j
      have hij := congrFun (congrArg WithLp.ofLp h) (i, j)
      simp only [Fintype.sum_option, matToEucl, WithLp.ofLp_add, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at hij
      simp only [Fintype.sum_option, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply]
      exact hij
  rw [hS_eucl, stiemke (fun o => matToEucl (generator A b o)), not_not]
  constructor
  · rintro ⟨y, hnn, k, hk⟩
    let Yraw : Sq n := fun i j => y (i, j)
    let Y : Sq n := (2 : ℝ)⁻¹ • (Yraw + Yraw.transpose)
    have hYsym : Y.IsSymm := by
      ext i j; simp [Y, add_comm]
    have heval : ∀ o, ⟪y, matToEucl (generator A b o)⟫ = (Y.transpose * generator A b o).trace := by
      intro o
      have hy : y = matToEucl Yraw := by ext p; simp [matToEucl, Yraw]
      rw [hy, inner_matToEucl, ← trace_symm_part Yraw _ (generator_isSymm A b o)]
    have hsome : ∀ i, ⟪y, matToEucl (generator A b (some i))⟫ =
        (A * Y * A.transpose - Y) i i := by
      intro i
      rw [heval (some i), generator, trace_mul_gen_some, hYsym.eq]
    have hnone : ⟪y, matToEucl (generator A b none)⟫ = -(b ⬝ᵥ (Y *ᵥ b)) := by
      rw [heval none, generator, trace_mul_gen_none, hYsym.eq]
    refine ⟨Y, hYsym, fun i => by rw [← hsome i]; exact hnn (some i),
      by have := hnn none; rw [hnone] at this; linarith, ?_⟩
    cases k with
    | none => right; rw [hnone] at hk; linarith
    | some i => left; exact ⟨i, by rw [← hsome i]; exact hk⟩
  · rintro ⟨Y, hYsym, hdiag, hquad, hstrict⟩
    refine ⟨matToEucl Y, ?_, ?_⟩
    · intro o
      rw [inner_matToEucl]
      cases o with
      | none => rw [generator, trace_mul_gen_none, hYsym.eq]; linarith
      | some i => rw [generator, trace_mul_gen_some, hYsym.eq]; exact hdiag i
    · rcases hstrict with ⟨i, hi⟩ | hlt
      · refine ⟨some i, ?_⟩
        rw [inner_matToEucl, generator, trace_mul_gen_some, hYsym.eq]; exact hi
      · refine ⟨none, ?_⟩
        rw [inner_matToEucl, generator, trace_mul_gen_none, hYsym.eq]; linarith

/-! ### Section 3: Energy, invertibility, determinant, spectral, and singular-value structure -/

private lemma part3_structure (n : ℕ) (A : Sq n) (b p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (heq : A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) :
    let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
    let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
    let M := Dhalf * A * Dinv
    let u := fun i => b i / Real.sqrt (p i)
    let s := ∑ i, b i ^ 2 / p i
    (∀ x : Fin n → ℝ,
      (A *ᵥ x) ⬝ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ x)) - x ⬝ᵥ (Matrix.diagonal p *ᵥ x) =
        (b ⬝ᵥ x) ^ 2) ∧
    M.transpose * M = 1 + Matrix.vecMulVec u u ∧
    IsUnit A.det ∧
    A.det ^ 2 = 1 + s ∧
    1 ≤ A.det ^ 2 ∧
    (1 < A.det ^ 2 ↔ b ≠ 0) ∧
    (0 < n → (M.transpose * M).charpoly =
      (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 + s))) ∧
    (∀ μ : ℂ, IsComplexEig A μ → 1 ≤ ‖μ‖) ∧
    (IsObservable A b → ∀ μ : ℂ, IsComplexEig A μ → 1 < ‖μ‖) := by
  intro Dhalf Dinv M u s
  have hMTM : M.transpose * M = 1 + Matrix.vecMulVec u u := by
    have hDht : Dhalf.transpose = Dhalf := Matrix.diagonal_transpose _
    have hDit : Dinv.transpose = Dinv := Matrix.diagonal_transpose _
    have h1 : M.transpose * M =
        Dinv * (A.transpose * Matrix.diagonal p * A) * Dinv := by
      simp only [M, Matrix.transpose_mul, hDht, hDit]
      calc Dinv * (A.transpose * Dhalf) * (Dhalf * A * Dinv)
          = Dinv * (A.transpose * (Dhalf * Dhalf) * A) * Dinv := by
              simp only [Matrix.mul_assoc]
        _ = Dinv * (A.transpose * Matrix.diagonal p * A) * Dinv := by
              rw [diag_sqrt_mul_self hp]
    rw [h1, show A.transpose * Matrix.diagonal p * A = Matrix.diagonal p + Matrix.vecMulVec b b
      from eq_add_of_sub_eq' heq, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · calc Dinv * Matrix.diagonal p * Dinv
          = Dinv * (Dhalf * Dhalf) * Dinv := by rw [diag_sqrt_mul_self hp]
        _ = (Dinv * Dhalf) * (Dhalf * Dinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [diag_inv_mul_sqrt hp, diag_sqrt_mul_inv hp, mul_one]
    · exact diag_inv_vecMulVec b
  have hdetM : M.det = A.det := by
    simp only [M, Matrix.det_mul]
    rw [mul_comm Dhalf.det A.det, mul_assoc, ← Matrix.det_mul, diag_sqrt_mul_inv hp,
      Matrix.det_one, mul_one]
  have hdot : u ⬝ᵥ u = s := dot_self_div_sqrt hp b
  have hdet_sq : A.det ^ 2 = 1 + s := by
    calc A.det ^ 2 = M.det ^ 2 := by rw [hdetM]
      _ = M.transpose.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
      _ = (1 + Matrix.vecMulVec u u).det := by rw [hMTM]
      _ = 1 + u ⬝ᵥ u := det_one_add_vecMulVec u u
      _ = 1 + s := by rw [hdot]
  have hs_nn : 0 ≤ s := sum_sq_div_nonneg hp b
  have hdet_ge : 1 ≤ A.det ^ 2 := by linarith
  have hdet_unit : IsUnit A.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0] at hdet_ge; norm_num at hdet_ge
  have heig_id : ∀ (μ : ℂ) (v : Fin n → ℂ), A.map Complex.ofReal *ᵥ v = μ • v →
      (‖μ‖ ^ 2 - 1) * (∑ i, p i * ‖v i‖ ^ 2) = ‖(fun i => (b i : ℂ)) ⬝ᵥ v‖ ^ 2 := by
    intro μ v hv
    have hlhs : (star v ⬝ᵥ ((A.transpose * Matrix.diagonal p * A -
        Matrix.diagonal p).map Complex.ofReal *ᵥ v)).re =
        (‖μ‖ ^ 2 - 1) * ∑ i, p i * ‖v i‖ ^ 2 := by
      have hdiag_map : (Matrix.diagonal p).map Complex.ofReal =
          Matrix.diagonal (fun i => (p i : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have hmap_sub : (A.transpose * Matrix.diagonal p * A - Matrix.diagonal p).map
          Complex.ofReal = (A.map Complex.ofReal).transpose *
            Matrix.diagonal (fun i => (p i : ℂ)) * (A.map Complex.ofReal) -
            Matrix.diagonal (fun i => (p i : ℂ)) := by
        ext i j
        by_cases h : i = j <;>
          simp [h, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      rw [hmap_sub, Matrix.sub_mulVec, dotProduct_sub]
      have hdiag_quad : ∀ w : Fin n → ℂ,
          star w ⬝ᵥ (Matrix.diagonal (fun i => (p i : ℂ)) *ᵥ w) =
            ∑ i, (p i : ℂ) * (‖w i‖ ^ 2 : ℂ) := by
        intro w
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : star w i * ((p i : ℂ) * w i) = (p i : ℂ) * (star (w i) * w i) := by
          change star (w i) * ((p i : ℂ) * w i) = _; ring
        rw [this, Complex.star_def, Complex.conj_mul']
      have hterm1 : star v ⬝ᵥ (((A.map Complex.ofReal).transpose *
          Matrix.diagonal (fun i => (p i : ℂ)) * (A.map Complex.ofReal)) *ᵥ v) =
          (‖μ‖ ^ 2 : ℂ) * ∑ i, (p i : ℂ) * (‖v i‖ ^ 2 : ℂ) := by
        have hst : star v ᵥ* (A.map Complex.ofReal).transpose = star (A.map Complex.ofReal *ᵥ v) := by
          ext i
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        calc star v ⬝ᵥ (((A.map Complex.ofReal).transpose *
              Matrix.diagonal (fun i => (p i : ℂ)) * (A.map Complex.ofReal)) *ᵥ v)
            = (star v ᵥ* (A.map Complex.ofReal).transpose) ⬝ᵥ
                (Matrix.diagonal (fun i => (p i : ℂ)) *ᵥ (A.map Complex.ofReal *ᵥ v)) := by
                  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = star (μ • v) ⬝ᵥ (Matrix.diagonal (fun i => (p i : ℂ)) *ᵥ (μ • v)) := by
                rw [hst, hv]
          _ = (star μ * μ) * (star v ⬝ᵥ (Matrix.diagonal (fun i => (p i : ℂ)) *ᵥ v)) := by
                simp only [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
                  smul_eq_mul]
                ring
          _ = (‖μ‖ ^ 2 : ℂ) * ∑ i, (p i : ℂ) * (‖v i‖ ^ 2 : ℂ) := by
                rw [Complex.star_def, Complex.conj_mul', hdiag_quad v]
      have hterm2 : star v ⬝ᵥ (Matrix.diagonal (fun i => (p i : ℂ)) *ᵥ v) =
          ∑ i, (p i : ℂ) * (‖v i‖ ^ 2 : ℂ) := hdiag_quad v
      rw [hterm1, hterm2]
      have hcast : (‖μ‖ ^ 2 : ℂ) * ∑ i, (p i : ℂ) * (‖v i‖ ^ 2 : ℂ) -
          ∑ i, (p i : ℂ) * (‖v i‖ ^ 2 : ℂ) =
          (((‖μ‖ ^ 2 - 1) * ∑ i, p i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have hrhs : (star v ⬝ᵥ ((Matrix.vecMulVec b b).map Complex.ofReal *ᵥ v)).re =
        ‖(fun i => (b i : ℂ)) ⬝ᵥ v‖ ^ 2 := by
      have hfac : star v ⬝ᵥ ((Matrix.vecMulVec b b).map Complex.ofReal *ᵥ v) =
          star ((fun i => (b i : ℂ)) ⬝ᵥ v) * ((fun i => (b i : ℂ)) ⬝ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.vecMulVec_apply,
          Complex.ofReal_mul, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp only [Pi.star_apply, Complex.star_def]; ring
      rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hlhs, heq, hrhs]
  have hsum_pos : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < ∑ i, p i * ‖v i‖ ^ 2 := by
    intro v hv
    have hne : ∃ i, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hp i) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
  refine ⟨?_, hMTM, hdet_unit, hdet_sq, hdet_ge, ?_, ?_, ?_, ?_⟩
  · intro x
    calc (A *ᵥ x) ⬝ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ x)) - x ⬝ᵥ (Matrix.diagonal p *ᵥ x)
        = x ⬝ᵥ ((A.transpose * Matrix.diagonal p * A - Matrix.diagonal p) *ᵥ x) := by
            rw [Matrix.sub_mulVec, dotProduct_sub]
            congr 1
            have hlhs : (A *ᵥ x) ⬝ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ x)) =
                ∑ k, p k * ((A *ᵥ x) k) ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal, sq]
              refine Finset.sum_congr rfl fun k _ => by ring
            have hrhs : x ⬝ᵥ ((A.transpose * Matrix.diagonal p * A) *ᵥ x) =
                ∑ k, p k * ((A *ᵥ x) k) ^ 2 := by
              have hstep : ∀ i j, (A.transpose * Matrix.diagonal p * A) i j =
                  ∑ k, A k i * p k * A k j := by
                intro i j
                simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
              simp only [dotProduct, Matrix.mulVec, hstep, sq]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              have hswap : ∑ i, ∑ j, ∑ k, x i * (A k i * p k * A k j * x j) =
                  ∑ k, ∑ i, ∑ j, p k * (A k i * x i * (A k j * x j)) := by
                calc ∑ i, ∑ j, ∑ k, x i * (A k i * p k * A k j * x j)
                    = ∑ i, ∑ k, ∑ j, x i * (A k i * p k * A k j * x j) :=
                        Finset.sum_congr rfl fun i _ => Finset.sum_comm
                  _ = ∑ k, ∑ i, ∑ j, x i * (A k i * p k * A k j * x j) := Finset.sum_comm
                  _ = ∑ k, ∑ i, ∑ j, p k * (A k i * x i * (A k j * x j)) :=
                        Finset.sum_congr rfl fun k _ =>
                          Finset.sum_congr rfl fun i _ =>
                            Finset.sum_congr rfl fun j _ => by ring
              rw [← hswap]
            rw [hlhs, hrhs]
      _ = x ⬝ᵥ (Matrix.vecMulVec b b *ᵥ x) := by rw [heq]
      _ = (b ⬝ᵥ x) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [hdet_sq]; constructor
    · intro h; exact (sum_sq_div_pos_iff hp b).mp (by linarith)
    · intro h; linarith [(sum_sq_div_pos_iff hp b).mpr h]
  · intro hn
    rw [hMTM, charpoly_one_add_vecMulVec hn u, hdot]
  · rintro μ ⟨v, hv, hAv⟩
    have hid := heig_id μ v hAv
    have hnn : 0 ≤ (‖μ‖ ^ 2 - 1) * ∑ i, p i * ‖v i‖ ^ 2 := by rw [hid]; exact sq_nonneg _
    have hsq : 1 ≤ ‖μ‖ ^ 2 := by
      have hsp := hsum_pos v hv
      nlinarith
    nlinarith [norm_nonneg μ]
  · rintro hobs μ ⟨v, hv, hAv⟩
    have hid := heig_id μ v hAv
    have hbn : (fun i => (b i : ℂ)) ⬝ᵥ v ≠ 0 := hobs μ v hv hAv
    have hpos : 0 < (‖μ‖ ^ 2 - 1) * ∑ i, p i * ‖v i‖ ^ 2 := by
      rw [hid]; exact sq_pos_of_pos (norm_pos_iff.mpr hbn)
    have hsq : 1 < ‖μ‖ ^ 2 := by
      have hsp := hsum_pos v hv
      nlinarith
    nlinarith [norm_nonneg μ]

/-! ### Section 4: Rank-one-above-isometry equivalence for fixed `P` -/

private lemma part4_rank_one_above (n : ℕ) (A : Sq n) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    (∃ b : Fin n → ℝ,
      A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) ↔
      IsRankOneAboveIso
        (Matrix.diagonal (fun i => Real.sqrt (p i)) * A *
          Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)) := by
  let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
  let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
  let M := Dhalf * A * Dinv
  have hM_eq : ∀ b : Fin n → ℝ,
      (A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) ↔
        M.transpose * M - 1 =
          Matrix.vecMulVec (fun i => b i / Real.sqrt (p i)) (fun i => b i / Real.sqrt (p i)) := by
    intro b
    have hconj : M.transpose * M - 1 =
        Dinv * (A.transpose * Matrix.diagonal p * A - Matrix.diagonal p) * Dinv := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · simp only [M, Matrix.transpose_mul, Dhalf, Dinv, Matrix.diagonal_transpose]
        calc Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
              (A.transpose * Matrix.diagonal (fun i => Real.sqrt (p i))) *
              (Matrix.diagonal (fun i => Real.sqrt (p i)) * A *
                Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹))
            = Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
              (A.transpose * (Matrix.diagonal (fun i => Real.sqrt (p i)) *
                Matrix.diagonal (fun i => Real.sqrt (p i))) * A) *
              Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
              (A.transpose * Matrix.diagonal p * A) *
              Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) := by rw [diag_sqrt_mul_self hp]
      · calc (1 : Sq n) = (Dinv * Dhalf) * (Dhalf * Dinv) := by
                rw [diag_inv_mul_sqrt hp, diag_sqrt_mul_inv hp, mul_one]
          _ = Dinv * (Dhalf * Dhalf) * Dinv := by simp only [Matrix.mul_assoc]
          _ = Dinv * Matrix.diagonal p * Dinv := by rw [diag_sqrt_mul_self hp]
    constructor
    · intro h
      rw [hconj, h, diag_inv_vecMulVec b]
    · intro h
      rw [hconj, ← diag_inv_vecMulVec (p := p) b] at h
      have h2 := congrArg (fun X => Dhalf * X * Dhalf) h
      have hsimp : ∀ X : Sq n, Dhalf * (Dinv * X * Dinv) * Dhalf = X := fun X => by
        calc Dhalf * (Dinv * X * Dinv) * Dhalf
            = (Dhalf * Dinv) * X * (Dinv * Dhalf) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [diag_sqrt_mul_inv hp, diag_inv_mul_sqrt hp, one_mul, mul_one]
      rw [hsimp, hsimp] at h2
      exact h2
  have hdetM : M.det = A.det := by
    simp only [M, Matrix.det_mul]
    rw [mul_comm Dhalf.det A.det, mul_assoc, ← Matrix.det_mul, diag_sqrt_mul_inv hp,
      Matrix.det_one, mul_one]
  constructor
  · rintro ⟨b, hb⟩
    have hst := part3_structure n A b p hp hb
    refine ⟨?_, ?_⟩
    · rw [(hM_eq b).mp hb]
      exact posSemidef_vecMulVec_self _
    · intro hn
      rw [hdetM, hst.2.2.2.1]
      exact hst.2.2.2.2.2.2.1 hn
  · rintro ⟨hpsd, hcp⟩
    have hDcp : 0 < n → (M.transpose * M - 1).charpoly =
        Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (M.transpose * M - 1).trace) := by
      intro hn
      have h1 : (M.transpose * M - 1).charpoly =
          (M.transpose * M).charpoly.comp (Polynomial.X + Polynomial.C (1 : ℝ)) := by
        simpa using charpoly_sub_const_one (M.transpose * M) 1
      have hsimp_cp : (M.transpose * M - 1).charpoly =
          Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (M.det ^ 2 - 1)) := by
        rw [h1, hcp hn]
        simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, map_sub, map_one]
        ring
      have htr : (M.transpose * M - 1).trace = M.det ^ 2 - 1 := by
        have hsum_eig : (M.transpose * M - 1).trace =
            ∑ i, hpsd.isHermitian.eigenvalues i := hpsd.isHermitian.trace_eq_sum_eigenvalues
        have hroots := congrArg Polynomial.roots hsimp_cp
        have hne1 : (Polynomial.X ^ (n - 1) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
        have hne2 : (Polynomial.X - Polynomial.C (M.det ^ 2 - 1) : ℝ[X]) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero _
        rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_pow,
          Polynomial.roots_X_sub_C, hpsd.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
        have hsum := congrArg Multiset.sum hroots
        simp only [Multiset.sum_add, Multiset.nsmul_singleton, Multiset.sum_replicate,
          nsmul_zero, zero_add, Multiset.sum_singleton] at hsum
        rw [hsum_eig]
        simpa [Multiset.map_id', Finset.sum_eq_multiset_sum] using hsum
      rw [htr, hsimp_cp]
    obtain ⟨u, hu⟩ := posSemidef_eq_vecMulVec_of_charpoly hpsd hDcp
    refine ⟨fun i => Real.sqrt (p i) * u i, ?_⟩
    rw [hM_eq]
    rw [hu]
    congr 1
    · funext i; exact (mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (hp i))).symm
    · funext i; exact (mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (hp i))).symm

/-! ### Section 5: Direct `diag(P, -1)` embedding characterization -/

private lemma part5_lorentz_block (n : ℕ) (A : Sq n) (b p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    (A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) ↔
      ∃ (c : Fin n → ℝ) (d : ℝ),
        augBlock A.transpose b c d * diagExt p (-1) * (augBlock A.transpose b c d).transpose =
          diagExt p (-1) := by
  have hdiag_eq : diagExt p (-1) =
      Matrix.fromBlocks (Matrix.diagonal p) 0 0 (Matrix.of fun _ _ => (-1 : ℝ)) := by
    ext (i | _) (j | _) <;> simp [diagExt, Matrix.diagonal_apply, Matrix.fromBlocks]
  have hmul_eq : ∀ (c : Fin n → ℝ) (d : ℝ),
      augBlock A.transpose b c d * diagExt p (-1) * (augBlock A.transpose b c d).transpose =
        Matrix.fromBlocks
          (A.transpose * Matrix.diagonal p * A - Matrix.vecMulVec b b)
          (Matrix.replicateCol Unit (A.transpose *ᵥ (Matrix.diagonal p *ᵥ c) - d • b))
          (Matrix.replicateRow Unit (A.transpose *ᵥ (Matrix.diagonal p *ᵥ c) - d • b))
          (Matrix.of fun _ _ => c ⬝ᵥ (Matrix.diagonal p *ᵥ c) - d ^ 2) := by
    intro c d
    rw [hdiag_eq, show augBlock A.transpose b c d =
      Matrix.fromBlocks A.transpose (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit c)
        (Matrix.of fun _ _ => d) from rfl,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | _) (j | _)
    · simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, sub_eq_add_neg]
    · simp [Matrix.mul_apply, Matrix.mulVec, Matrix.mulVec_diagonal, dotProduct,
        Matrix.transpose_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Matrix.diagonal_apply, sub_eq_add_neg, Finset.mul_sum, Finset.sum_mul,
        mul_comm, mul_left_comm, mul_assoc]
    · simp [Matrix.mul_apply, Matrix.mulVec, Matrix.mulVec_diagonal, dotProduct,
        Matrix.transpose_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
        Matrix.diagonal_apply, sub_eq_add_neg, Finset.mul_sum, Finset.sum_mul,
        mul_comm, mul_left_comm, mul_assoc]
    · simp [Matrix.mul_apply, Matrix.mulVec, Matrix.mulVec_diagonal, dotProduct,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.diagonal_apply,
        sq, sub_eq_add_neg, Finset.sum_mul, Finset.mul_sum,
        mul_comm, mul_left_comm, mul_assoc]
  constructor
  · intro heq
    let s : ℝ := ∑ i, b i ^ 2 / p i
    have hs_nn : 0 ≤ s := sum_sq_div_nonneg hp b
    have h1s_pos : 0 < 1 + s := by linarith
    let d : ℝ := Real.sqrt (1 + s)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr h1s_pos
    let bp : Fin n → ℝ := fun i => b i / p i
    have hPbp : Matrix.diagonal p *ᵥ bp = b := by
      ext i; simp [Matrix.mulVec_diagonal, bp, mul_div_cancel₀ _ (hp i).ne']
    let c : Fin n → ℝ := fun i => d⁻¹ * (A *ᵥ bp) i
    refine ⟨c, d, ?_⟩
    rw [hmul_eq, hdiag_eq]
    have htr : A.transpose *ᵥ (Matrix.diagonal p *ᵥ c) = d • b := by
      have hc_eq : c = d⁻¹ • (A *ᵥ bp) := rfl
      rw [hc_eq, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec,
        show A.transpose * Matrix.diagonal p * A = Matrix.diagonal p + Matrix.vecMulVec b b
          from eq_add_of_sub_eq' heq,
        Matrix.add_mulVec, hPbp]
      have hvb : Matrix.vecMulVec b b *ᵥ bp = s • b := by
        ext i
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, s, bp,
          dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [(hp j).ne']
      rw [hvb]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hsq : d * d = 1 + s := Real.mul_self_sqrt h1s_pos.le
      rw [show d⁻¹ * (b i + s * b i) = (d⁻¹ * (1 + s)) * b i by ring,
        show d⁻¹ * (1 + s) = d by field_simp [hd_pos.ne']; linarith]
    have hq : c ⬝ᵥ (Matrix.diagonal p *ᵥ c) - d ^ 2 = -1 := by
      have h1 : c ⬝ᵥ (Matrix.diagonal p *ᵥ c) =
          d⁻¹ ^ 2 * (bp ⬝ᵥ (A.transpose *ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ bp)))) := by
        have hc_eq : c = d⁻¹ • (A *ᵥ bp) := rfl
        rw [hc_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hadj : (A *ᵥ bp) ⬝ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ bp)) =
            bp ⬝ᵥ (A.transpose *ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ bp))) := by
          simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hadj]; ring
      rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        show A.transpose * Matrix.diagonal p * A = Matrix.diagonal p + Matrix.vecMulVec b b
          from eq_add_of_sub_eq' heq,
        Matrix.add_mulVec, dotProduct_add, hPbp]
      have hbp_b : bp ⬝ᵥ b = s := by
        simp only [dotProduct, bp, s, div_mul_eq_mul_div, sq]
      have hbp_vv : bp ⬝ᵥ (Matrix.vecMulVec b b *ᵥ bp) = s ^ 2 := by
        have hvb : Matrix.vecMulVec b b *ᵥ bp = s • b := by
          ext i
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, s, bp,
            dotProduct]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [(hp j).ne']
        rw [hvb, dotProduct_smul, smul_eq_mul, hbp_b, sq]
      rw [hbp_b, hbp_vv]
      have hdsq : d ^ 2 = 1 + s := Real.sq_sqrt h1s_pos.le
      rw [inv_pow, hdsq]
      field_simp [h1s_pos.ne']
      ring
    ext (i | _) (j | _)
    · simp only [Matrix.fromBlocks_apply₁₁]
      have h1 : A.transpose * Matrix.diagonal p * A - Matrix.vecMulVec b b = Matrix.diagonal p :=
        sub_eq_of_eq_add' (eq_add_of_sub_eq heq)
      exact congrFun (congrFun h1 i) j
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply, Matrix.zero_apply,
        htr, sub_self, Pi.zero_apply]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.zero_apply,
        htr, sub_self, Pi.zero_apply]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hq]
  · rintro ⟨c, d, h⟩
    rw [hmul_eq, hdiag_eq] at h
    ext i j
    have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply] at hij ⊢
    linarith

/-! ### Section 6: Inverse duality between `InS` and `InSDual` -/

private lemma part6_inv_dual (n : ℕ) (A : Sq n) (b : Fin n → ℝ) :
    InS n A b ↔ IsUnit A.det ∧ InSDual n A⁻¹.transpose (A⁻¹.transpose *ᵥ b) := by
  constructor
  · rintro ⟨p, hp, heq⟩
    have hunit : IsUnit A.det := (part3_structure n A b p hp heq).2.2.1
    refine ⟨hunit, p, hp, ?_⟩
    have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hAT : A.transpose * A⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, hAA, Matrix.transpose_one]
    have hAT' : A⁻¹.transpose * A.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hunit, Matrix.transpose_one]
    have hvv : Matrix.vecMulVec (A⁻¹.transpose *ᵥ b) (A⁻¹.transpose *ᵥ b) =
        A⁻¹.transpose * Matrix.vecMulVec b b * A⁻¹ := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    calc A⁻¹.transpose * Matrix.diagonal p * A⁻¹.transpose.transpose +
          Matrix.vecMulVec (A⁻¹.transpose *ᵥ b) (A⁻¹.transpose *ᵥ b)
        = A⁻¹.transpose * (Matrix.diagonal p + Matrix.vecMulVec b b) * A⁻¹ := by
            rw [Matrix.transpose_transpose, hvv, Matrix.mul_add, Matrix.add_mul]
      _ = A⁻¹.transpose * (A.transpose * Matrix.diagonal p * A) * A⁻¹ := by
            rw [show Matrix.diagonal p + Matrix.vecMulVec b b =
              A.transpose * Matrix.diagonal p * A from (eq_add_of_sub_eq' heq).symm]
      _ = (A⁻¹.transpose * A.transpose) * Matrix.diagonal p * (A * A⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal p := by
            rw [hAT', Matrix.mul_nonsing_inv A hunit, one_mul, mul_one]
  · rintro ⟨hunit, p, hp, heq⟩
    refine ⟨p, hp, ?_⟩
    have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
    have hAT : A.transpose * A⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hunit, Matrix.transpose_one]
    have hvv : Matrix.vecMulVec (A⁻¹.transpose *ᵥ b) (A⁻¹.transpose *ᵥ b) =
        A⁻¹.transpose * Matrix.vecMulVec b b * A⁻¹ := by
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [Matrix.transpose_transpose, hvv] at heq
    have hmul := congrArg (fun X => A.transpose * X * A) heq
    simp only [Matrix.mul_add, Matrix.add_mul] at hmul
    have ht1 : A.transpose * (A⁻¹.transpose * Matrix.diagonal p * A⁻¹) * A =
        Matrix.diagonal p := by
      calc A.transpose * (A⁻¹.transpose * Matrix.diagonal p * A⁻¹) * A
          = (A.transpose * A⁻¹.transpose) * Matrix.diagonal p * (A⁻¹ * A) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal p := by rw [hAT, Matrix.nonsing_inv_mul A hunit, one_mul, mul_one]
    have ht2 : A.transpose * (A⁻¹.transpose * Matrix.vecMulVec b b * A⁻¹) * A =
        Matrix.vecMulVec b b := by
      calc A.transpose * (A⁻¹.transpose * Matrix.vecMulVec b b * A⁻¹) * A
          = (A.transpose * A⁻¹.transpose) * Matrix.vecMulVec b b * (A⁻¹ * A) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.vecMulVec b b := by rw [hAT, Matrix.nonsing_inv_mul A hunit, one_mul, mul_one]
    rw [ht1, ht2] at hmul
    exact sub_eq_of_eq_add' hmul.symm

/-! ### Section 7: Stein dual block-orthogonal embedding (Answer 1) -/

private lemma part7_stein_orth (n : ℕ) (A : Sq n) (b p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    ((A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
      ∃ (c : Fin n → ℝ) (d : ℝ),
        augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose = diagExt p 1) ∧
    ((A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
      ∃ (c : Fin n → ℝ) (d : ℝ),
        let D := diagExt (fun i => Real.sqrt (p i)) 1
        let Q := D⁻¹ * augBlock A b c d * D
        Q * Q.transpose = 1) := by
  have hdiag_eq : diagExt p 1 =
      Matrix.fromBlocks (Matrix.diagonal p) 0 0 (Matrix.of fun _ _ => (1 : ℝ)) := by
    ext (i | _) (j | _) <;> simp [diagExt, Matrix.diagonal_apply, Matrix.fromBlocks]
  have hmul_eq : ∀ (c : Fin n → ℝ) (d : ℝ),
      augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose =
        Matrix.fromBlocks
          (A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b)
          (Matrix.replicateCol Unit (A *ᵥ (Matrix.diagonal p *ᵥ c) + d • b))
          (Matrix.replicateRow Unit (A *ᵥ (Matrix.diagonal p *ᵥ c) + d • b))
          (Matrix.of fun _ _ => c ⬝ᵥ (Matrix.diagonal p *ᵥ c) + d ^ 2) := by
    intro c d
    rw [hdiag_eq, show augBlock A b c d =
      Matrix.fromBlocks A (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit c)
        (Matrix.of fun _ _ => d) from rfl,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | _) (j | _)
    · simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    · simp [Matrix.mul_apply, Matrix.mulVec, Matrix.mulVec_diagonal, dotProduct,
        Matrix.transpose_apply, Matrix.replicateCol_apply, Matrix.diagonal_apply,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
    · simp [Matrix.mul_apply, Matrix.mulVec, Matrix.mulVec_diagonal, dotProduct,
        Matrix.transpose_apply, Matrix.replicateRow_apply, Matrix.diagonal_apply,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
    · simp [Matrix.mul_apply, Matrix.mulVec, Matrix.mulVec_diagonal, dotProduct,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.diagonal_apply,
        sq, Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  have h1 : (A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
      ∃ (c : Fin n → ℝ) (d : ℝ),
        augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose = diagExt p 1 := by
    constructor
    · intro heq
      -- Find a unit vector orthogonal to all n rows of [M | v] in ℝ^(n+1).
      let row : Fin n → EuclideanSpace ℝ (Fin n ⊕ Unit) := fun i =>
        (EuclideanSpace.equiv (Fin n ⊕ Unit) ℝ).symm (Sum.elim
          (fun j => (Real.sqrt (p i))⁻¹ * A i j * Real.sqrt (p j))
          (fun _ => (Real.sqrt (p i))⁻¹ * b i))
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) := Submodule.span ℝ (Set.range row)
      have hdim_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) := by
        have hW : Module.finrank ℝ W ≤ Fintype.card (Fin n) := by
          exact (finrank_span_le_card (Set.range row)).trans (by
            simpa [Set.toFinset_range] using Finset.card_image_le (s := Finset.univ) (f := row))
        have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n ⊕ Unit)) = n + 1 := by
          simp [finrank_euclideanSpace]
        rw [Fintype.card_fin] at hW
        omega
      have horth_ne : Wᗮ ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        rw [hbot, finrank_bot, add_zero] at hsum
        omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      let q : EuclideanSpace ℝ (Fin n ⊕ Unit) := (‖w‖)⁻¹ • w
      have hq_norm : ‖q‖ = 1 := by
        simp [q, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      have hq_orth : ∀ i : Fin n, ⟪row i, q⟫ = 0 := by
        intro i
        have hri : row i ∈ W := Submodule.subset_span ⟨i, rfl⟩
        have hqm : q ∈ Wᗮ := Submodule.smul_mem _ _ hw_mem
        exact Submodule.inner_right_of_mem_orthogonal hri hqm
      let c : Fin n → ℝ := fun j => q (Sum.inl j) / Real.sqrt (p j)
      let d : ℝ := q (Sum.inr ())
      refine ⟨c, d, ?_⟩
      rw [hmul_eq, hdiag_eq]
      have htr : A *ᵥ (Matrix.diagonal p *ᵥ c) + d • b = 0 := by
        ext i
        have ho := hq_orth i
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fintype.sum_sum_type, Fintype.sum_unique, row] at ho
        have hscale := congrArg (fun t => Real.sqrt (p i) * t) ho
        rw [mul_zero, mul_add, Finset.mul_sum] at hscale
        have hsimp : ∑ j : Fin n, Real.sqrt (p i) *
            (q (Sum.inl j) * ((Real.sqrt (p i))⁻¹ * A i j * Real.sqrt (p j))) +
            Real.sqrt (p i) * (d * ((Real.sqrt (p i))⁻¹ * b i)) =
            (A *ᵥ (Matrix.diagonal p *ᵥ c) + d • b) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Matrix.mulVec_diagonal, c]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hsi := Real.sqrt_ne_zero'.mpr (hp i)
            have hsj := Real.sqrt_ne_zero'.mpr (hp j)
            have hsq := Real.mul_self_sqrt (hp j).le
            simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, if_true]
            field_simp [hsi, hsj]
            rw [sq, hsq]
          · have hsi := Real.sqrt_ne_zero'.mpr (hp i)
            field_simp [hsi]
        exact hsimp.symm.trans hscale
      have hq1 : c ⬝ᵥ (Matrix.diagonal p *ᵥ c) + d ^ 2 = 1 := by
        have hns : ‖q‖ ^ 2 = 1 := by rw [hq_norm]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hns
        simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_unique] at hns
        convert hns using 1
        congr 1
        simp only [dotProduct, Matrix.mulVec_diagonal, c]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsj := Real.sqrt_ne_zero'.mpr (hp j)
        have hsq := Real.mul_self_sqrt (hp j).le
        field_simp [hsj]; nlinarith
      ext (i | _) (j | _)
      · exact congrFun (congrFun heq i) j
      · have hi := congrFun htr i
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply, Matrix.zero_apply]
        exact hi
      · have hj := congrFun htr j
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.zero_apply]
        exact hj
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hq1]
    · rintro ⟨c, d, h⟩
      rw [hmul_eq, hdiag_eq] at h
      ext i j
      exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  refine ⟨h1, h1.trans (exists_congr fun c => exists_congr fun d => ?_)⟩
  dsimp only
  let D := diagExt (fun i => Real.sqrt (p i)) 1
  have hDt : D.transpose = D := Matrix.diagonal_transpose _
  have hDD : D * D = diagExt p 1 := by
    simp only [D, diagExt, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; cases x with
    | inl i => exact Real.mul_self_sqrt (hp i).le
    | inr _ => norm_num
  have hDinv_D_aux : diagExt (fun i => (Real.sqrt (p i))⁻¹) 1 * D = 1 := by
    simp only [D, diagExt, Matrix.diagonal_mul_diagonal]
    ext (i | _) (j | _) <;> simp [Matrix.diagonal_apply, Matrix.one_apply,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hp _))]
  have hDinv_eq : D⁻¹ = diagExt (fun i => (Real.sqrt (p i))⁻¹) 1 :=
    Matrix.inv_eq_left_inv hDinv_D_aux
  have hDinv_t : D⁻¹.transpose = D⁻¹ := by rw [hDinv_eq]; exact Matrix.diagonal_transpose _
  have hDinv_D : D⁻¹ * D = 1 := by rw [hDinv_eq]; exact hDinv_D_aux
  have hD_Dinv : D * D⁻¹ = 1 := by
    rw [hDinv_eq]; simp only [D, diagExt, Matrix.diagonal_mul_diagonal]
    ext (i | _) (j | _) <;> simp [Matrix.diagonal_apply, Matrix.one_apply,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hp _))]
  have hQQ : (D⁻¹ * augBlock A b c d * D) * (D⁻¹ * augBlock A b c d * D).transpose =
      D⁻¹ * (augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose) * D⁻¹ := by
    simp only [Matrix.transpose_mul, hDt, hDinv_t]
    calc D⁻¹ * augBlock A b c d * D * (D * ((augBlock A b c d).transpose * D⁻¹))
        = D⁻¹ * (augBlock A b c d * (D * D) * (augBlock A b c d).transpose) * D⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose) * D⁻¹ := by
            rw [hDD]
  rw [hQQ]
  constructor
  · intro h
    have h' := congrArg (fun X => D⁻¹ * X * D⁻¹) h
    calc D⁻¹ * (augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose) * D⁻¹
        = D⁻¹ * diagExt p 1 * D⁻¹ := h'
      _ = D⁻¹ * (D * D) * D⁻¹ := by rw [hDD]
      _ = (D⁻¹ * D) * (D * D⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinv_D, hD_Dinv, mul_one]
  · intro h
    have h' := congrArg (fun X => D * X * D) h
    calc augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose
        = (D * D⁻¹) * (augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose) *
            (D⁻¹ * D) := by rw [hD_Dinv, hDinv_D, one_mul, mul_one]
      _ = D * (D⁻¹ * (augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose) * D⁻¹) * D := by
            simp only [Matrix.mul_assoc]
      _ = D * 1 * D := h'
      _ = diagExt p 1 := by rw [mul_one, hDD]

/-! ### Section 8: Stein dual singular-value / determinant structure -/

private lemma part8_stein_structure (n : ℕ) (A : Sq n) (b p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (heq : A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) :
    let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
    let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
    let M := Dinv * A * Dhalf
    let v := fun i => b i / Real.sqrt (p i)
    let s := ∑ i, b i ^ 2 / p i
    M * M.transpose = 1 - Matrix.vecMulVec v v ∧
    s ≤ 1 ∧
    A.det ^ 2 = 1 - s ∧
    (A.det ^ 2 < 1 ↔ b ≠ 0) ∧
    (0 < n → (M * M.transpose).charpoly =
      (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 - s))) := by
  intro Dhalf Dinv M v s
  have hMMT : M * M.transpose = 1 - Matrix.vecMulVec v v := by
    have hDht : Dhalf.transpose = Dhalf := Matrix.diagonal_transpose _
    have hDit : Dinv.transpose = Dinv := Matrix.diagonal_transpose _
    have h1 : M * M.transpose = Dinv * (A * Matrix.diagonal p * A.transpose) * Dinv := by
      simp only [M, Matrix.transpose_mul, hDht, hDit]
      calc Dinv * A * Dhalf * (Dhalf * (A.transpose * Dinv))
          = Dinv * (A * (Dhalf * Dhalf) * A.transpose) * Dinv := by simp only [Matrix.mul_assoc]
        _ = Dinv * (A * Matrix.diagonal p * A.transpose) * Dinv := by rw [diag_sqrt_mul_self hp]
    rw [h1, show A * Matrix.diagonal p * A.transpose = Matrix.diagonal p - Matrix.vecMulVec b b
      from eq_sub_of_add_eq heq, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc Dinv * Matrix.diagonal p * Dinv
          = Dinv * (Dhalf * Dhalf) * Dinv := by rw [diag_sqrt_mul_self hp]
        _ = (Dinv * Dhalf) * (Dhalf * Dinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [diag_inv_mul_sqrt hp, diag_sqrt_mul_inv hp, mul_one]
    · exact diag_inv_vecMulVec b
  have hdetM : M.det = A.det := by
    simp only [M, Matrix.det_mul]
    rw [mul_comm Dinv.det A.det, mul_assoc, ← Matrix.det_mul, diag_inv_mul_sqrt hp,
      Matrix.det_one, mul_one]
  have hdot : v ⬝ᵥ v = s := dot_self_div_sqrt hp b
  have hdet_sq : A.det ^ 2 = 1 - s := by
    calc A.det ^ 2 = M.det ^ 2 := by rw [hdetM]
      _ = M.det * M.transpose.det := by rw [Matrix.det_transpose, sq]
      _ = (M * M.transpose).det := (Matrix.det_mul _ _).symm
      _ = (1 - Matrix.vecMulVec v v).det := by rw [hMMT]
      _ = 1 - v ⬝ᵥ v := det_one_sub_vecMulVec v v
      _ = 1 - s := by rw [hdot]
  refine ⟨hMMT, by linarith [sq_nonneg A.det], hdet_sq, ?_, ?_⟩
  · rw [hdet_sq]; constructor
    · intro h; exact (sum_sq_div_pos_iff hp b).mp (by linarith)
    · intro h; linarith [(sum_sq_div_pos_iff hp b).mpr h]
  · intro hn
    rw [hMMT, charpoly_one_sub_vecMulVec hn v, hdot]

/-! ### Section 9: Rank-one-below-coisometry equivalence for fixed `P` -/

private lemma part9_rank_one_below (n : ℕ) (A : Sq n) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    (∃ b : Fin n → ℝ,
      A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
      IsRankOneBelowIso
        (Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) * A *
          Matrix.diagonal (fun i => Real.sqrt (p i))) := by
  let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
  let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
  let M := Dinv * A * Dhalf
  have hM_eq : ∀ b : Fin n → ℝ,
      (A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
        1 - M * M.transpose =
          Matrix.vecMulVec (fun i => b i / Real.sqrt (p i)) (fun i => b i / Real.sqrt (p i)) := by
    intro b
    have hconj : 1 - M * M.transpose =
        Dinv * (Matrix.diagonal p - A * Matrix.diagonal p * A.transpose) * Dinv := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc (1 : Sq n) = (Dinv * Dhalf) * (Dhalf * Dinv) := by
                rw [diag_inv_mul_sqrt hp, diag_sqrt_mul_inv hp, mul_one]
          _ = Dinv * (Dhalf * Dhalf) * Dinv := by simp only [Matrix.mul_assoc]
          _ = Dinv * Matrix.diagonal p * Dinv := by rw [diag_sqrt_mul_self hp]
      · simp only [M, Matrix.transpose_mul, Dhalf, Dinv, Matrix.diagonal_transpose]
        calc Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) * A *
              Matrix.diagonal (fun i => Real.sqrt (p i)) *
              (Matrix.diagonal (fun i => Real.sqrt (p i)) *
                (A.transpose * Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)))
            = Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
              (A * (Matrix.diagonal (fun i => Real.sqrt (p i)) *
                Matrix.diagonal (fun i => Real.sqrt (p i))) * A.transpose) *
              Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) *
              (A * Matrix.diagonal p * A.transpose) *
              Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) := by rw [diag_sqrt_mul_self hp]
    constructor
    · intro h
      rw [hconj, show Matrix.diagonal p - A * Matrix.diagonal p * A.transpose =
        Matrix.vecMulVec b b from (eq_sub_of_add_eq' h).symm, diag_inv_vecMulVec b]
    · intro h
      rw [hconj, ← diag_inv_vecMulVec (p := p) b] at h
      have h2 := congrArg (fun X => Dhalf * X * Dhalf) h
      have hsimp : ∀ X : Sq n, Dhalf * (Dinv * X * Dinv) * Dhalf = X := fun X => by
        calc Dhalf * (Dinv * X * Dinv) * Dhalf
            = (Dhalf * Dinv) * X * (Dinv * Dhalf) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [diag_sqrt_mul_inv hp, diag_inv_mul_sqrt hp, one_mul, mul_one]
      have h3 : Matrix.diagonal p - A * Matrix.diagonal p * A.transpose = Matrix.vecMulVec b b := by
        rw [hsimp, hsimp] at h2
        exact h2
      exact eq_of_sub_eq_zero (by rw [← h3]; abel)
  have hdetM : M.det = A.det := by
    simp only [M, Matrix.det_mul]
    rw [mul_comm Dinv.det A.det, mul_assoc, ← Matrix.det_mul, diag_inv_mul_sqrt hp,
      Matrix.det_one, mul_one]
  constructor
  · rintro ⟨b, hb⟩
    have hst := part8_stein_structure n A b p hp hb
    refine ⟨?_, ?_⟩
    · rw [(hM_eq b).mp hb]
      exact posSemidef_vecMulVec_self _
    · intro hn
      rw [hdetM, hst.2.2.1]
      exact hst.2.2.2.2 hn
  · rintro ⟨hpsd, hcp⟩
    have hDcp : 0 < n → (1 - M * M.transpose).charpoly =
        Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (1 - M * M.transpose).trace) := by
      intro hn
      have h1 : (1 - M * M.transpose).charpoly =
          Polynomial.C ((-1 : ℝ) ^ n) *
            (M * M.transpose).charpoly.comp (Polynomial.C (1 : ℝ) - Polynomial.X) := by
        simpa using charpoly_const_one_sub (M * M.transpose) 1
      have hprod : (1 - M * M.transpose).charpoly =
          Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (1 - M.det ^ 2)) := by
        apply Polynomial.funext; intro t
        rw [h1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hcp hn]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
        have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
        rw [hpow, show (1 - t - 1 : ℝ) = (-1 : ℝ) * t by ring, mul_pow]
        have hc : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ)) *
              ((-1 : ℝ) ^ (n - 1) * t ^ (n - 1) * (1 - t - M.det ^ 2))
            = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
                (t ^ (n - 1) * (t - (1 - M.det ^ 2))) := by ring
          _ = t ^ (n - 1) * (t - (1 - M.det ^ 2)) := by rw [hc, one_mul]
      have htr : (1 - M * M.transpose).trace = 1 - M.det ^ 2 := by
        have hsum_eig : (1 - M * M.transpose).trace =
            ∑ i, hpsd.isHermitian.eigenvalues i := hpsd.isHermitian.trace_eq_sum_eigenvalues
        have hroots := congrArg Polynomial.roots hprod
        have hne1 : (Polynomial.X ^ (n - 1) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
        have hne2 : (Polynomial.X - Polynomial.C (1 - M.det ^ 2) : ℝ[X]) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero _
        rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_pow,
          Polynomial.roots_X_sub_C, hpsd.isHermitian.roots_charpoly_eq_eigenvalues] at hroots
        have hsum := congrArg Multiset.sum hroots
        simp only [Multiset.sum_add, Multiset.nsmul_singleton, Multiset.sum_replicate,
          nsmul_zero, zero_add, Multiset.sum_singleton] at hsum
        rw [hsum_eig]
        simpa [Multiset.map_id', Finset.sum_eq_multiset_sum] using hsum
      rw [htr, hprod]
    obtain ⟨v, hv⟩ := posSemidef_eq_vecMulVec_of_charpoly hpsd hDcp
    refine ⟨fun i => Real.sqrt (p i) * v i, ?_⟩
    rw [hM_eq, hv]
    congr 1
    · funext i; exact (mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (hp i))).symm
    · funext i; exact (mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (hp i))).symm

/-! ### Section 10: Lyapunov operator, uniqueness, spectral-radius decay, and observability -/

private lemma charpoly_eval_eq_zero_iff_eig {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    B.charpoly.eval μ = 0 ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = μ • v := by
  have hev : B.charpoly.eval μ = (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - B).det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    change (Polynomial.evalRingHom μ) (Matrix.charmatrix B i j) = _
    by_cases hij : i = j <;> simp [hij, Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hev, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

private lemma isComplexEig_transpose {n : ℕ} (A : Sq n) (μ : ℂ) :
    IsComplexEig A.transpose μ ↔ IsComplexEig A μ := by
  rw [IsComplexEig, IsComplexEig, Matrix.transpose_map,
    ← charpoly_eval_eq_zero_iff_eig, ← charpoly_eval_eq_zero_iff_eig, Matrix.charpoly_transpose]

private lemma lyap_bijective_of_no_prod_one {n : ℕ} (A : Sq n)
    (hno : ∀ μ ν : ℂ, IsComplexEig A μ → IsComplexEig A ν → μ * ν ≠ 1) :
    Function.Bijective (lyapOp A) := by
  suffices hinj : Function.Injective (lyapOp A) from
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro X hX
  change A.transpose * X * A - X = 0 at hX
  have hXC : (A.map Complex.ofReal).transpose * (X.map Complex.ofReal) * (A.map Complex.ofReal) =
      X.map Complex.ofReal := by
    have h0 : A.transpose * X * A = X := sub_eq_zero.mp hX
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      using congrArg Complex.ofReal hij
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun Z => AC.transpose * Z
      map_add' := fun Z1 Z2 => Matrix.mul_add _ _ _
      map_smul' := fun r Z => by simp [Matrix.mul_smul] }
  let K : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {Z | AC.transpose * Z * AC = Z}
      add_mem' := fun {Z1 Z2} h1 h2 => by
        change AC.transpose * (Z1 + Z2) * AC = Z1 + Z2
        rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
      zero_mem' := by
        change AC.transpose * 0 * AC = 0; simp
      smul_mem' := fun r {Z} h => by
        change AC.transpose * (r • Z) * AC = r • Z
        rw [Matrix.mul_smul, Matrix.smul_mul, h] }
  have hL_maps : ∀ Z ∈ K, L Z ∈ K := by
    intro Z hZ
    change AC.transpose * (AC.transpose * Z) * AC = AC.transpose * Z
    calc AC.transpose * (AC.transpose * Z) * AC
        = AC.transpose * (AC.transpose * Z * AC) := by simp only [Matrix.mul_assoc]
      _ = AC.transpose * Z := by rw [hZ]
  by_contra hXne
  have hXC_ne : X.map Complex.ofReal ≠ 0 := by
    intro h0; apply hXne; ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h0 i) j)
  have hK_nontriv : Nontrivial K :=
    ⟨⟨⟨X.map Complex.ofReal, hXC⟩, 0, fun h => hXC_ne (congrArg Subtype.val h)⟩⟩
  let LK : Module.End ℂ K := L.restrict hL_maps
  haveI : Nontrivial K := hK_nontriv
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue LK
  obtain ⟨⟨Z, hZ⟩, hZ_mem⟩ := hμ.exists_hasEigenvector
  have hZ_ne0 : Z ≠ 0 := fun h0 => hZ_mem.2 (Subtype.ext h0)
  have hLZ : AC.transpose * Z = μ • Z := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hZ_mem.1)
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have : Z = 0 := by rw [← hZ, hLZ, h0, zero_smul, Matrix.zero_mul]
    exact hZ_ne0 this
  have hZR : AC.transpose * Z.transpose = μ⁻¹ • Z.transpose := by
    have h1 : μ • (Z * AC) = Z := by
      calc μ • (Z * AC) = (μ • Z) * AC := (Matrix.smul_mul _ _ _).symm
        _ = AC.transpose * Z * AC := by rw [hLZ]
        _ = Z := hZ
    have h2 : Z * AC = μ⁻¹ • Z := by
      calc Z * AC = μ⁻¹ • (μ • (Z * AC)) := by rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
        _ = μ⁻¹ • Z := by rw [h1]
    have h3 := congrArg Matrix.transpose h2
    simpa [Matrix.transpose_mul, Matrix.transpose_smul] using h3
  have heig1 : IsComplexEig A.transpose μ := by
    have hex : ∃ j, (fun i => Z i j) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hZ_ne0 (Matrix.ext fun i j => congrFun (hall j) i)
    obtain ⟨j, hj⟩ := hex
    refine ⟨fun i => Z i j, hj, ?_⟩
    rw [Matrix.transpose_map]
    ext i
    exact congrFun (congrFun hLZ i) j
  have heig2 : IsComplexEig A.transpose μ⁻¹ := by
    have hex : ∃ j, (fun i => Z.transpose i j) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hZ_ne0 (Matrix.ext fun i j => congrFun (hall i) j)
    obtain ⟨j, hj⟩ := hex
    refine ⟨fun i => Z.transpose i j, hj, ?_⟩
    rw [Matrix.transpose_map]
    ext i
    exact congrFun (congrFun hZR i) j
  rw [isComplexEig_transpose] at heig1 heig2
  exact hno μ μ⁻¹ heig1 heig2 (mul_inv_cancel₀ hμ_ne)

private lemma matrix_pow_decay :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
      (∀ μ : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = μ • v) → ‖μ‖ < 1) →
      ∃ (C r : ℝ), 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k i j, ‖(B ^ k) i j‖ ≤ C * r ^ k
  | 0, _, _ => ⟨0, 0, le_rfl, le_rfl, by norm_num, fun _ i => Fin.elim0 i⟩
  | m + 1, B, hspec => by
      let fB : Module.End ℂ (Fin (m + 1) → ℂ) := Matrix.toLin' B
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fB
      obtain ⟨v0, hv0_mem⟩ := hμ.exists_hasEigenvector
      have hv0_ne : v0 ≠ 0 := hv0_mem.2
      have hBv0 : B *ᵥ v0 = μ • v0 := by simpa [fB] using Module.End.mem_eigenspace_iff.mp hv0_mem.1
      have hμ_lt : ‖μ‖ < 1 := hspec μ ⟨v0, hv0_ne, hBv0⟩
      -- Use a finite basis indexed by Unit ⊕ Fin m directly via Submodule.exists_isCompl.
      let span0 : Submodule ℂ (Fin (m + 1) → ℂ) := Submodule.span ℂ {v0}
      obtain ⟨W, hcomp⟩ := Submodule.exists_isCompl span0
      have hfinW : Module.finrank ℂ W = m := by
        have h1 : Module.finrank ℂ span0 = 1 := finrank_span_singleton hv0_ne
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq span0 W
        rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2
        simp only [Module.finrank_pi, Fintype.card_fin] at h2
        omega
      let bW : Module.Basis (Fin m) ℂ W := Module.finBasisOfFinrankEq ℂ W hfinW
      let bf : Unit ⊕ Fin m → (Fin (m + 1) → ℂ) := Sum.elim (fun _ => v0) (fun j => (bW j).1)
      have hbf_li : LinearIndependent ℂ bf := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fintype.sum_sum_type, Fintype.sum_unique] at hc
        have hhc : c (Sum.inl ()) • v0 + ∑ j : Fin m, c (Sum.inr j) • (bW j).1 = 0 := by
          simpa [bf] using hc
        have hmem1 : c (Sum.inl ()) • v0 ∈ span0 := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hmem2 : ∑ j : Fin m, c (Sum.inr j) • (bW j).1 ∈ W :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bW j).2
        have h01 : c (Sum.inl ()) • v0 = 0 := by
          have : c (Sum.inl ()) • v0 ∈ span0 ⊓ W :=
            ⟨hmem1, by rw [show c (Sum.inl ()) • v0 = -(∑ j : Fin m, c (Sum.inr j) • (bW j).1)
              from eq_neg_of_add_eq_zero_left hhc]; exact W.neg_mem hmem2⟩
          exact (Submodule.disjoint_def.mp hcomp.disjoint) _ this.1 this.2
        have hc_eq : c (Sum.inl ()) • v0 + ∑ j : Fin m, c (Sum.inr j) • (bW j).1 = 0 := hhc
        have h02 : ∑ j : Fin m, c (Sum.inr j) • (bW j).1 = 0 := by
          rw [h01, zero_add] at hc_eq; exact hc_eq
        have hc0 : c (Sum.inl ()) = 0 := (smul_eq_zero.mp h01).resolve_right hv0_ne
        have hcj : ∀ j : Fin m, c (Sum.inr j) = 0 := by
          have : ∑ j : Fin m, c (Sum.inr j) • bW j = 0 := Subtype.ext (by simpa using h02)
          exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ this
        intro x; cases x with | inl _ => exact hc0 | inr j => exact hcj j
      have hcard_eq : Fintype.card (Unit ⊕ Fin m) = m + 1 := by simp [add_comm]
      let eIdx : Unit ⊕ Fin m ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hcard_eq
      let S : Matrix (Fin (m + 1)) (Unit ⊕ Fin m) ℂ := fun i x => bf x i
      let Se : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j => S i (eIdx.symm j)
      have hSe_unit : IsUnit Se.det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        have hlin : Function.Injective (Matrix.toLin' Se) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro c hc
          have hsum : ∑ x : Unit ⊕ Fin m, c (eIdx x) • bf x = 0 := by
            ext i
            have hi := congrFun hc i
            change ∑ j : Fin (m + 1), bf (eIdx.symm j) i * c j = 0 at hi
            rw [← eIdx.sum_comp (fun j => bf (eIdx.symm j) i * c j)] at hi
            simpa [mul_comm] using hi
          have h0 := Fintype.linearIndependent_iff.mp hbf_li (fun x => c (eIdx x)) hsum
          ext j; simpa using h0 (eIdx.symm j)
        have hbij : Function.Bijective (Matrix.toLin' Se) :=
          ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
        let eSe : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) := LinearEquiv.ofBijective _ hbij
        let Inv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.toLin'.symm eSe.symm.toLinearMap
        have hmul : Inv * Se = 1 := by
          apply Matrix.toLin'.injective
          apply LinearMap.ext; intro v
          rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
          have h1 : Matrix.toLin' Inv = eSe.symm.toLinearMap := Matrix.toLin'.apply_symm_apply _
          rw [h1]
          exact eSe.symm_apply_apply v
        exact (Matrix.isUnit_iff_isUnit_det Se).mpr
          (isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse hmul))
      let Sinv : Matrix (Unit ⊕ Fin m) (Fin (m + 1)) ℂ := fun x j => Se⁻¹ (eIdx x) j
      have hSinvS : Sinv * S = 1 := by
        ext x y
        have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul Se hSe_unit) (eIdx x)) (eIdx y)
        simp only [Matrix.mul_apply, Matrix.one_apply, eIdx.apply_eq_iff_eq] at h1
        change ∑ k, Se⁻¹ (eIdx x) k * bf y k = if x = y then 1 else 0
        simpa [Se, S] using h1
      have hSSinv : S * Sinv = 1 := by
        ext i j
        have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv Se hSe_unit) i) j
        simp only [Matrix.mul_apply, Matrix.one_apply] at h1
        rw [← eIdx.sum_comp] at h1
        change ∑ x, bf x i * Se⁻¹ (eIdx x) j = if i = j then 1 else 0
        simpa [Se, S] using h1
      let B' : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ := Sinv * B * S
      have hcol0 : ∀ x : Unit ⊕ Fin m, B' x (Sum.inl ()) = if x = Sum.inl () then μ else 0 := by
        intro x
        have hBS : B *ᵥ (fun i => S i (Sum.inl ())) = μ • (fun i => S i (Sum.inl ())) := by
          simpa [S, bf, fB] using hBv0
        have := congrFun (show Sinv *ᵥ (B *ᵥ (fun i => S i (Sum.inl ()))) =
          μ • (Sinv *ᵥ (fun i => S i (Sum.inl ()))) from by rw [hBS, Matrix.mulVec_smul]) x
        have hl : (Sinv *ᵥ (B *ᵥ (fun i => S i (Sum.inl ())))) x = B' x (Sum.inl ()) := by
          simp only [B', Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
            mul_assoc]
          exact Finset.sum_comm
        have hr : (Sinv *ᵥ (fun i => S i (Sum.inl ()))) x = if x = Sum.inl () then 1 else 0 := by
          have hx := congrFun (congrFun hSinvS x) (Sum.inl ())
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using hx
        rw [hl] at this
        simp only [Pi.smul_apply, smul_eq_mul, hr] at this
        simpa using this
      let w : Fin m → ℂ := fun j => B' (Sum.inl ()) (Sum.inr j)
      let D : Matrix (Fin m) (Fin m) ℂ := fun i j => B' (Sum.inr i) (Sum.inr j)
      have hB'_eq : B' = Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => μ) (Matrix.replicateRow Unit w) 0 D := by
        ext (i | i) (j | j)
        · simpa [Matrix.fromBlocks] using hcol0 (Sum.inl i)
        · simp [Matrix.fromBlocks, Matrix.replicateRow_apply, w]
        · simpa [Matrix.fromBlocks] using hcol0 (Sum.inr i)
        · simp [Matrix.fromBlocks, D]
      have hDspec : ∀ ν : ℂ, (∃ u : Fin m → ℂ, u ≠ 0 ∧ D *ᵥ u = ν • u) → ‖ν‖ < 1 := by
        intro ν hν
        have hcpB' : B'.charpoly = B.charpoly := by
          have h1 : B' = (Matrix.reindex eIdx.symm eIdx.symm) (Se⁻¹ * B * Se) := by
            ext x y
            change ∑ l, (∑ k, Se⁻¹ (eIdx x) k * B k l) * bf y l =
              ∑ l, (∑ k, Se⁻¹ (eIdx x) k * B k l) * bf (eIdx.symm (eIdx y)) l
            simp only [Equiv.symm_apply_apply]
          rw [h1, Matrix.charpoly_reindex, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv Se hSe_unit, one_mul]
        have hcp_fac : B'.charpoly = (Polynomial.X - Polynomial.C μ) * D.charpoly := by
          rw [hB'_eq, Matrix.charpoly]
          have hcm : (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => μ) (Matrix.replicateRow Unit w) 0 D).charmatrix =
              Matrix.fromBlocks
                (Matrix.of fun (_ _ : Unit) => Polynomial.X - Polynomial.C μ)
                (-(Matrix.replicateRow Unit w).map Polynomial.C)
                0
                D.charmatrix := by
            ext (i | i) (j | j) <;> simp [Matrix.charmatrix, Matrix.fromBlocks,
              Matrix.diagonal_apply, Matrix.replicateRow_apply]
          rw [hcm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
          rfl
        have hD0 : D.charpoly.eval ν = 0 := (charpoly_eval_eq_zero_iff_eig D ν).mpr hν
        have hB0 : B.charpoly.eval ν = 0 := by
          rw [← hcpB', hcp_fac, Polynomial.eval_mul, hD0, mul_zero]
        exact hspec ν ((charpoly_eval_eq_zero_iff_eig B ν).mp hB0)
      obtain ⟨CD, rD, hCD_nn, hrD_nn, hrD_lt, hD_bd⟩ := matrix_pow_decay m D hDspec
      let r0 : ℝ := max ‖μ‖ rD
      have hr0_nn : 0 ≤ r0 := le_trans (norm_nonneg μ) (le_max_left _ _)
      have hr0_lt : r0 < 1 := max_lt hμ_lt hrD_lt
      let r : ℝ := (r0 + 1) / 2
      have hr_pos : 0 < r := by change 0 < (r0 + 1) / 2; linarith
      have hr_lt : r < 1 := by change (r0 + 1) / 2 < 1; linarith
      have hr0_lt_r : r0 < r := by change r0 < (r0 + 1) / 2; linarith
      -- Bound wk inductively: ‖wk j‖ ≤ K * k * r0^(k-1) ≤ K' * r^k.
      let Mw : ℝ := ∑ j : Fin m, ‖w j‖
      have hMw_nn : 0 ≤ Mw := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hwk_bd : ∀ k : ℕ, ∃ wk : Fin m → ℂ,
          B' ^ k = Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => μ ^ k)
            (Matrix.replicateRow Unit wk) 0 (D ^ k) ∧
          ∀ j : Fin m, ‖wk j‖ ≤ (k : ℝ) * (Mw * CD) * r0 ^ (k - 1) := by
        intro k
        induction k with
        | zero =>
            refine ⟨0, ?_, fun _ => by simp⟩
            ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
        | succ k ih =>
            obtain ⟨wk, hwk, hbd⟩ := ih
            refine ⟨μ • wk + (w ᵥ* D ^ k), ?_, ?_⟩
            · rw [pow_succ', hwk, hB'_eq, Matrix.fromBlocks_multiply]
              ext (i | i) (j | j)
              · simp [Matrix.mul_apply, Matrix.of_apply, pow_succ']
              · simp [Matrix.mul_apply, Matrix.of_apply, Matrix.replicateRow_apply, Matrix.vecMul,
                  dotProduct]
              · simp [Matrix.mul_apply]
              · simp [Matrix.mul_apply, pow_succ']
            · intro j
              have ht1 : ‖μ * wk j‖ ≤ (k : ℝ) * (Mw * CD) * r0 ^ k := by
                rw [norm_mul]
                calc ‖μ‖ * ‖wk j‖
                    ≤ r0 * ((k : ℝ) * (Mw * CD) * r0 ^ (k - 1)) :=
                      mul_le_mul (le_max_left _ _) (hbd j) (norm_nonneg _) hr0_nn
                  _ = (k : ℝ) * (Mw * CD) * r0 ^ k := by
                      cases k with
                      | zero => simp
                      | succ k' => simp [pow_succ]; ring
              have ht2 : ‖(w ᵥ* D ^ k) j‖ ≤ (Mw * CD) * r0 ^ k := by
                calc ‖∑ l : Fin m, w l * (D ^ k) l j‖
                    ≤ ∑ l : Fin m, ‖w l * (D ^ k) l j‖ := norm_sum_le _ _
                  _ = ∑ l : Fin m, ‖w l‖ * ‖(D ^ k) l j‖ := by
                      refine Finset.sum_congr rfl fun _ _ => norm_mul _ _
                  _ ≤ ∑ l : Fin m, ‖w l‖ * (CD * rD ^ k) :=
                      Finset.sum_le_sum fun l _ =>
                        mul_le_mul_of_nonneg_left (hD_bd k l j) (norm_nonneg _)
                  _ = Mw * CD * rD ^ k := by rw [← Finset.sum_mul]; ring
                  _ ≤ Mw * CD * r0 ^ k :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrD_nn (le_max_right _ _) k)
                        (mul_nonneg hMw_nn hCD_nn)
              calc ‖μ * wk j + (w ᵥ* D ^ k) j‖
                  ≤ ‖μ * wk j‖ + ‖(w ᵥ* D ^ k) j‖ := norm_add_le _ _
                _ ≤ (k : ℝ) * (Mw * CD) * r0 ^ k + (Mw * CD) * r0 ^ k := add_le_add ht1 ht2
                _ = ((k + 1 : ℕ) : ℝ) * (Mw * CD) * r0 ^ ((k + 1) - 1) := by
                    simp only [Nat.add_sub_cancel]; push_cast; ring
      -- Elementary bound: (k : ℝ) * r0^(k-1) ≤ (1 / (r - r0)) * r^k
      have hlin_pow : ∀ k : ℕ, (k : ℝ) * r0 ^ (k - 1) ≤ (r - r0)⁻¹ * r ^ k := by
        intro k
        have hgap : 0 < r - r0 := sub_pos.mpr hr0_lt_r
        rw [le_inv_mul_iff₀ hgap]
        cases k with
        | zero => simp
        | succ k' =>
            have hsum_ge : ((k' + 1 : ℕ) : ℝ) * r0 ^ k' ≤ ∑ i ∈ Finset.range (k' + 1),
                r ^ i * r0 ^ (k' - i) := by
              calc ((k' + 1 : ℕ) : ℝ) * r0 ^ k'
                  = ∑ _i ∈ Finset.range (k' + 1), r0 ^ k' := by simp
                _ ≤ ∑ i ∈ Finset.range (k' + 1), r ^ i * r0 ^ (k' - i) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hi' : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                    calc r0 ^ k' = r0 ^ i * r0 ^ (k' - i) := by
                            rw [← pow_add, Nat.add_sub_of_le hi']
                      _ ≤ r ^ i * r0 ^ (k' - i) :=
                            mul_le_mul_of_nonneg_right
                              (pow_le_pow_left₀ hr0_nn hr0_lt_r.le i) (pow_nonneg hr0_nn _)
            have hmul : (∑ i ∈ Finset.range (k' + 1), r ^ i * r0 ^ (k' - i)) * (r - r0) =
                r ^ (k' + 1) - r0 ^ (k' + 1) := geom_sum₂_mul r r0 (k' + 1)
            have h1 := mul_le_mul_of_nonneg_right hsum_ge hgap.le
            rw [hmul] at h1
            have : r ^ (k' + 1) - r0 ^ (k' + 1) ≤ r ^ (k' + 1) := by linarith [pow_nonneg hr0_nn (k' + 1)]
            simp only [Nat.add_sub_cancel]
            linarith
      let CB' : ℝ := max 1 (max CD ((r - r0)⁻¹ * (Mw * CD)))
      have hCB'_nn : 0 ≤ CB' := le_trans (by norm_num) (le_max_left _ _)
      have hB'_bd : ∀ k x y, ‖(B' ^ k) x y‖ ≤ CB' * r ^ k := by
        intro k x y
        obtain ⟨wk, hwk, hbd⟩ := hwk_bd k
        rw [hwk]
        cases x with
        | inl _ => cases y with
          | inl _ =>
              simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
              rw [norm_pow]
              calc ‖μ‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg μ)
                      (le_trans (le_max_left _ _) hr0_lt_r.le) k
                _ = 1 * r ^ k := (one_mul _).symm
                _ ≤ CB' * r ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le k)
          | inr j =>
              simp only [Matrix.fromBlocks_apply₁₂, Matrix.replicateRow_apply]
              calc ‖wk j‖ ≤ (k : ℝ) * (Mw * CD) * r0 ^ (k - 1) := hbd j
                _ = (Mw * CD) * ((k : ℝ) * r0 ^ (k - 1)) := by ring
                _ ≤ (Mw * CD) * ((r - r0)⁻¹ * r ^ k) :=
                    mul_le_mul_of_nonneg_left (hlin_pow k) (mul_nonneg hMw_nn hCD_nn)
                _ = ((r - r0)⁻¹ * (Mw * CD)) * r ^ k := by ring
                _ ≤ CB' * r ^ k := mul_le_mul_of_nonneg_right
                    (le_trans (le_max_right _ _) (le_max_right _ _)) (pow_nonneg hr_pos.le k)
        | inr i => cases y with
          | inl _ =>
              simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, norm_zero]
              exact mul_nonneg hCB'_nn (pow_nonneg hr_pos.le k)
          | inr j =>
              simp only [Matrix.fromBlocks_apply₂₂]
              calc ‖(D ^ k) i j‖ ≤ CD * rD ^ k := hD_bd k i j
                _ ≤ CD * r ^ k := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hrD_nn (le_trans (le_max_right _ _) hr0_lt_r.le) k) hCD_nn
                _ ≤ CB' * r ^ k := mul_le_mul_of_nonneg_right
                    (le_trans (le_max_left _ _) (le_max_right _ _)) (pow_nonneg hr_pos.le k)
      have hpow_conj : ∀ k : ℕ, B ^ k = S * B' ^ k * Sinv := by
        intro k; induction k with
        | zero => simp [hSSinv]
        | succ k ih =>
            rw [pow_succ, ih, pow_succ]
            calc S * B' ^ k * Sinv * B
                = S * B' ^ k * Sinv * B * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
                    rw [Matrix.mul_one]
              _ = S * B' ^ k * Sinv * B * (S * Sinv) := by rw [hSSinv]
              _ = S * (B' ^ k * B') * Sinv := by simp only [B', Matrix.mul_assoc]
      let MS : ℝ := ∑ i : Fin (m + 1), ∑ x : Unit ⊕ Fin m, ‖S i x‖
      let MSinv : ℝ := ∑ y : Unit ⊕ Fin m, ∑ j : Fin (m + 1), ‖Sinv y j‖
      refine ⟨MS * MSinv * CB', r,
        mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)) hCB'_nn,
        hr_pos.le, hr_lt, ?_⟩
      intro k i j
      rw [hpow_conj k]
      have hSi : ∑ x : Unit ⊕ Fin m, ‖S i x‖ ≤ MS :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have hSj : ∑ y : Unit ⊕ Fin m, ‖Sinv y j‖ ≤ MSinv := by
        refine Finset.sum_le_sum fun y _ =>
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      calc ‖(S * B' ^ k * Sinv) i j‖
          = ‖∑ y, (∑ x, S i x * (B' ^ k) x y) * Sinv y j‖ := by
              simp [Matrix.mul_apply]
        _ ≤ ∑ y, ‖(∑ x, S i x * (B' ^ k) x y) * Sinv y j‖ := norm_sum_le _ _
        _ ≤ ∑ y, (∑ x, ‖S i x‖ * (CB' * r ^ k)) * ‖Sinv y j‖ := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (hB'_bd k x y) (norm_nonneg _))
        _ = (∑ x, ‖S i x‖) * (∑ y, ‖Sinv y j‖) * (CB' * r ^ k) := by
              rw [show (∑ y, (∑ x, ‖S i x‖ * (CB' * r ^ k)) * ‖Sinv y j‖) =
                ((∑ x, ‖S i x‖) * (CB' * r ^ k)) * ∑ y, ‖Sinv y j‖ by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]]; ring
        _ ≤ MS * MSinv * (CB' * r ^ k) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hSi hSj (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))
                (mul_nonneg hCB'_nn (pow_nonneg hr_pos.le k))
        _ = MS * MSinv * CB' * r ^ k := by ring

private lemma part10_lyap_op (n : ℕ) (A : Sq n) :
    (∀ X : Sq n, X.IsSymm → (lyapOp A X).IsSymm) ∧
    ((∀ μ ν : ℂ, IsComplexEig A μ → IsComplexEig A ν → μ * ν ≠ 1) →
      Function.Bijective (lyapOp A) ∧
        (∀ X : Sq n, (lyapOp A X).IsSymm → X.IsSymm)) ∧
    (∀ b : Fin n → ℝ,
      (∀ μ : ℂ, IsComplexEig A μ → 1 < ‖μ‖) →
      ∃! P : Sq n, P.IsSymm ∧ lyapOp A P = Matrix.vecMulVec b b ∧
        P.PosSemidef ∧ (P.PosDef ↔ IsObservable A b)) ∧
    (InS n A 0 ↔
      ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧
        let M := Matrix.diagonal (fun i => Real.sqrt (p i)) * A *
          Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
        M.transpose * M = 1) ∧
    ((0 < n ∧ ∀ μ : ℂ, IsComplexEig A μ → 1 < ‖μ‖) → ¬ InS n A 0) := by
  have hsymm : ∀ X : Sq n, X.IsSymm → (lyapOp A X).IsSymm := by
    intro X hX
    change (A.transpose * X * A - X).transpose = A.transpose * X * A - X
    simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq,
      Matrix.mul_assoc]
  have hno_inv : (∀ μ ν : ℂ, IsComplexEig A μ → IsComplexEig A ν → μ * ν ≠ 1) →
      Function.Bijective (lyapOp A) ∧ (∀ X : Sq n, (lyapOp A X).IsSymm → X.IsSymm) := by
    intro hno
    have hbij := lyap_bijective_of_no_prod_one A hno
    refine ⟨hbij, fun X hXs => hbij.1 ?_⟩
    have ht : lyapOp A X.transpose = (lyapOp A X).transpose := by
      change A.transpose * X.transpose * A - X.transpose = (A.transpose * X * A - X).transpose
      simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [ht, hXs.eq]
  refine ⟨hsymm, hno_inv, ?_, ?_, ?_⟩
  · intro b hspec
    have hno : ∀ μ ν : ℂ, IsComplexEig A μ → IsComplexEig A ν → μ * ν ≠ 1 := by
      intro μ ν hμ hν heq
      have h1 : 1 < ‖μ * ν‖ := by rw [norm_mul]; nlinarith [hspec μ hμ, hspec ν hν]
      rw [heq, norm_one] at h1
      exact lt_irrefl 1 h1
    have hbij := (hno_inv hno).1
    have hunit : IsUnit A.det := by
      refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      have h0eig : IsComplexEig A 0 := by
        rw [IsComplexEig, ← charpoly_eval_eq_zero_iff_eig]
        have hev0 : (A.map Complex.ofReal).charpoly.eval 0 = (-(A.map Complex.ofReal)).det := by
          rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext i j
          change (Polynomial.evalRingHom 0) (Matrix.charmatrix (A.map Complex.ofReal) i j) = _
          by_cases hij : i = j <;> simp [hij, Matrix.charmatrix, Matrix.diagonal_apply]
        have hdet_map : (A.map Complex.ofReal).det = (A.det : ℂ) := by
          change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
          exact (RingHom.map_det Complex.ofRealHom A).symm
        rw [hev0, Matrix.det_neg, hdet_map, h0]; simp
      have hlt0 := hspec 0 h0eig
      rw [norm_zero] at hlt0
      linarith
    let B : Sq n := A⁻¹
    let BC : Matrix (Fin n) (Fin n) ℂ := B.map Complex.ofReal
    have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hunit
    have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hAB_C : A.map Complex.ofReal * BC = 1 := by
      change Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix B = 1
      rw [← map_mul, hAB, map_one]
    have hBA_C : BC * A.map Complex.ofReal = 1 := by
      change Complex.ofRealHom.mapMatrix B * Complex.ofRealHom.mapMatrix A = 1
      rw [← map_mul, hBA, map_one]
    have hBC_spec : ∀ μ : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ BC *ᵥ v = μ • v) → ‖μ‖ < 1 := by
      rintro μ ⟨v, hv, hBv⟩
      have hμ_ne : μ ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hBv
        have hv0 : v = 0 := by
          have hm := congrArg (A.map Complex.ofReal *ᵥ ·) hBv
          rw [Matrix.mulVec_mulVec, hAB_C, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
          exact hm
        exact hv hv0
      have hAv : A.map Complex.ofReal *ᵥ v = μ⁻¹ • v := by
        have hm := congrArg (A.map Complex.ofReal *ᵥ ·) hBv
        rw [Matrix.mulVec_mulVec, hAB_C, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
        calc A.map Complex.ofReal *ᵥ v = μ⁻¹ • (μ • (A.map Complex.ofReal *ᵥ v)) := by
                rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
          _ = μ⁻¹ • v := by rw [← hm]
      have hgt := hspec μ⁻¹ ⟨v, hv, hAv⟩
      rw [norm_inv] at hgt
      have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
      calc ‖μ‖ = ‖μ‖ * 1 := (mul_one _).symm
        _ < ‖μ‖ * ‖μ‖⁻¹ := mul_lt_mul_of_pos_left hgt hpos
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    obtain ⟨C, r, hC_nn, hr_nn, hr_lt, hBC_bd⟩ := matrix_pow_decay n BC hBC_spec
    have hBC_pow : ∀ k : ℕ, (B ^ k).map Complex.ofReal = BC ^ k := by
      intro k
      change Complex.ofRealHom.mapMatrix (B ^ k) = (Complex.ofRealHom.mapMatrix B) ^ k
      exact map_pow Complex.ofRealHom.mapMatrix B k
    have hB_bd : ∀ k i j, ‖(B ^ k) i j‖ ≤ C * r ^ k := by
      intro k i j
      have hbd := hBC_bd k i j
      rw [← hBC_pow k] at hbd
      simpa [Matrix.map_apply] using hbd
    let term : ℕ → Sq n := fun k => (B ^ (k + 1)).transpose * Matrix.vecMulVec b b * (B ^ (k + 1))
    have hterm_bd : ∀ k i j, ‖term k i j‖ ≤ (∑ l, |b l|) ^ 2 * C ^ 2 * (r ^ 2) ^ k := by
      intro k i j
      have h1 : term k i j = ((B ^ (k + 1)).transpose *ᵥ b) i * ((B ^ (k + 1)).transpose *ᵥ b) j := by
        simp only [term, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
      have hbnd : ∀ idx, |((B ^ (k + 1)).transpose *ᵥ b) idx| ≤ (∑ l, |b l|) * (C * r ^ k) := by
        intro idx
        calc |∑ l, (B ^ (k + 1)) l idx * b l|
            ≤ ∑ l, |(B ^ (k + 1)) l idx * b l| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ l, |(B ^ (k + 1)) l idx| * |b l| := by
                refine Finset.sum_congr rfl fun _ _ => abs_mul _ _
          _ ≤ ∑ l, (C * r ^ (k + 1)) * |b l| := Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hB_bd (k + 1) l idx) (abs_nonneg _)
          _ ≤ ∑ l, (C * r ^ k) * |b l| := Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_nn k) hr_lt.le) hC_nn)
                  (abs_nonneg _)
          _ = (∑ l, |b l|) * (C * r ^ k) := by rw [← Finset.mul_sum]; ring
      rw [h1, Real.norm_eq_abs, abs_mul]
      calc |((B ^ (k + 1)).transpose *ᵥ b) i| * |((B ^ (k + 1)).transpose *ᵥ b) j|
          ≤ ((∑ l, |b l|) * (C * r ^ k)) * ((∑ l, |b l|) * (C * r ^ k)) :=
              mul_le_mul (hbnd i) (hbnd j) (abs_nonneg _)
                (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (mul_nonneg hC_nn (pow_nonneg hr_nn k)))
        _ = (∑ l, |b l|) ^ 2 * C ^ 2 * (r ^ 2) ^ k := by
              rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hsumm_ij : ∀ i j, Summable (fun k => term k i j) := by
      intro i j
      exact Summable.of_norm_bounded
        (Summable.mul_left _ (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt))
        (fun k => hterm_bd k i j)
    let P : Sq n := fun i j => ∑' k, term k i j
    have hP_symm : P.IsSymm := by
      ext i j
      change (∑' k, term k j i) = ∑' k, term k i j
      congr 1; funext k
      have hts : (term k).IsSymm := by
        change ((B ^ (k + 1)).transpose * Matrix.vecMulVec b b * B ^ (k + 1)).transpose = _
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        have hv : (Matrix.vecMulVec b b).transpose = Matrix.vecMulVec b b := by
          ext r c; simp [Matrix.vecMulVec_apply, mul_comm]
        rw [hv, ← Matrix.mul_assoc]
      exact congrFun (congrFun hts.eq i) j
    have hP_eq : lyapOp A P = Matrix.vecMulVec b b := by
      ext i j
      change (A.transpose * P * A) i j - P i j = Matrix.vecMulVec b b i j
      have hmul_sum : (A.transpose * P * A) i j =
          ∑' k, (A.transpose * term k * A) i j := by
        simp only [Matrix.mul_apply, P]
        calc ∑ l, (∑ l', A.transpose i l' * ∑' k, term k l' l) * A l j
            = ∑ l, ∑ l', ∑' k, A.transpose i l' * term k l' l * A l j := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l' _ => ?_
                rw [← tsum_mul_left, ← tsum_mul_right]
          _ = ∑ l, ∑' k, ∑ l', A.transpose i l' * term k l' l * A l j := by
                refine Finset.sum_congr rfl fun l _ =>
                  (Summable.tsum_finsetSum fun l' _ =>
                    ((hsumm_ij l' l).mul_left _).mul_right _).symm
          _ = ∑' k, ∑ l, ∑ l', A.transpose i l' * term k l' l * A l j :=
                (Summable.tsum_finsetSum fun l _ =>
                  summable_sum fun l' _ => ((hsumm_ij l' l).mul_left _).mul_right _).symm
          _ = ∑' k, (A.transpose * term k * A) i j := by
                congr 1; funext k; simp [Matrix.mul_apply, Finset.sum_mul]
      have hshift : ∀ k, A.transpose * term k * A =
          if k = 0 then Matrix.vecMulVec b b else term (k - 1) := by
        intro k
        have hATB : A.transpose * B.transpose = 1 := by
          rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
        have hBA' : B * A = 1 := hBA
        calc A.transpose * ((B ^ (k + 1)).transpose * Matrix.vecMulVec b b * B ^ (k + 1)) * A
            = (A.transpose * B.transpose * (B ^ k).transpose) * Matrix.vecMulVec b b *
                (B ^ k * (B * A)) := by
                  simp only [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (B ^ k).transpose * Matrix.vecMulVec b b * B ^ k := by
                  rw [hATB, hBA', one_mul, mul_one]
          _ = if k = 0 then Matrix.vecMulVec b b else term (k - 1) := by
                  cases k with
                  | zero => simp
                  | succ k' => simp [term]
      rw [hmul_sum]
      have hts_shift : ∑' k, (A.transpose * term k * A) i j =
          Matrix.vecMulVec b b i j + ∑' k, term k i j := by
        have hs' : Summable (fun k => (A.transpose * term k * A) i j) := by
          have : (fun k => (A.transpose * term k * A) i j) =
              fun k => if k = 0 then Matrix.vecMulVec b b i j else term (k - 1) i j := by
            funext k; rw [hshift k]; split_ifs <;> rfl
          rw [this]
          exact summable_nat_add_iff 1 |>.mp (by simpa using hsumm_ij i j)
        rw [hs'.tsum_eq_zero_add]
        congr 1
        · simp [hshift 0]
        · congr 1; funext k; simp [hshift (k + 1)]
      rw [hts_shift]
      simp [P]
    have hquad_term : ∀ (k : ℕ) (x : Fin n → ℝ),
        ∑ i, ∑ j, x i * term k i j * x j = (b ⬝ᵥ (B ^ (k + 1) *ᵥ x)) ^ 2 := by
      intro k x
      have hfac : ∀ i j, term k i j =
          ((B ^ (k + 1)).transpose *ᵥ b) i * ((B ^ (k + 1)).transpose *ᵥ b) j := by
        intro i j
        simp only [term, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
      have hdot_eq : x ⬝ᵥ ((B ^ (k + 1)).transpose *ᵥ b) = b ⬝ᵥ (B ^ (k + 1) *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      calc ∑ i, ∑ j, x i * term k i j * x j
          = ∑ i, ∑ j, (x i * ((B ^ (k + 1)).transpose *ᵥ b) i) *
              (x j * ((B ^ (k + 1)).transpose *ᵥ b) j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hfac i j]; ring
        _ = (x ⬝ᵥ ((B ^ (k + 1)).transpose *ᵥ b)) ^ 2 := by
              simp only [dotProduct, sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = (b ⬝ᵥ (B ^ (k + 1) *ᵥ x)) ^ 2 := by rw [hdot_eq]
    have hquad_eq : ∀ x : Fin n → ℝ,
        x ⬝ᵥ (P *ᵥ x) = ∑' k, (b ⬝ᵥ (B ^ (k + 1) *ᵥ x)) ^ 2 := by
      intro x
      simp only [dotProduct, Matrix.mulVec, P]
      calc ∑ i, x i * ∑ j, (∑' k, term k i j) * x j
          = ∑ i, ∑ j, ∑' k, x i * term k i j * x j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← tsum_mul_right, ← tsum_mul_left]
              congr 1; funext k; ring
        _ = ∑' k, ∑ i, ∑ j, x i * term k i j * x j := by
              have hinner : ∀ i, ∑ j, ∑' k, x i * term k i j * x j =
                  ∑' k, ∑ j, x i * term k i j * x j := fun i =>
                (Summable.tsum_finsetSum fun j _ =>
                  ((hsumm_ij i j).mul_left (x i)).mul_right (x j)).symm
              simp_rw [hinner]
              exact (Summable.tsum_finsetSum fun i _ =>
                summable_sum fun j _ =>
                  ((hsumm_ij i j).mul_left (x i)).mul_right (x j)).symm
        _ = ∑' k, (b ⬝ᵥ (B ^ (k + 1) *ᵥ x)) ^ 2 := by
              congr 1; funext k; exact hquad_term k x
    have hsumm_quad : ∀ x : Fin n → ℝ, Summable (fun k => (b ⬝ᵥ (B ^ (k + 1) *ᵥ x)) ^ 2) := by
      intro x
      have heq_fn : (fun k => (b ⬝ᵥ (B ^ (k + 1) *ᵥ x)) ^ 2) =
          fun k => ∑ i, ∑ j, x i * term k i j * x j := by
        funext k; exact (hquad_term k x).symm
      rw [heq_fn]
      exact summable_sum fun i _ => summable_sum fun j _ =>
        ((hsumm_ij i j).mul_left (x i)).mul_right (x j)
    have hP_psd : P.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(isSymm_iff_isHermitian_real P).mp hP_symm, fun x => ?_⟩
      simp only [star_trivial]
      rw [hquad_eq x]
      exact tsum_nonneg fun k => sq_nonneg _
    have hP_pd_iff : P.PosDef ↔ IsObservable A b := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨_, hpos⟩ μ v hv hAv
        intro hbv
        have hμ_ne : μ ≠ 0 := by
          have := hspec μ ⟨v, hv, hAv⟩
          intro h0; rw [h0, norm_zero] at this; linarith
        have hBv : BC *ᵥ v = μ⁻¹ • v := by
          have hm := congrArg (BC *ᵥ ·) hAv
          rw [Matrix.mulVec_mulVec, hBA_C, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
          calc BC *ᵥ v = μ⁻¹ • (μ • (BC *ᵥ v)) := by
                  rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
            _ = μ⁻¹ • v := by rw [← hm]
        have hBpow_v : ∀ k : ℕ, BC ^ k *ᵥ v = (μ⁻¹) ^ k • v := by
          intro k; induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, mul_comm, ← pow_succ']
        have horth : ∀ k : ℕ, b ⬝ᵥ (B ^ (k + 1) *ᵥ fun i => (v i).re) = 0 ∧
            b ⬝ᵥ (B ^ (k + 1) *ᵥ fun i => (v i).im) = 0 := by
          intro k
          have hc : (fun i => (b i : ℂ)) ⬝ᵥ (BC ^ (k + 1) *ᵥ v) = 0 := by
            rw [hBpow_v (k + 1), dotProduct_smul, hbv, smul_zero]
          have hre := congrArg Complex.re hc
          have him := congrArg Complex.im hc
          have hent : ∀ i j, (BC ^ (k + 1)) i j = (((B ^ (k + 1)) i j : ℝ) : ℂ) := by
            intro i j; rw [← hBC_pow (k + 1)]; rfl
          simp only [Complex.zero_re, Complex.zero_im, dotProduct, Matrix.mulVec, hent,
            Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
          exact ⟨hre, him⟩
        have hre_zero : (fun i => (v i).re) = 0 := by
          by_contra hne
          have hp := hpos hne
          simp only [star_trivial] at hp
          rw [hquad_eq] at hp
          simp only [(horth _).1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            tsum_zero, lt_self_iff_false] at hp
        have him_zero : (fun i => (v i).im) = 0 := by
          by_contra hne
          have hp := hpos hne
          simp only [star_trivial] at hp
          rw [hquad_eq] at hp
          simp only [(horth _).2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            tsum_zero, lt_self_iff_false] at hp
        apply hv; funext i; apply Complex.ext
        · exact congrFun hre_zero i
        · exact congrFun him_zero i
      · intro hobs
        refine ⟨(isSymm_iff_isHermitian_real P).mp hP_symm, fun x hx => ?_⟩
        simp only [star_trivial]
        have hnn : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
          rw [hquad_eq]; exact tsum_nonneg fun k => sq_nonneg _
        refine lt_of_le_of_ne hnn ?_
        intro h0
        rw [eq_comm, hquad_eq] at h0
        have hall0 : ∀ k : ℕ, b ⬝ᵥ (B ^ (k + 1) *ᵥ x) = 0 := by
          intro k
          have hle := (hsumm_quad x).le_tsum k (fun m _ => sq_nonneg _)
          rw [h0] at hle
          nlinarith [sq_nonneg (b ⬝ᵥ (B ^ (k + 1) *ᵥ x))]
        let seq : ℕ → (Fin n → ℂ) := fun k i => ((B ^ (k + 1) *ᵥ x) i : ℂ)
        let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range seq)
        have hBC_maps : ∀ w ∈ W, BC *ᵥ w ∈ W := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            rw [Matrix.mulVec_add]; exact W.add_mem ha hb)
            (fun r a _ ha => by rw [Matrix.mulVec_smul]; exact W.smul_mem r ha) hw
          rintro _ ⟨k, rfl⟩
          have heq_seq : BC *ᵥ seq k = seq (k + 1) := by
            ext i
            have hmv : (B ^ (k + 2)) *ᵥ x = B *ᵥ (B ^ (k + 1) *ᵥ x) := by
              rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ', ← Matrix.mulVec_mulVec]
            change (BC *ᵥ seq k) i = ((B ^ (k + 2) *ᵥ x) i : ℂ)
            rw [hmv]
            simp [seq, BC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
              Complex.ofReal_mul]
          rw [heq_seq]
          exact Submodule.subset_span ⟨k + 1, rfl⟩
        have hW_orth : ∀ w ∈ W, (fun i => (b i : ℂ)) ⬝ᵥ w = 0 := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            rw [dotProduct_add, ha, hb, add_zero])
            (fun r a _ ha => by rw [dotProduct_smul, ha, smul_zero]) hw
          rintro _ ⟨k, rfl⟩
          have := hall0 k
          have hc : ((b ⬝ᵥ (B ^ (k + 1) *ᵥ x) : ℝ) : ℂ) = 0 := by simp [this]
          simpa [seq, dotProduct] using hc
        have hseq0_ne : seq 0 ≠ 0 := by
          intro hz
          have hx0 : B *ᵥ x = 0 := by
            ext i; simpa [seq] using congrFun hz i
          have := congrArg (A *ᵥ ·) hx0
          simp [Matrix.mulVec_mulVec, hAB] at this
          exact hx this
        haveI : Nontrivial W :=
          ⟨⟨⟨seq 0, Submodule.subset_span ⟨0, rfl⟩⟩, 0, fun h => hseq0_ne (congrArg Subtype.val h)⟩⟩
        let fW : Module.End ℂ W := (Matrix.toLin' BC).restrict hBC_maps
        obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue fW
        obtain ⟨⟨v, hv_mem⟩, hv_eig⟩ := hν.exists_hasEigenvector
        have hv_ne0 : v ≠ 0 := fun h => hv_eig.2 (Subtype.ext h)
        have hBv : BC *ᵥ v = ν • v := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_eig.1)
        have hν_ne : ν ≠ 0 := by
          intro hz; rw [hz, zero_smul] at hBv
          have hm := congrArg (A.map Complex.ofReal *ᵥ ·) hBv
          rw [Matrix.mulVec_mulVec, hAB_C, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
          exact hv_ne0 hm
        have hAv : A.map Complex.ofReal *ᵥ v = ν⁻¹ • v := by
          have hm := congrArg (A.map Complex.ofReal *ᵥ ·) hBv
          rw [Matrix.mulVec_mulVec, hAB_C, Matrix.one_mulVec, Matrix.mulVec_smul] at hm
          calc A.map Complex.ofReal *ᵥ v = ν⁻¹ • (ν • (A.map Complex.ofReal *ᵥ v)) := by
                  rw [smul_smul, inv_mul_cancel₀ hν_ne, one_smul]
            _ = ν⁻¹ • v := by rw [← hm]
        exact hobs ν⁻¹ v hv_ne0 hAv (hW_orth v hv_mem)
    refine ⟨P, ⟨hP_symm, hP_eq, hP_psd, hP_pd_iff⟩, ?_⟩
    rintro Q ⟨_, hQ_eq, _, _⟩
    exact hbij.1 (hQ_eq.trans hP_eq.symm)
  · constructor
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨p, hp, ?_⟩
      have hst := (part3_structure n A 0 p hp hpeq).2.1
      have hvv0 : Matrix.vecMulVec (fun i : Fin n => (0 : Fin n → ℝ) i / Real.sqrt (p i))
          (fun i : Fin n => (0 : Fin n → ℝ) i / Real.sqrt (p i)) = 0 := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [hvv0, add_zero] at hst
      exact hst
    · rintro ⟨p, hp, hMM⟩
      refine ⟨p, hp, ?_⟩
      let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
      let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
      have h1 : Dinv * (A.transpose * Matrix.diagonal p * A) * Dinv = 1 := by
        have hDht : Dhalf.transpose = Dhalf := Matrix.diagonal_transpose _
        have hDit : Dinv.transpose = Dinv := Matrix.diagonal_transpose _
        calc Dinv * (A.transpose * Matrix.diagonal p * A) * Dinv
            = Dinv * (A.transpose * (Dhalf * Dhalf) * A) * Dinv := by rw [diag_sqrt_mul_self hp]
          _ = (Dhalf * A * Dinv).transpose * (Dhalf * A * Dinv) := by
                simp only [Matrix.transpose_mul, hDht, hDit, Matrix.mul_assoc]
          _ = 1 := hMM
      have h2 := congrArg (fun X => Dhalf * X * Dhalf) h1
      have hl : Dhalf * (Dinv * (A.transpose * Matrix.diagonal p * A) * Dinv) * Dhalf =
          A.transpose * Matrix.diagonal p * A := by
        calc Dhalf * (Dinv * (A.transpose * Matrix.diagonal p * A) * Dinv) * Dhalf
            = (Dhalf * Dinv) * (A.transpose * Matrix.diagonal p * A) * (Dinv * Dhalf) := by
                simp only [Matrix.mul_assoc]
          _ = A.transpose * Matrix.diagonal p * A := by
                rw [diag_sqrt_mul_inv hp, diag_inv_mul_sqrt hp, one_mul, mul_one]
      have hr : Dhalf * 1 * Dhalf = Matrix.diagonal p := by
        rw [mul_one, diag_sqrt_mul_self hp]
      rw [hl, hr] at h2
      simpa [Matrix.vecMulVec_zero] using sub_eq_zero.mpr h2
  · rintro ⟨hn, hspec⟩ ⟨p, hp, hpeq⟩
    have hno : ∀ μ ν : ℂ, IsComplexEig A μ → IsComplexEig A ν → μ * ν ≠ 1 := by
      intro μ ν hμ hν heq
      have h1 : 1 < ‖μ * ν‖ := by rw [norm_mul]; nlinarith [hspec μ hμ, hspec ν hν]
      rw [heq, norm_one] at h1
      exact lt_irrefl 1 h1
    have hinj := (hno_inv hno).1.1
    have hP0 : Matrix.diagonal p = 0 := hinj (by
      change A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = A.transpose * 0 * A - 0
      simpa [Matrix.vecMulVec_zero] using hpeq)
    have := congrFun (congrFun hP0 ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
    linarith [hp ⟨0, hn⟩]

/-! ### Section 11: Exact low-dimensional characterizations (`n = 1` and `n = 2`) -/

private lemma part11_low_dim :
    (∀ a β : ℝ,
      InS 1 (fun _ _ => a) (fun _ => β) ↔ (β = 0 ∧ |a| = 1) ∨ (β ≠ 0 ∧ 1 < |a|)) ∧
    (∀ a c d e b0 b1 : ℝ,
      InS 2 !![a, c; d, e] ![b0, b1] ↔
        ∃ p0 p1 : ℝ, 0 < p0 ∧ 0 < p1 ∧
          (a ^ 2 - 1) * p0 + d ^ 2 * p1 = b0 ^ 2 ∧
          a * c * p0 + d * e * p1 = b0 * b1 ∧
          c ^ 2 * p0 + (e ^ 2 - 1) * p1 = b1 ^ 2) ∧
    (∀ a c d e b0 b1 : ℝ,
      let Δ := (a ^ 2 - 1) * (e ^ 2 - 1) - c ^ 2 * d ^ 2
      Δ ≠ 0 →
      (InS 2 !![a, c; d, e] ![b0, b1] ↔
        0 < Δ * ((e ^ 2 - 1) * b0 ^ 2 - d ^ 2 * b1 ^ 2) ∧
        0 < Δ * ((a ^ 2 - 1) * b1 ^ 2 - c ^ 2 * b0 ^ 2) ∧
        a * c * ((e ^ 2 - 1) * b0 ^ 2 - d ^ 2 * b1 ^ 2) +
          d * e * ((a ^ 2 - 1) * b1 ^ 2 - c ^ 2 * b0 ^ 2) = Δ * b0 * b1)) := by
  have h2eq : ∀ a c d e b0 b1 : ℝ,
      InS 2 !![a, c; d, e] ![b0, b1] ↔
        ∃ p0 p1 : ℝ, 0 < p0 ∧ 0 < p1 ∧
          (a ^ 2 - 1) * p0 + d ^ 2 * p1 = b0 ^ 2 ∧
          a * c * p0 + d * e * p1 = b0 * b1 ∧
          c ^ 2 * p0 + (e ^ 2 - 1) * p1 = b1 ^ 2 := by
    intro a c d e b0 b1
    constructor
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨p 0, p 1, hp 0, hp 1, ?_, ?_, ?_⟩
      · have h := congrFun (congrFun hpeq 0) 0
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] at h
        linarith
      · have h := congrFun (congrFun hpeq 0) 1
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] at h
        linarith
      · have h := congrFun (congrFun hpeq 1) 1
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] at h
        linarith
    · rintro ⟨p0, p1, hp0, hp1, h00, h01, h11⟩
      refine ⟨![p0, p1], fun i => by fin_cases i <;> simpa, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] <;>
        linarith
  refine ⟨?_, h2eq, ?_⟩
  · intro a β
    let A1 : Sq 1 := fun _ _ => a
    have hmul1 : ∀ (f : Fin 1 → ℝ),
        (A1.transpose * Matrix.diagonal f * A1 - Matrix.diagonal f) 0 0 =
        f 0 * (a ^ 2 - 1) := by
      intro f
      change (∑ k : Fin 1, (∑ l : Fin 1, a * Matrix.diagonal f l k) * a) - Matrix.diagonal f 0 0 = _
      simp only [Fin.sum_univ_one, Matrix.diagonal_apply, if_true]
      ring
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have h := congrFun (congrFun hpeq 0) 0
      rw [hmul1 p] at h
      have h1 : p 0 * (a ^ 2 - 1) = β ^ 2 := by
        change p 0 * (a ^ 2 - 1) = β * β at h; exact h.trans (sq β).symm
      by_cases hβ : β = 0
      · left; refine ⟨hβ, ?_⟩
        rw [hβ, zero_pow (by norm_num)] at h1
        have ha2 : a ^ 2 = 1 := by
          have := (mul_eq_zero.mp h1).resolve_left (hp 0).ne'; linarith
        nlinarith [sq_abs a, abs_nonneg a]
      · right; refine ⟨hβ, ?_⟩
        have hpos : 0 < a ^ 2 - 1 := by nlinarith [hp 0, sq_pos_of_ne_zero hβ]
        nlinarith [sq_abs a, abs_nonneg a]
    · rintro (⟨hβ, ha⟩ | ⟨hβ, ha⟩)
      · refine ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
        ext i j; fin_cases i; fin_cases j
        have ha2 : a ^ 2 = 1 := by nlinarith [sq_abs a]
        have h0 := hmul1 (fun _ => 1)
        exact h0.trans (by simp [Matrix.vecMulVec_apply, hβ, ha2])
      · have hpos : 0 < a ^ 2 - 1 := by
          have h1 : 1 < |a| ^ 2 := by nlinarith
          rw [sq_abs] at h1; linarith
        refine ⟨fun _ => β ^ 2 / (a ^ 2 - 1), fun _ => div_pos (sq_pos_of_ne_zero hβ) hpos, ?_⟩
        ext i j; fin_cases i; fin_cases j
        have h0 := hmul1 (fun _ => β ^ 2 / (a ^ 2 - 1))
        exact h0.trans (by change _ = β * β; field_simp [hpos.ne'])
  · intro a c d e b0 b1 Δ hΔ
    rw [h2eq]
    let N0 := (e ^ 2 - 1) * b0 ^ 2 - d ^ 2 * b1 ^ 2
    let N1 := (a ^ 2 - 1) * b1 ^ 2 - c ^ 2 * b0 ^ 2
    constructor
    · rintro ⟨p0, p1, hp0, hp1, h00, h01, h11⟩
      have hN0 : Δ * p0 = N0 := by
        dsimp only [Δ, N0]; linear_combination (e ^ 2 - 1) * h00 - d ^ 2 * h11
      have hN1 : Δ * p1 = N1 := by
        dsimp only [Δ, N1]; linear_combination (a ^ 2 - 1) * h11 - c ^ 2 * h00
      refine ⟨?_, ?_, ?_⟩
      · change 0 < Δ * N0; rw [← hN0]; nlinarith [sq_pos_of_ne_zero hΔ]
      · change 0 < Δ * N1; rw [← hN1]; nlinarith [sq_pos_of_ne_zero hΔ]
      · change a * c * N0 + d * e * N1 = Δ * b0 * b1
        rw [← hN0, ← hN1]; linear_combination Δ * h01
    · rintro ⟨h0, h1, hcompat⟩
      refine ⟨N0 / Δ, N1 / Δ, ?_, ?_, ?_, ?_, ?_⟩
      · have hpos : 0 < Δ * N0 := h0
        have : 0 < (Δ * N0) / Δ ^ 2 := div_pos hpos (sq_pos_of_ne_zero hΔ)
        convert this using 1; field_simp [hΔ]
      · have hpos : 0 < Δ * N1 := h1
        have : 0 < (Δ * N1) / Δ ^ 2 := div_pos hpos (sq_pos_of_ne_zero hΔ)
        convert this using 1; field_simp [hΔ]
      · field_simp [hΔ]; dsimp only [Δ, N0, N1]; ring
      · field_simp [hΔ]; linarith
      · field_simp [hΔ]; dsimp only [Δ, N0, N1]; ring

end OMA.P_mo_349206_c2

theorem OMA.solution : type_of% @OMA.S_mo_349206_c2.main :=
  ⟨OMA.P_mo_349206_c2.part1_parent,
   OMA.P_mo_349206_c2.part2_stiemke,
   OMA.P_mo_349206_c2.part3_structure,
   OMA.P_mo_349206_c2.part4_rank_one_above,
   OMA.P_mo_349206_c2.part5_lorentz_block,
   OMA.P_mo_349206_c2.part6_inv_dual,
   OMA.P_mo_349206_c2.part7_stein_orth,
   OMA.P_mo_349206_c2.part8_stein_structure,
   OMA.P_mo_349206_c2.part9_rank_one_below,
   OMA.P_mo_349206_c2.part10_lyap_op,
   OMA.P_mo_349206_c2.part11_low_dim⟩
