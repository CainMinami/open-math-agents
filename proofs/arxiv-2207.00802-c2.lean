import OMAStatements.S_arxiv_2207_00802_c2
import Mathlib

/-!
Proof of arxiv-2207.00802-c2. Source of the result: M. A. Hahn, G. Nebe, M. Stanojkovski, B. Sturmfels,
Subspaces Fixed by a Nilpotent Matrix, https://arxiv.org/abs/2207.00802, Section 3 (found there with Macaulay2).

The argument, by hand. Write p_1468 etc. as in the paper.
* Modulo the shuffle equations p_1246 = 0, p_1467 = 0 and p_1468 + p_2467 = 0. The Plücker relation
  p_1246 p_4678 - p_1467 p_2468 + p_1468 p_2467 = 0 then gives p_1468 ^ 2 = 0 modulo J.
* The vector P = e_1468 + e_2368 - e_2458 - e_2467 + e_3457 satisfies all shuffle equations. The homomorphism to the
  dual numbers that sends p_I to P_I ε kills the shuffle equations and the Plücker ideal (whose elements have no
  constant and no linear term), but not p_1468.
* If p_1468 does not vanish at an invariant subspace L, then L contains a vector v with coordinates 1, 0, 0, 0 at
  1, 4, 6, 8, and v T^2 - v_2 v T^3 = e_3 is a nonzero vector of L with zero coordinates there, a contradiction.
-/

namespace OMA.P_arxiv_2207_00802_c2

open OMA.S_arxiv_2207_00802_c2

/-- the increasing map with the given four values -/
def qd (a b c d : Fin 8) (h : StrictMono ![a, b, c, d]) : Idx 4 8 := OrderEmbedding.ofStrictMono ![a, b, c, d] h

theorem eq_iff_vals (I J : Idx 4 8) : I = J ↔ I 0 = J 0 ∧ I 1 = J 1 ∧ I 2 = J 2 ∧ I 3 = J 3 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2, h3⟩
    ext k
    fin_cases k <;> simp [h0, h1, h2, h3]

/-- one step of T -/
def st (a b : Fin 8) : Bool := b.val == a.val + 1 && b.val != 4 && b.val != 6

/-- is the entry (a, b) of Id + z T nonzero -/
def uz (a b : Fin 8) : ℤ := if a = b ∨ st a b = true then 1 else 0

/-- the exponent of z in the entry (a, b) -/
def ez (a b : Fin 8) : ℕ := if a = b then 0 else 1

/-- the coefficient of z ^ i in the minor with the given rows and columns -/
def cz (i : ℕ) (a b c d a' b' c' d' : Fin 8) : ℤ :=
  if i = ez a a' + ez b b' + ez c c' + ez d d' then uz a a' * uz b b' * uz c c' * uz d d' else 0

theorem jordan_apply (K : Type*) [Field K] (a b : Fin 8) :
    jordanNilpotent K 8 [4, 2, 2] a b = if st a b = true then 1 else 0 := by
  have h : ((b : ℕ) = a + 1 ∧ (b : ℕ) ∉ ([4, 2, 2] : List ℕ).scanl (· + ·) 0) ↔ st a b = true := by
    revert a b
    decide
  unfold jordanNilpotent
  rw [Matrix.of_apply]
  exact if_congr h rfl rfl

theorem entry (K : Type*) [Field K] (a b : Fin 8) :
    ((1 : Matrix (Fin 8) (Fin 8) (Polynomial K)) +
      (Polynomial.X : Polynomial K) • (jordanNilpotent K 8 [4, 2, 2]).map Polynomial.C) a b
      = Polynomial.C ((uz a b : ℤ) : K) * Polynomial.X ^ ez a b := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, jordan_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have : st a a = false := by revert a; decide
    simp [uz, ez, this]
  · by_cases hs : st a b = true <;> simp [uz, ez, hab, hs]

theorem uz_ne (a b : Fin 8) (h : uz a b ≠ 0) : a ≤ b ∧ b.val ≤ a.val + 1 := by
  revert a b
  decide

theorem perm_mono : ∀ σ : Equiv.Perm (Fin 4), (∀ k k', k < k' → σ k < σ k') → σ = 1 := by
  decide

theorem minor_coeff (K : Type*) [Field K] (I J : Idx 4 8) (i : ℕ) :
    (((1 : Matrix (Fin 8) (Fin 8) (Polynomial K)) +
      (Polynomial.X : Polynomial K) • (jordanNilpotent K 8 [4, 2, 2]).map Polynomial.C).submatrix I J).det.coeff i
      = ((cz i (I 0) (I 1) (I 2) (I 3) (J 0) (J 1) (J 2) (J 3) : ℤ) : K) := by
  rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
      Matrix.submatrix_apply, entry, Fin.prod_univ_four]
    have : ∀ (x0 x1 x2 x3 : K) (e0 e1 e2 e3 : ℕ),
        Polynomial.C x0 * Polynomial.X ^ e0 * (Polynomial.C x1 * Polynomial.X ^ e1) *
          (Polynomial.C x2 * Polynomial.X ^ e2) * (Polynomial.C x3 * Polynomial.X ^ e3)
        = Polynomial.C (x0 * x1 * x2 * x3) * Polynomial.X ^ (e0 + e1 + e2 + e3) := by
      intros
      simp only [map_mul, pow_add]
      ring
    rw [this, Polynomial.coeff_C_mul_X_pow]
    unfold cz
    split_ifs <;> simp
  · intro σ _ hσ
    have hk : ∃ k, uz (I (σ k)) (J k) = 0 := by
      by_contra hcon
      push Not at hcon
      apply hσ
      apply perm_mono
      intro k k' hkk
      by_contra hle
      have hne : σ k ≠ σ k' := fun h => hkk.ne (σ.injective h)
      have hlt : σ k' < σ k := lt_of_le_of_ne (not_lt.mp hle) hne.symm
      have h1 := uz_ne _ _ (hcon k)
      have h2 := uz_ne _ _ (hcon k')
      have h3 : I (σ k') < I (σ k) := I.strictMono hlt
      have h4 : J k < J k' := J.strictMono hkk
      have h5 := h1.1
      have h6 := h2.2
      rw [Fin.lt_def] at h3 h4
      rw [Fin.le_def] at h5
      omega
    obtain ⟨k, hk⟩ := hk
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    rw [Matrix.submatrix_apply, entry, hk]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem shuffle_eq (K : Type*) [Field K] (i : ℕ) (J : Idx 4 8) :
    shuffleForm (jordanNilpotent K 8 [4, 2, 2]) i J =
      ∑ I : Idx 4 8, MvPolynomial.C ((cz i (I 0) (I 1) (I 2) (I 3) (J 0) (J 1) (J 2) (J 3) : ℤ) : K) *
        MvPolynomial.X I := by
  unfold shuffleForm
  simp only [minor_coeff]

theorem shuffle_explicit (K : Type*) [Field K] (i : ℕ) (J : Idx 4 8) (S : Finset (Idx 4 8))
    (h : ∀ I : Idx 4 8, cz i (I 0) (I 1) (I 2) (I 3) (J 0) (J 1) (J 2) (J 3) = if I ∈ S then 1 else 0) :
    shuffleForm (jordanNilpotent K 8 [4, 2, 2]) i J = ∑ I ∈ S, MvPolynomial.X I := by
  classical
  rw [shuffle_eq]
  simp only [h]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I => I ∈ S)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun I => ¬ I ∈ S)), add_zero]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro I hI
    simp [hI]
  · intro I hI
    simp [(Finset.mem_filter.mp hI).2]

theorem mem_of_shuffle (K : Type*) [Field K] (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) (J : Idx 4 8) :
    shuffleForm (jordanNilpotent K 8 [4, 2, 2]) i J ∈ shuffleIdeal (jordanNilpotent K 8 [4, 2, 2]) 4 :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨i, J, hi, hi', rfl⟩)

theorem all_idx (Q : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Prop)
    (h : ∀ a b : Fin 8, a < b → ∀ c, b < c → ∀ d, c < d → Q a b c d) (I : Idx 4 8) :
    Q (I 0) (I 1) (I 2) (I 3) :=
  h _ _ (I.strictMono (by decide)) _ (I.strictMono (by decide)) _ (I.strictMono (by decide))

/-- p_1246 -/
def i1246 : Idx 4 8 := qd 0 1 3 5 (by decide)
/-- p_1345 -/
def i1345 : Idx 4 8 := qd 0 2 3 4 (by decide)
/-- p_4678 -/
def i4678 : Idx 4 8 := qd 3 5 6 7 (by decide)
/-- p_1467 -/
def i1467 : Idx 4 8 := qd 0 3 5 6 (by decide)
/-- p_2367 -/
def i2367 : Idx 4 8 := qd 1 2 5 6 (by decide)
/-- p_2457 -/
def i2457 : Idx 4 8 := qd 1 3 4 6 (by decide)
/-- p_2468 -/
def i2468 : Idx 4 8 := qd 1 3 5 7 (by decide)
/-- p_2368 -/
def i2368 : Idx 4 8 := qd 1 2 5 7 (by decide)
/-- p_2458 -/
def i2458 : Idx 4 8 := qd 1 3 4 7 (by decide)
/-- p_2467 -/
def i2467 : Idx 4 8 := qd 1 3 5 6 (by decide)
/-- p_3457 -/
def i3457 : Idx 4 8 := qd 2 3 4 6 (by decide)
/-- p_1346 -/
def i1346 : Idx 4 8 := qd 0 2 3 5 (by decide)
/-- p_2345 -/
def i2345 : Idx 4 8 := qd 1 2 3 4 (by decide)
/-- p_3467 -/
def i3467 : Idx 4 8 := qd 2 3 5 6 (by decide)
/-- p_3468 -/
def i3468 : Idx 4 8 := qd 2 3 5 7 (by decide)

/-- the two increasing maps have the same values -/
def same (I J : Idx 4 8) : Prop := I 0 = J 0 ∧ I 1 = J 1 ∧ I 2 = J 2 ∧ I 3 = J 3

instance (I J : Idx 4 8) : Decidable (same I J) := by unfold same; infer_instance

theorem shuffle_list (K : Type*) [Field K] (i : ℕ) (J : Idx 4 8) (L : List (Idx 4 8))
    (hL : L.Pairwise (fun I I' => ¬ same I I'))
    (h : ∀ a b : Fin 8, a < b → ∀ c, b < c → ∀ d, c < d →
      cz i a b c d (J 0) (J 1) (J 2) (J 3) =
        if (∃ I ∈ L, a = I 0 ∧ b = I 1 ∧ c = I 2 ∧ d = I 3) then 1 else 0) :
    shuffleForm (jordanNilpotent K 8 [4, 2, 2]) i J = (L.map MvPolynomial.X).sum := by
  classical
  have hnd : L.Nodup := by
    refine hL.imp ?_
    intro I I' hne heq
    exact hne ((eq_iff_vals I I').mp heq)
  rw [shuffle_explicit K i J L.toFinset, List.sum_toFinset _ hnd]
  intro I
  have := all_idx (fun a b c d => cz i a b c d (J 0) (J 1) (J 2) (J 3) =
        if (∃ I ∈ L, a = I 0 ∧ b = I 1 ∧ c = I 2 ∧ d = I 3) then 1 else 0) h I
  rw [this]
  refine if_congr ?_ rfl rfl
  rw [List.mem_toFinset]
  constructor
  · rintro ⟨I', hI', h'⟩
    rw [(eq_iff_vals I I').mpr h']
    exact hI'
  · intro hI
    exact ⟨I, hI, rfl, rfl, rfl, rfl⟩

theorem f1 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 1 i1346
    = ([i1246, i1345].map MvPolynomial.X).sum :=
  shuffle_list K 1 i1346 _ (by decide +kernel) (by decide +kernel)

theorem f2 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 1 i2345
    = ([i1345].map MvPolynomial.X).sum :=
  shuffle_list K 1 i2345 _ (by decide +kernel) (by decide +kernel)

theorem f3 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 1 i2467
    = ([i1467, i2367, i2457].map MvPolynomial.X).sum :=
  shuffle_list K 1 i2467 _ (by decide +kernel) (by decide +kernel)

theorem f4 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 2 i3467
    = ([i2367, i2457].map MvPolynomial.X).sum :=
  shuffle_list K 2 i3467 _ (by decide +kernel) (by decide +kernel)

theorem f5 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 1 i2468
    = ([idx1468, i2368, i2458, i2467].map MvPolynomial.X).sum :=
  shuffle_list K 1 i2468 _ (by decide +kernel) (by decide +kernel)

theorem f6 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 2 i3468
    = ([i2368, i2458, i2467, i3457].map MvPolynomial.X).sum :=
  shuffle_list K 2 i3468 _ (by decide +kernel) (by decide +kernel)

theorem f7 (K : Type*) [Field K] : shuffleForm (jordanNilpotent K 8 [4, 2, 2]) 1 i3467
    = ([i2467, i3457].map MvPolynomial.X).sum :=
  shuffle_list K 1 i3467 _ (by decide +kernel) (by decide +kernel)

theorem det4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
          + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
      - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
          + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
      + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
          + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
      - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
          + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem pluecker_qd {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 8) R) (a b c d : Fin 8)
    (h : StrictMono ![a, b, c, d]) :
    pluecker M (qd a b c d h) = (Matrix.of fun (i : Fin 4) (k : Fin 4) => M i (![a, b, c, d] k)).det := rfl

theorem three_term {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 8) R) :
    pluecker M i1246 * pluecker M i4678 - pluecker M i1467 * pluecker M i2468
      + pluecker M idx1468 * pluecker M i2467 = 0 := by
  have h : idx1468 = qd 0 3 5 7 (by decide) := rfl
  rw [h]
  unfold i1246 i4678 i1467 i2468 i2467
  simp only [pluecker_qd, det4, Matrix.of_apply, Matrix.cons_val]
  ring

theorem sq_mem (K : Type*) [Field K] :
    (MvPolynomial.X idx1468 : MvPolynomial (Idx 4 8) K) ^ 2 ∈
      shuffleIdeal (jordanNilpotent K 8 [4, 2, 2]) 4 := by
  have g1 := mem_of_shuffle K 1 (by norm_num) (by norm_num) i1346
  have g2 := mem_of_shuffle K 1 (by norm_num) (by norm_num) i2345
  have g3 := mem_of_shuffle K 1 (by norm_num) (by norm_num) i2467
  have g4 := mem_of_shuffle K 2 (by norm_num) (by norm_num) i3467
  have g5 := mem_of_shuffle K 1 (by norm_num) (by norm_num) i2468
  have g6 := mem_of_shuffle K 2 (by norm_num) (by norm_num) i3468
  have g7 := mem_of_shuffle K 1 (by norm_num) (by norm_num) i3467
  rw [f1] at g1
  rw [f2] at g2
  rw [f3] at g3
  rw [f4] at g4
  rw [f5] at g5
  rw [f6] at g6
  rw [f7] at g7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at g1 g2 g3 g4 g5 g6 g7
  have g0 : (MvPolynomial.X i1246 * MvPolynomial.X i4678 - MvPolynomial.X i1467 * MvPolynomial.X i2468
      + MvPolynomial.X idx1468 * MvPolynomial.X i2467 : MvPolynomial (Idx 4 8) K) ∈
      shuffleIdeal (jordanNilpotent K 8 [4, 2, 2]) 4 := by
    apply Ideal.mem_sup_left
    unfold plueckerIdeal
    rw [RingHom.mem_ker]
    simp only [map_add, map_sub, map_mul, MvPolynomial.aeval_X]
    exact three_term _
  set J := shuffleIdeal (jordanNilpotent K 8 [4, 2, 2]) 4
  rw [← Ideal.Quotient.eq_zero_iff_mem] at g0 g1 g2 g3 g4 g5 g6 g7 ⊢
  simp only [map_add, map_sub, map_mul, map_pow] at g0 g1 g2 g3 g4 g5 g6 g7 ⊢
  generalize Ideal.Quotient.mk J (MvPolynomial.X i1246) = x1246 at *
  generalize Ideal.Quotient.mk J (MvPolynomial.X i1467) = x1467 at *
  generalize Ideal.Quotient.mk J (MvPolynomial.X i4678) = x4678 at *
  generalize Ideal.Quotient.mk J (MvPolynomial.X i2468) = x2468 at *
  generalize Ideal.Quotient.mk J (MvPolynomial.X idx1468) = x1468 at *
  generalize Ideal.Quotient.mk J (MvPolynomial.X i2467) = x2467 at *
  linear_combination x1468 * (g5 - g6 + g7) - g0 + x4678 * (g1 - g2) - x2468 * (g3 - g4)

/-! Non-membership -/

open TrivSqZeroExt in
theorem aeval_inr (K : Type*) [Field K] (v : Idx 4 8 → K) (f : MvPolynomial (Idx 4 8) K) :
    (MvPolynomial.aeval (fun I => (inr (v I) : TrivSqZeroExt K K)) f) =
      inl (MvPolynomial.constantCoeff f) +
        inr (∑ I, v I * MvPolynomial.constantCoeff (MvPolynomial.pderiv I f)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext
    · simp
    · simp [mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X]
    have : ∀ I, MvPolynomial.constantCoeff (MvPolynomial.pderiv I (p * MvPolynomial.X j)) =
        if I = j then MvPolynomial.constantCoeff p else 0 := by
      intro I
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : I = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    simp only [this]
    ext
    · simp
    · simp [mul_comm]

theorem embed_eq (I J : Idx 4 8) (h : ∀ i, ∃ k, J k = I i) : J = I := by
  choose g hg using h
  have hmono : StrictMono g := by
    intro a b hab
    rw [← J.lt_iff_lt, hg, hg]
    exact I.strictMono hab
  have hs : Function.Surjective g := Finite.surjective_of_injective hmono.injective
  apply OrderEmbedding.range_inj.mp
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨i, rfl⟩ := hs k
    exact ⟨i, (hg i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨g i, hg i⟩

open TrivSqZeroExt in
/-- a matrix over the dual numbers whose only nonzero maximal minor is the one at I, equal to ε -/
def mat (K : Type*) [Field K] (I : Idx 4 8) : Matrix (Fin 4) (Fin 8) (TrivSqZeroExt K K) :=
  Matrix.of fun i j => if j = I i then (if i = 0 then inr 1 else 1) else 0

open TrivSqZeroExt in
theorem pluecker_mat (K : Type*) [Field K] (I J : Idx 4 8) :
    pluecker (mat K I) J = inr (if J = I then 1 else 0) := by
  classical
  by_cases h : J = I
  · subst h
    have : (mat K J).submatrix id J = Matrix.diagonal (fun i => if i = 0 then inr 1 else 1) := by
      ext1 i k
      by_cases hik : i = k
      · subst hik
        simp [mat]
      · simp [mat, hik, Ne.symm hik]
    unfold pluecker
    rw [this, Matrix.det_diagonal]
    simp
  · have hex : ∃ i, ∀ k, J k ≠ I i := by
      by_contra hcon
      push Not at hcon
      exact h (embed_eq I J hcon)
    obtain ⟨i, hi⟩ := hex
    unfold pluecker
    rw [Matrix.det_eq_zero_of_row_eq_zero i]
    · simp [h]
    · intro k
      simp [mat, hi k]

open TrivSqZeroExt in
theorem pluecker_low (K : Type*) [Field K] (f : MvPolynomial (Idx 4 8) K) (hf : f ∈ plueckerIdeal K 4 8)
    (I : Idx 4 8) : MvPolynomial.constantCoeff f = 0 ∧
      MvPolynomial.constantCoeff (MvPolynomial.pderiv I f) = 0 := by
  classical
  unfold plueckerIdeal at hf
  rw [RingHom.mem_ker] at hf
  let ψ : MvPolynomial (Fin 4 × Fin 8) K →ₐ[K] TrivSqZeroExt K K :=
    MvPolynomial.aeval (fun p => mat K I p.1 p.2)
  have hψ : ∀ J, ψ (pluecker (genericMatrix K 4 8) J) = inr (if J = I then 1 else 0) := by
    intro J
    rw [← pluecker_mat]
    unfold pluecker
    rw [AlgHom.map_det]
    congr 1
    ext1 i k
    simp [genericMatrix, ψ]
  have h1 : (MvPolynomial.aeval (fun J => (inr (if J = I then 1 else 0) : TrivSqZeroExt K K)) f) = 0 := by
    have h2 : (ψ.comp (MvPolynomial.aeval (R := K) (pluecker (genericMatrix K 4 8)))) =
        MvPolynomial.aeval (fun J => (inr (if J = I then 1 else 0) : TrivSqZeroExt K K)) := by
      ext1 J
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hψ]
    rw [← h2, AlgHom.comp_apply]
    exact (congrArg ψ hf).trans (map_zero ψ)
  rw [aeval_inr] at h1
  constructor
  · have := congrArg fst h1
    simpa using this
  · have := congrArg snd h1
    simpa using this

/-- the vector e_1468 + e_2368 - e_2458 - e_2467 + e_3457, which satisfies the shuffle equations -/
def pz (I : Idx 4 8) : ℤ :=
  (if same I idx1468 then 1 else 0) + (if same I i2368 then 1 else 0) - (if same I i2458 then 1 else 0)
    - (if same I i2467 then 1 else 0) + (if same I i3457 then 1 else 0)

theorem pz_sum (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) (J : Idx 4 8) :
    ∑ I : Idx 4 8, pz I * cz i (I 0) (I 1) (I 2) (I 3) (J 0) (J 1) (J 2) (J 3) = 0 := by
  classical
  have hs : ∀ I I' : Idx 4 8, same I I' ↔ I = I' := fun I I' => (eq_iff_vals I I').symm
  unfold pz
  simp only [hs, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key : ∀ i : Fin 5, 1 ≤ i → ∀ a b : Fin 8, a < b → ∀ c, b < c → ∀ d, c < d →
      cz i (idx1468 0) (idx1468 1) (idx1468 2) (idx1468 3) a b c d
      + cz i (i2368 0) (i2368 1) (i2368 2) (i2368 3) a b c d
      - cz i (i2458 0) (i2458 1) (i2458 2) (i2458 3) a b c d
      - cz i (i2467 0) (i2467 1) (i2467 2) (i2467 3) a b c d
      + cz i (i3457 0) (i3457 1) (i3457 2) (i3457 3) a b c d = 0 := by
    decide +kernel
  exact all_idx _ (key ⟨i, by omega⟩ (by rw [Fin.le_def]; exact hi)) J

open TrivSqZeroExt in
theorem not_mem (K : Type*) [Field K] :
    (MvPolynomial.X idx1468 : MvPolynomial (Idx 4 8) K) ∉
      shuffleIdeal (jordanNilpotent K 8 [4, 2, 2]) 4 := by
  intro hmem
  let θ : MvPolynomial (Idx 4 8) K →ₐ[K] TrivSqZeroExt K K :=
    MvPolynomial.aeval (fun I => (inr ((pz I : ℤ) : K) : TrivSqZeroExt K K))
  have hle : shuffleIdeal (jordanNilpotent K 8 [4, 2, 2]) 4 ≤ RingHom.ker θ := by
    unfold shuffleIdeal
    refine sup_le ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker]
      change MvPolynomial.aeval _ f = 0
      rw [aeval_inr, (pluecker_low K f hf idx1468).1, Finset.sum_eq_zero]
      · simp
      · intro I _
        rw [(pluecker_low K f hf I).2, mul_zero]
    · rw [Ideal.span_le]
      rintro f ⟨i, J, hi, hi', rfl⟩
      change _ ∈ RingHom.ker θ
      rw [RingHom.mem_ker, shuffle_eq, map_sum]
      have : ∀ I : Idx 4 8, θ (MvPolynomial.C
          ((cz i (I 0) (I 1) (I 2) (I 3) (J 0) (J 1) (J 2) (J 3) : ℤ) : K) * MvPolynomial.X I) =
          inr (((pz I * cz i (I 0) (I 1) (I 2) (I 3) (J 0) (J 1) (J 2) (J 3) : ℤ)) : K) := by
        intro I
        rw [map_mul]
        change MvPolynomial.aeval _ _ * MvPolynomial.aeval _ _ = _
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, TrivSqZeroExt.algebraMap_eq_inl]
        ext <;> simp [mul_comm]
      simp only [this]
      rw [← inr_sum, ← Int.cast_sum, pz_sum i hi hi' J]
      simp
  have h0 := hle hmem
  rw [RingHom.mem_ker] at h0
  change MvPolynomial.aeval _ _ = 0 at h0
  rw [MvPolynomial.aeval_X] at h0
  have h1 : pz idx1468 = 1 := by decide +kernel
  rw [h1] at h0
  have := congrArg snd h0
  simp at this

/-! Vanishing on the fixed locus -/

theorem vecMul_jordan (F : Type*) [Field F] (v : Fin 8 → F) :
    Matrix.vecMul v (jordanNilpotent F 8 [4, 2, 2]) = ![0, v 0, v 1, v 2, 0, v 4, 0, v 6] := by
  ext j
  simp only [Matrix.vecMul, dotProduct, jordan_apply, Fin.sum_univ_eight]
  fin_cases j <;> simp [st]

theorem minor_zero (F : Type*) [Field F] (L : Submodule F (Fin 8 → F))
    (hL : ∀ v ∈ L, Matrix.vecMul v (jordanNilpotent F 8 [4, 2, 2]) ∈ L) (b : Module.Basis (Fin 4) F L) :
    pluecker (Matrix.of fun i => (b i : Fin 8 → F)) idx1468 = 0 := by
  by_contra hdet
  unfold pluecker at hdet
  set B := (Matrix.of fun i => (b i : Fin 8 → F)).submatrix id idx1468 with hB
  have hcoord : ∀ (c : Fin 4 → F) (k : Fin 4),
      ((∑ i, c i • (b i) : L) : Fin 8 → F) (idx1468 k) = Matrix.vecMul c B k := by
    intro c k
    simp [Matrix.vecMul, dotProduct, hB, Finset.sum_apply]
  have hinj : ∀ v ∈ L, (∀ k, v (idx1468 k) = 0) → v = 0 := by
    intro v hv hz
    have h1 := b.sum_repr ⟨v, hv⟩
    have h2 : Matrix.vecMul (fun i => b.repr ⟨v, hv⟩ i) B = 0 := by
      ext k
      rw [← hcoord, h1]
      exact hz k
    have h3 := Matrix.eq_zero_of_vecMul_eq_zero hdet h2
    have h4 : (⟨v, hv⟩ : L) = 0 := by
      rw [← h1]
      apply Finset.sum_eq_zero
      intro i _
      rw [show b.repr ⟨v, hv⟩ i = 0 from congrFun h3 i, zero_smul]
    exact congrArg Subtype.val h4
  obtain ⟨v, hv, hw⟩ : ∃ v ∈ L, ∀ k, v (idx1468 k) = (![1, 0, 0, 0] : Fin 4 → F) k := by
    refine ⟨((∑ i, (Matrix.vecMul ![1, 0, 0, 0] B⁻¹) i • (b i) : L) : Fin 8 → F), Subtype.property _, ?_⟩
    intro k
    rw [hcoord, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.vecMul_one]
  have v0 : v 0 = 1 := hw 0
  have v3 : v 3 = 0 := hw 1
  have v5 : v 5 = 0 := hw 2
  have v7 : v 7 = 0 := hw 3
  have m1 := hL v hv
  have m2 := hL _ m1
  have m3 := hL _ m2
  have hu := hinj _ (L.sub_mem m2 (L.smul_mem (v 1) m3)) (by
    intro k
    simp only [vecMul_jordan]
    fin_cases k <;> simp [idx1468, v0])
  have h2 := congrFun hu 2
  simp only [vecMul_jordan] at h2
  simp [v0] at h2

theorem jordan_map (K : Type*) [Field K] (F : Type*) [Field F] [Algebra K F] :
    (jordanNilpotent K 8 [4, 2, 2]).map (algebraMap K F) = jordanNilpotent F 8 [4, 2, 2] := by
  ext a b
  rw [Matrix.map_apply, jordan_apply, jordan_apply]
  split_ifs <;> simp

theorem mem_fixed (K : Type*) [Field K] :
    (MvPolynomial.X idx1468 : MvPolynomial (Idx 4 8) K) ∈
      fixedLocusIdeal (jordanNilpotent K 8 [4, 2, 2]) 4 := by
  intro L hL b
  rw [MvPolynomial.aeval_X]
  rw [jordan_map] at hL
  exact minor_zero _ L hL b

theorem nilp (K : Type*) [Field K] : IsNilpotent (jordanNilpotent K 8 [4, 2, 2]) := by
  refine ⟨4, ?_⟩
  have h0 : (Matrix.of fun a b : Fin 8 => if st a b = true then (1 : ℤ) else 0) ^ 4 = 0 := by
    decide +kernel
  have h1 : jordanNilpotent K 8 [4, 2, 2] =
      (Int.castRingHom K).mapMatrix (Matrix.of fun a b : Fin 8 => if st a b = true then (1 : ℤ) else 0) := by
    ext a b
    rw [jordan_apply]
    simp
  rw [h1, ← map_pow, h0, map_zero]

end OMA.P_arxiv_2207_00802_c2

open OMA.P_arxiv_2207_00802_c2 OMA.S_arxiv_2207_00802_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00802_c2.main := by
  intro K _
  refine ⟨?_, nilp K, mem_fixed K, not_mem K, sq_mem K, ?_⟩
  · intro h
    have := h 8 4 (jordanNilpotent K 8 [4, 2, 2]) (by norm_num) (by norm_num) (nilp K)
    exact not_mem K (this ▸ mem_fixed K)
  · intro h
    exact not_mem K (h ⟨2, sq_mem K⟩)
