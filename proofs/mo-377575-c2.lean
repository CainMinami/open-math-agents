import OMAStatements.S_mo_377575_c2
import Mathlib

/-
Route. Item 1: the first column of Q is an eigenvector of A with vᵀ v = 1, because A Q = Q U and
Qᵀ Q = 1. Item 2, forward: U = Qᵀ A Q is symmetric and upper triangular, so diagonal (the question's
argument). Item 2, backward: from A = P D P⁻¹ put G = Pᵀ P; G is invertible, symmetric and commutes
with D, so it is block diagonal for the eigenvalue classes of D. Each block is congruent to the
identity (an orthogonal basis for the bilinear form of the block, from Mathlib, rescaled by complex
square roots), which gives R commuting with D with Rᵀ G R = 1; then Q = P R is complex orthogonal and
A = Q D Qᵀ. Item 3: a normalized eigenvector (u0, u1) with u0² + u1² = 1 is completed by (-u1, u0).
-/

namespace OMA.P_mo_377575_c2

open Matrix OMA.S_mo_377575_c2

lemma exists_congr_one {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℂ)
    (hs : Hᵀ = H) (hd : H.det ≠ 0) : ∃ R : Matrix m m ℂ, Rᵀ * H * R = 1 := by
  classical
  set B : LinearMap.BilinForm ℂ (m → ℂ) := Matrix.toBilin' H with hBdef
  have hBapp : ∀ x y, B x y = ∑ i, ∑ j, x i * H i j * y j := fun x y => Matrix.toBilin'_apply H x y
  have hHs : ∀ i j, H j i = H i j := by
    intro i j
    have := congrFun (congrFun hs i) j
    simpa [Matrix.transpose_apply] using this
  have hB : B.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro x y
    rw [hBapp, hBapp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hHs i j]; ring
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  have hcard : Module.finrank ℂ (m → ℂ) = Fintype.card m := Module.finrank_fintype_fun_eq_card ℂ
  let e : Fin (Module.finrank ℂ (m → ℂ)) ≃ m := (finCongr hcard).trans (Fintype.equivFin m).symm
  let w := v.reindex e
  have hw : ∀ i j, i ≠ j → B (w i) (w j) = 0 := by
    intro i j hij
    simp only [w, Module.Basis.reindex_apply]
    exact hv (fun h => hij (e.symm.injective h))
  have hnz : ∀ j, B (w j) (w j) ≠ 0 := by
    intro j h0
    have hall : ∀ k, B (w j) (w k) = (0 : (m → ℂ) →ₗ[ℂ] ℂ) (w k) := by
      intro k
      by_cases hk : j = k
      · subst hk; simpa using h0
      · simpa using hw j k hk
    have hzero : B (w j) = 0 := w.ext hall
    have hvec : (w j) ᵥ* H = 0 := by
      funext k
      have := congrArg (fun f => f (Pi.single k 1)) hzero
      simp only [LinearMap.zero_apply] at this
      rw [hBapp] at this
      simpa [vecMul, dotProduct, Pi.single_apply] using this
    have hmul : H *ᵥ (w j) = 0 := by
      have h1 : Hᵀ *ᵥ (w j) = (w j) ᵥ* H := Matrix.mulVec_transpose H (w j)
      rw [hs] at h1
      rw [h1, hvec]
    exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w j, w.ne_zero j, hmul⟩)
  choose s hs2 using fun j => IsAlgClosed.exists_pow_nat_eq (B (w j) (w j)) two_pos
  have hs0 : ∀ j, s j ≠ 0 := by
    intro j h; have := hs2 j; rw [h] at this; simp at this; exact hnz j this.symm
  let R : Matrix m m ℂ := Matrix.of fun i j => w j i * (s j)⁻¹
  refine ⟨R, ?_⟩
  have key : ∀ i j, (Rᵀ * H * R) i j = (s i)⁻¹ * (s j)⁻¹ * B (w i) (w j) := by
    intro i j
    rw [hBapp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  ext i j
  rw [key]
  by_cases hij : i = j
  · subst hij
    rw [← hs2 i, Matrix.one_apply_eq]
    field_simp [hs0 i]
  · rw [hw i j hij, Matrix.one_apply_ne hij]; ring

lemma sum_dite_sub {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (g : {k // p k} → ℂ) :
    (∑ k, if h : p k then g ⟨k, h⟩ else 0) = ∑ x : {k // p k}, g x := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h2 : (∑ x : {k // ¬ p k}, (if h : p x.1 then g ⟨x.1, h⟩ else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [dif_neg x.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dif_pos x.2]

lemma exists_block_congr_one {n : ℕ} (d : Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ)
    (hs : Gᵀ = G) (hdet : G.det ≠ 0) (hblk : ∀ i j, d i ≠ d j → G i j = 0) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, Rᵀ * G * R = 1 ∧ ∀ i j, d i ≠ d j → R i j = 0 := by
  classical
  have hblock : ∀ c : ℂ, ∃ Rc : Matrix {i // d i = c} {i // d i = c} ℂ,
      Rcᵀ * (G.submatrix Subtype.val Subtype.val) * Rc = 1 := by
    intro c
    apply exists_congr_one
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
      have := congrFun (congrFun hs i.1) j.1
      rw [Matrix.transpose_apply] at this
      exact this
    · intro h0
      obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      let y : Fin n → ℂ := fun k => if h : d k = c then x ⟨k, h⟩ else 0
      have hy : G *ᵥ y = 0 := by
        funext k
        simp only [Matrix.mulVec, dotProduct, y, Pi.zero_apply]
        have e1 : (∑ l, G k l * (if h : d l = c then x ⟨l, h⟩ else 0))
            = ∑ l, (if h : d l = c then G k l * x ⟨l, h⟩ else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp
        rw [e1, sum_dite_sub (fun l => d l = c) (fun l => G k l.1 * x l)]
        by_cases hk : d k = c
        · have := congrFun hx ⟨k, hk⟩
          simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
        · apply Finset.sum_eq_zero
          intro l _
          rw [hblk k l.1 (by rw [l.2]; exact hk), zero_mul]
      have hy0 : y ≠ 0 := by
        intro h
        apply hx0
        funext l
        have := congrFun h l.1
        simp only [y, dif_pos l.2, Pi.zero_apply] at this
        simpa using this
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy0, hy⟩)
  choose Rb hRb using hblock
  let R : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => if h : d i = d j then Rb (d j) ⟨i, h⟩ ⟨j, rfl⟩ else 0
  have hcol : ∀ (c : ℂ) (i : Fin n) (hi : d i = c) (k : Fin n),
      R k i = if h : d k = c then Rb c ⟨k, h⟩ ⟨i, hi⟩ else 0 := by
    intro c i hi k
    subst hi
    rfl
  refine ⟨R, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hij : d i = d j
    · obtain ⟨c, hi, hj⟩ : ∃ c, d i = c ∧ d j = c := ⟨d j, hij, rfl⟩
      have inner : ∀ l, (∑ k, R k i * G k l)
          = ∑ x : {k // d k = c}, Rb c x ⟨i, hi⟩ * G x.1 l := by
        intro l
        rw [← sum_dite_sub (fun k => d k = c) (fun x => Rb c x ⟨i, hi⟩ * G x.1 l)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hcol c i hi k]
        split_ifs <;> simp
      have outer : (∑ l, (∑ k, R k i * G k l) * R l j)
          = ∑ y : {k // d k = c}, (∑ x : {k // d k = c}, Rb c x ⟨i, hi⟩ * G x.1 y.1) *
              Rb c y ⟨j, hj⟩ := by
        rw [← sum_dite_sub (fun l => d l = c)
          (fun y => (∑ x : {k // d k = c}, Rb c x ⟨i, hi⟩ * G x.1 y.1) * Rb c y ⟨j, hj⟩)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner l, hcol c j hj l]
        split_ifs <;> simp
      rw [outer]
      have := congrFun (congrFun (hRb c) ⟨i, hi⟩) ⟨j, hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply] at this
      rw [this]
      by_cases hij' : i = j
      · subst hij'; simp
      · rw [Matrix.one_apply_ne hij', Matrix.one_apply_ne]
        intro h; exact hij' (congrArg Subtype.val h)
    · have hne : i ≠ j := fun h => hij (h ▸ rfl)
      rw [Matrix.one_apply_ne hne]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : d l = d j
      · rw [Finset.sum_eq_zero, zero_mul]
        intro k _
        by_cases hk : d k = d i
        · rw [hblk k l (by rw [hk, hl]; exact hij), mul_zero]
        · simp [R, hk]
      · simp [R, hl]
  · intro i j hij
    simp [R, hij]

theorem part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n) (h : AdmitsOrthSchur A) :
    ∃ v : Fin n → ℂ, v ⬝ᵥ v = 1 ∧ ∃ μ : ℂ, A *ᵥ v = μ • v := by
  obtain ⟨Q, U, hQ, hU, hA⟩ := h
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨fun k => Q k i0, ?_, U i0 i0, ?_⟩
  · have := congrFun (congrFun hQ' i0) i0
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using this
  · have hAQ : A * Q = Q * U := by
      rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
    funext k
    have := congrFun (congrFun hAQ k) i0
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [this, Finset.sum_eq_single i0]
    · ring
    · intro l _ hl
      have hlt : i0 < l := by
        rw [Fin.lt_def]
        have : l.val ≠ 0 := fun h => hl (Fin.ext h)
        simp only [i0]
        omega
      rw [hU l i0 hlt, mul_zero]
    · simp

theorem part2a (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hsym : A.transpose = A)
    (h : AdmitsOrthSchur A) : Diagonalizable A := by
  obtain ⟨Q, U, hQ, hU, hA⟩ := h
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  have hUeq : Q.transpose * A * Q = U := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.one_mul, Matrix.mul_assoc, hQ',
      Matrix.mul_one]
  have hUs : U.transpose = U := by
    rw [← hUeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
      Matrix.mul_assoc]
  have hdiag : U = Matrix.diagonal (fun i => U i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      rcases lt_or_gt_of_ne hij with h | h
      · have := congrFun (congrFun hUs j) i
        rw [Matrix.transpose_apply] at this
        rw [this]; exact hU j i h
      · exact hU i j h
  refine ⟨Q, ?_, fun i => U i i, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det Q).mpr (Matrix.isUnit_det_of_left_inverse hQ')
  · rw [Matrix.inv_eq_left_inv hQ', ← hdiag]; exact hA

theorem part2b (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hsym : A.transpose = A)
    (h : Diagonalizable A) : AdmitsOrthSchur A := by
  obtain ⟨P, hP, d, hA⟩ := h
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPd
  have hAP : A * P = P * Matrix.diagonal d := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hPinv, Matrix.mul_one]
  set G := P.transpose * P with hG
  have hGs : G.transpose = G := by
    rw [hG, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGdet : G.det ≠ 0 := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hPd.ne_zero hPd.ne_zero
  have hGD : G * Matrix.diagonal d = Matrix.diagonal d * G := by
    have e1 : P.transpose * A * P = G * Matrix.diagonal d := by
      rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc]
    have e2 : (P.transpose * A * P).transpose = P.transpose * A * P := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym,
        Matrix.mul_assoc]
    rw [e1, Matrix.transpose_mul, Matrix.diagonal_transpose, hGs] at e2
    exact e2.symm
  have hblk : ∀ i j, d i ≠ d j → G i j = 0 := by
    intro i j hij
    have := congrFun (congrFun hGD i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    have h2 : (d j - d i) * G i j = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hij
    · exact h
  obtain ⟨R, hR, hRblk⟩ := exists_block_congr_one d G hGs hGdet hblk
  have hRD : R * Matrix.diagonal d = Matrix.diagonal d * R := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij]; ring
    · rw [hRblk i j hij]; ring
  set Q := P * R with hQdef
  have hQ' : Q.transpose * Q = 1 := by
    rw [hQdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, ← hG,
      ← Matrix.mul_assoc]
    exact hR
  have hQ : Q * Q.transpose = 1 := mul_eq_one_comm.1 hQ'
  have hAQ : A * Q = Q * Matrix.diagonal d := by
    rw [hQdef, ← Matrix.mul_assoc, hAP, Matrix.mul_assoc, ← hRD, ← Matrix.mul_assoc]
  refine ⟨Q, Matrix.diagonal d, hQ, ?_, ?_⟩
  · intro i j hji
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hji)
  · calc A = A * (Q * Q.transpose) := by rw [hQ, Matrix.mul_one]
      _ = Q * Matrix.diagonal d * Q.transpose := by rw [← Matrix.mul_assoc, hAQ]

theorem part3 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    AdmitsOrthSchur A ↔ ∃ v : Fin 2 → ℂ, v ⬝ᵥ v ≠ 0 ∧ ∃ μ : ℂ, A *ᵥ v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv, μ, hμ⟩ := part1 2 A (by norm_num) h
    exact ⟨v, by rw [hv]; exact one_ne_zero, μ, hμ⟩
  · rintro ⟨v, hvv, μ, hv⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v ⬝ᵥ v) two_pos
    have hs0 : s ≠ 0 := by
      intro h0; apply hvv; rw [← hs, h0]; ring
    have hsq : v 0 * v 0 + v 1 * v 1 = s ^ 2 := by
      rw [hs]; simp [dotProduct, Fin.sum_univ_two]
    have hv0 := congrFun hv 0
    have hv1 := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv0 hv1
    obtain ⟨u0, hu0⟩ : ∃ x : ℂ, x = v 0 / s := ⟨_, rfl⟩
    obtain ⟨u1, hu1⟩ : ∃ x : ℂ, x = v 1 / s := ⟨_, rfl⟩
    have huu : u0 * u0 + u1 * u1 = 1 := by
      rw [hu0, hu1]; field_simp; linear_combination hsq
    have he0 : A 0 0 * u0 + A 0 1 * u1 = μ * u0 := by
      rw [hu0, hu1]; field_simp; linear_combination hv0
    have he1 : A 1 0 * u0 + A 1 1 * u1 = μ * u1 := by
      rw [hu0, hu1]; field_simp; linear_combination hv1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![u0, -u1; u1, u0]
    have hQ : Q * Q.transpose = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination huu | ring1
    refine ⟨Q, Q.transpose * A * Q, hQ, ?_, ?_⟩
    · intro i j hji
      fin_cases i <;> fin_cases j
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (-u1) * he0 + u0 * he1
      · exact absurd hji (lt_irrefl _)
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hQ,
        Matrix.mul_one]

end OMA.P_mo_377575_c2

open OMA.P_mo_377575_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_377575_c2.main :=
  ⟨part1, fun n A hs => ⟨part2a n A hs, part2b n A hs⟩, part3⟩
