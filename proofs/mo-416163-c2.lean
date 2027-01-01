import OMAStatements.S_mo_416163_c2
import Mathlib

namespace TriInv
open OMA.S_mo_416163_c2 Matrix

variable {K : Type} [Field K]

/-- a short-rank matrix can be rescaled by a matrix of determinant one -/
lemma scale {n : ℕ} {J : Type} [Fintype J] (hJ : Fintype.card J < n) (A : Matrix (Fin n) J K)
    {t : K} (ht : t ≠ 0) : ∃ g : Matrix (Fin n) (Fin n) K, g.det = 1 ∧ g * A = t • A := by
  have hk : LinearMap.ker A.vecMulLinear ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hJ)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
  have hv' : v ᵥ* A = 0 := hv
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  have hi' : v i ≠ 0 := hi
  let u : Fin n → K := Pi.single i ((v i)⁻¹ * (t⁻¹ ^ n - 1))
  have hu : v ⬝ᵥ u = t⁻¹ ^ n - 1 := by
    simp only [u, dotProduct_single]
    rw [← mul_assoc, mul_inv_cancel₀ hi', one_mul]
  refine ⟨t • (1 + vecMulVec u v), ?_, ?_⟩
  · rw [det_smul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, hu, Fintype.card_fin, add_sub_cancel, ← mul_pow,
      mul_inv_cancel₀ ht, one_pow]
  · rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, hv']
    have h0 : vecMulVec u (0 : J → K) = 0 := by ext; simp [vecMulVec_apply]
    rw [h0, add_zero]

lemma eval_line {σ : Type} (T : σ → K) (t : K) (P : MvPolynomial σ K) :
    (MvPolynomial.aeval (fun q => Polynomial.C (T q) * Polynomial.X) P : Polynomial K).eval t =
      MvPolynomial.eval (t • T) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (T i) t]

lemma slot1 [Infinite K] {a b c : ℕ} (H : HasInvariant K a b c) : a ≤ b * c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP, hne⟩ := H
  apply hne (MvPolynomial.eval 0 P)
  apply MvPolynomial.funext
  intro T
  rw [MvPolynomial.eval_C]
  let A : Matrix (Fin a) (Fin b × Fin c) K := fun i q => T (i, q)
  have h1 : ∀ t : K, t ≠ 0 → MvPolynomial.eval (t • T) P = MvPolynomial.eval T P := by
    intro t ht
    obtain ⟨g, hg, hgA⟩ := scale (by simpa using hlt) A ht
    rw [← hP g 1 1 hg det_one det_one T]
    congr 2
    funext q
    obtain ⟨i, j, k⟩ := q
    have : ∑ x, g i x * T (x, j, k) = t * T (i, j, k) := by
      have h := congrFun (congrFun hgA i) (j, k)
      rwa [mul_apply] at h
    simp only [act, Fintype.sum_prod_type, one_apply, Pi.smul_apply, smul_eq_mul, ← this]
    simp
  let p : Polynomial K := MvPolynomial.aeval (fun q => Polynomial.C (T q) * Polynomial.X) P
  have hp : ∀ t : K, p.eval t = MvPolynomial.eval (t • T) P := by
    intro t
    exact eval_line T t P
  have hpc : p = Polynomial.C (MvPolynomial.eval T P) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Finite.infinite_compl (Set.finite_singleton (0 : K))).mono ?_
    intro t ht
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    rw [hp, h1 t ht]
  have h0 := hp 0
  rw [hpc, Polynomial.eval_C, zero_smul] at h0
  exact h0

/-- transport of invariants along a permutation of the three factors -/
lemma transport {a b c a' b' c' : ℕ} (e : (Fin a × Fin b × Fin c) ≃ (Fin a' × Fin b' × Fin c'))
    (he : ∀ (g : Matrix (Fin a') (Fin a') K) (h : Matrix (Fin b') (Fin b') K)
      (l : Matrix (Fin c') (Fin c') K), g.det = 1 → h.det = 1 → l.det = 1 →
      ∃ (g' : Matrix (Fin a) (Fin a) K) (h' : Matrix (Fin b) (Fin b) K)
        (l' : Matrix (Fin c) (Fin c) K), g'.det = 1 ∧ h'.det = 1 ∧ l'.det = 1 ∧
        ∀ p q, g (e q).1 (e p).1 * h (e q).2.1 (e p).2.1 * l (e q).2.2 (e p).2.2 =
          g' q.1 p.1 * h' q.2.1 p.2.1 * l' q.2.2 p.2.2)
    (H : HasInvariant K a b c) : HasInvariant K a' b' c' := by
  obtain ⟨P, hP, hne⟩ := H
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro g h l hg hh hl T
    obtain ⟨g', h', l', hg', hh', hl', hq⟩ := he g h l hg hh hl
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, ← hP g' h' l' hg' hh' hl' (T ∘ e)]
    congr 2
    funext q
    simp only [act, Function.comp]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun p _ => by rw [hq]
  · intro z hz
    apply hne z
    apply MvPolynomial.rename_injective e e.injective
    rw [hz, MvPolynomial.rename_C]

lemma swap12 {a b c : ℕ} (H : HasInvariant K a b c) : HasInvariant K b a c :=
  transport ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
    (fun g h l hg hh hl => ⟨h, g, l, hh, hg, hl, fun p q => by simp only [Equiv.coe_fn_mk]; ring⟩) H

lemma swap13 {a b c : ℕ} (H : HasInvariant K a b c) : HasInvariant K c b a :=
  transport ⟨fun p => (p.2.2, p.2.1, p.1), fun p => (p.2.2, p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩
    (fun g h l hg hh hl => ⟨l, h, g, hl, hh, hg, fun p q => by simp only [Equiv.coe_fn_mk]; ring⟩) H

open Kronecker in
lemma boundary {b c : ℕ} (hb : 0 < b) (hc : 0 < c) : HasInvariant K (b * c) b c := by
  let e : Fin b × Fin c ≃ Fin (b * c) := finProdFinEquiv
  let M : Tensor K (b * c) b c → Matrix (Fin b × Fin c) (Fin b × Fin c) K := fun T r q => T (e r, q)
  let X : Matrix (Fin b × Fin c) (Fin b × Fin c) (MvPolynomial (Fin (b * c) × Fin b × Fin c) K) :=
    fun r q => MvPolynomial.X (e r, q)
  have hX : ∀ T, MvPolynomial.eval T X.det = (M T).det := by
    intro T
    rw [RingHom.map_det]
    congr 1
    ext r q
    exact MvPolynomial.eval_X _
  refine ⟨X.det, ?_, ?_⟩
  · intro g h l hg hh hl T
    rw [hX, hX]
    have : M (act g h l T) = g.submatrix e e * M T * (h ⊗ₖ l)ᵀ := by
      ext r q
      rw [mul_apply]
      simp only [M, act]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : (g.submatrix e e * M T) r p = ∑ i, g (e r) (e i) * T (e i, p) := by
        rw [mul_apply]; rfl
      have h2 : (h ⊗ₖ l)ᵀ p q = h q.1 p.1 * l q.2 p.2 := rfl
      have h3 : (∑ i, g (e r) (e i) * T (e i, p)) * (h q.1 p.1 * l q.2 p.2)
          = ∑ i, g (e r) (e i) * h q.1 p.1 * l q.2 p.2 * T (e i, p) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [← e.sum_comp]
      exact ((congrArg₂ (· * ·) h1 h2).trans h3).symm
    rw [this, det_mul, det_mul, det_transpose, det_kronecker, det_submatrix_equiv_self, hg, hh, hl]
    simp
  · intro z hz
    have : Nonempty (Fin b × Fin c) := ⟨(⟨0, hb⟩, ⟨0, hc⟩)⟩
    have h0 := hX 0
    have h1 := hX fun p => if e.symm p.1 = p.2 then 1 else 0
    have e0 : M 0 = 0 := rfl
    have e1 : M (fun p => if e.symm p.1 = p.2 then 1 else 0) = 1 := by
      ext r q
      simp [M, one_apply]
    rw [e0, det_zero, hz, MvPolynomial.eval_C] at h0
    rw [e1, det_one, hz, MvPolynomial.eval_C] at h1
    exact zero_ne_one (h0.symm.trans h1)

end TriInv

theorem OMA.solution : type_of% @OMA.S_mo_416163_c2.main := by
  intro K _ _ a b c
  refine ⟨fun H => ⟨TriInv.slot1 H, TriInv.slot1 (TriInv.swap12 H), ?_⟩, ?_⟩
  · rw [mul_comm]; exact TriInv.slot1 (TriInv.swap13 H)
  · rintro ha hb hc (rfl | rfl | rfl)
    · exact TriInv.boundary hb hc
    · exact TriInv.swap12 (TriInv.boundary ha hc)
    · rw [mul_comm] 
      exact TriInv.swap13 (TriInv.boundary hb ha)
