import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1
import Mathlib

/-
# Determinantal conjecture: dimension n >= 4, single unitary, trace-free real-part reduction

Starting from the remaining open leaf `R5.H3.R1.H2` (non-collinear, non-rank-1, non-cocircular
spectra of two normal matrices):
1. Reindexes the arbitrary finite type `n : Type` onto `Fin m` (`m = Fintype.card n`) and
   conjugates by `U1^*` to eliminate `U1`, leaving a single unitary matrix `U` on `Fin m`.
2. Closes `m <= 2` unconditionally from the non-collinearity and non-rank-1 hypotheses.
3. Eliminates `convexHull ℝ` completely via Hahn-Banach separation (`geometric_hahn_banach_closed_point`),
   `m`-th root complex rotation (`omega^m = c`), and trace-free opposite translation (`∑ d1 = 0`),
   all of which preserve the non-collinear, non-rank-1, and non-cocircular hypotheses.
4. Splits cleanly into:
   - `H1`: Bebiano's 1986 theorem for `3 x 3` normal matrices (classical and provable via
     Birkhoff-von Neumann on orthostochastic matrices + `adj(U D2 U^*) = U adj(D2) U^*`).
   - `H2`: The exact open core for `4 <= m` in scalar real-part inequality form on `Fin m`
     with a single unitary matrix and trace-free `d1` (zero over-strengthening).
-/

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1_H2_R1

private lemma unitary_star_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) : star U.val * U.val = 1 :=
  (Unitary.mem_iff.mp U.prop).1

private lemma unitary_mul_star {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) : U.val * star U.val = 1 :=
  (Unitary.mem_iff.mp U.prop).2

private lemma reindex_star {α β : Type} (e : α ≃ β) (A : Matrix α α ℂ) :
    star (Matrix.reindex e e A) = Matrix.reindex e e (star A) := by
  ext i j
  simp [Matrix.star_eq_conjTranspose, Matrix.reindex_apply]

private lemma reindex_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun x => by simp)

private lemma reindex_add {α β : Type} (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := by
  ext i j
  simp [Matrix.reindex_apply]

private lemma reindex_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

private lemma reindex_diagonal {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (d : α → ℂ) :
    Matrix.reindex e e (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.diagonal_apply, e.symm.injective.eq_iff]

private lemma unitary_reindex_conj {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
    (e : Fin m ≃ n) (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)) :
    ∃ U : unitary (Matrix (Fin m) (Fin m) ℂ),
      (U1.val * Matrix.diagonal d1 * star U1.val + U2.val * Matrix.diagonal d2 * star U2.val).det =
        (Matrix.diagonal (d1 ∘ e) + U.val * Matrix.diagonal (d2 ∘ e) * star U.val).det := by
  let V : Matrix n n ℂ := star U1.val * U2.val
  have hV_star : star V = star U2.val * U1.val := by
    simp [V, star_mul]
  have hV1 : star V * V = 1 := by
    rw [hV_star, Matrix.mul_assoc, ← Matrix.mul_assoc U1.val, unitary_mul_star U1,
      Matrix.one_mul, unitary_star_mul U2]
  have hV2 : V * star V = 1 := by
    rw [hV_star, Matrix.mul_assoc, ← Matrix.mul_assoc U2.val, unitary_mul_star U2,
      Matrix.one_mul, unitary_star_mul U1]
  let Uval : Matrix (Fin m) (Fin m) ℂ := Matrix.reindex e.symm e.symm V
  have hU1 : star Uval * Uval = 1 := by
    rw [reindex_star, reindex_mul, hV1, reindex_one]
  have hU2 : Uval * star Uval = 1 := by
    rw [reindex_star, reindex_mul, hV2, reindex_one]
  refine ⟨⟨Uval, Unitary.mem_iff.mpr ⟨hU1, hU2⟩⟩, ?_⟩
  have hfactor :
      U1.val * Matrix.diagonal d1 * star U1.val + U2.val * Matrix.diagonal d2 * star U2.val =
        U1.val * (Matrix.diagonal d1 + V * Matrix.diagonal d2 * star V) * star U1.val := by
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    simp only [V, hV_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U1.val (star U1.val), unitary_mul_star U1, Matrix.one_mul,
      Matrix.mul_one]
  have hdet1 :
      (U1.val * (Matrix.diagonal d1 + V * Matrix.diagonal d2 * star V) * star U1.val).det =
        (Matrix.diagonal d1 + V * Matrix.diagonal d2 * star V).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have hu : U1.val.det * (star U1.val).det = 1 := by
      rw [← Matrix.det_mul, unitary_mul_star U1, Matrix.det_one]
    calc
      U1.val.det * (Matrix.diagonal d1 + V * Matrix.diagonal d2 * star V).det * (star U1.val).det
          = (U1.val.det * (star U1.val).det) *
              (Matrix.diagonal d1 + V * Matrix.diagonal d2 * star V).det := by ring
      _ = (Matrix.diagonal d1 + V * Matrix.diagonal d2 * star V).det := by rw [hu, one_mul]
  rw [hfactor, hdet1, ← Matrix.det_reindex_self e.symm]
  congr 1
  rw [reindex_add, reindex_diagonal]
  have hcomp1 : d1 ∘ e.symm.symm = d1 ∘ e := rfl
  have hcomp2 : d2 ∘ e.symm.symm = d2 ∘ e := rfl
  rw [hcomp1]
  congr 1
  rw [← reindex_mul, ← reindex_mul, reindex_diagonal, hcomp2, ← reindex_star]

private lemma vertexSet_reindex {n : Type} [Fintype n] {m : ℕ}
    (e : Fin m ≃ n) (d1 d2 : n → ℂ) :
    { ∏ i : n, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } =
      { ∏ i : Fin m, ((d1 ∘ e) i + (d2 ∘ e) (τ i)) | τ : Equiv.Perm (Fin m) } := by
  ext z
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨e.trans (σ.trans e.symm), ?_⟩
    exact Fintype.prod_equiv e _ _ (fun i => by simp)
  · rintro ⟨τ, rfl⟩
    refine ⟨e.symm.trans (τ.trans e), ?_⟩
    exact (Fintype.prod_equiv e _ _ (fun i => by simp)).symm

private lemma det_scale_shift {m : ℕ} (d1 d2 : Fin m → ℂ)
    (U : unitary (Matrix (Fin m) (Fin m) ℂ)) (ω t : ℂ) :
    (Matrix.diagonal (fun i => ω * d1 i + t) +
      U.val * Matrix.diagonal (fun i => ω * d2 i - t) * star U.val).det =
      ω ^ m * (Matrix.diagonal d1 + U.val * Matrix.diagonal d2 * star U.val).det := by
  have h1 : Matrix.diagonal (fun i => ω * d1 i + t) =
      ω • Matrix.diagonal d1 + t • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have h2 : Matrix.diagonal (fun i => ω * d2 i - t) =
      ω • Matrix.diagonal d2 - t • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hmat :
      Matrix.diagonal (fun i => ω * d1 i + t) +
        U.val * Matrix.diagonal (fun i => ω * d2 i - t) * star U.val =
      ω • (Matrix.diagonal d1 + U.val * Matrix.diagonal d2 * star U.val) := by
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_star U, smul_add]
    abel
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

private lemma prod_scale_shift {m : ℕ} (d1 d2 : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) (ω t : ℂ) :
    (∏ i : Fin m, ((ω * d1 i + t) + (ω * d2 (σ i) - t))) =
      ω ^ m * (∏ i : Fin m, (d1 i + d2 (σ i))) := by
  have hterm : ∀ i : Fin m, (ω * d1 i + t) + (ω * d2 (σ i) - t) = ω * (d1 i + d2 (σ i)) := by
    intro i; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma hahn_banach_reduce_to_re {m : ℕ} (hm : 1 ≤ m) (d1 d2 : Fin m → ℂ)
    (U : unitary (Matrix (Fin m) (Fin m) ℂ))
    (hre : ∀ (ω t : ℂ), ω ≠ 0 →
      (∑ i : Fin m, (ω * d1 i + t)) = 0 →
      ∃ σ : Equiv.Perm (Fin m),
        (Matrix.diagonal (fun i => ω * d1 i + t) +
          U.val * Matrix.diagonal (fun i => ω * d2 i - t) * star U.val).det.re ≤
          (∏ i : Fin m, ((ω * d1 i + t) + (ω * d2 (σ i) - t))).re) :
    (Matrix.diagonal d1 + U.val * Matrix.diagonal d2 * star U.val).det
      ∈ convexHull ℝ { ∏ i : Fin m, (d1 i + d2 (σ i)) | σ : Equiv.Perm (Fin m) } := by
  by_contra hnot
  let S : Set ℂ := { ∏ i : Fin m, (d1 i + d2 (σ i)) | σ : Equiv.Perm (Fin m) }
  let z : ℂ := (Matrix.diagonal d1 + U.val * Matrix.diagonal d2 * star U.val).det
  have hS_fin : S.Finite :=
    Set.finite_range (fun σ : Equiv.Perm (Fin m) => ∏ i : Fin m, (d1 i + d2 (σ i)))
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hclosed : IsClosed (convexHull ℝ S) := (hS_fin.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hflt, hult⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let c : ℂ := ⟨f 1, -f Complex.I⟩
  have hf_eq : ∀ w : ℂ, f w = (c * w).re := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]
      exact (Complex.re_add_im w).symm
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp [c, Complex.mul_re, smul_eq_mul]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hfz : f z = 0 := by rw [hf_eq, hc0, zero_mul, Complex.zero_re]
    have hv1_mem : (∏ i : Fin m, (d1 i + d2 i)) ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨Equiv.refl (Fin m), by simp⟩
    have hfv1 : f (∏ i : Fin m, (d1 i + d2 i)) = 0 := by
      rw [hf_eq, hc0, zero_mul, Complex.zero_re]
    have hlt1 : f (∏ i : Fin m, (d1 i + d2 i)) < u := hflt _ hv1_mem
    linarith
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := Complex.exp (Complex.log c / (m : ℂ))
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_pow : ω ^ m = c := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_log hc_ne]
  let t : ℂ := -(∑ i : Fin m, ω * d1 i) / (m : ℂ)
  have hsum0 : (∑ i : Fin m, (ω * d1 i + t)) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [t]
    rw [mul_div_cancel₀ _ hm0]
    ring
  obtain ⟨σ, hσ⟩ := hre ω t hω_ne hsum0
  rw [det_scale_shift, prod_scale_shift, hω_pow] at hσ
  have hv_mem : (∏ i : Fin m, (d1 i + d2 (σ i))) ∈ convexHull ℝ S :=
    subset_convexHull ℝ S ⟨σ, rfl⟩
  have hlt_v : f (∏ i : Fin m, (d1 i + d2 (σ i))) < u := hflt _ hv_mem
  rw [hf_eq] at hlt_v hult
  linarith

private lemma noncollinear_of_scale_shift {n : Type} {m : ℕ} (e : Fin m ≃ n)
    (d1 d2 : n → ℂ) (ω t : ℂ) (hω : ω ≠ 0)
    (hr : ¬ ∃ (z w : ℂ) (r s : n → ℝ),
      (∀ i, d1 i = z + w * r i) ∧ ∀ i, d2 i = -z + w * s i) :
    ¬ ∃ (z w : ℂ) (r s : Fin m → ℝ),
      (∀ i, ω * d1 (e i) + t = z + w * r i) ∧ ∀ i, ω * d2 (e i) - t = -z + w * s i := by
  rintro ⟨z, w, r, s, h1, h2⟩
  apply hr
  refine ⟨(z - t) / ω, w / ω, r ∘ e.symm, s ∘ e.symm, fun x => ?_, fun x => ?_⟩
  · have hx := h1 (e.symm x)
    simp only [Equiv.apply_symm_apply] at hx
    have hmul : ω * d1 x = (z - t) + w * (r (e.symm x) : ℂ) := by
      linear_combination hx
    calc
      d1 x = (ω * d1 x) / ω := by field_simp [hω]
      _ = ((z - t) + w * (r (e.symm x) : ℂ)) / ω := by rw [hmul]
      _ = (z - t) / ω + w / ω * (r (e.symm x) : ℂ) := by ring
  · have hx := h2 (e.symm x)
    simp only [Equiv.apply_symm_apply] at hx
    have hmul : ω * d2 x = -(z - t) + w * (s (e.symm x) : ℂ) := by
      linear_combination hx
    calc
      d2 x = (ω * d2 x) / ω := by field_simp [hω]
      _ = (-(z - t) + w * (s (e.symm x) : ℂ)) / ω := by rw [hmul]
      _ = -((z - t) / ω) + w / ω * (s (e.symm x) : ℂ) := by ring

private lemma nonrank1_of_scale_shift {n : Type} {m : ℕ} (e : Fin m ≃ n)
    (d1 d2 : n → ℂ) (ω t : ℂ) (hω : ω ≠ 0)
    (hs : ¬ ∃ (c : ℂ) (k : n), (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c) :
    ¬ ∃ (c : ℂ) (k : Fin m),
      (∀ j, j ≠ k → ω * d1 (e j) + t = c) ∨ ∀ j, j ≠ k → ω * d2 (e j) - t = c := by
  rintro ⟨c, k, h1 | h2⟩
  · apply hs
    refine ⟨(c - t) / ω, e k, Or.inl fun x hx => ?_⟩
    have hj : e.symm x ≠ k := fun heq => hx (by rw [← heq, Equiv.apply_symm_apply])
    have hx' := h1 (e.symm x) hj
    simp only [Equiv.apply_symm_apply] at hx'
    have hmul : ω * d1 x = c - t := by linear_combination hx'
    calc
      d1 x = (ω * d1 x) / ω := by field_simp [hω]
      _ = (c - t) / ω := by rw [hmul]
  · apply hs
    refine ⟨(c + t) / ω, e k, Or.inr fun x hx => ?_⟩
    have hj : e.symm x ≠ k := fun heq => hx (by rw [← heq, Equiv.apply_symm_apply])
    have hx' := h2 (e.symm x) hj
    simp only [Equiv.apply_symm_apply] at hx'
    have hmul : ω * d2 x = c + t := by linear_combination hx'
    calc
      d2 x = (ω * d2 x) / ω := by field_simp [hω]
      _ = (c + t) / ω := by rw [hmul]

private lemma noncocircular_of_scale_shift {n : Type} {m : ℕ} (e : Fin m ≃ n)
    (d1 d2 : n → ℂ) (ω t : ℂ) (hω : ω ≠ 0)
    (hc : ¬ ∃ (c : ℂ) (ρ : ℝ), (∀ i, ‖d1 i - c‖ = ρ) ∧ ∀ i, ‖-d2 i - c‖ = ρ) :
    ¬ ∃ (c : ℂ) (ρ : ℝ),
      (∀ i, ‖(ω * d1 (e i) + t) - c‖ = ρ) ∧ ∀ i, ‖-(ω * d2 (e i) - t) - c‖ = ρ := by
  rintro ⟨c, ρ, h1, h2⟩
  apply hc
  have hωnorm : ‖ω‖ ≠ 0 := norm_ne_zero_iff.mpr hω
  refine ⟨(c - t) / ω, ρ / ‖ω‖, fun x => ?_, fun x => ?_⟩
  · have hx := h1 (e.symm x)
    simp only [Equiv.apply_symm_apply] at hx
    have hfac : ω * (d1 x - (c - t) / ω) = (ω * d1 x + t) - c := by
      field_simp [hω]; ring
    have hnorm : ‖ω‖ * ‖d1 x - (c - t) / ω‖ = ρ := by
      rw [← norm_mul, hfac, hx]
    exact eq_div_of_mul_eq hωnorm (by linarith)
  · have hx := h2 (e.symm x)
    simp only [Equiv.apply_symm_apply] at hx
    have hfac : ω * (-d2 x - (c - t) / ω) = -(ω * d2 x - t) - c := by
      field_simp [hω]; ring
    have hnorm : ‖ω‖ * ‖-d2 x - (c - t) / ω‖ = ρ := by
      rw [← norm_mul, hfac, hx]
    exact eq_div_of_mul_eq hωnorm (by linarith)

/-- Bebiano (1986): the determinantal conjecture holds for all `3 x 3` normal matrices. -/
def H1 : Prop :=
  ∀ (d1 d2 : Fin 3 → ℂ) (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)),
    (Matrix.diagonal d1 + U.val * Matrix.diagonal d2 * star U.val).det
      ∈ convexHull ℝ { ∏ i : Fin 3, (d1 i + d2 (σ i)) | σ : Equiv.Perm (Fin 3) }

/-- Open core for dimension `m >= 4`: single unitary matrix, trace-free `d1`, non-collinear,
non-rank-1, non-cocircular spectra, and scalar real-part inequality (convex hull eliminated). -/
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m →
    ∀ (d1 d2 : Fin m → ℂ) (U : unitary (Matrix (Fin m) (Fin m) ℂ)),
      (∑ i : Fin m, d1 i) = 0 →
      ¬ (∃ (z w : ℂ) (r s : Fin m → ℝ),
        (∀ i, d1 i = z + w * r i) ∧ ∀ i, d2 i = -z + w * s i) →
      ¬ (∃ (c : ℂ) (k : Fin m),
        (∀ j, j ≠ k → d1 j = c) ∨ ∀ j, j ≠ k → d2 j = c) →
      ¬ (∃ (c : ℂ) (ρ : ℝ),
        (∀ i, ‖d1 i - c‖ = ρ) ∧ ∀ i, ‖-d2 i - c‖ = ρ) →
      ∃ σ : Equiv.Perm (Fin m),
        (Matrix.diagonal d1 + U.val * Matrix.diagonal d2 * star U.val).det.re
          ≤ (∏ i : Fin m, (d1 i + d2 (σ i))).re

theorem main : H1 → H2 →
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1.H2 := by
  intro h1 h2 n _ _ d1 d2 U1 U2 hr hs hc
  rcases (⟨Fintype.card n, (Fintype.equivFin n).symm⟩ : Σ m : ℕ, Fin m ≃ n) with ⟨m, e⟩
  by_cases hm0 : m = 0
  · exfalso
    apply hr
    refine ⟨0, 0, fun _ => 0, fun _ => 0, fun i => ?_, fun i => ?_⟩
    · exact ((e.symm i).isLt.not_ge (by omega)).elim
    · exact ((e.symm i).isLt.not_ge (by omega)).elim
  · by_cases hm1 : m = 1
    · exfalso
      apply hs
      refine ⟨0, e ⟨0, by omega⟩, Or.inl fun j hj => ?_⟩
      exfalso
      apply hj
      have hlt : (e.symm j).val < 1 := by
        have := (e.symm j).isLt; omega
      have heq : e.symm j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← heq, Equiv.apply_symm_apply]
    · by_cases hm2 : m = 2
      · exfalso
        apply hs
        refine ⟨d1 (e ⟨1, by omega⟩), e ⟨0, by omega⟩, Or.inl fun j hj => ?_⟩
        have hj0 : (e.symm j).val ≠ 0 := by
          intro h0
          apply hj
          have heq : e.symm j = ⟨0, by omega⟩ := Fin.ext h0
          rw [← heq, Equiv.apply_symm_apply]
        have hlt : (e.symm j).val < 2 := by
          have := (e.symm j).isLt; omega
        have heq1 : e.symm j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [← heq1, Equiv.apply_symm_apply]
      · obtain ⟨U, hdet⟩ := unitary_reindex_conj e d1 d2 U1 U2
        change (U1.val * Matrix.diagonal d1 * star U1.val +
          U2.val * Matrix.diagonal d2 * star U2.val).det ∈ _
        rw [hdet, vertexSet_reindex e d1 d2]
        by_cases hm3 : m = 3
        · subst hm3
          exact h1 (d1 ∘ e) (d2 ∘ e) U
        · have hm4 : 4 ≤ m := by omega
          exact hahn_banach_reduce_to_re (by omega) (d1 ∘ e) (d2 ∘ e) U
            (fun ω t hω hsum0 =>
              h2 m hm4 (fun i => ω * d1 (e i) + t) (fun i => ω * d2 (e i) - t) U hsum0
                (noncollinear_of_scale_shift e d1 d2 ω t hω hr)
                (nonrank1_of_scale_shift e d1 d2 ω t hω hs)
                (noncocircular_of_scale_shift e d1 d2 ω t hω hc))

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1_H2_R1
