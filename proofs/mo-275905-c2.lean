import OMAStatements.S_mo_275905_c2
import Mathlib

/-!
Proof of the corrected edition. Part 1: diagonal examples. Part 2: an entry is at most the
operator norm, and for a positive semidefinite matrix the operator norm is its largest
eigenvalue, whose k-th power is at most the trace of the k-th power. The lemma part_three (Frobenius norms)
proves the answer's inequality, which the theorem no longer claims; it is kept but unused.
-/

namespace OMA.P_mo_275905_c2

open Matrix Finset OMA.S_mo_275905_c2
open scoped ComplexOrder

section frob

open scoped Matrix.Norms.Frobenius

lemma trace_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (Mᴴ * M).trace.re = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, Complex.re_sum, conjTranspose_apply,
    RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma frob_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  rw [trace_re, frobenius_norm_def]
  have h0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [frob_sq, trace_re]
    calc ‖M i j‖ ^ 2 ≤ ∑ k, ‖M i k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖M i k‖ ^ 2) (fun k _ => by positivity)
            (mem_univ j)
      _ ≤ ∑ l, ∑ k, ‖M l k‖ ^ 2 :=
          Finset.single_le_sum (f := fun l => ∑ k, ‖M l k‖ ^ 2)
            (fun l _ => Finset.sum_nonneg fun k _ => by positivity) (mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h1

lemma pow_half {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ 2) ^ ((k : ℝ) / 2) = x ^ k := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  rw [show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]

lemma part_three (n : ℕ) (A B D : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin n) :
    ‖(D * A * D * A * D * A * B) i i‖ ≤
      (A ^ 2).trace.re ^ (3 / 2 : ℝ) * (B ^ 2).trace.re ^ (1 / 2 : ℝ) *
        (Dᴴ * D).trace.re ^ (3 / 2 : ℝ) := by
  have h := fun M N : Matrix (Fin n) (Fin n) ℂ => frobenius_norm_mul M N
  have hA2 : (A ^ 2).trace.re = ‖A‖ ^ 2 := by
    rw [frob_sq, hA.eq, sq]
  have hB2 : (B ^ 2).trace.re = ‖B‖ ^ 2 := by
    rw [frob_sq, hB.eq, sq]
  rw [hA2, hB2, ← frob_sq]
  rw [show (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / 2 by norm_num,
    show (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / 2 by norm_num,
    pow_half (norm_nonneg A), pow_half (norm_nonneg B), pow_half (norm_nonneg D)]
  calc ‖(D * A * D * A * D * A * B) i i‖ ≤ ‖D * A * D * A * D * A * B‖ := entry_le _ _ _
    _ ≤ ‖D * A * D * A * D * A‖ * ‖B‖ := h _ _
    _ ≤ ‖D * A * D * A * D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D * A * D * A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D * A * D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D * A‖ * ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ ≤ ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖D‖ * ‖A‖ * ‖B‖ := by gcongr; exact h _ _
    _ = ‖A‖ ^ 3 * ‖B‖ ^ 1 * ‖D‖ ^ 3 := by ring

end frob

section l2

open scoped Matrix.Norms.L2Operator MatrixOrder

lemma entry_le_op {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ‖M i i‖ ≤ ‖M‖ := by
  simpa using (PiLp.norm_apply_le _ i).trans (l2_opNorm_mulVec M (EuclideanSpace.single i 1))

lemma psd_pow {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (k : ℕ) : ‖A‖ ^ k ≤ ‖(A ^ k).trace‖ := by
  have hB := hA.pow k
  obtain ⟨m, hm⟩ := hB.1.spectrum_real_eq_range_eigenvalues ▸
    spectrum.pow_mem_pow A k (CStarAlgebra.norm_mem_spectrum_of_nonneg hA.nonneg)
  rw [← hm, hB.1.trace_eq_sum_eigenvalues]
  refine le_trans ?_ (Complex.re_le_norm _)
  simpa using single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (mem_univ m)

end l2

end OMA.P_mo_275905_c2

open Matrix OMA.S_mo_275905_c2 OMA.P_mo_275905_c2 in
open scoped ComplexOrder Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_275905_c2.main := by
  refine ⟨fun p q r C => ?_, fun n A B d hA hB hd i => ?_⟩
  · obtain ⟨u, hu⟩ := exists_gt (max C 1)
    obtain ⟨hC, h1⟩ := max_lt_iff.1 hu
    refine ⟨⟨dg ![1, 0, 0], dg ![1, 0, 0], ![u, -u, 1], ?_⟩,
      ⟨dg ![u, -u, 1], dg ![1, 0, 0], ![1, 0, 0], ?_⟩,
      ⟨dg ![1, 0, 0], dg ![u, -u, 1], ![1, 0, 0], ?_⟩⟩
    all_goals
      simp [Beats, dg, trace_diagonal, Fin.sum_univ_three, Fin.forall_fin_succ, IsHermitian,
        posSemidef_diagonal_iff, pow_succ, abs_of_pos (one_pos.trans h1)]
      linarith [le_self_pow₀ h1.le three_ne_zero]
  · have : Nonempty (Fin n) := ⟨i⟩
    have h := List.norm_prod_le [dg d, A, dg d, A, dg d, A, B]
    simp [← mul_assoc] at h
    have hD := psd_pow (dg d) (.diagonal fun j => by simpa using hd j) 3
    have hA3 := psd_pow A hA 3
    have hB1 := psd_pow B hB 1
    rw [pow_one, pow_one] at hB1
    refine (entry_le_op _ _).trans (h.trans ?_)
    calc _ = ‖dg d‖ ^ 3 * ‖A‖ ^ 3 * ‖B‖ := by ring
      _ ≤ _ := by gcongr
