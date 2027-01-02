import OMAStatements.S_arxiv_2203_11338_c2
import Mathlib

namespace ToeplitzPencil
open OMA.S_arxiv_2203_11338_c2
open Real Set

private theorem int_cos (m : ℤ) : ∫ x in (0 : ℝ)..π, cos ((m : ℝ) * x) = if m = 0 then π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hm, integral_cos]
    simp [Real.sin_int_mul_pi]

/-- The adjacency matrix of a path. -/
private noncomputable def adj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k => (if k.val = j.val + 1 then 1 else 0) + (if k.val + 1 = j.val then 1 else 0)

private theorem toep (a b : ℝ) (n : ℕ) :
    toeplitz (fun x => a + b * cos x) n = a • (1 : Matrix (Fin n) (Fin n) ℝ) + (b / 2) • adj n := by
  ext j k
  have e : ∀ x : ℝ, (a + b * cos x) * cos (((j.val : ℝ) - k.val) * x) =
      a * cos ((((j.val : ℤ) - k.val : ℤ) : ℝ) * x) +
      (b / 2 * cos ((((j.val : ℤ) - k.val + 1 : ℤ) : ℝ) * x) +
       b / 2 * cos ((((j.val : ℤ) - k.val - 1 : ℤ) : ℝ) * x)) := by
    intro x
    push_cast
    rw [add_mul ((j.val : ℝ) - k.val) 1 x, sub_mul ((j.val : ℝ) - k.val) 1 x, one_mul, cos_add, cos_sub]
    ring
  have hi : ∀ (c : ℝ) (m : ℤ), IntervalIntegrable (fun x : ℝ => c * cos ((m : ℝ) * x))
      MeasureTheory.volume 0 π := fun c m => by
    apply Continuous.intervalIntegrable; fun_prop
  unfold toeplitz
  simp only [e]
  rw [intervalIntegral.integral_add (hi _ _) ((hi _ _).add (hi _ _)),
    intervalIntegral.integral_add (hi _ _) (hi _ _)]
  simp only [intervalIntegral.integral_const_mul, int_cos]
  have hp := Real.pi_ne_zero
  have c1 : ((j.val : ℤ) - k.val = 0) ↔ j = k := by rw [Fin.ext_iff]; omega
  have c2 : ((j.val : ℤ) - k.val + 1 = 0) ↔ k.val = j.val + 1 := by omega
  have c3 : ((j.val : ℤ) - k.val - 1 = 0) ↔ k.val + 1 = j.val := by omega
  simp only [c1, c2, c3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, adj, smul_eq_mul]
  rw [div_eq_iff hp]
  split_ifs <;> ring

private theorem grid_mem (n : ℕ) (i : Fin n) : grid n i ∈ Ioo 0 π := by
  have hp := Real.pi_pos
  have h : (i.val : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ i.2
  refine ⟨by unfold grid; positivity, ?_⟩
  unfold grid
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left h hp

private theorem grid_mono (n : ℕ) : StrictMono (grid n) := by
  intro i j hij
  have hp := Real.pi_pos
  have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
  unfold grid
  gcongr

/-- The sine matrix. -/
private noncomputable def V (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k i => sin ((k.val + 1 : ℝ) * grid n i)

private theorem adj_sum (n : ℕ) (j : Fin n) (F : ℕ → ℝ) (h0 : F 0 = 0) (hn : F (n + 1) = 0) :
    ∑ k : Fin n, adj n j k * F (k.val + 1) = F (j.val + 2) + F j.val := by
  have hj := j.2
  unfold adj
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun k => if k = j.val + 1 then F (k + 1) else 0) n,
      Finset.sum_ite_eq' (Finset.range n) (j.val + 1) (fun k => F (k + 1))]
    split_ifs with h
    · rfl
    · have : n + 1 = j.val + 2 := by rw [Finset.mem_range] at h; omega
      rw [← this, hn]
  · rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 = j.val then F (k + 1) else 0) n]
    rcases Nat.eq_zero_or_pos j.val with h | h
    · rw [h, h0]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    · rw [Finset.sum_eq_single (j.val - 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro k _ hk; exact if_neg (by omega)
      · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk

private theorem adj_V (n : ℕ) (j i : Fin n) :
    ∑ k, adj n j k * V n k i = 2 * cos (grid n i) * V n j i := by
  have h := adj_sum n j (fun m => sin ((m : ℝ) * grid n i)) (by simp) (by
    have : ((n + 1 : ℕ) : ℝ) * grid n i = ((i.val + 1 : ℕ) : ℝ) * π := by
      unfold grid; push_cast; field_simp
    rw [this]; exact Real.sin_nat_mul_pi _)
  simp only [Nat.cast_add, Nat.cast_one] at h
  unfold V
  rw [h]
  have e1 : ((j.val : ℝ) + (2 : ℕ)) * grid n i = (j.val + 1 : ℝ) * grid n i + grid n i := by
    push_cast; ring
  have e2 : (j.val : ℝ) * grid n i = (j.val + 1 : ℝ) * grid n i - grid n i := by ring
  rw [e1, e2, sin_add, sin_sub]; ring

private theorem V_det (n : ℕ) : (V n).det ≠ 0 := by
  have hinj : Function.Injective fun i : Fin n => 2 * cos (grid n i) := by
    intro i j h
    have h' : cos (grid n i) = cos (grid n j) := by simpa using h
    exact (grid_mono n).injective (Real.injOn_cos (Ioo_subset_Icc_self (grid_mem n i))
      (Ioo_subset_Icc_self (grid_mem n j)) h')
  have hli : LinearIndependent ℝ (fun i : Fin n => (V n).col i) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (adj n)) _ hinj _ fun i => ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, fun h => ?_⟩
    · ext j
      rw [Matrix.toLin'_apply]
      exact adj_V n j i
    · have h0 := congrFun h ⟨0, i.pos⟩
      have h1 : V n ⟨0, i.pos⟩ i = 0 := h0
      have h2 := Real.sin_pos_of_mem_Ioo (grid_mem n i)
      unfold V at h1
      simp at h1
      exact h2.ne' h1
  have := Matrix.linearIndependent_cols_iff_isUnit.1 hli
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

private theorem det_eq (a b : ℝ) (n : ℕ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + (b / 2) • adj n).det = ∏ i, (a + b * cos (grid n i)) := by
  have h : (a • (1 : Matrix (Fin n) (Fin n) ℝ) + (b / 2) • adj n) * V n =
      V n * Matrix.diagonal fun i => a + b * cos (grid n i) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    ext j i
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
      adj_V]
    simp only [smul_eq_mul]; ring
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (V n).det] at h2
  exact mul_right_cancel₀ (V_det n) h2

private theorem pencil (a b c d : ℝ) (hg : ∀ x ∈ Ioo 0 π, 0 < c + d * cos x) (n : ℕ) :
    (toeplitz (fun x => c + d * cos x) n).det ≠ 0 ∧
      ∀ r : ℝ, (toeplitz (fun x => a + b * cos x) n - r • toeplitz (fun x => c + d * cos x) n).det =
        (toeplitz (fun x => c + d * cos x) n).det *
          ∏ i, ((a + b * cos (grid n i)) / (c + d * cos (grid n i)) - r) := by
  refine ⟨?_, fun r => ?_⟩
  · rw [toep, det_eq]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (hg _ (grid_mem n i)).ne'
  · have e : toeplitz (fun x => a + b * cos x) n - r • toeplitz (fun x => c + d * cos x) n =
        (a - r * c) • (1 : Matrix (Fin n) (Fin n) ℝ) + ((b - r * d) / 2) • adj n := by
      rw [toep, toep]
      ext j k
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e, det_eq, toep, det_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := (hg _ (grid_mem n i)).ne'
    field_simp
    ring

end ToeplitzPencil

open ToeplitzPencil in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11338_c2.main := by
  intro a b c d hg
  refine ⟨fun n _ => pencil a b c d hg n, fun _ _ => 0, fun _ => continuousOn_const, fun K => ⟨0, fun n _ =>
    ⟨_, grid_mono n, grid_mem n, (pencil a b c d hg n).1, (pencil a b c d hg n).2, fun i => ?_⟩⟩⟩
  simp
