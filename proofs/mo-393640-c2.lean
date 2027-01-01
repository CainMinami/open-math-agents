import OMAStatements.S_mo_393640_c2

open OMA.S_mo_393640_c2
namespace ParityLattice
noncomputable section
variable {b : ℕ}
abbrev I (b : ℕ) := Fin (b+1)

def V (b : ℕ) : Matrix (I b) (I b) ℤ :=
  Matrix.of fun r k => (if r = k then 1 else 0) + (if k = 0 then 1 else 0)

lemma determinant : (V b).det = 2 := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [V]
  · intro i j hij
    change i < j at hij
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    simp [V, hij.ne, hj]

def L (x : I b → ℝ) (k : I b) := x k + if k = 0 then ∑ r, x r else 0

lemma eval (w x : I b → ℝ) :
    form (V b) w x = ∑ k, w k * (L x k)^2 := by
  unfold form
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = 0 <;> simp [V, L, h, add_mul, Finset.sum_add_distrib]

def e (i : I b) : I b → ℤ := fun r => if r = i then 1 else 0
def d (i : I b) : I b → ℤ := e 0 - e i
def C (r : I b) : ℝ := (e 0 r : ℝ) / 2
def dist (w c : I b → ℝ) (p : I b → ℤ) := form (V b) w (fun r => (p r : ℝ) - c r)

lemma leval (i : Fin b) (c : I b → ℝ) (k : I b) :
    L (fun r => (e i.succ r : ℝ) - c r) k =
      (if k = i.succ then 1 else 0) + (if k = 0 then 1 else 0) - L c k := by
  by_cases h : k = 0 <;> simp [L, e, h, Finset.sum_sub_distrib]
  ring

lemma deval (i : Fin b) (c : I b → ℝ) (k : I b) :
    L (fun r => (d i.succ r : ℝ) - c r) k =
      -(if k = i.succ then 1 else 0) + (if k = 0 then 1 else 0) - L c k := by
  by_cases h : k = 0 <;> simp [L, d, e, h, Finset.sum_sub_distrib]
  ring

lemma center (k : I b) : L C k = if k = 0 then 1 else 0 := by
  by_cases h : k = 0 <;> norm_num [L, C, e, h, ← Finset.sum_div]

lemma atCenter (w : I b → ℝ) (i : Fin b) :
    dist w C (e i.succ) = w i.succ ∧ dist w C (d i.succ) = w i.succ := by
  simp [dist, eval, leval, deval, center, ite_pow]

lemma pairSum (w c : I b → ℝ) (i : Fin b) :
    dist w c (e i.succ) + dist w c (d i.succ) =
    2 * w i.succ + ∑ k, 2 * w k * ((if k = 0 then 1 else 0) - L c k)^2 := by
  unfold dist
  rw [eval, eval, ← Finset.sum_add_distrib]
  conv_rhs =>
    lhs
    rw [← Finset.sum_ite_eq' Finset.univ i.succ (fun k => 2 * w k) |>.trans (if_pos (Finset.mem_univ _))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [leval, deval]
  split_ifs <;> ring

lemma gap (z : I b → ℤ) :
    ∃ k, 1 ≤ (L (fun r => (z r : ℝ) - C r) k)^2 := by
  by_cases h : ∃ k, k ≠ 0 ∧ z k ≠ 0
  · obtain ⟨k,hk,hz⟩ := h
    refine ⟨k, ?_⟩
    simp only [L, C, e, if_neg hk, Int.cast_zero, zero_div, sub_zero, add_zero]
    have H : (1 : ℤ) ≤ (z k)^2 := by
      have : 0 < (z k)^2 := sq_pos_of_ne_zero hz
      omega
    exact_mod_cast H
  · push Not at h
    refine ⟨0, ?_⟩
    have hs : (∑ r, ((z r : ℝ) - C r)) = (z 0 : ℝ) - C (b := b) 0 := by
      apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      intro k _ hk
      simp [h k hk, C, e, hk]
    unfold L
    rw [hs, if_pos rfl]
    have H : (1 : ℤ) ≤ (2 * z 0 - 1)^2 := by
      have : 0 < (2 * z 0 - 1)^2 := sq_pos_of_ne_zero (by omega)
      omega
    have H' : (1 : ℝ) ≤ (2 * (z 0 : ℝ) - 1)^2 := by exact_mod_cast H
    simp only [show C (b := b) 0 = 1 / 2 by simp [C, e]]
    linarith

def W (i : Fin b) (k : I b) : ℝ := if k = i.succ then 1 else 2

lemma bound (i : Fin b) (z : I b → ℤ) : 1 ≤ dist (W i) C z := by
  obtain ⟨k,hk⟩ := gap z
  unfold dist
  rw [eval]
  apply le_trans _ (Finset.single_le_sum (f := fun r => W i r *
    (L (fun s => (z s : ℝ) - C s) r)^2) _ (Finset.mem_univ k))
  · exact one_le_mul_of_one_le_of_one_le (by unfold W; split <;> norm_num) hk
  · intro r _
    exact mul_nonneg (by unfold W; split <;> norm_num) (sq_nonneg _)

lemma separate : Function.Injective (fun i : Fin b => delaunay (form (V b) (W i))) := by
  intro i j hij
  let S : Set (I b → ℤ) := {p | ∀ z, dist (W i) C p ≤ dist (W i) C z}
  have hS : S ∈ delaunay (form (V b) (W i)) := ⟨C, rfl⟩
  have he : e i.succ ∈ S := by
    intro z
    rw [(atCenter (W i) i).1, show W i i.succ = 1 by simp [W]]
    exact bound i z
  have hd : d i.succ ∈ S := by
    intro z
    rw [(atCenter (W i) i).2, show W i i.succ = 1 by simp [W]]
    exact bound i z
  change delaunay (form (V b) (W i)) = delaunay (form (V b) (W j)) at hij
  rw [hij] at hS
  obtain ⟨c, hc⟩ := hS
  rw [hc] at he hd
  have hs : dist (W j) c (e i.succ) + dist (W j) c (d i.succ) ≤
      dist (W j) c (e j.succ) + dist (W j) c (d j.succ) :=
    add_le_add (he (e j.succ)) (hd (d j.succ))
  rw [pairSum, pairSum] at hs
  have hw : W j i.succ ≤ W j j.succ := by linarith
  by_contra h
  norm_num [W, h] at hw

end
end ParityLattice

open ParityLattice in
theorem OMA.solution : type_of% @OMA.S_mo_393640_c2.main := by
  intro B
  refine ⟨B+1, V B, determinant, W, ?_, separate⟩
  intro i k
  unfold W
  split <;> norm_num
