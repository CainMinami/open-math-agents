import OMAStatements.S_mo_473403_c2

open OMA.S_mo_473403_c2 Real Filter Finset
open scoped Topology

variable {N : ℕ} (a : ℕ → ℝ)

private lemma avg_const (c : ℝ) : mean (N := N) (fun _ => c) = c := by
  simp [mean]

private lemma rev_sign (i : ℕ) (s : Cube N) :
    signAt i (revSigns s) = -signAt i s := by
  by_cases h : i < N
  · cases hs : s ⟨i,h⟩ <;> simp [signAt, h, revSigns, hs]
  · simp [signAt, h]

private lemma cancel_point (i : ℕ) (s : Cube N) :
    point a i s * point a i (revSigns s) = 1 := by
  simp [point, rev_sign, ← exp_add]

private lemma past {n i : ℕ} (hn : n ≤ i) (s t : Cube N)
    (h : ∀ j : Fin N, j.val < i → s j = t j) : point a n s = point a n t := by
  unfold point
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := lt_of_lt_of_le (mem_range.mp hj) hn
  by_cases k : j < N
  · simp [signAt, k, h ⟨j,k⟩ hj']
  · simp [signAt, k]

private lemma orth {i : ℕ} (hi : i < N) (f : Cube N → ℝ)
    (hf : ∀ s t, (∀ j : Fin N, j.val < i → s j = t j) → f s = f t) :
    B f (axis a i) = 0 := by
  let flip : Cube N → Cube N := fun s j => if j.val = i then !(s j) else s j
  have inv : Function.Involutive flip := by
    intro s
    funext j
    by_cases hj : j.val = i <;> simp [flip, hj]
  let F := fun s => f s * axis a i (revSigns s)
  have neg (s : Cube N) : F (flip s) = -F s := by
    have eq (j : Fin N) (hj : j.val < i) : flip s j = s j := by
      simp [flip, hj.ne]
    have p := past a (le_refl i) (revSigns (flip s)) (revSigns s)
      (fun j hj => by simp [revSigns, eq j hj])
    have q : signAt i (flip s) = -signAt i s := by
      cases hs : s ⟨i,hi⟩ <;> simp [signAt, hi, flip, hs]
    simp [F, axis, hf _ _ eq, p, rev_sign, q]
  have e := Equiv.sum_comp (inv.toPerm) F
  change ∑ s, F (flip s) = ∑ s, F s at e
  simp_rw [neg, sum_neg_distrib] at e
  change (∑ s, F s) / (2 : ℝ)^N = 0
  rw [show ∑ s, F s = 0 by linarith, zero_div]


private lemma symB (f g : Cube N → ℝ) : B f g = B g f := by
  have inv : Function.Involutive (@revSigns N) := by
    intro s
    funext j
    simp [revSigns]
  unfold B mean
  congr 1
  have e := Equiv.sum_comp inv.toPerm (fun s => g s * f (revSigns s))
  change (∑ s, g (revSigns s) * f (revSigns (revSigns s))) = _ at e
  simpa only [inv _, mul_comm] using e

private lemma gram (i j : Fin N) :
    B (N := N) (axis a i) (axis a j) = if i = j then -1 else 0 := by
  have aux (k l : Fin N) (h : k < l) : B (N := N) (axis a k) (axis a l) = 0 := by
    apply orth a l.isLt
    intro s t he
    unfold axis
    rw [past a (show k.val ≤ l.val from h.le) s t he]
    simp [signAt, k.isLt, he k h]
  split
  · subst j
    have eq (s : Cube N) : axis a i s * axis a i (revSigns s) = -1 := by
      unfold axis
      rw [mul_mul_mul_comm, cancel_point, rev_sign]
      cases h : s i <;> simp [signAt, i.isLt, h]
    unfold B
    simp_rw [eq]
    exact avg_const _
  · rename_i h
    rcases lt_or_gt_of_ne h with hh | hh
    · exact aux i j hh
    · rw [symB]
      exact aux j i hh

private lemma expandB (t : ℝ) (x : Fin N → ℝ) (f : Cube N → ℝ) :
    B (frame a t x) f = t * B (fun _ => 1) f +
      ∑ i : Fin N, x i * B (axis a i) f := by
  unfold B mean frame
  simp only [add_mul, sum_mul, sum_add_distrib, one_mul, mul_assoc,
    ← mul_div_assoc, mul_sum, ← sum_div, ← add_div]
  rw [sum_comm (s := univ) (t := univ) (f := fun (s : Cube N) (i : Fin N) =>
    x i * (axis a i s * f (revSigns s)))]


private lemma isometry (t u : ℝ) (x y : Fin N → ℝ) :
    B (frame a t x) (frame a u y) = t*u - ∑ i, x i * y i := by
  have hz (i : Fin N) : B (N := N) (fun _ => 1) (axis a i) = 0 :=
    orth a i.isLt _ (fun _ _ _ => rfl)
  have h1 : B (N := N) (fun _ => 1) (fun _ => 1) = 1 := by
    simp only [B, mul_one]
    exact avg_const _
  have ht : B (fun _ => 1) (frame a u y) = u := by
    rw [symB, expandB]
    simp [h1, fun i : Fin N => (symB (N := N) (axis a i) (fun _ => 1)).trans (hz i)]
  have hx (i : Fin N) : B (axis a i) (frame a u y) = -y i := by
    rw [symB, expandB]
    simp [hz, gram, mul_ite]
  simp [expandB a t x, ht, hx, sub_eq_add_neg]

private lemma tilt {i : ℕ} (hi : i < N) (u : ℝ) (s : Cube N) :
    arc a i u s = cosh u * point a i s + sinh u * axis a i s := by
  have e : exp (u * signAt i s) = cosh u + sinh u * signAt i s := by
    cases h : s ⟨i,hi⟩ <;> simp [signAt, hi, h, cosh_eq, sinh_eq] <;> ring
  unfold arc axis
  rw [e]
  ring

private lemma nextPt (i : ℕ) (s : Cube N) :
    point a (i+1) s = arc a i (a i) s := by
  simp [point, arc, sum_range_succ, exp_add]

private lemma geod {i : ℕ} (hi : i < N) (u v : ℝ) :
    B (N := N) (arc a i u) (arc a i v) = cosh (u-v) := by
  have hz := orth a hi (point a i) (past a (le_refl i))
  have e (s : Cube N) : arc a i u s * arc a i v (revSigns s) =
      cosh (u-v) + (sinh v * cosh u - sinh u * cosh v) *
        (point a i s * axis a i (revSigns s)) := by
    rw [tilt a hi, tilt a hi, cosh_sub]
    unfold axis
    rw [rev_sign]
    have p := cancel_point a i s
    rcases show signAt i s = 1 ∨ signAt i s = -1 by
      cases h : s ⟨i,hi⟩ <;> simp [signAt, hi, h] with h | h <;>
      rw [h] <;> linear_combination (cosh u * cosh v - sinh u * sinh v) * p
  unfold B
  simp_rw [e]
  unfold B mean at hz
  unfold mean
  rw [sum_add_distrib, add_div, ← mul_sum, mul_div_assoc, hz, mul_zero, add_zero]
  exact avg_const _


private lemma projection (n : ℕ) (hn : n ≤ N) :
    B (N := N) (point a n) (fun _ => 1) = ∏ i ∈ range n, cosh (a i) := by
  induction n with
  | zero =>
    simp only [B, point, range_zero, sum_empty, exp_zero, mul_one, prod_empty]
    exact avg_const _
  | succ i ih =>
    have hi : i < N := hn
    have hz := (symB (N := N) (axis a i) (fun _ => 1)).trans
      (orth a hi _ (fun _ _ _ => rfl))
    rw [prod_range_succ, ← ih hi.le, mul_comm]
    simp only [B, mean, mul_one] at hz ⊢
    simp_rw [nextPt, tilt a hi]
    rw [sum_add_distrib, add_div, ← mul_sum, ← mul_sum, mul_div_assoc,
      mul_div_assoc, hz, mul_zero, add_zero]

private lemma mgf (n : ℕ) : moment a n = ∏ i ∈ range n, cosh (a i) := by
  simpa only [moment, B, mul_one] using projection a n le_rfl


private lemma convergence (ha : Summable (fun i => (a i)^2)) :
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (moment a) atTop (𝓝 (cosh r)) := by
  have mono : Monotone (moment a) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [mgf, mgf, prod_range_succ]
    exact le_mul_of_one_le_right (prod_nonneg fun i _ => (cosh_pos _).le) (one_le_cosh _)
  have bound : BddAbove (Set.range (moment a)) := by
    refine ⟨exp ((∑' i, (a i)^2) / 2), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mgf]
    calc
      _ ≤ ∏ i ∈ range n, exp ((a i)^2 / 2) :=
        prod_le_prod (fun i _ => (cosh_pos _).le) (fun i _ => cosh_le_exp_half_sq _)
      _ ≤ _ := by
        rw [← exp_sum, ← sum_div]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right
          (ha.sum_le_tsum _ (fun i _ => sq_nonneg _)) (by norm_num))
  have h : 1 ≤ ⨆ n, moment a n := by
    have h0 := le_ciSup bound 0
    rwa [mgf a 0, range_zero, prod_empty] at h0
  refine ⟨arcosh _, arcosh_nonneg h, ?_⟩
  rw [cosh_arcosh h]
  exact tendsto_atTop_ciSup mono bound

theorem OMA.solution : type_of% @OMA.S_mo_473403_c2.main := by
  intro a
  refine ⟨fun N => ⟨isometry a, ?_, fun i hi =>
    ⟨orth a hi, geod a hi, tilt a hi, nextPt a i⟩⟩, convergence a⟩
  intro n hn
  refine ⟨?_, (projection a n hn).trans (mgf a n).symm, ?_⟩
  · unfold B
    simp_rw [cancel_point]
    exact avg_const _
  · rw [mgf]
    exact prod_pos fun i _ => cosh_pos _

