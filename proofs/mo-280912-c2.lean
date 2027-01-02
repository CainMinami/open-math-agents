import OMAStatements.S_mo_280912_c2
open OMA.S_mo_280912_c2 Finset

private theorem bound_one {Y : Type} [Fintype Y] {r : Y → ℝ} (h : Law r) (y : Y) :
    r y ≤ 1 := by
  rw [← h.2]
  exact single_le_sum (fun i _ => h.1 i) (mem_univ y)

theorem OMA.solution : type_of% @OMA.S_mo_280912_c2.main := by
  intro X Y _ _ a b p q ha hb hp hq
  let v := fun y => ∑ x, a x * (p x y - q x y)^2
  have vn (y : Y) : 0 ≤ v y :=
    sum_nonneg fun x _ => mul_nonneg (ha.1 x) (sq_nonneg _)
  have col (y : Y) : (∑ x, a x * |p x y - q x y|) ≤ Real.sqrt (v y) := by
    have h := Real.sum_sqrt_mul_sqrt_le univ ha.1
      (fun x => mul_nonneg (ha.1 x) (sq_nonneg (p x y - q x y)))
    rw [ha.2, Real.sqrt_one, one_mul] at h
    apply le_trans (le_of_eq _) h
    apply sum_congr rfl
    intro x _
    rw [Real.sqrt_mul (ha.1 x), Real.sqrt_sq_eq_abs, ← mul_assoc,
      Real.mul_self_sqrt (ha.1 x)]
  let L := ∑ y, ∑ x, a x * |p x y - q x y|
  have rows : L = jointL1 a a p q := by
    unfold L jointL1
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (ha.1 x)]
  have tri (c d : X → ℝ) :
      jointL1 a c p q ≤ jointL1 a d p q + ∑ x, |c x - d x| := by
    unfold jointL1
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    calc
      _ ≤ ∑ y, (|a x * p x y - d x * q x y| + |d x * q x y - c x * q x y|) :=
        sum_le_sum fun y _ => abs_sub_le _ _ _
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        calc
          _ = ∑ y, |c x - d x| * q x y := by
            apply sum_congr rfl
            intro y _
            rw [← sub_mul, abs_mul, abs_of_nonneg ((hq x).1 y), abs_sub_comm]
          _ = _ := by rw [← mul_sum, (hq x).2, mul_one]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold D
    apply sum_congr rfl
    intro y _
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply sum_congr rfl
    intro x _
    change _ = ‖Real.sqrt (a x) * (p x y - q x y)‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (ha.1 x)]
  · intro h x hx
    funext y
    have hy := (sum_eq_zero_iff_of_nonneg
      (fun i _ => Real.sqrt_nonneg (v i))).mp h y (mem_univ y)
    have hv := Real.sq_sqrt (vn y)
    rw [hy, zero_pow (by decide)] at hv
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (ha.1 i) (sq_nonneg (p i y - q i y)))).mp hv.symm x (mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hx.ne'))
  · intro h
    unfold D
    apply sum_eq_zero
    intro y _
    have hz : v y = 0 := by
      apply sum_eq_zero
      intro x _
      rcases (ha.1 x).eq_or_lt with e | e
      · rw [← e, zero_mul]
      · simp [h x e]
    exact (congrArg Real.sqrt hz).trans Real.sqrt_zero
  · have hl : L ≤ D a p q := sum_le_sum fun y _ => col y
    rw [rows] at hl
    apply (tri b a).trans
    exact add_le_add hl (sum_le_sum fun x _ => (abs_sub_comm _ _).le)
  · have hl : (∑ y, v y) ≤ L := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (ha.1 x)
      have ht : |p x y - q x y| ≤ 1 := abs_sub_le_iff.mpr
        ⟨(sub_le_self _ ((hq x).1 y)).trans (bound_one (hp x) y),
         (sub_le_self _ ((hp x).1 y)).trans (bound_one (hq x) y)⟩
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg _) ht
    rw [rows] at hl
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1 : ℝ))
      (fun y => Real.sqrt (v y))
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (vn _)] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left (hl.trans (tri a b)) (by positivity))
