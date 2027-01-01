import OMAStatements.S_mo_478017_c2

open MeasureTheory Matrix OMA.S_mo_478017_c2

theorem OMA.solution : type_of% @OMA.S_mo_478017_c2.main := by
  intro Ω inst μ prob m n r P D x y hP hx hD hy hd hm hc hs a B v hv
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have sym (i : Fin m) (j k : Fin n) : B i k j = B i j k := by
    apply integral_congr_ae
    filter_upwards [hs] with ω h
    exact congrArg (y ω i * ·) (congrArg (fun M => M j k) h)
  have flipB (i : Fin m) (j : Fin n) :
      (∑ k, v k * B i k j) = ∑ k, B i j k * v k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [sym i j k, mul_comm]
  let q := ∑ k, v k ^ 2
  have hq : 0 < q := Finset.sum_pos' (fun i _ => sq_nonneg (v i))
    ⟨p, Finset.mem_univ _, sq_pos_of_ne_zero hp⟩
  have dot (b : ℝ) : (∑ k, b / q * v k * v k) = b := by
    simp_rw [mul_assoc, ← sq]
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ b hq.ne'
  have act (b : ℝ) (i : Fin m) (j : Fin n) :
      (∑ k, B i j k * (b * v k)) = b * ∑ k, B i j k * v k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  constructor
  · constructor
    · rintro ⟨C,H,w,h0,h1,_⟩
      refine ⟨fun i => ∑ k, (H i k * v k + C i k * w k), ?_⟩
      intro i j
      have he := (mul_eq_zero.mp (h0 i p)).resolve_right hp
      rw [← flipB, ← h1 i j, he, zero_mul, add_zero]
    · rintro ⟨s, h⟩
      refine ⟨fun i j => a i / q * v j, fun i j => s i / q * v j, 0, ?_⟩
      dsimp only [Pi.zero_apply]
      simp only [dot, sub_self, mul_zero, zero_mul, add_zero, flipB, h, act]
      simp [mul_assoc, mul_comm, mul_left_comm]
  · intro s h t
    change Solves a B t (fun i j => (a i + t * s i) / q * v j) v
    unfold Solves
    dsimp only
    simp only [dot, add_sub_cancel_left, flipB, h, act]
    constructor
    · intro i j
      ring
    · intro j
      apply Finset.sum_eq_zero
      intro i _
      ring
