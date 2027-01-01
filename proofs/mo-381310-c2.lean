import OMAStatements.S_mo_381310_c2

open Set Complex Metric OMA.S_mo_381310_c2

namespace CommonZeros381310

noncomputable def wave (x : ℂ) := sin (x * Real.pi)

lemma entireWave : Differentiable ℂ wave := by
  unfold wave
  fun_prop

lemma inputs_of_int {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ n : ℤ, f n = 0 ∧ g n = 0) : Inputs f g := by
  refine ⟨hf, hg, (infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact h n

lemma pointwise {F : ℂ × ℂ → ℂ} (h : Detects F) (z w : ℂ) :
    F (z,w) = 0 ↔ z = 0 ∧ w = 0 := by
  have hi : Inputs (fun x => wave x * z) (fun x => wave x * w) :=
    inputs_of_int (entireWave.mul_const _) (entireWave.mul_const _)
      (by intro n; simp [wave, sin_int_mul_pi])
  have hw : wave (1/2) = 1 := by
    unfold wave
    rw [show (1:ℂ)/2 * Real.pi = Real.pi / (2:ℂ) by ring, sin_pi_div_two]
  simpa only [hw, one_mul] using h _ _ hi (1/2)

lemma obstruction {F : ℂ × ℂ → ℂ} (h : Detects F) (hd : Differentiable ℂ F) : False := by
  have hc := (isCompact_sphere (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn
    ⟨(1,0), by simp [mem_closedBall]⟩ hd.continuous.norm.continuousOn
  have pos : 0 < ‖F p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he := ((pointwise h p.1 p.2).mp hz).1
    have hs := hp.1
    simp [he] at hs
  obtain ⟨δ, hδ, hsmall⟩ := continuousAt_iff.mp
    (hd.continuous.continuousAt (x := (0,0))) _ pos
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨hrδ, hr1⟩ := lt_min_iff.mp hr'
  have hn : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
  have hs : ‖F (0,r)‖ < ‖F p‖ := by
    have ht := hsmall (x := (0,(r:ℂ))) (by
      simp [Prod.dist_eq, abs_of_pos hr, hrδ, hδ])
    rwa [(pointwise h 0 0).mpr ⟨rfl,rfl⟩, dist_zero_right] at ht
  have nz : ∀ z : ℂ, F (z,r) ≠ 0 := fun z hz =>
    (ofReal_ne_zero.mpr hr.ne') ((pointwise h z r).mp hz).2
  have d : Differentiable ℂ (fun z : ℂ => F (z,r)) :=
    hd.comp (differentiable_id.prodMk (differentiable_const (r:ℂ)))
  have hb : ‖(F (0,r))⁻¹‖ ≤ ‖F p‖⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := 1)) (d.inv nz).diffContOnCl ?_
      (subset_closure (mem_ball_self zero_lt_one))
    intro z hz
    rw [frontier_ball _ one_ne_zero] at hz
    change ‖(F (z,r))⁻¹‖ ≤ _
    rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (nz z)) pos]
    exact hmin (show (z,(r:ℂ)) ∈ sphere (0:ℂ) 1 ×ˢ closedBall (0:ℂ) 1 from
      ⟨hz, by rw [mem_closedBall, dist_zero_right, hn]; exact hr1.le⟩)
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (nz 0)) pos] at hb
  exact hs.not_ge hb


abbrev Index := ↥(Ioo (-1:ℝ) 1)

noncomputable def pt (a : Index) : ℂ := (a.val : ℂ) + I

lemma inside (a : Index) : pt a ∈ ball I 1 := by
  rw [mem_ball, dist_eq, pt, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr a.property

noncomputable def testFn (a : Index) (x : ℂ) := wave x * (x - pt a)

lemma good (a b : Index) : Inputs (testFn a) (testFn b) := by
  have hd (c : Index) : Differentiable ℂ (testFn c) :=
    entireWave.mul (differentiable_id.sub_const _)
  exact inputs_of_int (hd a) (hd b) (by intro n; simp [testFn, wave, sin_int_mul_pi])

lemma rootInDisk (a : Index) {x : ℂ} (hx : x ∈ ball I 1) :
    testFn a x = 0 ↔ x = pt a := by
  have hw : wave x ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hz
    have he := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hk
    rw [mem_ball, dist_eq, he] at hx
    have ht := (Complex.abs_im_le_norm ((k:ℂ) - I)).trans_lt hx
    norm_num at ht
  simp [testFn, hw, sub_eq_zero]

lemma countTest {F : ℂ × ℂ → ℂ} (h : Detects F) (a b : Index) :
    zerosIn (fun x => F (testFn a x, testFn b x)) (ball I 1) =
      if a = b then 1 else 0 := by
  have he : {x | x ∈ ball I 1 ∧ F (testFn a x, testFn b x) = 0} =
      {x | x = pt a ∧ a = b} := by
    ext x
    simp only [mem_ofPred_eq, h _ _ (good a b)]
    constructor
    · rintro ⟨hx, ha, hb⟩
      have ea := (rootInDisk a hx).mp ha
      have eb := (rootInDisk b hx).mp hb
      exact ⟨ea, Subtype.ext (Complex.ofReal_injective (add_right_cancel (ea.symm.trans eb)))⟩
    · rintro ⟨rfl, rfl⟩
      have hz := (rootInDisk a (inside a)).mpr rfl
      exact ⟨inside a, hz, hz⟩
  unfold zerosIn
  rw [he]
  split <;> rename_i hab <;> simp [hab]

lemma noQueries {F : ℂ × ℂ → ℂ} (h : Detects F) : ¬ CountableByQueries F := by
  rintro ⟨T, ht⟩
  choose n hn using fun a => (ht _ _ (good a a)).1
  have inj : Function.Injective n := by
    intro a b hab
    by_contra ne
    have mixed : Matches (T (n a)) (testFn a) (testFn b) :=
      ⟨(hn a).1, by rw [hab]; exact (hn b).2⟩
    have e := ((ht _ _ (good a a)).2 _ (hn a)).trans
      ((ht _ _ (good a b)).2 _ mixed).symm
    simp [countTest h, ne] at e
  have hc : (Ioo (-1:ℝ) 1).Countable := countable_coe_iff.mp inj.countable
  exact (by norm_num : ¬ (1:ℝ) ≤ -1) (Cardinal.Real.Ioo_countable_iff.mp hc)

end CommonZeros381310

theorem OMA.solution : type_of% @OMA.S_mo_381310_c2.main := by
  intro F h
  exact ⟨CommonZeros381310.obstruction h, CommonZeros381310.noQueries h⟩
