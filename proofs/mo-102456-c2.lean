import OMAStatements.S_mo_102456_c2

open Polynomial Function OMA.S_mo_102456_c2

private theorem root_iff (p : ℂ[X]) (z : ℂ) :
    z ∈ p.rootSet ℂ ↔ p ≠ 0 ∧ p.eval z = 0 := by
  simp [mem_rootSet]

private theorem closer {w z : ℂ} (h : ‖w‖ < ‖z‖) (k : ‖w-1‖ < ‖z-1‖)
    {r : ℂ} (hr : r ∈ OMA.S_mo_102456_c2.segment) : ‖w-r‖ ≤ ‖z-r‖ := by
  obtain ⟨a, ⟨ha, hb⟩, rfl⟩ := hr
  have A := pow_le_pow_left₀ (norm_nonneg _) h.le 2
  have B := pow_le_pow_left₀ (norm_nonneg _) k.le 2
  suffices ‖w-(a : ℂ)‖ ^ 2 ≤ ‖z-(a : ℂ)‖ ^ 2 by
    nlinarith [norm_nonneg (z-(a : ℂ))]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im] at A B ⊢
  linarith [mul_le_mul_of_nonneg_left A (sub_nonneg.mpr hb), mul_le_mul_of_nonneg_left B ha]

private theorem interiorPoint {z : ℂ} (hz : z ∉ OMA.S_mo_102456_c2.segment) :
    ∃ w : ℂ, ‖w‖ < ‖z‖ ∧ ‖w-1‖ < ‖z-1‖ := by
  suffices ∃ w : ℂ, ‖w‖^2 < ‖z‖^2 ∧ ‖w-1‖^2 < ‖z-1‖^2 by
    obtain ⟨w,A,B⟩ := this
    exact ⟨w, lt_of_not_ge fun e => A.not_ge (pow_le_pow_left₀ (norm_nonneg _) e 2),
      lt_of_not_ge fun e => B.not_ge (pow_le_pow_left₀ (norm_nonneg _) e 2)⟩
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  by_cases hi : z.im = 0
  · by_cases h : z.re < 0
    · refine ⟨0, ?_, ?_⟩ <;> simp only [Complex.zero_re, Complex.zero_im, hi] <;> nlinarith
    have k : 1 < z.re := by
      by_contra! he
      exact hz ⟨z.re, ⟨le_of_not_gt h, he⟩, by apply Complex.ext <;> simp [hi]⟩
    refine ⟨1, ?_, ?_⟩ <;> simp only [Complex.one_re, Complex.one_im, hi] <;> nlinarith
  refine ⟨z.re, ?_, ?_⟩ <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    nlinarith [sq_pos_of_ne_zero hi]

private theorem densePoint : DenseRange point := by
  have d : DenseRange (fun r : ℚ => (r : ℝ)) := Rat.denseRange_cast
  let e := Complex.equivRealProdCLM.symm
  have H := e.surjective.denseRange.comp (d.prodMap d) e.continuous
  have he : point = e ∘ Prod.map (fun r : ℚ => (r : ℝ)) (fun r : ℚ => (r : ℝ)) := by
    funext x
    apply Complex.equivRealProdCLM.injective
    rw [comp_apply, show e = Complex.equivRealProdCLM.symm from rfl, ContinuousLinearEquiv.apply_symm_apply]
    change ((point x).re, (point x).im) = _
    simp [point, Prod.map]
  rwa [he]

private theorem detect (p : ℂ[X])
    (H : ∀ u v, ‖point u‖ < ‖point v‖ → ‖point u - 1‖ < ‖point v - 1‖ →
      ‖p.eval (point u)‖ ≤ ‖p.eval (point v)‖) : Confined p := by
  intro z hz
  obtain ⟨hne, he⟩ := (root_iff p z).mp hz
  by_contra ho
  let S := {w : ℂ | ‖w‖ < ‖z‖ ∧ ‖w-1‖ < ‖z-1‖}
  have op : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  apply hne
  apply p.eq_zero_of_infinite_isRoot
  have inf : S.Infinite := by
    intro fin
    have eq := IsClopen.eq_univ (show IsClopen S from ⟨fin.isClosed, op⟩) (interiorPoint ho)
    have hzS : z ∈ S := eq.symm ▸ (Set.mem_univ z)
    exact lt_irrefl _ hzS.1
  apply inf.mono
  intro w hw
  change p.eval w = 0
  by_contra hn
  let U := {x : ℂ × ℂ | ‖x.1‖ < ‖x.2‖ ∧ ‖x.1-1‖ < ‖x.2-1‖ ∧ ‖p.eval x.2‖ < ‖p.eval x.1‖}
  have ou : IsOpen U := (isOpen_lt continuous_fst.norm continuous_snd.norm).inter
    ((isOpen_lt (continuous_fst.sub continuous_const).norm
      (continuous_snd.sub continuous_const).norm).inter
      (isOpen_lt (p.continuous.comp continuous_snd).norm (p.continuous.comp continuous_fst).norm))
  obtain ⟨⟨u,v⟩, a,b,c⟩ := (densePoint.prodMap densePoint).exists_mem_open ou
    ⟨(w,z), hw.1, hw.2, by simpa [he] using norm_pos_iff.mpr hn⟩
  exact (H u v a b).not_gt c

private noncomputable def factors (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun r => X - C r).prod

private theorem compareEval {p : ℂ[X]} (hp : Confined p) {w z : ℂ}
    (a : ‖w‖ < ‖z‖) (b : ‖w-1‖ < ‖z-1‖) : ‖p.eval w‖ ≤ ‖p.eval z‖ := by
  have aux : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ OMA.S_mo_102456_c2.segment) →
      ‖(factors s).eval w‖ ≤ ‖(factors s).eval z‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [factors]
    | @cons r s ih =>
      intro h
      rw [show factors (r ::ₘ s) = (X - C r) * factors s by simp [factors]]
      simp only [eval_mul, norm_mul, eval_sub, eval_X, eval_C]
      exact mul_le_mul (closer a b (h r (by simp)))
        (ih fun t ht => h t (Multiset.mem_cons_of_mem ht)) (norm_nonneg _) (norm_nonneg _)
  by_cases h : p = 0
  · simp [h]
  have hh := aux p.roots fun r hr => hp ((root_iff p r).mpr ⟨h, (mem_roots h).mp hr⟩)
  have fac : p = C p.leadingCoeff * factors p.roots := (IsAlgClosed.splits p).eq_prod_roots
  conv_lhs => rw [fac]
  conv_rhs => rw [fac]
  simp only [eval_mul, eval_C, norm_mul]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg p.leadingCoeff)

private theorem sampleOK (s : Multiset ℚ) (h : ∀ r ∈ s, r ∈ Set.Icc (0 : ℚ) 1) :
    Confined (sample s) := by
  intro z hz
  have he := ((root_iff _ _).mp hz).2
  rw [sample, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at he
  obtain ⟨r,hr,he⟩ := he
  simp only [comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at he
  subst z
  refine ⟨(r : ℝ), ?_, by simp⟩
  exact ⟨by exact_mod_cast (h r hr).1, by exact_mod_cast (h r hr).2⟩

variable {N : ℕ} (f : Fin (N+1) → ℂ[X])

private theorem scaleDiff (c : ℂ) (p : ℂ[X]) :
    applyDiff f (C c * p) = C c * applyDiff f p := by
  simp only [applyDiff, iterate_derivative_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem vary (p : ℂ[X]) (w : ℂ) :
    Continuous fun a : ℝ => ‖(applyDiff f ((X - C (a : ℂ)) * p)).eval w‖ := by
  have eq (c : ℂ) : applyDiff f ((X - C c) * p) =
      applyDiff f (X * p) - C c * applyDiff f p := by
    rw [← scaleDiff, sub_mul]
    simp only [applyDiff, iterate_derivative_sub, mul_sub, Finset.sum_sub_distrib]
  simp only [eq, eval_sub, eval_mul, eval_C]
  fun_prop

private theorem extendOne (p : ℂ[X]) (w z : ℂ)
    (h : ∀ r ∈ Set.Icc (0 : ℚ) 1,
      ‖(applyDiff f ((X - C (r : ℂ)) * p)).eval w‖ ≤
      ‖(applyDiff f ((X - C (r : ℂ)) * p)).eval z‖)
    (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      ‖(applyDiff f ((X - C (a : ℂ)) * p)).eval w‖ ≤
      ‖(applyDiff f ((X - C (a : ℂ)) * p)).eval z‖ := by
  let g (x : ℝ) := max 0 (min x 1)
  have cg : Continuous g := by unfold g; fun_prop
  have ga : g a = a := by simp [g, min_eq_left ha.2, max_eq_right ha.1]
  rw [← ga]
  refine (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).induction_on
    (p := fun x => ‖(applyDiff f ((X - C (g x : ℂ)) * p)).eval w‖ ≤
      ‖(applyDiff f ((X - C (g x : ℂ)) * p)).eval z‖) a
    (isClosed_le ((vary f p w).comp cg) ((vary f p z).comp cg)) ?_
  intro r
  have hr := h (max 0 (min r 1)) ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have ee : g (r : ℝ) = ((max 0 (min r 1) : ℚ) : ℝ) := by simp [g]
  rw [ee]
  rw [Complex.ofReal_ratCast]
  exact hr

private theorem extendAll (w z : ℂ)
    (h : ∀ t : Multiset ℚ, (∀ r ∈ t, r ∈ Set.Icc (0 : ℚ) 1) →
      ‖(applyDiff f (sample t)).eval w‖ ≤ ‖(applyDiff f (sample t)).eval z‖)
    (s : Multiset ℂ) (hs : ∀ r ∈ s, r ∈ OMA.S_mo_102456_c2.segment)
    (t : Multiset ℚ) (ht : ∀ r ∈ t, r ∈ Set.Icc (0 : ℚ) 1) :
    ‖(applyDiff f (factors s * sample t)).eval w‖ ≤
    ‖(applyDiff f (factors s * sample t)).eval z‖ := by
  induction s using Multiset.induction_on generalizing t with
  | empty => simpa [factors] using h t ht
  | @cons r s ih =>
    obtain ⟨a,ha,rfl⟩ := hs r (by simp)
    rw [show factors ((a : ℂ) ::ₘ s) = (X - C (a : ℂ)) * factors s by simp [factors],
      mul_assoc]
    refine extendOne f (factors s * sample t) w z ?_ a ha
    intro q hq
    have he := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) (q ::ₘ t) (by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hq
      · exact ht x hx)
    rw [show sample (q ::ₘ t) = (X - C (q : ℂ)) * sample t by simp [sample],
      mul_left_comm (factors s)] at he
    exact he

theorem OMA.solution : type_of% @OMA.S_mo_102456_c2.main := by
  intro N f
  constructor
  · intro H s hs u v a b
    exact compareEval (H _ (sampleOK s hs)) a b
  intro H p hp
  apply detect
  intro u v a b
  have hs : ∀ r ∈ p.roots, r ∈ OMA.S_mo_102456_c2.segment := by
    intro r hr
    by_cases e : p = 0
    · simp [e] at hr
    exact hp ((root_iff p r).mpr ⟨e, (mem_roots e).mp hr⟩)
  have h := extendAll f (point u) (point v) (fun t ht => H t ht u v a b) p.roots hs 0 (by simp)
  simp only [show sample 0 = 1 by simp [sample], mul_one] at h
  have fac : p = C p.leadingCoeff * factors p.roots := (IsAlgClosed.splits p).eq_prod_roots
  rw [fac, scaleDiff, eval_mul, eval_mul, norm_mul, norm_mul, eval_C, eval_C]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg p.leadingCoeff)
