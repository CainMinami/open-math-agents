import OMAStatements.S_mo_43552_c2

section
open OMA.S_mo_43552_c2 Filter

lemma coords (x y : ℝ) : |x| ≤ radial x y ∧ |y| ≤ radial x y :=
  ⟨Real.abs_le_sqrt (by nlinarith), Real.abs_le_sqrt (by nlinarith)⟩

lemma radLip (x y a b : ℝ) : |radial x y - radial a b| ≤ |x-a| + |y-b| := by
  have h := (abs_norm_sub_norm_le (⟨x,y⟩ : ℂ) ⟨a,b⟩).trans (Complex.norm_le_abs_re_add_abs_im _)
  simpa [radial, Complex.norm_eq_sqrt_sq_add_sq] using h

lemma testEq (R r : ℝ) (q : Vec) (w : ℝ) (hR : 0 < R) (hr : 0 < r) (hw : 0 ≤ w) :
    shell R r q w = true ↔ |tube R q - r| ≤ w := by
  have up (u k : ℝ) : (u ≤ 0 ∨ u^2 ≤ k) ↔ u ≤ √k :=
    ⟨fun h => h.elim (·.trans (Real.sqrt_nonneg _)) Real.le_sqrt_of_sq_le,
      fun h => (le_or_gt u 0).imp_right fun p => (Real.le_sqrt' p).1 h⟩
  have ht : 0 ≤ tube R q := Real.sqrt_nonneg _
  have hk : √(4*R^2*(q.x^2+q.y^2)) = 2*R*radial q.x q.y := by
    rw [show 4*R^2 = (2*R)^2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), radial]
  have hs : tube R q^2 = q.x^2+q.y^2+R^2+q.z^2 - 2*R*radial q.x q.y := by
    unfold tube radial
    rw [Real.sq_sqrt (by positivity), sub_sq, Real.sq_sqrt (by positivity)]
    ring
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_comm]
  simp only [shell, decide_eq_true_eq, up, ← Real.sqrt_le_iff, hk]
  rw [sub_le_comm, le_sub_comm, ← hs, sq_le_sq₀ ht (by positivity), ← sub_nonpos (a := r), up,
    Real.sqrt_sq ht]

lemma cover (f : ℝ → ℝ → Bool) (t : ℝ)
    (safe : ∀ c h, |t-c| ≤ h → f c h = true) (n : ℕ) (c h : ℝ)
    (ht : |t-c| ≤ h) : ∃ x ∈ (scan f n c h).1, |t-x| ≤ h / 2^n := by
  induction n generalizing c h with
  | zero => exact ⟨c, by simp [scan, safe c h ht], by simpa using ht⟩
  | succ n ih =>
    simp only [scan, safe c h ht, if_true, List.mem_append]
    rw [pow_succ', ← div_div]
    obtain ⟨_,_⟩ := abs_le.1 ht
    rcases le_total t c with _|_
    · exact (ih (c-h/2) (h/2) (abs_le.2 ⟨by linarith, by linarith⟩)).imp fun _ => .imp_left .inl
    · exact (ih (c+h/2) (h/2) (abs_le.2 ⟨by linarith, by linarith⟩)).imp fun _ => .imp_left .inr

lemma keep (f : ℝ → ℝ → Bool) (n : ℕ) (c h x : ℝ) (hh : 0 ≤ h)
    (hx : x ∈ (scan f n c h).1) : |x-c| ≤ h ∧ f x (h / 2^n) = true := by
  induction n generalizing c h with
  | zero =>
    by_cases e : f c h = true <;> simp [scan, e] at hx
    simp [hx, hh, e]
  | succ n ih =>
    by_cases e : f c h = true <;> simp [scan, e] at hx
    rw [pow_succ', ← div_div]
    rcases hx with hx|hx <;> obtain ⟨hb,hf⟩ := ih _ _ (by positivity) hx <;>
      rw [abs_le] at hb ⊢ <;> exact ⟨⟨by linarith, by linarith⟩, hf⟩

lemma cost (f : ℝ → ℝ → Bool) (n : ℕ) (c h : ℝ) :
    (scan f (n+1) c h).2 = (scan f n c h).2 + 2 * (scan f n c h).1.length ∧
    (scan f n c h).2 < 2^(n+1) := by
  induction n generalizing c h with
  | zero => by_cases e : f c h = true <;> simp [scan,e]
  | succ n ih =>
    have a := ih (c-h/2) (h/2)
    have b := ih (c+h/2) (h/2)
    by_cases e : f c h = true
    · simp only [scan.eq_2 f c h (n+1), scan.eq_2 f c h n, if_pos e, List.length_append]
      rw [pow_succ 2 (n+1)]
      omega
    · simp [scan,e]

theorem OMA.solution : type_of% @OMA.S_mo_43552_c2.main := by
  intro R r hr hR p d hd ray
  let B := bound R r p d
  let m : ℝ := if ray then B else 0
  let f := fun c h => shell R r (atParam p d c) (size d * h)
  let g := fun t => tube R (atParam p d t) - r
  have hR' := hr.trans hR
  have hB : 0 < B := div_pos (by unfold size; positivity) hd
  have forward (x : ℝ) (hx : x ∈ Set.Icc (m-B) (m+B)) (e : ray = true) : 0 ≤ x := by
    linarith [hx.1, show m = B from if_pos e]
  have survive (n : ℕ) (c : ℝ) (hc : c ∈ (scan f n m B).1) :
      c ∈ Set.Icc (m-B) (m+B) ∧ |g c| ≤ size d * (B / 2^n) := by
    obtain ⟨hb,ht⟩ := keep f n m B c hB.le hc
    rw [abs_sub_comm] at hb
    exact ⟨Set.mem_Icc_iff_abs_le.1 hb,
      (testEq R r _ _ hR' hr (mul_nonneg hd.le (by positivity))).1 ht⟩
  constructor
  · intro n
    refine ⟨?_, fun c hc => ⟨forward c (survive n c hc).1, (survive n c hc).2⟩, cost f n m B⟩
    rintro t ⟨ht,he⟩
    refine cover f t (fun c h hh => ?_) n m B ?_
    · have e (x v : ℝ) : |x+c*v-(x+t*v)| ≤ |v| * h := by
        rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, mul_comm, abs_sub_comm]
        gcongr
      refine (testEq R r _ _ hR' hr (mul_nonneg hd.le ((abs_nonneg _).trans hh))).2 ?_
      rw [← he, size, add_mul, add_mul]
      refine (radLip _ _ _ _).trans (add_le_add ?_ (e _ _))
      rw [sub_sub_sub_cancel_right]
      exact (radLip _ _ _ _).trans (add_le_add (e _ _) (e _ _))
    · have hb : |t| ≤ B := by
        refine (le_div_iff₀ hd).2 ?_
        have u (x v : ℝ) : |t| * |v| ≤ |x+t*v| + |x| := by
          simpa [abs_mul] using abs_sub (x+t*v) x
        obtain ⟨ha,hz⟩ := coords (radial (p.x+t*d.x) (p.y+t*d.y) - R) (p.z+t*d.z)
        obtain ⟨hx,hy⟩ := coords (p.x+t*d.x) (p.y+t*d.y)
        simp only [tube, atParam] at he
        unfold size
        linarith [u p.x d.x, u p.y d.y, u p.z d.z, (abs_le.1 ha).2]
      unfold m
      split_ifs with e
      · exact abs_le.2 ⟨by linarith [ht e], by linarith [(abs_le.1 hb).2]⟩
      · simpa
  · intro ε hε
    have hg : Continuous g := by unfold g tube atParam radial; fun_prop
    obtain ⟨δ,hδ,hm⟩ := ((isCompact_Icc (a := m-B) (b := m+B)).diff (Metric.isOpen_thickening
      (δ := ε) (E := {t | hit R r p d ray t}))).exists_forall_le' hg.abs.continuousOn (a := 0)
      fun x hx => abs_pos.2 fun e => hx.2 <|
        Metric.self_subset_thickening hε _ ⟨forward x hx.1, sub_eq_zero.1 e⟩
    have ht := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_div_atTop B).const_mul (size d)
    rw [mul_zero] at ht
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun n hn c hc => ?_⟩
    obtain ⟨hi,hs⟩ := survive n c hc
    obtain ⟨t,ht,h⟩ := Metric.mem_thickening_iff.1 <| of_not_not fun h =>
      (hm c ⟨hi,h⟩).not_gt (hs.trans_lt (hN n hn))
    exact ⟨t, ht, (dist_comm _ _).trans_lt h⟩
end
