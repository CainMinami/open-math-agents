import OMAStatements.S_mo_289690_c2

open MeasureTheory OMA.S_mo_289690_c2

private def P : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | k+1, x => ((P k x).1 - x * (P k x).2, (P k x).2 + x * (P k x).1)

private lemma smoothP (k : ℕ) :
    ContDiff ℝ 2 (fun x => (P k x).1) ∧ ContDiff ℝ 2 (fun x => (P k x).2) := by
  induction k with
  | zero => simp [P, contDiff_const]
  | succ k h =>
    obtain ⟨a,b⟩ := h
    simp only [P]
    exact ⟨a.sub (contDiff_id.mul b), b.add (contDiff_id.mul a)⟩

private lemma initP (k : ℕ) : P k 0 = (1,0) := by
  induction k <;> simp_all [P]

private lemma dP (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (P (k+1) t).1) (-((k : ℝ)+1) * (P k x).2) x ∧
    HasDerivAt (fun t => (P (k+1) t).2) (((k : ℝ)+1) * (P k x).1) x := by
  induction k with
  | zero =>
    simp [P, hasDerivAt_const, hasDerivAt_id']
  | succ k h =>
    constructor
    · convert h.1.sub ((hasDerivAt_id' x).mul h.2) using 1
      all_goals try rfl
      simp only [P, Nat.cast_succ]
      ring
    · convert h.2.add ((hasDerivAt_id' x).mul h.1) using 1
      all_goals try rfl
      simp only [P, Nat.cast_succ]
      ring

private def A (k : ℕ) (x : ℝ) := (P (k+1) x).1
private noncomputable def B (k : ℕ) (x : ℝ) := (P (k+1) x).2 / ((k : ℝ)+1)
private def p (x : ℝ) := 1 + x^2

private lemma da (k : ℕ) : deriv (A k) = fun x => -((k : ℝ)+1) * (P k x).2 :=
  funext fun x => (dP k x).1.deriv

private lemma db (k : ℕ) : deriv (B k) = fun x => (P k x).1 := by
  funext x
  unfold B
  rw [((dP k x).2.div_const ((k : ℝ)+1)).deriv]
  field_simp

private lemma ode (k : ℕ) (x : ℝ) :
    p x * deriv (deriv (B k)) x - k * deriv p x * deriv (B k) x +
      k * ((k : ℝ)+1) * B k x = 0 ∧
    p x * deriv (deriv (A k)) x - k * deriv p x * deriv (A k) x +
      k * ((k : ℝ)+1) * A k x = 0 := by
  have dp : deriv p x = 2*x := by
    unfold p
    simp
  rw [db, da, dp]
  cases k with
  | zero => simp [P]
  | succ k =>
    rw [(dP k x).1.deriv, ((dP k x).2.const_mul (-(((k+1 : ℕ) : ℝ)+1))).deriv]
    simp only [A, B, P, p, Nat.cast_succ]
    constructor
    · field_simp
      ring
    · ring

private noncomputable def F (i : ℕ × Bool) := if i.2 then A (2*i.1) else B (2*i.1)

private lemma solutions (n : ℕ) :
    Solves p n (F (n,false)) 0 1 ∧ Solves p n (F (n,true)) 1 0 := by
  change Solves p n (B (2*n)) 0 1 ∧ Solves p n (A (2*n)) 1 0
  constructor
  · refine ⟨(smoothP (2*n+1)).2.div_const _, ?_, ?_, fun x => ?_⟩
    · simp [B, initP]
    · simp [db, initP]
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ode (2*n) x).1
  · refine ⟨(smoothP (2*n+1)).1, ?_, ?_, fun x => ?_⟩
    · simp [A, initP]
    · simp [da, initP]
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ode (2*n) x).2

theorem OMA.solution : type_of% @OMA.S_mo_289690_c2.main := by
  refine ⟨p, F, by unfold p; fun_prop, fun x => by unfold p; positivity, solutions, ?_⟩
  intro μ hμ h
  have : NeZero μ := ⟨hμ⟩
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    simpa [F,A,P] using h.1 (0,true) (0,true)
  have : IsFiniteMeasure μ := (integrable_const_iff.mp hc).resolve_left one_ne_zero
  let u := fun x => F (0,true) x * F (2,true) x
  let v := fun x => F (0,false) x * F (1,false) x
  let w := fun x => F (0,true) x * F (1,true) x
  have hu : Integrable u μ := h.1 _ _
  have hv : Integrable v μ := h.1 _ _
  have hw : Integrable w μ := h.1 _ _
  have zu : (∫ x, u x ∂μ) = 0 := h.2 (0,true) (2,true) (by decide)
  have zv : (∫ x, v x ∂μ) = 0 := h.2 (0,false) (1,false) (by decide)
  have zw : (∫ x, w x ∂μ) = 0 := h.2 (0,true) (1,true) (by decide)
  have rel : (fun x => 3*u x + 45*v x + 5*w x) = fun _ => (8 : ℝ) := by
    funext x
    norm_num [u,v,w,F,A,B,P]
    ring
  have hz : (∫ x, 3*u x + 45*v x + 5*w x ∂μ) = 0 := by
    rw [integral_add (show Integrable (fun x => 3*u x + 45*v x) μ from (hu.const_mul 3).add (hv.const_mul 45)) (hw.const_mul 5),
      integral_add (hu.const_mul 3) (hv.const_mul 45), integral_const_mul,
      integral_const_mul, integral_const_mul, zu, zv, zw]
    norm_num
  rw [rel, integral_const, smul_eq_mul] at hz
  exact (mul_ne_zero (measureReal_univ_pos (μ := μ)).ne' (by norm_num)) hz
