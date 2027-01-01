import OMAStatements.S_mo_74020_c2

open OMA.S_mo_74020_c2 Set Filter Topology
noncomputable section

private theorem compactSq : IsCompact square := isCompact_Icc.prod isCompact_Icc

private theorem crossEq {a b c d z : P → ℝ} {p : P} (h : SolvesAt a b c d z p) :
    (c p * z p + d p) * dx z p = (a p * z p + b p) * dy z p := by
  have e := (div_eq_div_iff h.2.1 h.2.2.1).mp h.2.2.2
  exact (mul_comm _ _).trans e.symm

private theorem coords (z : P → ℝ) (p : P) (x y : ℝ) :
    fderiv ℝ z p (x,y) = x * dx z p + y * dy z p := by
  have h : (x,y) = x • ((1,0) : P) + y • ((0,1) : P) := by ext <;> simp
  rw [h, map_add, map_smul, map_smul]
  rfl

private theorem critical (w z : P → ℝ) (p : P) (k : ℝ)
    (hw : DifferentiableAt ℝ w p) (hz : DifferentiableAt ℝ z p)
    (hm : IsLocalMax (fun q : P => ((w q - z q) * Real.exp (-k * q.1)) *
      ((w q - z q) * Real.exp (-k * q.1))) p) (hne : w p - z p ≠ 0) (x y : ℝ) :
    x * (dx w p - dx z p) + y * (dy w p - dy z p) = k * x * (w p - z p) := by
  have he := ((hasFDerivAt_const (-k) p (𝕜 := ℝ)).fun_mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).exp
  have hf := (hw.hasFDerivAt.sub hz.hasFDerivAt).fun_mul he
  have h := DFunLike.congr_fun (hm.hasFDerivAt_eq_zero (hf.fun_mul hf)) (x,y)
  simp [coords] at h
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (show (w p - z p) * Real.exp (-(k * p.1)) ^ 2 ≠ 0 by
    exact mul_ne_zero hne (pow_ne_zero _ (Real.exp_pos _).ne'))
  rw [mul_zero]
  linear_combination h

private theorem peakBound {a b c d A B F D v u x y X Y M R ε : ℝ}
    (hm : 0 < M) (hr : 0 < R) (he : 0 ≤ ε)
    (hD : c * v + d ≠ 0) (hR : 1 + |a| + |c| ≤ R * |c * v + d|)
    (hM : |u| + |x| + |y| ≤ M)
    (ha : |A - a| ≤ ε) (hb : |B - b| ≤ ε) (hc : |F - c| ≤ ε) (hd : |D - d| ≤ ε)
    (hz : (c*v+d)*X = (a*v+b)*Y) (hw : (F*u+D)*x = (A*u+B)*y)
    (hp : (c*v+d)*(x-X) + (-(a*v+b))*(y-Y) = (R*M+1)*(c*v+d)*(u-v)) :
    |u-v| ≤ R * (M+1) * M * ε := by
  have hu : |u| ≤ M := by linarith [abs_nonneg x, abs_nonneg y]
  have hxy : |x| + |y| ≤ M := by linarith [abs_nonneg u]
  have noise (s t : ℝ) (hs : |s| ≤ ε) (ht : |t| ≤ ε) :
      |s*u+t| ≤ ε * (M+1) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_add, mul_one]
    exact add_le_add (mul_le_mul hs hu (abs_nonneg _) he) ht
  have err : |((A-a)*u+(B-b))*y - ((F-c)*u+(D-d))*x| ≤ ε*(M+1)*M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ε*(M+1)*|y| + ε*(M+1)*|x| := add_le_add
        (mul_le_mul_of_nonneg_right (noise _ _ ha hb) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (noise _ _ hc hd) (abs_nonneg _))
      _ ≤ _ := by rw [← mul_add, add_comm |y|]; exact mul_le_mul_of_nonneg_left hxy (by positivity)
  have coef : |a*y-c*x| ≤ R*|c*v+d| * M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hx : |x| ≤ M := by linarith [abs_nonneg y]
    have hy : |y| ≤ M := by linarith [abs_nonneg x]
    calc
      _ ≤ |a| * M + |c| * M := add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hm.le
  have eq : (R*M+1)*(c*v+d)*(u-v) = (a*y-c*x)*(u-v) +
      (((A-a)*u+(B-b))*y - ((F-c)*u+(D-d))*x) := by
    linear_combination -hp + hw - hz
  have key := (congrArg abs eq).le.trans ((abs_add_le _ _).trans
    (add_le_add ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right coef (abs_nonneg _))) err))
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < R*M+1 by positivity)] at key
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hD)
  have h1 : 1 ≤ R*|c*v+d| := by linarith [abs_nonneg a, abs_nonneg c]
  linarith only [key, mul_le_mul_of_nonneg_right h1 (show 0 ≤ ε*(M+1)*M by positivity)]

private theorem stability {a b c d z : P → ℝ} (reg : Regular a b c d)
    (hz : Solution a b c d z) (M : ℝ) (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε →
      ∀ A B F D w : P → ℝ, Solution A B F D w → EqOn z w edge →
      (∀ p ∈ square, |w p| + |dx w p| + |dy w p| ≤ M) →
      (∀ p ∈ square, |A p - a p| ≤ ε ∧ |B p - b p| ≤ ε ∧
        |F p - c p| ≤ ε ∧ |D p - d p| ≤ ε) →
      ∀ p ∈ square, |w p - z p| ≤ C * ε := by
  have ha := reg.1.continuous
  have hc := reg.2.2.1.continuous
  have hd := reg.2.2.2.1.continuous
  have hzc := hz.1.continuous
  have ct : ContinuousOn (fun p => (1 + |a p| + |c p|) / |c p*z p+d p|) square :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => abs_ne_zero.mpr (hz.2 p hp).2.1)
  obtain ⟨r,hr⟩ := compactSq.bddAbove_image ct
  let R := |r| + 1
  have hR : 0 < R := by unfold R; positivity
  let k := R*M+1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨Real.exp (2*k) * (R*(M+1)*M), by positivity, ?_⟩
  intro ε he A B F D w hw bd hM noise p hp
  let f := fun q : P => (w q - z q)*Real.exp (-k*q.1)
  have hwc := hw.1.continuous
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨q,hq,hmax⟩ := compactSq.exists_isMaxOn ⟨p,hp⟩ (cf.mul cf).continuousOn
  have bound : |w q - z q| ≤ R*(M+1)*M*ε := by
    by_cases hne : w q - z q = 0
    · rw [hne, abs_zero]; positivity
    have hi : q ∈ interior square := by
      by_contra hn
      exact hne (sub_eq_zero.mpr (bd (show q ∈ edge from ⟨subset_closure hq, hn⟩)).symm)
    have sol := hz.2 q hq
    have den := sol.2.1
    have hrq : (1 + |a q| + |c q|) / |c q*z q+d q| ≤ r := hr ⟨q,hq,rfl⟩
    have hRq := (div_le_iff₀ (abs_pos.mpr den)).mp
      (hrq.trans (show r ≤ R by unfold R; linarith [le_abs_self r]))
    obtain ⟨ea,eb,ec,ed⟩ := noise q hq
    exact peakBound hm hR he den hRq (hM q hq) ea eb ec ed (crossEq sol)
      (crossEq (hw.2 q hq)) (critical w z q k (hw.2 q hq).1 sol.1
        (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hi)) hne _ _)
  have le : |f p| ≤ |f q| := by
    have h : f p * f p ≤ f q * f q := hmax hp
    nlinarith [sq_abs (f p), sq_abs (f q), abs_nonneg (f q)]
  dsimp [f] at le
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-k*p.1))
  refine le.trans ?_
  have hex : Real.exp (-k*q.1) ≤ Real.exp (2*k) * Real.exp (-k*p.1) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [hp.1.2, hq.1.1]
  exact (mul_le_mul bound hex (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

private theorem singular :
    ∃ a b c d z : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ContDiff ℝ ⊤ z ∧
      (∀ p : P, p ≠ (0,0) → a p * d p - b p * c p ≠ 0 ∧ SolvesAt a b c d z p) ∧
      ∀ w : P → ℝ, ¬ SolvesAt a b c d w (0,0) := by
  let r := fun p : P => p.1^2 + p.2^2
  have cr : ContDiff ℝ ⊤ r := by unfold r; fun_prop
  refine ⟨r, fun p => -(r p * p.2), r, fun p => r p * (1 - p.2), Prod.snd,
    cr, by fun_prop, cr, by fun_prop, contDiff_snd, ?_, ?_⟩
  · intro p hp
    have hr : r p ≠ 0 := by
      unfold r
      intro h
      apply hp
      ext <;> dsimp <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have den : r p * p.2 + r p * (1 - p.2) = r p := by ring
    constructor
    · change r p * (r p * (1 - p.2)) - -(r p * p.2) * r p ≠ 0
      convert pow_ne_zero 2 hr using 1
      ring
    · refine ⟨hasFDerivAt_snd.differentiableAt, ?_, ?_, ?_⟩
      · rw [den]; exact hr
      · simp [dy, (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fderiv]
      · simp [ratio, dx, dy, (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fderiv]
  · intro w hw
    exact hw.2.1 (by simp [r])

theorem OMA.solution : type_of% @OMA.S_mo_74020_c2.main := by
  refine ⟨?_, singular⟩
  intro a b c d reg
  constructor
  · intro g X L U ho hg chart flow
    let z := g ∘ L
    have value : ∀ q ∈ U, z (X q) = g q.1 := by
      intro q hq
      exact congrArg g (chart q hq).2.2.2
    refine ⟨z, ?_⟩
    rintro ⟨s,t⟩ hq
    have hd : DifferentiableAt ℝ z (X (s,t)) :=
      (hg _).comp _ (chart _ hq).2.2.1
    refine ⟨value _ (chart _ hq).1, value _ hq, hd, ?_⟩
    intro hden hy
    refine ⟨hd, hden, hy, (div_eq_div_iff hden hy).mpr ?_⟩
    have path := hd.hasFDerivAt.comp_hasDerivAt t (flow (s,t) hq)
    have ev : (z ∘ (fun u => X (s,u))) =ᶠ[𝓝 t] (fun _ => g s) := by
      have hh : Continuous (fun u : ℝ => (s,u)) := by fun_prop
      filter_upwards [hh.continuousAt (ho.mem_nhds hq)] with u hu
      exact value (s,u) hu
    have zero := path.unique (ev.hasDerivAt_iff.mpr (hasDerivAt_const t (g s)))
    rw [coords] at zero
    rw [value _ hq]
    dsimp at zero ⊢
    linear_combination -zero
  · intro z hz
    refine ⟨?_, ?_, stability reg hz⟩
    · intro p hp
      have h : p ∈ square := compactSq.isClosed.closure_eq ▸
        (show p ∈ closure square from hp.1)
      have sol := hz.2 p h
      have eq := (div_eq_iff sol.2.1).mp sol.2.2.2
      have ne : ratio z p * c p - a p ≠ 0 := by
        intro bad
        apply reg.2.2.2.2 p h
        linear_combination -c p * eq - (c p * z p + d p) * bad
      apply (eq_div_iff ne).mpr
      linear_combination -eq
    · intro w hw bd
      have cf := hw.1.continuous_fderiv (by simp)
      have cx : Continuous (dx w) := cf.clm_apply continuous_const
      have cy : Continuous (dy w) := cf.clm_apply continuous_const
      obtain ⟨m,hm⟩ := compactSq.bddAbove_image
        (((hw.1.continuous.abs.add cx.abs).add cy.abs).continuousOn)
      obtain ⟨C,_,est⟩ := stability reg hz (|m|+1) (by positivity)
      have h := est 0 le_rfl a b c d w hw bd (fun p hp =>
        (show |w p| + |dx w p| + |dy w p| ≤ m from hm ⟨p,hp,rfl⟩).trans
          (by linarith [le_abs_self m])) (by simp)
      intro p hp
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [mul_zero] using h p hp))).symm
end
