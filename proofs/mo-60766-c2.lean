import OMAStatements.S_mo_60766_c2

open OMA.S_mo_60766_c2 Set
namespace ChargedRod
variable {a b c t q : ℝ}

lemma up (x : ℝ) : 0 < U x := by unfold U; positivity
lemma usq (x : ℝ) : U x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)
lemma du (x : ℝ) : HasDerivAt U (x / U x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt (by dsimp; positivity)
  convert h using 1
  · rfl
  · simp [U, Pi.pow_apply]; ring

lemma dp (x y u : ℝ) : HasDerivAt (path x y) (velocity x y u) u := by
  unfold path
  simpa [path, velocity, mul_div_assoc] using
    ((du u).const_mul x).prodMk ((hasDerivAt_id' u).const_mul y)

lemma ds (x y u : ℝ) : HasDerivAt (arc x y) (speed x y u) u := by
  have h : Continuous (speed x y) := by
    have hn : ∀ z, U z ≠ 0 := fun z => (up z).ne'
    have hu : Continuous U := continuous_iff_continuousAt.mpr fun z => (du z).continuousAt
    unfold speed velocity
    dsimp
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 u)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma speedBound (ha : 0 < a) (h : b^2+c^2 = a^2) (x : ℝ) :
    a * (x / U x) ≤ speed b c x ∧ (0 < x → 0 < speed b c x) := by
  have hu := up x
  unfold speed velocity
  dsimp
  have he : (b*x/U x)^2 + c^2 = (a*(x/U x))^2 + (c/U x)^2 := by
    field_simp
    linear_combination x^2 * h + c^2 * usq x
  rw [he]
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (c / U x)]), fun hx => by positivity⟩

lemma monoArc (ha : 0 < a) (h : b^2+c^2 = a^2) :
    StrictMonoOn (arc b c) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (show Continuous (arc b c) from continuous_iff_continuousAt.mpr fun x => (ds b c x).continuousAt).continuousOn
  rw [interior_Ici]
  intro x hx
  rw [(ds b c x).deriv]
  exact (speedBound ha h x).2 hx

lemma invert (ha : 0 < a) (h : b^2+c^2 = a^2) (s : ℝ) (hs : 0 ≤ s) :
    ∃! t : ℝ, 0 ≤ t ∧ arc b c t = s := by
  let f := fun x => arc b c x - a * U x
  have df (x : ℝ) : HasDerivAt f (speed b c x - a * (x / U x)) x :=
    (ds b c x).sub ((du x).const_mul a)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (show Continuous f from continuous_iff_continuousAt.mpr fun x => (df x).continuousAt).continuousOn
      (fun x _ => (df x).differentiableAt.differentiableWithinAt)
    intro x _
    rw [(df x).deriv]
    exact sub_nonneg.mpr (speedBound ha h x).1
  let T := s/a + 1
  have ht : 0 ≤ T := by unfold T; positivity
  have hl := hm (mem_Ici.mpr (le_refl (0:ℝ))) (show T ∈ Ici 0 from ht) ht
  have hz : arc b c 0 = 0 := by simp [arc]
  have hu : U 0 = 1 := by simp [U]
  unfold f at hl
  rw [hz, hu] at hl
  have hsT : s ≤ arc b c T := by
    have hT : T ≤ U T := Real.le_sqrt_of_sq_le (by linarith)
    have he : a*T = s+a := by unfold T; field_simp
    linarith [mul_le_mul_of_nonneg_left hT ha.le]
  obtain ⟨u, hu', hu''⟩ := intermediate_value_Icc ht
    (show Continuous (arc b c) from continuous_iff_continuousAt.mpr fun x => (ds b c x).continuousAt).continuousOn
    (show s ∈ Icc (arc b c 0) (arc b c T) from ⟨hz.symm ▸ hs, hsT⟩)
  exact ⟨u, ⟨hu'.1, hu''⟩, fun v hv =>
    (monoArc ha h).injOn hv.1 hu'.1 (hv.2.trans hu''.symm)⟩

lemma bound (ha : 0 < a) (h : b^2+c^2 = a^2) : |b| ≤ a := by
  simpa [abs_of_pos ha] using (sq_le_sq.mp (show b^2 ≤ a^2 by nlinarith [sq_nonneg c]))

lemma traceLine (ha : 0 < a) (hq : 0 < q) (h : b^2+c^2 = a^2) (ht : 0 < t) :
    outside a (path b c t).1 (path b c t).2 ∧
    foot a (path b c t).1 (path b c t).2 = b ∧
    ∃ k : ℝ, 0 < k ∧ field a q (path b c t).1 (path b c t).2 = k • velocity b c t := by
  have hu := up t
  have hu1 : 1 < U t := by nlinarith [usq t, sq_pos_of_pos ht]
  have hab := abs_le.mp (bound ha h)
  have hau := mul_lt_mul_of_pos_left hu1 ha
  have hp : 0 < a*U t+b := by linarith
  have hm : 0 < a*U t-b := by linarith
  have hl : distTo (-a) (b*U t) (c*t) = a*U t+b := by
    unfold distTo
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) hp.le).mpr
    linear_combination t^2 * h + (b^2-a^2) * usq t
  have hr : distTo a (b*U t) (c*t) = a*U t-b := by
    unfold distTo
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) hm.le).mpr
    linear_combination t^2 * h + (b^2-a^2) * usq t
  dsimp [path, foot, field, velocity]
  rw [hl, hr]
  refine ⟨?_, by ring, ?_⟩
  · by_cases hc : c = 0
    · right
      have hb : |b| = a := (sq_eq_sq₀ (abs_nonneg b) ha.le).mp (by
        rw [sq_abs]; rw [hc] at h; nlinarith)
      rw [abs_mul, hb, abs_of_pos hu]
      linarith
    · exact Or.inl (mul_ne_zero hc ht.ne')
  · have hd : 0 < (a*U t+b+(a*U t-b))^2 - 4*a^2 := by
      nlinarith [show 0 < a^2*t^2 by positivity,
        congrArg (fun z => a^2*z) (usq t)]
    let K := 4*a*q / ((a*U t+b+(a*U t-b))^2 - 4*a^2)
    have hk : 0 < K := by unfold K; positivity
    refine ⟨K * (2*a*t*U t / ((a*U t+b)*(a*U t-b))), by positivity, ?_⟩
    change (K * _, K * _) = _
    apply Prod.ext
    · dsimp
      rw [mul_assoc]
      congr 1
      rw [div_add_div _ _ hp.ne' hm.ne', div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero hp.ne' hm.ne')
        (mul_ne_zero (mul_ne_zero hp.ne' hm.ne') hu.ne')).mpr
      linear_combination 2*a*b*U t*(a*U t+b)*(a*U t-b) * usq t
    · dsimp
      rw [mul_assoc]
      congr 1
      field_simp [hp.ne', hm.ne', hu.ne']
      ring

lemma cover (ha : 0 < a) (x y : ℝ) (ho : outside a x y) :
    ∃ b c t : ℝ, b = foot a x y ∧ |b| ≤ a ∧ b^2+c^2 = a^2 ∧
      0 < t ∧ path b c t = (x,y) ∧ 0 < arc b c t := by
  let L := distTo (-a) x y
  let R := distTo a x y
  let d := (L+R)/2
  let b := (L-R)/2
  have hl : L^2 = (x+a)^2+y^2 := by
    unfold L distTo
    rw [sub_neg_eq_add, Real.sq_sqrt (by positivity)]
  have hr : R^2 = (x-a)^2+y^2 := Real.sq_sqrt (by positivity)
  have lp : 0 ≤ L := Real.sqrt_nonneg _
  have rp : 0 ≤ R := Real.sqrt_nonneg _
  have hd : a < d := by
    unfold d
    rcases ho with hy | hx
    · have h1 : x+a < L := by nlinarith [sq_pos_of_ne_zero hy]
      have h2 : a-x < R := by nlinarith [sq_pos_of_ne_zero hy]
      linarith
    · rcases lt_abs.mp hx with h1 | h1
      · have h2 : x+a ≤ L := by nlinarith [sq_nonneg y]
        have h3 : x-a ≤ R := by nlinarith [sq_nonneg y]
        linarith
      · have h2 : -(x+a) ≤ L := by nlinarith [sq_nonneg y]
        have h3 : a-x ≤ R := by nlinarith [sq_nonneg y]
        linarith
  have hdb : d*b = a*x := by
    unfold d b
    linear_combination hl/4 - hr/4
  have he : d^2+b^2 = x^2+y^2+a^2 := by
    unfold d b
    linear_combination hl/2 + hr/2
  let t := Real.sqrt ((d/a)^2-1)
  have hu : 1 < d/a := (one_lt_div ha).mpr hd
  have ht2 : 0 < (d/a)^2-1 := by nlinarith
  have ht : 0 < t := Real.sqrt_pos.mpr ht2
  have htu : U t = d/a := by
    unfold U t
    rw [Real.sq_sqrt ht2.le, add_sub_cancel, Real.sqrt_sq (by linarith)]
  have hx : b*U t = x := by rw [htu]; field_simp; linarith
  have hd' : a*U t = d := by rw [htu]; field_simp
  let c := y/t
  have hy : c*t = y := div_mul_cancel₀ _ ht.ne'
  have hid : b^2+c^2 = a^2 := by
    rw [← hd', ← hx, ← hy] at he
    apply mul_right_cancel₀ (show t^2 ≠ 0 by positivity)
    linear_combination -he + (a^2-b^2) * usq t
  refine ⟨b,c,t,rfl,bound ha hid,hid,ht,Prod.ext hx hy,?_⟩
  have hm := monoArc ha hid (mem_Ici.mpr (le_refl (0:ℝ))) (show t ∈ Ici 0 from ht.le) ht
  rwa [show arc b c 0 = 0 by simp [arc]] at hm

end ChargedRod

open ChargedRod in
theorem OMA.solution : type_of% @OMA.S_mo_60766_c2.main := by
  intro a q ha hq
  refine ⟨cover ha, ?_, ?_⟩
  · intro b hb
    have h : 0 ≤ a^2-b^2 := sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_of_pos ha]))
    exact ⟨_, Real.sqrt_nonneg (a^2-b^2), by rw [Real.sq_sqrt h]; ring⟩
  · intro b c h
    exact ⟨by simp [path, U], by simp [arc], fun t => ⟨dp b c t, ds b c t⟩,
      fun _ ht => traceLine ha hq h ht, monoArc ha h, invert ha h⟩
