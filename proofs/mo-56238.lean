import OMAStatements.S_mo_56238

section
open OMA.S_mo_56238 Set MeasureTheory

variable {A : Op} {q Ω : ℝ} {f : ℝ → ℝ} {z : State}

theorem propDeriv (A : Op) (t : ℝ) : HasDerivAt (prop A) (A * prop A t) t :=
  hasDerivAt_exp_smul_const' A t

theorem propCont (A : Op) : Continuous (prop A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (propDeriv A t).continuousAt

theorem propInv (A : Op) (t : ℝ) (u : State) : prop A t (prop A (-t) u) = u := by
  let : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℝ Op
  rw [← mul_apply_eq_comp,prop,prop,neg_smul t A,
    ← NormedSpace.exp_add_of_commute (Commute.refl (t • A)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero,one_apply_eq_self]

theorem expSum (x : ℝ) : HasSum (fun n : ℕ ↦ x^n/(n.factorial:ℝ)) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

theorem propBound {t T : ℝ} (ht : |t| ≤ T) : ‖prop A t‖ ≤ Real.exp (T*‖A‖) := by
  rw [prop,NormedSpace.exp_eq_tsum ℝ]
  refine tsum_of_norm_bounded (expSum _) fun n ↦ ?_
  rw [norm_smul,norm_inv,RCLike.norm_natCast,inv_mul_eq_div]
  gcongr
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_smul_le t A).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) _)

theorem normZ (c : ℝ) : ‖((0:ℝ),c)‖ = |c| := by simp [Prod.norm_def]

theorem pulseNorm (q Ω t : ℝ) : ‖pulse q Ω t‖ ≤ |q| *Ω^2/2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
    change ‖((0:ℝ),q*Ω^2/2*Real.cos (Ω*t)*z.1)‖ ≤ _
    rw [normZ]
    simp only [abs_mul,abs_div,abs_pow,sq_abs,Nat.abs_ofNat]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      (norm_fst_le z) (abs_nonneg _) (by positivity)

theorem intCont (A : Op) (q Ω : ℝ) : Continuous (interaction A q Ω) :=
  (((propCont A).comp continuous_neg).mul (by
    unfold pulse
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk (by fun_prop)))).mul (propCont A)

theorem intBound {T s : ℝ} (hs : |s| ≤ T) :
    ‖interaction A q Ω s‖ ≤ Real.exp (T*‖A‖)^2*(|q| *Ω^2/2) :=
  norm_mul₃_le.trans ((mul_le_mul (mul_le_mul (propBound (by simpa)) (pulseNorm ..)
    (norm_nonneg _) (by positivity)) (propBound hs) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem rhsEq (β a q Ω : ℝ) (f : ℝ → ℝ) (t : ℝ) (z : State) :
    rhs β a q Ω f t z = (base β a Ω + pulse q Ω t) z + (0,f t) := by
  ext <;> simp [rhs,base,pulse]; ring

theorem forceCont (A : Op) (hf : Continuous f) : Continuous (fun t ↦ prop A (-t) (0,f t)) :=
  ((propCont A).comp continuous_neg).clm_apply (continuous_const.prodMk hf)

theorem termCont (hf : Continuous f) : ∀ n, Continuous (term A q Ω f z n)
  | 0 => continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ ↦ (forceCont A hf).intervalIntegrable ..) 0)
  | n+1 => intervalIntegral.continuous_primitive
      (fun _ _ ↦ ((intCont A q Ω).clm_apply (termCont hf n)).intervalIntegrable ..) 0

theorem termBound {T H : ℝ} (bh : ∀ s, |s| ≤ T → |f s| ≤ H) (n : ℕ) (t : ℝ) (ht : |t| ≤ T) :
    let E := Real.exp (T*‖A‖)
    let K := E^2*(|q| *Ω^2/2)
    ‖term A q Ω f z n t‖ ≤ (K*|t|)^n/(n.factorial:ℝ)*(‖z‖+T*E*H) := by
  intro E K
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (bh 0 (by simpa))
  induction n generalizing t with
  | zero =>
    simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E*H) fun s hs ↦ ?_).trans ?_
    · have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      exact (prop A (-s)).le_of_opNorm_le_of_le (propBound (by simpa using hst.trans ht))
        ((normZ _).trans_le (bh s (hst.trans ht)))
    · rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left ht (mul_nonneg (Real.exp_pos _).le hH)).trans_eq (by ring)
  | succ n ih =>
    rw [term,intervalIntegral.norm_intervalIntegral_eq]
    refine (norm_integral_le_of_norm_le (g := fun s ↦ K^(n+1)/n.factorial*(‖z‖+T*E*H)*|s-0|^n)
      (Continuous.integrableOn_uIoc (by fun_prop))
      ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_)).trans_eq ?_
    · have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      refine ((interaction A q Ω s).le_of_opNorm_le_of_le (a := K)
        (intBound (hst.trans ht)) (ih s (hst.trans ht))).trans_eq ?_
      rw [sub_zero]; ring
    · rw [integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,sub_zero]
      push_cast
      field_simp
      ring

theorem localForcing (hf : Continuous f) (T : ℝ) : ∃ H, ∀ s, |s| ≤ T → |f s| ≤ H :=
  ((isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hf.continuousOn).imp
    fun _ h s hs ↦ h s (abs_le.1 hs)

theorem sumTerm (hf : Continuous f) (t : ℝ) : Summable (fun n ↦ term A q Ω f z n t) := by
  obtain ⟨H,bh⟩ := localForcing hf |t|
  exact ((expSum _).summable.mul_right _).of_norm_bounded fun n ↦ termBound bh n t le_rfl

theorem transformedDeriv (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑' n, term A q Ω f z n s)
      (prop A (-t) (0,f t)+interaction A q Ω t (∑' n, term A q Ω f z n t)) t := by
  let R := |t|+1
  have ht : t ∈ Ioo (-R) R := abs_lt.1 (lt_add_one _)
  obtain ⟨H,bh⟩ := localForcing hf R
  let K := Real.exp (R*‖A‖)^2*(|q| *Ω^2/2)
  let C := ‖z‖+R*Real.exp (R*‖A‖)*H
  have hR : 0 ≤ R := (abs_nonneg t).trans (abs_lt.2 ht).le
  have hH : 0 ≤ H := (abs_nonneg _).trans (bh t (abs_lt.2 ht).le)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have tail : HasDerivAt (fun s ↦ ∑' n, term A q Ω f z (n+1) s)
      (∑' n, interaction A q Ω t (term A q Ω f z n t)) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := fun n s ↦ interaction A q Ω s (term A q Ω f z n s))
      (((expSum (K*R)).summable.mul_right C).mul_left K) isOpen_Ioo isPreconnected_Ioo
      (fun n s _ ↦ (((intCont A q Ω).clm_apply (termCont hf n)).integral_hasStrictDerivAt 0 s).hasDerivAt)
      (fun n s hs ↦ ?_) ht ((summable_nat_add_iff 1).2 (sumTerm hf t)) ht
    have lim : |s| ≤ R := (abs_lt.2 hs).le
    exact (interaction A q Ω s).le_of_opNorm_le_of_le (intBound lim)
      ((termBound bh n s lim).trans (by gcongr))
  rw [funext fun s ↦ (sumTerm hf s).tsum_eq_zero_add,(interaction A q Ω t).map_tsum (sumTerm hf t)]
  exact (((forceCont A hf).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z).add tail

theorem initVal : solution A q Ω f z 0 = z := by
  rw [solution,tsum_eq_single 0]
  · simp [prop,term]
  · rintro (_|n) h <;> simp_all [term]

theorem solDeriv (β a q Ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (z : State) (t : ℝ) :
    let V := solution (base β a Ω) q Ω f z
    HasDerivAt V (rhs β a q Ω f t (V t)) t := by
  refine ((propDeriv _ t).clm_apply (transformedDeriv hf t)).congr_deriv ?_
  simp only [rhsEq,solution,interaction,map_add,mul_apply_eq_comp,add_apply,propInv]
  abel

theorem resid (β a q Ω : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (z : State)
    (T δ ε : ℝ) (Z Z' : ℝ → State) (_ : 0 ≤ T) (hz : ‖Z 0-z‖ ≤ δ)
    (hZ : ∀ s ∈ Icc 0 T, HasDerivAt Z (Z' s) s ∧ ‖Z' s-rhs β a q Ω f s (Z s)‖ ≤ ε) :
    let A := base β a Ω
    let V := solution A q Ω f z
    ∀ t ∈ Icc 0 T, ‖Z t-V t‖ ≤ gronwallBound δ (‖A‖+|q| *Ω^2/2) ε t := by
  intro A V t ht
  have lip s : LipschitzWith ⟨‖A‖+|q| *Ω^2/2, by positivity⟩ (rhs β a q Ω f s) :=
    .of_dist_le_mul fun x y ↦ by
      simp only [rhsEq,dist_add_right]
      simp only [dist_eq_norm,← map_sub]
      exact (A+pulse q Ω s).le_of_opNorm_le
        ((norm_add_le _ _).trans (add_le_add_right (pulseNorm ..) _)) _
  have dv := solDeriv β a q Ω hf z
  have h := dist_le_of_approx_trajectories_ODE (f:=Z) (g:=V) lip
    (HasDerivAt.continuousOn fun s hs ↦ (hZ s hs).1)
    (fun s hs ↦ (hZ s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    (fun s hs ↦ by simpa only [dist_eq_norm] using (hZ s (Ico_subset_Icc_self hs)).2)
    (HasDerivAt.continuousOn fun s _ ↦ dv s)
    (fun s _ ↦ (dv s).hasDerivWithinAt)
    (fun _ _ ↦ (dist_self _).le)
    (show dist (Z 0) (V 0) ≤ δ by simpa [V,initVal,dist_eq_norm] using hz) t ht
  rwa [dist_eq_norm,add_zero,sub_zero] at h

theorem OMA.solution : type_of% @OMA.S_mo_56238.main := by
  intro β a q Ω f z hf A V
  refine ⟨initVal, sumTerm hf, solDeriv β a q Ω hf z, ?_, resid β a q Ω hf z, ?_, ?_⟩
  · intro T H _ _ bh E K C N t ht
    have h := tsum_of_norm_bounded (((hasSum_nat_add_iff' N).2 (expSum (K*|t|))).mul_right C)
      fun n ↦ termBound bh (n+N) t ht
    rw [((hasSum_nat_add_iff' N).2 (sumTerm hf t).hasSum).tsum_eq] at h
    change ‖prop A t _ - prop A t _‖ ≤ _
    rw [← map_sub]
    exact ((prop A t).le_of_opNorm_le_of_le (propBound ht) h).trans_eq (by ring)
  · intro ω t m u v
    have dm := (show DifferentiableAt ℝ m t by dsimp only [m]; fun_prop).hasDerivAt
    have h := (hasDerivAt_id t).const_mul ω
    rw [show deriv u t = _ from (h.cos.mul dm).deriv,show deriv v t = _ from (h.sin.mul dm).deriv]
    dsimp [u,v]
    linear_combination ω*(m t)^2*Real.sin_sq_add_cos_sq (ω*t)
  · intro F t κ d b D c U S Z hk hD ht
    have one : κ*c=F := by dsimp [c]; field_simp
    have two : d*U+b*S=Ω^2*c/2 := by dsimp [U,S]; field_simp; dsimp only [D]
    have three : d*S-b*U=0 := by dsimp [U,S]; ring
    let Z' : ℝ → State := fun s ↦ ((Z s).2,-q*Ω^2*(U*Real.cos (Ω*s)+S*Real.sin (Ω*s)))
    apply resid β a q Ω (f:=fun _ ↦ F) continuous_const (Z 0) t 0 _ Z Z' ht (by simp) _ t ⟨ht,le_rfl⟩
    intro s _
    have cs := ((hasDerivAt_id s).const_mul Ω).cos
    have sn := ((hasDerivAt_id s).const_mul Ω).sin
    constructor
    · have x := (((cs.const_mul U).add (sn.const_mul S)).const_mul q).const_add c
      have v := ((sn.const_mul (-U)).add (cs.const_mul S)).const_mul (q*Ω)
      exact (x.prodMk v).congr_deriv (by ext <;> dsimp [Z',Z,OMA.S_mo_56238.harmonic] <;> ring)
    · have eq : Z' s-rhs β a q Ω (fun _ ↦ F) s (Z s) =
          (0,-q^2*Ω^2/2*Real.cos (Ω*s)*(U*Real.cos (Ω*s)+S*Real.sin (Ω*s))) := by
        refine Prod.ext (sub_self _) ?_
        dsimp [Z',Z,OMA.S_mo_56238.harmonic,rhs]
        dsimp only [d,b,κ] at one two three
        linear_combination one + q*Real.cos (Ω*s)*two + q*Real.sin (Ω*s)*three
      rw [eq,normZ]
      simp only [abs_mul,abs_div,abs_neg,abs_pow,sq_abs,Nat.abs_ofNat]
      refine mul_le_mul (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
        ((abs_add_le ..).trans ?_) (abs_nonneg _) (by positivity)
      simp only [abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

end
