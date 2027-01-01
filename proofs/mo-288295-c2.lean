import OMAStatements.S_mo_288295_c2

open Filter Topology Matrix OMA.S_mo_288295_c2
noncomputable section

private theorem firstMoment {ι : Type} [DecidableEq ι] (a : ι) (r : ι → ℝ)
    (hr : ∀ b, b ≠ a → r b ≠ r a) (s : Finset ι) (ha : a ∈ s)
    (w : ι → ℝ) (hw : w a ≠ 0) :
    ∃ n < s.card, ∑ i ∈ s, w i * r i ^ n ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : ∀ i ∈ s, i = a
    · have he : s = {a} := by
        ext i
        simp only [Finset.mem_singleton]
        exact ⟨hs i, fun h => h.symm ▸ ha⟩
      subst s
      exact ⟨0, by simp, by simp [hw]⟩
    push Not at hs
    obtain ⟨b,hb,hba⟩ := hs
    obtain ⟨n,hn,hne⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
      (Finset.mem_erase.mpr ⟨Ne.symm hba,ha⟩) (fun i => w i * (r i - r b))
      (mul_ne_zero hw (sub_ne_zero.mpr (Ne.symm (hr b hba))))
    rw [Finset.card_erase_of_mem hb] at hn
    by_contra! hz
    apply hne
    calc
      _ = ∑ i ∈ s, w i * (r i - r b) * r i ^ n :=
        by rw [← Finset.sum_erase_add _ _ hb]; simp
      _ = (∑ i ∈ s, w i * r i ^ (n+1)) - (∑ i ∈ s, w i * r i ^ n) * r b := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hz n (by omega), hz (n+1) (by omega)]; ring

variable {d p : ℕ} (x : Fin p → EuclideanSpace ℝ (Fin d))

private theorem derivatives (n : ℕ) :
    iteratedDeriv n (fun l => (kernel x l).det) =
      fun l => ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * rate x σ ^ n * Real.exp (l * rate x σ) := by
  induction n with
  | zero =>
    funext l
    simp only [iteratedDeriv_zero, det_apply', kernel, of_apply, rate, Finset.mul_sum, Real.exp_sum, pow_zero, mul_one]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext l
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro σ _
    convert! (((hasDerivAt_id' l).mul_const (rate x σ)).exp.const_mul
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * rate x σ ^ n)) using 1
    ring

private theorem analyticDet (A : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (h : ∀ i j, AnalyticAt ℝ (fun l => A l i j) 0) :
    AnalyticAt ℝ (fun l => (A l).det) 0 := by
  simp only [det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  exact fun i _ => h _ _


theorem OMA.solution : type_of% @OMA.S_mo_288295_c2.main := by
  classical
  intro d p hp x hx
  have hr : ∀ σ : Equiv.Perm (Fin p), σ ≠ 1 → rate x σ ≠ rate x 1 := by
    intro σ hσ
    have he : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    obtain ⟨i,hi⟩ := he
    have hneg : rate x σ < 0 := by
      apply Finset.sum_neg' (fun _ _ => neg_nonpos.mpr (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, neg_lt_zero.mpr
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.ne hi))))⟩
    have h0 : rate x 1 = 0 := by simp [rate]
    exact h0.symm ▸ hneg.ne
  have hex : ∃ n, n < p.factorial ∧ moment x n ≠ 0 := by
    simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, moment] using
      firstMoment 1 (rate x) hr Finset.univ (Finset.mem_univ _)
        (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ)) (by simp)
  have hd (n : ℕ) : iteratedDeriv n (fun l => (kernel x l).det) 0 = moment x n := by
    simp [derivatives, moment]
  obtain ⟨n,hn,hm⟩ := hex
  constructor
  · have H : ∃ k, moment x k ≠ 0 := ⟨n,hm⟩
    have least : IsLeast {k | moment x k ≠ 0} (Nat.find H) :=
      ⟨Nat.find_spec H, fun _ h => Nat.find_min' H h⟩
    exact ⟨_, lt_of_le_of_lt (Nat.find_min' H hm) hn, least, by simpa only [hd] using least⟩
  let D := fun l => (kernel x l).det
  let A := fun l i j => (kernel x l).adjugate i j
  have hk (i j : Fin p) : AnalyticAt ℝ (fun l => kernel x l i j) 0 :=
    (analyticAt_id.mul analyticAt_const).rexp
  have hD : AnalyticAt ℝ D 0 := analyticDet _ hk
  have hA : AnalyticAt ℝ A 0 := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    simp only [Matrix.adjugate_apply]
    apply analyticDet
    intro u v
    by_cases h : u = j
    · simp only [Matrix.updateRow_apply, if_pos h]
      exact analyticAt_const
    · simp only [Matrix.updateRow_apply, if_neg h]
      exact hk u v
  have dn : analyticOrderAt D 0 ≠ ⊤ := by
    intro h
    apply hm
    rw [← hd]
    have hz : D =ᶠ[𝓝 0] fun _ => 0 := analyticOrderAt_eq_top.mp h
    change iteratedDeriv n D 0 = 0
    rw [hz.iteratedDeriv_eq n]
    simp
  have an : analyticOrderAt A 0 ≠ ⊤ := by
    intro h
    apply dn
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [analyticOrderAt_eq_top.mp h] with l hl
    have ha : (kernel x l).adjugate = 0 := by
      ext i j
      exact congrFun (congrFun hl i) j
    let i : Fin p := ⟨0, by omega⟩
    have he := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i i)
      (Matrix.mul_adjugate (kernel x l))
    simpa [D, ha] using he.symm
  obtain ⟨g,hg,g0,ge⟩ := hD.analyticOrderAt_ne_top.mp dn
  obtain ⟨u,hu,u0,ue⟩ := hA.analyticOrderAt_ne_top.mp an
  let a := analyticOrderNatAt D 0
  let b := analyticOrderNatAt A 0
  refine ⟨(a : ℤ) - b, (g 0)⁻¹ • Matrix.of (u 0), ?_, ?_⟩
  · exact smul_ne_zero (inv_ne_zero g0) (fun h => u0 (Matrix.of.injective h))
  have co : Continuous (fun f : Fin p → Fin p → ℝ => Matrix.of f) :=
    continuous_matrixOf.mpr continuous_id
  have ht : ContinuousAt (fun l => (g l)⁻¹ • Matrix.of (u l)) 0 :=
    (hg.continuousAt.inv₀ g0).smul (co.continuousAt.comp hu.continuousAt)
  apply (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr'
  filter_upwards [ge.filter_mono nhdsWithin_le_nhds, ue.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with l gl ul hl
  have hnz : l ≠ 0 := ne_of_gt hl
  change D l = (l - 0) ^ a • g l at gl
  change A l = (l - 0) ^ b • u l at ul
  have ha : (kernel x l).adjugate = l ^ b • Matrix.of (u l) := by
    rw [sub_zero] at ul
    rw [Matrix.smul_of]
    exact congrArg Matrix.of ul
  rw [Matrix.inv_def, Ring.inverse_eq_inv, ha, zpow_sub₀ hnz, zpow_natCast, zpow_natCast]
  change (g l)⁻¹ • Matrix.of (u l) = _ • (D l)⁻¹ • _
  rw [gl, sub_zero, smul_eq_mul, smul_smul, smul_smul]
  congr 1
  rw [_root_.mul_inv_rev]
  field_simp
