import OMAStatements.S_mo_370503_c2

open OMA.S_mo_370503_c2 Set Complex Filter Topology
noncomputable section
namespace PowerSolution

variable (a b d : Op) (p : State)


private lemma recurrence (m : ℕ) :
    ((m : ℂ) + 1) • coeff a b d p (m+3) = a (coeff a b d p (m+2)) + b (coeff a b d p (m+1)) + d (coeff a b d p m) := by
  rw [coeff, smul_inv_smul₀]
  exact_mod_cast (show m + 1 ≠ 0 by omega)

/- 当 m + 1 超过 ‖a‖ R + ‖b‖ R² + ‖d‖ R³ 时，下一项的加权范数
   不超过前三项的加权范数的最大值。因此只需控制有限多个初始项。 -/
private lemma bounded (R : ℝ) (hr : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, ‖coeff a b d p i‖ * R^i ≤ C := by
  have hR : 0 < R := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (‖a‖ * R + ‖b‖ * R^2 + ‖d‖ * R^3)
  let C := ∑ j ∈ Finset.range (N+3), ‖coeff a b d p j‖ * R^j
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < N + 3
    · exact Finset.single_le_sum (f := fun j => ‖coeff a b d p j‖ * R^j)
        (fun j _ => by positivity) (Finset.mem_range.mpr hi)
    obtain ⟨m, rfl⟩ : ∃ m, i = m+3 := ⟨i-3, by omega⟩
    have bound (T : Op) (j l : ℕ) (hj : j < m+3) (he : m+3 = j+l) :
        ‖T (coeff a b d p j)‖ * R^(m+3) ≤ ‖T‖ * R^l * C := by
      calc
        _ ≤ ‖T‖ * ‖coeff a b d p j‖ * R^(m+3) := by gcongr; exact T.le_opNorm _
        _ = ‖T‖ * R^l * (‖coeff a b d p j‖ * R^j) := by rw [he, pow_add]; ring
        _ ≤ _ := by gcongr; exact ih j hj
    have hm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + 1 by positivity)
    calc
      _ = ‖((m : ℂ) + 1) • coeff a b d p (m+3)‖ * R^(m+3) := by
        rw [norm_smul, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast, Nat.cast_add_one, mul_assoc]
      _ ≤ (‖a (coeff a b d p (m+2))‖ + ‖b (coeff a b d p (m+1))‖ + ‖d (coeff a b d p m)‖) * R^(m+3) := by
        rw [recurrence]
        exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) (by positivity)
      _ ≤ (‖a‖ * R + ‖b‖ * R^2 + ‖d‖ * R^3) * C := by
        simp only [add_mul]
        exact add_le_add (add_le_add (by simpa using bound a (m+2) 1 (by omega) rfl)
          (bound b (m+1) 2 (by omega) rfl)) (bound d m 3 (by omega) rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hC

private lemma converges (z : ℂ) :
    Summable fun m : ℕ => z^m • coeff a b d p (m+2) := by
  let R := 2 * ‖z‖ + 1
  have hr : 1 ≤ R := by unfold R; linarith [norm_nonneg z]
  obtain ⟨C,hC,H⟩ := bounded a b d p R hr
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C)
  intro m
  rw [norm_smul, norm_pow]
  calc
    _ ≤ (R * (1/2))^m * ‖coeff a b d p (m+2)‖ := by gcongr; unfold R; linarith
    _ = (‖coeff a b d p (m+2)‖ * R^m) * (1/2)^m := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (H (m+2))
      gcongr
      · omega

private def Y (z : ℂ) := ∑' m : ℕ, z^m • coeff a b d p (m+2)
private def V (a b d : Op) (z : ℂ) : Op := a + z • b + z^2 • d
private def term (m : ℕ) (z : ℂ) := ((m : ℂ) * z^(m-1)) • coeff a b d p (m+2)

private lemma shifted (z : ℂ) :
    HasSum (fun m : ℕ => z^m • coeff a b d p (m+1)) (z • Y a b d p z) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [coeff, pow_succ', mul_smul, Y] using
    ((converges a b d p z).hasSum.const_smul z)

private lemma shifted₂ (z : ℂ) :
    HasSum (fun m : ℕ => z^m • coeff a b d p m) (z^2 • Y a b d p z) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [coeff, pow_succ', pow_two, mul_smul] using
    ((shifted a b d p z).const_smul z)

private lemma dsum (z : ℂ) :
    HasSum (fun m => term a b d p m z) (V a b d z (Y a b d p z)) := by
  have H := ((a.hasSum (converges a b d p z).hasSum).add
    (b.hasSum (shifted a b d p z))).add (d.hasSum (shifted₂ a b d p z))
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [term, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_mul, zero_smul, Finset.sum_range_one, sub_zero, V, add_apply,
    smul_apply, map_smul, Y, mul_comm ((↑_ : ℂ) + 1), mul_smul,
    recurrence, smul_add] using H

/- 在半径 R 的开球内，导数各项的范数由正实点 R 处的对应范数控制。 -/
private lemma solution (z : ℂ) :
    HasDerivAt (Y a b d p) (V a b d z (Y a b d p z)) z := by
  let R := ‖z‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [Metric.mem_ball, R]
  rw [← (dsum a b d p z).tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m w => w^m • coeff a b d p (m+2)) (g' := term a b d p)
    (dsum a b d p (R : ℂ)).summable.norm Metric.isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected ?_ ?_ hz (converges a b d p z) hz
  · intro m w _
    simpa [term] using ((hasDerivAt_id' w).pow m).smul_const (coeff a b d p (m+2))
  · intro m w hw
    simp only [term, norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
    gcongr

private lemma unique (f g : ℝ → State)
    (hf : ∀ t : ℝ, HasDerivAt f (V a b d t (f t)) t)
    (hg : ∀ t : ℝ, HasDerivAt g (V a b d t (g t)) t)
    (he : f 0 = g 0) (x : ℝ) : f x = g x := by
  let l := min x 0 - 1
  let r := max x 0 + 1
  have h0 : (0:ℝ) ∈ Ioo l r := by unfold l r; constructor <;> grind
  have hx : x ∈ Ioo l r := by unfold l r; constructor <;> grind
  have hc : Continuous (fun t : ℝ => V a b d t) := by unfold V; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hc.continuousOn
  apply ODE_solution_unique_of_mem_Ioo (v := fun t : ℝ => ⇑(V a b d t))
    (s := fun _ => univ) (K := M.toNNReal) _ h0
    (fun t _ => ⟨hf t, mem_univ _⟩) (fun t _ => ⟨hg t, mem_univ _⟩) he hx
  intro t ht
  apply LipschitzWith.lipschitzOnWith
  apply (V a b d t).lipschitz.weaken
  exact NNReal.coe_le_coe.mp ((hM t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal _))

variable (n : ℕ) (h k : ℝ)

private lemma ode_iff (hh : h ≠ 0) (u : ℝ → State) (x : ℝ) :
    SolvesAt n h k u x ↔ HasDerivAt u (V (A n h k) B (D h) x (u x)) x := by
  have hi : I * (h : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hh)
  let w := V (A n h k) B (D h) x (u x)
  have hw : w.2 = (x : ℂ) * (u x).1 := by
    simp [w, V, A, B, D]
  have hw' : -(n : ℂ) * (u x).2 + I * h * w.1 + ((x : ℂ)^2 + k) * (u x).1 = 0 := by
    simp [w, V, A, B, D]
    have hh₁ : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
    field_simp
    ring_nf
    simp [I_sq]
  constructor
  · rintro ⟨hy,hF,he⟩
    have he' : deriv (fun t => (u t).1) x = w.1 := by
      apply mul_left_cancel₀ hi
      linear_combination he - hw'
    rw [← hw] at hF
    have hy' := hy.hasDerivAt
    rw [he'] at hy'
    exact hy'.prodMk hF
  · intro H
    have hy : HasDerivAt (fun t => (u t).1) w.1 x := by
      simpa using (hasDerivAt_const x (ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_apply H
    have hF : HasDerivAt (fun t => (u t).2) w.2 x := by
      simpa using (hasDerivAt_const x (ContinuousLinearMap.snd ℝ ℂ ℂ)).clm_apply H
    rw [hw] at hF
    exact ⟨hy.differentiableAt, hF, by rw [hy.deriv]; exact hw'⟩

private lemma initial : series n h k p 0 = p := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [coeff]
  · intro m hm
    simp [zero_pow hm]

private lemma along (x : ℝ) :
    HasDerivAt (fun t : ℝ => series n h k p t)
      (V (A n h k) B (D h) x (series n h k p x)) x := by
  simpa only [ofRealCLM_apply, ofReal_one, one_smul] using!
    (solution (A n h k) B (D h) p x).scomp x ofRealCLM.hasDerivAt

private lemma quad (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)^2 + k) (2 * (x : ℂ)) x := by
  simpa using (((hasDerivAt_id' x).pow 2).add_const k).ofReal_comp

private lemma primitive (hn : 1 ≤ n) (s : Set ℝ) (hs : IsOpen s)
    (u : ℝ → State)
    (hu : ∀ x ∈ s, (u x).2 = ((x : ℂ)^2 + k) * (u x).1 / n)
    (x : ℝ) (hx : x ∈ s) (hy : DifferentiableAt ℝ (fun t => (u t).1) x) :
    HasDerivAt (fun t => (u t).2) ((x : ℂ) * (u x).1) x ↔
      ((x : ℂ)^2 + k) * deriv (fun t => (u t).1) x = ((n : ℂ)-2) * x * (u x).1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have H := (((quad k x).mul hy.hasDerivAt).div_const (n : ℂ)).congr_of_eventuallyEq
    (f₁ := fun t => (u t).2) (eventually_of_mem (hs.mem_nhds hx) hu)
  constructor
  · intro hF
    have e := (div_eq_iff hn').mp (H.unique hF)
    linear_combination e
  · intro he
    convert! H using 1
    symm
    apply (div_eq_iff hn').mpr
    linear_combination he

private lemma bne (x : ℝ) : branch n k x ≠ 0 :=
  ofReal_ne_zero.mpr (Real.exp_pos _).ne'

private lemma db (x : ℝ) (hx : x^2 + k ≠ 0) :
    HasDerivAt (branch n k)
      (branch n k x * (((n : ℂ)-2) * x / ((x : ℂ)^2 + k))) x := by
  have H := (((((hasDerivAt_id' x).pow 2).add_const k).log hx).const_mul
    (((n : ℝ)-2)/2)).exp.ofReal_comp
  convert! H using 1
  simp [branch]
  ring

private lemma rat (y : ℝ → ℂ) (x : ℝ) (hx : x^2+k ≠ 0)
    (hy : DifferentiableAt ℝ y x) :
    HasDerivAt (fun t => y t / branch n k t) 0 x ↔
      ((x : ℂ)^2 + k) * deriv y x = ((n : ℂ)-2) * x * y x := by
  have hq : (x : ℂ)^2 + k ≠ 0 := by exact_mod_cast hx
  have hb := bne n k x
  have H := hy.hasDerivAt.div (db n k x hx) hb
  constructor
  · intro hz
    have e := H.unique hz
    field_simp at e
    linear_combination e
  · intro he
    convert! H using 1
    field_simp
    linear_combination -he

/- 对 h = 0，在正则区间上用商的导数为零求解，在奇点保留未除以 x² + k 的方程。 -/
private lemma regular (s : Set ℝ) (hs : IsOpen s) (y : ℝ → ℂ)
    (hy : ∀ x ∈ s, DifferentiableAt ℝ y x) :
    (∀ x ∈ s, ((x : ℂ)^2 + k) * deriv y x = ((n : ℂ)-2) * x * y x) ↔
    (∀ x ∈ s, x^2 + k = 0 → ((n : ℂ)-2) * x * y x = 0) ∧
    ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
      (∀ x ∈ r, x^2 + k ≠ 0) → ∃ C : ℂ, ∀ x ∈ r, y x = C * branch n k x := by
  constructor
  · intro he
    constructor
    · intro x hx hq
      rw [← he x hx, show (x : ℂ)^2 + k = 0 by exact_mod_cast hq, zero_mul]
    intro r hr hrc hrs hq
    have hd : ∀ x ∈ r, HasDerivAt (fun t => y t / branch n k t) 0 x :=
      fun x hx => (rat n k y x (hq x hx) (hy x (hrs hx))).mpr (he x (hrs hx))
    obtain ⟨C,hC⟩ := hr.exists_is_const_of_deriv_eq_zero hrc
      (f := fun t => y t / branch n k t)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv)
    exact ⟨C, fun x hx => (div_eq_iff (bne n k x)).mp (hC x hx)⟩
  · rintro ⟨h0,hr⟩ x hx
    by_cases hq : x^2 + k = 0
    · rw [h0 x hx hq, show (x : ℂ)^2 + k = 0 by exact_mod_cast hq, zero_mul]
    have he : ∀ᶠ t in 𝓝 x, t ∈ s ∧ t^2 + k ≠ 0 :=
      (eventually_mem_set.mpr (hs.mem_nhds hx)).and
        ((show ContinuousAt (fun t : ℝ => t^2 + k) x by fun_prop).eventually_ne hq)
    obtain ⟨ε,hε,hr'⟩ := Metric.eventually_nhds_iff.mp he
    obtain ⟨C,hC⟩ := hr (Metric.ball x ε) Metric.isOpen_ball
      (convex_ball x ε).isPreconnected (fun t ht => (hr' ht).1) (fun t ht => (hr' ht).2)
    apply (rat n k y x hq (hy x hx)).mp
    apply (hasDerivAt_const x C).congr_of_eventuallyEq
    exact eventually_of_mem (Metric.ball_mem_nhds x hε)
      (fun t ht => (div_eq_iff (bne n k t)).mpr (hC t ht))

end PowerSolution

open PowerSolution

theorem OMA.solution : type_of% @OMA.S_mo_370503_c2.main := by
  intro n hn h k _hk
  constructor
  · intro hh p
    have hd : Differentiable ℂ (series n h k p) :=
      fun z => (PowerSolution.solution (A n h k) B (D h) p z).differentiableAt
    refine ⟨converges (A n h k) B (D h) p, fun z _ => hd.analyticAt z,
      initial p n h k, fun x => (ode_iff n h k hh _ x).mpr (along p n h k x), ?_⟩
    intro u hu H x
    apply PowerSolution.unique (A n h k) B (D h) u (fun t : ℝ => series n h k p t)
      (fun t => (ode_iff n h k hh u t).mp (H t)) (along p n h k) _ x
    simpa using hu.trans (initial p n h k).symm
  · intro hh s hs u
    subst h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    constructor
    · intro H
      have hy := fun x hx => (H x hx).1
      have hu : ∀ x ∈ s, (u x).2 = ((x : ℂ)^2 + k) * (u x).1 / n := by
        intro x hx
        apply (eq_div_iff hn').mpr
        have e := (H x hx).2.2
        simp only [ofReal_zero, mul_zero, zero_mul, add_zero] at e
        linear_combination -e
      obtain ⟨h0,hr⟩ := (regular n k s hs (fun t => (u t).1) hy).mp
        (fun x hx => (primitive n k hn s hs u hu x hx (hy x hx)).mp (H x hx).2.1)
      exact ⟨fun x hx => ⟨hy x hx, hu x hx, h0 x hx⟩, hr⟩
    · rintro ⟨H,hr⟩ x hx
      have hy := fun t ht => (H t ht).1
      have hu := fun t ht => (H t ht).2.1
      have he := (regular n k s hs (fun t => (u t).1) hy).mpr
        ⟨fun t ht => (H t ht).2.2, hr⟩
      refine ⟨hy x hx, (primitive n k hn s hs u hu x hx (hy x hx)).mpr (he x hx), ?_⟩
      simp only [ofReal_zero, mul_zero, zero_mul, add_zero]
      linear_combination -((eq_div_iff hn').mp (hu x hx))

end
