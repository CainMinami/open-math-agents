import OMAStatements.S_mo_299520_c2
open Set MeasureTheory OMA.S_mo_299520_c2
open intervalIntegral
namespace GronwallMO
variable {T k t : ℝ} {f g : ℝ → ℝ}

private lemma ker (hf : Data T f) (k t : ℝ) :
    Data T (fun u => Real.exp (-(k * (t-u))) * f u) :=
  ⟨ContinuousOn.mul (by fun_prop) hf.1, fun u hu =>
    mul_nonneg (Real.exp_pos _).le (hf.2 u hu)⟩

private lemma intg (hf : Data T f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.1.mono (Icc_subset_Icc ha hb)

private lemma factor (f : ℝ → ℝ) (k t : ℝ) :
    D k f t = Real.exp (-(k*t)) * ∫ u in 0..t, Real.exp (k*u) * f u := by
  rw [D, ← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

private lemma prodD (hT : 0 ≤ T) (hf : Data T f) (k : ℝ) :
    Data T (fun u => f u * D k f u) := by
  constructor
  · apply hf.1.mul
    simp_rw [show D k f = fun t => Real.exp (-(k*t)) *
      ∫ u in 0..t, Real.exp (k*u) * f u from funext (factor f k)]
    apply ContinuousOn.mul (by fun_prop)
    have h : ContinuousOn (fun u => Real.exp (k*u) * f u) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact ContinuousOn.mul (by fun_prop) hf.1
    simpa only [uIcc_of_le hT] using continuousOn_primitive_interval h.integrableOn_uIcc
  · intro u hu
    apply mul_nonneg (hf.2 _ hu)
    exact integral_nonneg hu.1 fun x hx => (ker hf k u).2 x ⟨hx.1, hx.2.trans hu.2⟩

private lemma monoD (hf : Data T f) (hg : Data T g) (ht : t ∈ Icc 0 T)
    (h : ∀ u ∈ Icc 0 t, f u ≤ g u) (k : ℝ) : D k f t ≤ D k g t :=
  integral_mono_on ht.1 (intg (ker hf k t) le_rfl ht.1 ht.2)
    (intg (ker hg k t) le_rfl ht.1 ht.2)
    fun u hu => mul_le_mul_of_nonneg_left (h u hu) (Real.exp_pos _).le

private lemma dc (hk : 0 < k) (B t : ℝ) :
    D k (fun _ => B) t = B / k * (1 - Real.exp (-(k*t))) := by
  rw [factor, intervalIntegral.integral_mul_const, integral_comp_mul_left Real.exp hk.ne',
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, Real.exp_neg]
  field_simp

private lemma con {B : ℝ} (hB : 0 ≤ B) (T : ℝ) : Data T (fun _ => B) :=
  ⟨continuousOn_const, fun _ _ => hB⟩

private lemma jc (hk : 0 < k) {B : ℝ} (hB : 0 < B) (ht : t ∈ Icc 0 T) :
    J k (fun _ => B) t ≤ (B/k)^2 * (1 - Real.exp (-(k*t))) := by
  have h := monoD (prodD (ht.1.trans ht.2) (con hB.le T) k)
    (con (show 0 ≤ B * (B/k) by positivity) T) ht (by
      intro u _
      rw [dc hk]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (Real.exp_pos _).le)) hB.le) k
  rw [dc hk, show B * (B/k) / k = (B/k)^2 by ring] at h
  exact h

private lemma monoJ (hf : Data T f) (hg : Data T g) (ht : t ∈ Icc 0 T)
    (h : ∀ u ∈ Icc 0 t, f u ≤ g u) (k : ℝ) : J k f t ≤ J k g t := by
  have hT := ht.1.trans ht.2
  apply monoD (prodD hT hf k) (prodD hT hg k) ht
  intro u hu
  have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
  exact mul_le_mul (h u hu)
    (monoD hf hg hu' (fun s hs => h s ⟨hs.1, hs.2.trans hu.2⟩) k)
    (integral_nonneg hu.1 fun s hs => (ker hf k u).2 s ⟨hs.1, hs.2.trans hu'.2⟩)
    (hg.2 u hu')

private lemma comparison {C : ℝ} {a p b : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 < C)
    (hp : Subsolution T C k a p) (hb : Data T b)
    (hs : ∀ u ∈ Icc 0 T, a u + C * J k b u < b u) :
    ∀ u ∈ Icc 0 T, p u < b u := by
  have start : p 0 < b 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
    simpa [J,D] using (hp.2 0 h0).trans_lt (by
      simpa [J,D] using hs 0 h0 : a 0 + C * J k p 0 < b 0)
  have root : ∀ u ∈ Icc 0 T, b u ≤ p u → ∃ x ∈ Icc 0 u, p x - b x = 0 := by
    intro u hu h
    exact intermediate_value_Icc hu.1
      ((hp.1.1.sub hb.1).mono (Icc_subset_Icc le_rfl hu.2))
      (show (0 : ℝ) ∈ Icc (p 0 - b 0) (p u - b u) from
        ⟨sub_nonpos.mpr start.le, sub_nonneg.mpr h⟩)
  intro u hu
  by_contra! he
  obtain ⟨x,hx,hz⟩ := root u hu he
  have closed := (hp.1.1.sub hb.1).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0 : ℝ)))
  obtain ⟨v,hv,hl⟩ := (isCompact_Icc.inter_right closed).exists_isLeast
    ⟨x, ⟨hx.1,hx.2.trans hu.2⟩, ⟨hx.1,hx.2.trans hu.2⟩, hz⟩
  have hvT : v ∈ Icc 0 T := hv.1
  have eq : p v - b v = 0 := hv.2.2
  have bound : ∀ y ∈ Icc 0 v, p y ≤ b y := by
    intro y hy
    rcases hy.2.eq_or_lt with rfl | hlt
    · exact (sub_eq_zero.mp eq).le
    by_contra! h
    obtain ⟨z,hz',ez⟩ := root y ⟨hy.1,hy.2.trans hvT.2⟩ h.le
    have zT : z ∈ Icc 0 T := ⟨hz'.1,hz'.2.trans (hy.2.trans hvT.2)⟩
    exact (hlt.not_ge (le_trans (hl ⟨zT,zT,ez⟩) hz'.2))
  have h := monoJ hp.1 hb hvT bound k
  exact (ne_of_lt ((hp.2 v hvT).trans_lt ((add_le_add_right
    (mul_le_mul_of_nonneg_left h hc.le) (a v)).trans_lt (hs v hvT)))) (sub_eq_zero.mp eq)

private lemma lower (hf : Data 1 f) (ht : t ∈ Icc 0 1)
    {l L : ℝ} (hl : 0 ≤ l) (hlt : l ≤ t) (hL : 0 ≤ L)
    (h : ∀ u ∈ Icc l t, L ≤ f u) :
    (t-l) * (Real.exp (-1) * L) ≤ D 1 f t := by
  have g := ker hf 1 t
  have h₁ := intg g hl hlt ht.2
  have h₂ := intg g le_rfl ht.1 ht.2
  have h₃ := intervalIntegral.integral_mono_interval hl hlt le_rfl
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact g.2 x ⟨hx.1.le,hx.2.trans ht.2⟩) h₂
  apply le_trans _ h₃
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply integral_mono_on hlt intervalIntegrable_const h₁
  intro u hu
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2,hu.1]))
    (h u hu) hL (Real.exp_pos _).le

private lemma unbounded :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ R : ℝ, ∃ p : ℝ → ℝ,
      Subsolution 1 C 1 (fun _ => M) p ∧ R < p 1 := by
  let E := Real.exp (-1)
  have hE : 0 < E := Real.exp_pos _
  let C := 81 / E^2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,9,hc,by norm_num,?_⟩
  intro R
  let d := 1 + 1 / (|R| + 1)
  have hd : 1 < d := lt_add_of_pos_right _ (by positivity)
  let p := fun t : ℝ => 1 / (d-t)^2
  have hp : Data 1 p := by
    constructor
    · exact continuousOn_const.div (by fun_prop) (fun x hx =>
        pow_ne_zero _ (sub_pos.mpr (hx.2.trans_lt hd)).ne')
    · intro x _
      unfold p
      positivity
  refine ⟨p,⟨hp,?_⟩,?_⟩
  · intro t ht
    let r := d-t
    have hr : 0 < r := sub_pos.mpr (ht.2.trans_lt hd)
    by_cases hs : t < 2*r
    · have hr' : 1 < 3*r := by unfold r at *; linarith
      have small : p t ≤ 9 := by
        change 1 / r^2 ≤ 9
        rw [div_le_iff₀ (by positivity : 0 < r^2)]
        nlinarith
      have hj : 0 ≤ J 1 p t := integral_nonneg ht.1 fun x hx =>
        (ker (prodD zero_le_one hp 1) 1 t).2 x ⟨hx.1,hx.2.trans ht.2⟩
      exact small.trans (le_add_of_nonneg_right (mul_nonneg hc.le hj))
    let L := 1 / (9*r^2)
    have hL : 0 < L := by unfold L; positivity
    have low : ∀ u ∈ Icc (t-2*r) t, L ≤ p u := by
      intro u hu
      apply one_div_le_one_div_of_le (pow_pos (sub_pos.mpr (hu.2.trans_lt
        (ht.2.trans_lt hd))) 2)
      have h1 : d-u ≤ 3*r := by unfold r at *; linarith [hu.1]
      nlinarith [show u < d from hu.2.trans_lt (ht.2.trans_lt hd)]
    have hj : r * (E * (L * (r * (E * L)))) ≤ J 1 p t := by
      have hh := lower (prodD zero_le_one hp 1) ht
        (l := t-r) (L := L * (r * (E * L))) (by linarith) (by linarith)
        (by positivity) (by
          intro u hu
          have hu' : u ∈ Icc 0 1 := ⟨by linarith [hu.1], hu.2.trans ht.2⟩
          have hi := lower hp hu' (l := u-r) (L := L) (by linarith [hu.1])
            (by linarith) hL.le (fun x hx =>
              low x ⟨by linarith [hx.1,hu.1],hx.2.trans hu.2⟩)
          rw [sub_sub_cancel] at hi
          exact mul_le_mul (low u ⟨by linarith [hu.1],hu.2⟩) hi
            (by positivity) (hp.2 u hu'))
      rw [sub_sub_cancel] at hh
      exact hh
    apply le_add_of_nonneg_of_le (by norm_num : (0:ℝ) ≤ 9)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hj hc.le)
    change 1 / r^2 = 81 / E^2 * _
    unfold L
    field_simp
    ring
  · simp only [p,d,add_sub_cancel_left,one_div,inv_pow,inv_inv]
    nlinarith [le_abs_self R,abs_nonneg R]

end GronwallMO
open GronwallMO

theorem OMA.solution : type_of% @OMA.S_mo_299520_c2.main := by
  refine ⟨?_,unbounded⟩
  intro T C k a p hT hc hk _ hp
  refine ⟨fun _ hb hs => comparison hT hc hp hb hs,?_⟩
  intro B hB ha t ht
  have hcomp := comparison hT hc hp (con hB.le T) (by
    intro u hu
    have h := (jc hk hB hu).trans_lt (mul_lt_of_lt_one_right
      (by positivity) (sub_lt_self _ (Real.exp_pos _)))
    exact lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_left h hc) _) (ha u hu))
  have h := (monoJ hp.1 (con hB.le T) ht
    (fun u hu => (hcomp u ⟨hu.1,hu.2.trans ht.2⟩).le) k).trans (jc hk hB ht)
  rw [mul_assoc C]
  exact (hp.2 t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left h hc.le) _)
