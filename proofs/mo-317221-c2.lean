import OMAStatements.S_mo_317221_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open OMA.S_mo_317221_c2

namespace Overshoot

noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

abbrev Path := ℕ → ℝ

def tail (w : Path) : Path := fun i => w (i + 1)

lemma splitLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : Path => (w 0, tail w)) (paths ν) (ν.prod (paths ν)) := by
  have hi : iIndepFun (fun (i : ℕ) (w : Path) => w i) (paths ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (fun _ => measurable_id)
  have ht : Measurable tail := by unfold tail; fun_prop
  have hind : IndepFun (fun w : Path => w 0) tail (paths ν) := by
    refine IndepFun.indepFun_process (Y := fun i (w : Path) => w (i + 1))
      (by fun_prop) (by fun_prop) ?_
    intro I
    let J := I.image Nat.succ
    have hd : Disjoint ({0} : Finset ℕ) J := by simp [J]
    let a : ({0} : Finset ℕ) := ⟨0, by simp⟩
    let b : I → J := fun i => ⟨i.val.succ, Finset.mem_image_of_mem _ i.property⟩
    have hφ : Measurable (fun x : ({0} : Finset ℕ) → ℝ => x a) := by fun_prop
    have hψ : Measurable (fun (z : J → ℝ) (i : I) => z (b i)) := by fun_prop
    exact (hi.indepFun_finset _ _ hd (by fun_prop)).comp hφ hψ
  refine ⟨by fun_prop, ?_⟩
  rw [hind.map_prod_eq_prod_map_map ((measurable_pi_apply 0).aemeasurable) ht.aemeasurable]
  have hm : (paths ν).map tail = paths ν :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) Nat.succ_injective
  rw [hm, paths, Measure.infinitePi_map_eval]

/- g 取常数 1 时记录是否上穿，取恒等映射时记录超越量。 -/
def pay (g : ℝ → ℝ) : ℕ → ℝ → Path → ℝ
  | 0, _, _ => 0
  | n+1, y, w => if y < w 0 then g (w 0 - y) else pay g n (y - w 0) (tail w)

variable {g : ℝ → ℝ} {y : ℝ}

lemma pay_meas (hg : Measurable g) (n : ℕ) :
    Measurable (fun z : ℝ × Path => pay g n z.1 z.2) := by
  induction n with
  | zero => simp only [pay]; fun_prop
  | succ n ih =>
    simp only [pay]
    refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    exact ih.comp (f := fun z : ℝ × Path => (z.1 - z.2 0, tail z.2)) (by unfold tail; fun_prop)

lemma meas (hg : Measurable g) (n : ℕ) (y : ℝ) : Measurable (pay g n y) :=
  (pay_meas hg n).comp (f := fun w => (y,w)) (by fun_prop)

def BoundedPay (g : ℝ → ℝ) := ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (0 : ℝ) 1

lemma pay_bound (hb : BoundedPay g) (hy : 0 ≤ y) {w : Path}
    (hw : ∀ i, w i ≤ 1) (n : ℕ) : pay g n y w ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing y w with
  | zero => simp [pay]
  | succ n ih =>
    rw [pay]
    split_ifs with h
    · exact hb _ ⟨sub_nonneg.mpr h.le, (sub_le_self _ hy).trans (hw 0)⟩
    · exact ih (sub_nonneg.mpr (le_of_not_gt h)) (fun i => hw (i+1))

variable (hs : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1)
include hs

lemma steps : ∀ᵐ w ∂paths ν, ∀ i, w i ≤ 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae
    (hs.mono fun _ hx => hx.2)

lemma pay_norm (hb : BoundedPay g) (hy : 0 ≤ y) (n : ℕ) :
    ∀ᵐ w ∂paths ν, ‖pay g n y w‖ ≤ 1 := by
  filter_upwards [steps hs] with w hw
  have h := pay_bound hb hy hw n
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma pay_int (hg : Measurable g) (hb : BoundedPay g) (hy : 0 ≤ y) (n : ℕ) :
    Integrable (pay g n y) (paths ν) :=
  .of_bound (meas hg n y).aestronglyMeasurable 1 (pay_norm hs hb hy n)

def mean (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : ℝ → ℝ) (n : ℕ) (y : ℝ) :=
  ∫ w, pay g n y w ∂paths ν

lemma step (hg : Measurable g) (hb : BoundedPay g) (hy : 0 ≤ y) (n : ℕ) :
    let f := fun x => if y < x then g (x - y) else mean ν g n (y - x)
    Integrable f ν ∧ mean ν g (n+1) y = ∫ x, f x ∂ν := by
  let F := fun z : ℝ × Path => if y < z.1 then g (z.1 - y) else pay g n (y - z.1) z.2
  have hm : Measurable F := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    exact (pay_meas hg n).comp (f := fun z : ℝ × Path => (y - z.1, z.2)) (by fun_prop)
  have hi : Integrable F (ν.prod (paths ν)) := by
    apply ((splitLaw ν).integrable_comp hm.aestronglyMeasurable).mp
    simpa only [Function.comp_def, F, pay] using pay_int hs hg hb hy (n+1)
  have he : (fun x => ∫ w, F (x,w) ∂paths ν) =
      (fun x => if y < x then g (x - y) else mean ν g n (y - x)) := by
    funext x
    by_cases h : y < x <;> simp [F, h, mean]
  constructor
  · rw [← he]
    exact hi.integral_prod_left
  · rw [← he, ← integral_prod F hi, ← (splitLaw ν).map_eq,
      integral_map (splitLaw ν).measurable.aemeasurable hm.aestronglyMeasurable]
    simp only [mean, pay, F]

omit hs in
lemma oneBound : BoundedPay (fun _ => 1) := fun _ _ => ⟨zero_le_one, le_rfl⟩

lemma mean_eq (hy : 0 ≤ y) (n : ℕ) : mean ν id n y = approx ν n y := by
  induction n generalizing y with
  | zero => simp [mean, pay, approx]
  | succ n ih =>
    rw [(step hs measurable_id (fun _ h => h) hy n).2, approx]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : y < x
    · simp [h]
    · simp [h, ih (sub_nonneg.mpr (le_of_not_gt h))]

abbrev M (ν : Measure ℝ) (t : ℝ) := ∫ x, Real.exp (x * t) ∂ν

lemma exp_int {t : ℝ} (ht : 0 < t) : Integrable (fun x => Real.exp (x * t)) ν := by
  apply Integrable.of_bound (by fun_prop) (Real.exp t)
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_of_le_one_left ht.le hx.2

lemma mgf_gt (symm : ν.map (fun x => -x) = ν) (nd : ν {0} ≠ 1)
    {t : ℝ} (ht : 0 < t) : 1 < M ν t := by
  have hzero : (∫ x, x ∂ν) = 0 := by
    have h : (∫ x, x ∂ν) = ∫ x, -x ∂ν :=
      calc
        _ = ∫ x, x ∂ν.map (fun x => -x) := by rw [symm]
        _ = _ := integral_map (by fun_prop) (by fun_prop)
    rw [integral_neg] at h
    linarith
  have hi : Integrable (fun x : ℝ => x) ν := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hs] with x hx
    exact (Real.norm_eq_abs x).trans_le (abs_le.mpr hx)
  have hj : Integrable (fun x => x * t + 1) ν :=
    (hi.mul_const _).add (integrable_const _)
  let f := fun x => Real.exp (x * t) - (x * t + 1)
  have hf : Integrable f ν := (exp_int hs ht).sub hj
  have hp : 0 ≤ᵐ[ν] f := ae_of_all _ fun x => sub_nonneg.mpr (Real.add_one_le_exp _)
  have hpos : 0 < ∫ x, f x ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
    intro hz
    have ha := (integral_eq_zero_iff_of_nonneg_ae hp hf).mp hz.symm
    apply nd
    change ν {x : ℝ | x = 0} = 1
    apply (ae_iff_prob_eq_one (by fun_prop)).mp
    filter_upwards [ha] with x hx
    by_contra h
    exact (sub_pos.mpr (Real.add_one_lt_exp (mul_ne_zero h ht.ne'))).ne' hx
  unfold f at hpos
  rw [integral_sub (exp_int hs ht) hj,
      integral_add (hi.mul_const _) (integrable_const _), integral_mul_const, hzero] at hpos
  simpa [M] using sub_pos.mp hpos

abbrev prob (ν : Measure ℝ) [IsProbabilityMeasure ν] := mean ν (fun _ => 1)

lemma prob_nonneg (hy : 0 ≤ y) (n : ℕ) : 0 ≤ prob ν n y := by
  apply integral_nonneg_of_ae
  filter_upwards [steps hs] with w hw
  exact (pay_bound oneBound hy hw n).1

/- 指数函数经一步积分后乘以 M。越界时余距至少为 -1，
   因而以 1 代替指数值仍能保持下界。 -/
lemma exp_bound {t : ℝ} (ht : 0 < t) (hm : 1 < M ν t) (hy : 0 ≤ y) (n : ℕ) :
    Real.exp (-(y + 1) * t) ≤ prob ν n y + (M ν t)⁻¹ ^ n := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero]
    exact le_add_of_nonneg_of_le (prob_nonneg hs hy 0)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.le))
  | succ n ih =>
    have hm0 : 0 < M ν t := lt_trans zero_lt_one hm
    let c := Real.exp (-(y + 1) * t)
    let r := (M ν t)⁻¹ ^ n
    let f := fun x => if y < x then (1 : ℝ) else prob ν n (y - x)
    have hstep := step hs (measurable_const (a := (1 : ℝ))) oneBound hy n
    have hf : Integrable f ν := hstep.1
    have he : prob ν (n+1) y = ∫ x, f x ∂ν := hstep.2
    have hineq : c * M ν t ≤ prob ν (n+1) y + r := by
      calc
        c * M ν t = ∫ x, c * Real.exp (x * t) ∂ν := (integral_const_mul _ _).symm
        _ ≤ ∫ x, f x + r ∂ν := by
          refine integral_mono_ae ((exp_int hs ht).const_mul c) (hf.add (integrable_const _)) ?_
          filter_upwards [hs] with x hx
          dsimp only [c, f]
          rw [← Real.exp_add, show -(y + 1) * t + x * t = -(y - x + 1) * t by ring]
          split_ifs with h
          · have h1 : -(y - x + 1) ≤ 0 := by linarith [hx.2]
            exact le_add_of_le_of_nonneg
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h1 ht.le))
              (pow_nonneg (inv_nonneg.mpr hm0.le) _)
          · exact ih (sub_nonneg.mpr (le_of_not_gt h))
        _ = _ := by rw [integral_add hf (integrable_const _), he]; simp
    apply (mul_le_mul_iff_left₀ hm0).mp
    rw [add_mul, pow_succ, mul_assoc, inv_mul_cancel₀ hm0.ne', mul_one]
    exact hineq.trans (add_le_add (le_mul_of_one_le_right (prob_nonneg hs hy _) hm.le) le_rfl)

omit hs in
lemma shift (w : Path) (k : ℕ) : walk w (k+1) = walk (tail w) k + w 0 := by
  simp only [walk, Finset.sum_range_succ', tail]

omit hs in
lemma at_hit (hy : 0 ≤ y) {w : Path} {k : ℕ} (hk : y < walk w k)
    (hprev : ∀ j < k, walk w j ≤ y) (g : ℝ → ℝ) (n : ℕ) :
    pay g n y w = if k ≤ n then g (walk w k - y) else 0 := by
  induction k generalizing y w n with
  | zero => simp [walk] at hk; linarith
  | succ k ih =>
    cases n with
    | zero => simp [pay]
    | succ n =>
      rw [pay, shift]
      simp only [Nat.succ_le_succ_iff]
      by_cases h : y < w 0
      · have h0 : k = 0 := by
          by_contra hne
          have h1 := hprev 1 (by omega)
          simp [walk] at h1
          exact h.not_ge h1
        simp [h, h0, walk]
      · rw [if_neg h]
        have ht : y - w 0 < walk (tail w) k := by rw [shift] at hk; linarith
        have hp : ∀ j < k, walk (tail w) j ≤ y - w 0 := by
          intro j hj
          have h1 := hprev (j+1) (Nat.succ_lt_succ hj)
          rw [shift] at h1
          linarith
        rw [ih (sub_nonneg.mpr (le_of_not_gt h)) ht hp n, show walk (tail w) k - (y - w 0) = walk (tail w) k + w 0 - y by ring]

omit hs in
lemma no_hit {w : Path} (hw : ∀ j, walk w j ≤ y) (g : ℝ → ℝ) (n : ℕ) :
    pay g n y w = 0 := by
  induction n generalizing y w with
  | zero => rfl
  | succ n ih =>
    have h1 := hw 1
    simp [walk] at h1
    rw [pay, if_neg (not_lt.mpr h1)]
    apply ih
    intro j
    have h := hw (j+1)
    rw [shift] at h
    linarith

def out (g : ℝ → ℝ) (y : ℝ) (w : Path) :=
  if y < walk w (tau y w) then g (walk w (tau y w) - y) else 0

omit hs in
lemma pay_formula (hy : 0 ≤ y) (w : Path) (g : ℝ → ℝ) (n : ℕ) :
    pay g n y w = if tau y w ≤ n then out g y w else 0 := by
  unfold out
  by_cases h : y < walk w (tau y w)
  · rw [if_pos h]
    apply at_hit hy h
    intro j hj
    exact le_of_not_gt fun hj' =>
      hj.not_ge (Nat.sInf_le (s := {k | y < walk w k}) hj')
  · have hall : ∀ j, walk w j ≤ y := by
      intro j
      exact le_of_not_gt fun hj =>
        h (Nat.sInf_mem (s := {k | y < walk w k}) ⟨j, hj⟩)
    simp [no_hit hall g n, h]

omit hs in
lemma limit_pay (hy : 0 ≤ y) (g : ℝ → ℝ) (w : Path) :
    Tendsto (fun n => pay g n y w) atTop (𝓝 (out g y w)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (tau y w)] with n hn
  rw [pay_formula hy, if_pos hn]

omit hs in
lemma out_bound (hb : BoundedPay g) (hy : 0 ≤ y) {w : Path} (hw : ∀ i, w i ≤ 1) :
    out g y w ∈ Set.Icc (0 : ℝ) 1 := by
  simpa only [pay_formula hy, if_pos le_rfl] using pay_bound hb hy hw (tau y w)

lemma out_int (hg : Measurable g) (hb : BoundedPay g) (hy : 0 ≤ y) :
    Integrable (out g y) (paths ν) := by
  refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n => pay g n y) (fun n => (meas hg n y).aestronglyMeasurable)
    (ae_of_all _ (limit_pay hy g))) 1 ?_
  filter_upwards [steps hs] with w hw
  have h := out_bound hb hy hw
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma mean_limit (hg : Measurable g) (hb : BoundedPay g) (hy : 0 ≤ y) :
    Tendsto (fun n => mean ν g n y) atTop (𝓝 (∫ w, out g y w ∂paths ν)) :=
  tendsto_integral_of_dominated_convergence (F := fun n => pay g n y) (fun _ => 1)
    (fun n => (meas hg n y).aestronglyMeasurable) (integrable_const _)
    (pay_norm hs hb hy) (ae_of_all _ (limit_pay hy g))

lemma crosses (symm : ν.map (fun x => -x) = ν) (nd : ν {0} ≠ 1) (hy : 0 ≤ y) :
    ∀ᵐ w ∂paths ν, y < walk w (tau y w) := by
  let f := out (fun _ => 1) y
  have hi : Integrable f (paths ν) := out_int hs measurable_const oneBound hy
  have hlim : Tendsto (fun n => prob ν n y) atTop (𝓝 (∫ w, f w ∂paths ν)) :=
    mean_limit hs measurable_const oneBound hy
  have hlow : 1 ≤ ∫ w, f w ∂paths ν := by
    have ht : Tendsto (fun t : ℝ => Real.exp (-(y+1) * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ => Real.exp (-(y+1) * t)) := by fun_prop
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using hc.tendsto 0
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hm := mgf_gt hs symm nd (show 0 < t from ht)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_le_one.trans hm.le)) (inv_lt_one_of_one_lt₀ hm)
    have h := ge_of_tendsto (hlim.add hpow) (Eventually.of_forall (exp_bound hs ht hm hy))
    simpa using h
  have hn : 0 ≤ᵐ[paths ν] (fun w => 1 - f w) := by
    filter_upwards [steps hs] with w hw
    exact sub_nonneg.mpr (out_bound oneBound hy hw).2
  have hz : (∫ w, 1 - f w ∂paths ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub (integrable_const _) hi]
    simpa using sub_nonpos.mpr hlow
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub hi)).mp hz
  filter_upwards [ha] with w hw
  by_contra h
  simp [f, out, h] at hw

lemma truncation (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ (∫ w, out id y w ∂paths ν) - approx ν n y ∧
    (∫ w, out id y w ∂paths ν) - approx ν n y ≤ 1 - prob ν n y := by
  have hi := out_int hs measurable_id (fun _ h => h) hy
  have hj := pay_int hs measurable_id (fun _ h => h) hy n
  have hk := pay_int hs measurable_const oneBound hy n
  rw [← mean_eq hs hy, prob, mean, mean, ← integral_sub hi hj]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [steps hs] with w hw
    simp only [pay_formula hy]
    split
    · simp
    · simpa using (out_bound (g := id) (fun _ h => h) hy hw).1
  · calc
      _ ≤ ∫ w, 1 - pay (fun _ => 1) n y w ∂paths ν := by
        refine integral_mono_ae (hi.sub hj) ((integrable_const _).sub hk) ?_
        filter_upwards [steps hs] with w hw
        simp only [pay_formula hy]
        split
        · simpa using (out_bound oneBound hy hw).2
        · simpa using (out_bound (g := id) (fun _ h => h) hy hw).2
      _ = _ := by rw [integral_sub (integrable_const _) hk]; simp

end
end Overshoot

open Overshoot

theorem OMA.solution : type_of% @OMA.S_mo_317221_c2.main := by
  intro ν inst symm hs nd L hL
  have hy : 0 ≤ L := zero_le_one.trans hL
  have hc := crosses hs symm nd hy
  have hi := out_int hs measurable_id (fun _ h => h) hy
  have he : (fun w => out id L w + L) =ᵐ[paths ν] (fun w => walk w (tau L w)) := by
    filter_upwards [hc] with w hw
    simp [out, hw]
  refine ⟨hc, (hi.add (integrable_const L)).congr he, ?_⟩
  dsimp only
  rw [← integral_congr_ae he, integral_add hi (integrable_const L)]
  simp only [integral_const, probReal_univ, one_smul, add_sub_cancel_right]
  constructor
  · simp_rw [← mean_eq hs hy]
    exact mean_limit hs measurable_id (fun _ h => h) hy
  · intro n t ht
    obtain ⟨hl, hu⟩ := truncation hs hy n
    refine ⟨hl, hu.trans ?_⟩
    have hb := exp_bound hs ht (mgf_gt hs symm nd ht) hy n
    unfold M at hb
    linarith
