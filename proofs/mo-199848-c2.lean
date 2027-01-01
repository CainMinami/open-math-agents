import OMAStatements.S_mo_199848_c2

open Set Filter Topology OMA.S_mo_199848_c2

namespace FanExample

private lemma joinDeriv {a f g p q : ℝ → ℝ} {x : ℝ}
    (ha : ContinuousAt a x)
    (hf : a x ≤ 0 → HasDerivAt f (p x) x)
    (hg : HasDerivAt g (q x) x)
    (he : a x = 0 → f x = g x ∧ p x = q x) :
    HasDerivAt (fun y => if a y < 0 then f y else g y)
      (if a x < 0 then p x else q x) x := by
  rcases lt_trichotomy (a x) 0 with h|h|h
  · rw [if_pos h]
    apply (hf h.le).congr_of_eventuallyEq
    filter_upwards [ha.eventually (gt_mem_nhds h)] with y hy using if_pos hy
  · rw [if_neg (not_lt.mpr h.ge)]
    have H := hf h.le
    rw [(he h).2] at H
    rw [← hasDerivWithinAt_univ]
    have hs : (Set.univ : Set ℝ) = {y | a y < 0} ∪ {y | ¬ a y < 0} := by
      ext; simp; exact lt_or_ge _ _
    rw [hs]
    apply HasDerivWithinAt.union
    · exact H.hasDerivWithinAt.congr (fun y hy => if_pos hy)
        (by rw [if_neg (not_lt.mpr h.ge), (he h).1])
    · exact hg.hasDerivWithinAt.congr (fun y hy => if_neg hy)
        (if_neg (not_lt.mpr h.ge))
  · rw [if_neg h.not_gt]
    apply hg.congr_of_eventuallyEq
    filter_upwards [ha.eventually (lt_mem_nhds h)] with y hy using if_neg (not_lt.mpr hy.le)

private lemma joinCont {a f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (ha : ContinuousAt a z) (hf : a z ≤ 0 → ContinuousAt f z)
    (hg : ContinuousAt g z) (he : a z = 0 → f z = g z) :
    ContinuousAt (fun y => if a y < 0 then f y else g y) z := by
  rcases lt_trichotomy (a z) 0 with h|h|h
  · apply (hf h.le).congr
    filter_upwards [ha.eventually (gt_mem_nhds h)] with y hy using (if_pos hy).symm
  · unfold ContinuousAt
    simp only [if_neg (not_lt.mpr h.ge)]
    apply Tendsto.if
    · rw [← he h]
      exact (hf h.le).tendsto.mono_left inf_le_left
    · exact hg.tendsto.mono_left inf_le_left
  · apply hg.congr
    filter_upwards [ha.eventually (lt_mem_nhds h)] with y hy using (if_neg (not_lt.mpr hy.le)).symm

noncomputable section

def plane (x t : ℝ) := (5*t - 3*x)/4
def cone (x t : ℝ) := Real.sqrt (t^2 - x^2)
def fan (x t : ℝ) := if 5*x - 3*t < 0 then cone x t else plane x t
def slopeX (x t : ℝ) := if 5*x - 3*t < 0 then -x / cone x t else -3/4

lemma pos {x t : ℝ} (hx : 0 < x) (h : 5*x - 3*t ≤ 0) : 0 < t^2 - x^2 := by
  nlinarith [mul_pos (show 0 < t-x by linarith) (show 0 < t+x by linarith)]

lemma seam {x t : ℝ} (hx : 0 < x) (h : 5*x - 3*t = 0) :
    cone x t = plane x t ∧ -x / cone x t = -3/4 ∧ t / cone x t = 5/4 := by
  have ht : t = 5*x/3 := by linarith
  subst t
  have e : cone x (5*x/3) = 4*x/3 := by
    unfold cone
    rw [show (5*x/3)^2 - x^2 = (4*x/3)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [e]
  unfold plane
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp

lemma planeX (x t : ℝ) : HasDerivAt (fun y => plane y t) (-3/4) x := by
  unfold plane
  convert! (((hasDerivAt_id' x).const_mul 3).const_sub (5*t)).div_const 4 using 1; norm_num

lemma planeT (x t : ℝ) : HasDerivAt (plane x) (5/4) t := by
  unfold plane
  convert! (((hasDerivAt_id' t).const_mul 5).sub_const (3*x)).div_const 4 using 1; norm_num

lemma fanX (x t : ℝ) (hx : 0 < x) : HasDerivAt (fun y => fan y t) (slopeX x t) x := by
  apply joinDeriv (a := fun y => 5*y - 3*t) (f := fun y => cone y t)
    (p := fun y => -y / cone y t) (q := fun _ => -3/4) (by fun_prop) _ (planeX x t)
  · intro h
    exact ⟨(seam hx h).1, (seam hx h).2.1⟩
  · intro h
    unfold cone
    convert! ((((hasDerivAt_id' x).pow 2).const_sub (t^2)).sqrt (pos hx h).ne') using 1; simp only [Pi.pow_apply]; ring

lemma speed : Real.sqrt (1 + (-3/4 : ℝ)^2) = 5/4 := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  norm_num

lemma fanT (x t : ℝ) (hx : 0 < x) :
    HasDerivAt (fan x) (Real.sqrt (1 + slopeX x t ^ 2)) t := by
  have e : Real.sqrt (1 + slopeX x t ^ 2) =
      if 5*x - 3*t < 0 then t / cone x t else 5/4 := by
    unfold slopeX
    split_ifs with h
    · have ht : 0 < t := by linarith
      have hp := pos hx h.le
      have hc : 0 < cone x t := Real.sqrt_pos.2 hp
      have hs : cone x t ^ 2 = t^2 - x^2 := Real.sq_sqrt hp.le
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      field_simp
      nlinarith
    · exact speed
  rw [e]
  apply joinDeriv (a := fun s => 5*x - 3*s) (f := cone x)
    (p := fun s => s / cone x s) (q := fun _ => 5/4) (by fun_prop) _ (planeT x t)
  · intro h
    exact ⟨(seam hx h).1, (seam hx h).2.2⟩
  · intro h
    unfold cone
    convert! ((((hasDerivAt_id' t).pow 2).sub_const (x^2)).sqrt (pos hx h).ne') using 1;
      simp only [Pi.pow_apply]; ring

def initial (x : ℝ) := -3*x/4

lemma build (T : ℝ) (u p : ℝ → ℝ → ℝ)
    (hi : ∀ x : ℝ, 0 < x → u x 0 = initial x)
    (hu : ∀ z : ℝ × ℝ, 0 < z.1 → ContinuousAt (Function.uncurry u) z)
    (hp : ∀ z : ℝ × ℝ, 0 < z.1 → ContinuousAt (Function.uncurry p) z)
    (hx : ∀ x t, 0 < x → HasDerivAt (fun y => u y t) (p x t) x)
    (ht : ∀ x t, 0 < x → HasDerivAt (u x) (Real.sqrt (1 + p x t ^ 2)) t) :
    ClassicalSolution (Ioo 0 1) initial (fun _ _ => 1) u T := by
  refine ⟨fun x h => hi x h.1, fun z h => (hu z h.1.1).continuousWithinAt, ?_, ?_, ?_⟩
  · apply ContinuousOn.congr (f := fun z : ℝ × ℝ =>
        p z.1 z.2 • (ContinuousLinearMap.id ℝ ℝ))
    · intro z hz
      exact ((hp z hz.1.1).smul continuousAt_const).continuousWithinAt
    · intro z hz
      dsimp only; rw [(hx z.1 z.2 hz.1.1).hasFDerivAt.fderiv]
      ext
      simp [mul_comm]
  · apply ContinuousOn.congr (f := fun z : ℝ × ℝ => Real.sqrt (1 + p z.1 z.2 ^ 2))
    · intro z hz
      exact (continuousAt_const.add ((hp z hz.1.1).pow 2)).sqrt.continuousWithinAt
    · intro z hz
      exact (ht z.1 z.2 hz.1.1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ hz.2.1)
  · intro x h t _
    refine ⟨(hx x t h.1).differentiableAt, ?_⟩
    rw [one_mul, ← norm_deriv_eq_norm_fderiv, (hx x t h.1).deriv, Real.norm_eq_abs, sq_abs]
    exact (ht x t h.1).hasDerivWithinAt

lemma flatSol (T : ℝ) : ClassicalSolution (Ioo 0 1) initial (fun _ _ => 1) plane T := by
  apply build T plane (fun _ _ => -3/4)
  · intros; unfold plane initial; ring
  · intros; unfold Function.uncurry plane; fun_prop
  · intros; exact continuousAt_const
  · exact fun x t _ => planeX x t
  · intro x t _
    rw [speed]
    exact planeT x t

lemma fanSol (T : ℝ) : ClassicalSolution (Ioo 0 1) initial (fun _ _ => 1) fan T := by
  apply build T fan slopeX
  · intro x hx
    unfold fan
    rw [if_neg (by linarith)]
    unfold plane initial
    ring
  · intro z hz
    apply joinCont (a := fun y => 5*y.1 - 3*y.2) (f := Function.uncurry cone)
      (g := Function.uncurry plane) (by fun_prop)
    · intro _; unfold Function.uncurry cone; fun_prop
    · unfold Function.uncurry plane; fun_prop
    · exact fun h => (seam hz h).1
  · intro z hz
    apply joinCont (a := fun y => 5*y.1 - 3*y.2) (f := fun y => -y.1 / cone y.1 y.2)
      (g := fun _ => -3/4) (by fun_prop)
    · intro h
      exact continuousAt_fst.neg.div (by unfold cone; fun_prop) (Real.sqrt_pos.2 (pos hz h)).ne'
    · exact continuousAt_const
    · exact fun h => (seam hz h).2.1
  · exact fanX
  · exact fanT

end
end FanExample

open FanExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199848_c2.main) := by
  intro H
  obtain ⟨T, hT, u, _, uniq⟩ := H ℝ (Ioo 0 1) isOpen_Ioo
    (isConnected_Ioo zero_lt_one) (Metric.isBounded_Ioo 0 1)
    1 zero_lt_one initial (fun _ _ => 1)
    (by intro x _; unfold initial; exact (analyticAt_const.mul analyticAt_id).div analyticAt_const (by norm_num))
    (fun _ _ => analyticOnNhd_const)
    (fun _ _ => ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩)
    continuousOn_const
  obtain ⟨h0,h1⟩ := hT
  have hx : T/4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht : T/2 ∈ Ico 0 T := ⟨by linarith, by linarith⟩
  have e := (uniq fan (fanSol T) _ hx _ ht).trans (uniq plane (flatSol T) _ hx _ ht).symm
  unfold fan at e
  rw [if_pos (by linarith)] at e
  have hs : cone (T/4) (T/2) ^ 2 = (T/2)^2 - (T/4)^2 :=
    Real.sq_sqrt (pos hx.1 (by linarith)).le
  rw [e] at hs
  unfold plane at hs
  nlinarith [sq_pos_of_pos h0]

