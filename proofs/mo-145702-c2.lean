import OMAStatements.S_mo_145702_c2

open Real Set Filter MeasureTheory
open scoped Topology NNReal
open OMA.S_mo_145702_c2

noncomputable section
namespace Dynamics
variable {n : ℕ} {a α β : ℝ} {y z x : Vec n}

lemma errorBound (n : ℕ) (a α β R : ℝ) :
    ∃ K : ℝ≥0, ∀ (T ε : ℝ) (p q d : ℝ → State n), p 0 = q 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt p (field a α β (p t)) t ∧
        HasDerivAt q (d t) t ∧ ‖p t‖ ≤ R ∧ ‖q t‖ ≤ R ∧
        dist (d t) (field a α β (q t)) ≤ ε) →
      ∀ t ∈ Icc 0 T, dist (p t) (q t) ≤ gronwallBound 0 K ε t := by
  have hc : ContDiff ℝ 1 (field (n := n) a α β) := by
    unfold field mix
    fun_prop
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : State n) R) (isCompact_closedBall _ _)
  refine ⟨K, ?_⟩
  intro T ε p q d h0 h t ht
  have H := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => field a α β) (s := fun _ => Metric.closedBall 0 R)
    (a := 0) (b := T) (f := p) (g := q) (f' := fun r => field a α β (p r)) (g' := d)
    (εf := 0) (εg := ε) (δ := 0) (fun _ _ => hK)
    (fun r hr => (h r hr).1.continuousAt.continuousWithinAt)
    (fun r hr => (h r (Ico_subset_Icc_self hr)).1.hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _))
    (fun r hr => by simpa [Metric.mem_closedBall] using (h r (Ico_subset_Icc_self hr)).2.2.1)
    (fun r hr => (h r hr).2.1.continuousAt.continuousWithinAt)
    (fun r hr => (h r (Ico_subset_Icc_self hr)).2.1.hasDerivWithinAt)
    (fun r hr => (h r (Ico_subset_Icc_self hr)).2.2.2.2)
    (fun r hr => by simpa [Metric.mem_closedBall] using (h r (Ico_subset_Icc_self hr)).2.2.2.1)
    (by simp [h0]) t ht
  simpa using H

structure Good (F : Vec n → Vec n) (B : Vec n) : Prop where
  cont : Continuous F
  mono : Monotone F
  pos : 0 ≤ F 0
  bound : ∀ v, F v ≤ B

lemma sizeGood (a : ℝ) (ha : α ∈ Icc 0 1) (hb : 0 < β) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Good (sizeMap a α β y z) (z + y) where
  cont := by unfold sizeMap susceptible mix; fun_prop
  mono := by
    intro u v huv k
    have hm : mix a α u k ≤ mix a α v k := by
      unfold mix
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (huv s) (by positivity))
        (sub_nonneg.mpr ha.2)) (mul_le_mul_of_nonneg_left (huv k) ha.1)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hm) hb.le)) (hy k)) _
  pos := by
    intro k
    simpa [sizeMap, susceptible, mix] using hz k
  bound := by
    intro v k
    exact sub_le_self _ (mul_nonneg (hy k) (exp_pos _).le)

variable {F : Vec n → Vec n} {B : Vec n}

lemma vecLim {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {v : ι → Vec n} (hm : Monotone v) (hb : ∀ i, v i ≤ B) :
    Tendsto v atTop (𝓝 (fun k => ⨆ i, v i k)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact tendsto_atTop_ciSup (fun i j h => hm h k) ⟨B k, by
    rintro _ ⟨i,rfl⟩
    exact hb i k⟩

def lastVal (F : Vec n → Vec n) : Vec n := fun k => ⨆ m : ℕ, F^[m] 0 k

lemma Good.algebraic (h : Good F B) :
    Tendsto (fun m : ℕ => F^[m] 0) atTop (𝓝 (lastVal F)) ∧
    F (lastVal F) = lastVal F ∧ 0 ≤ lastVal F ∧ lastVal F ≤ B ∧
    ∀ w, 0 ≤ w → F w ≤ w → lastVal F ≤ w := by
  have hm : Monotone (fun m : ℕ => F^[m] 0) := by
    apply monotone_nat_of_le_succ
    intro m
    rw [Function.iterate_succ_apply]
    exact h.mono.iterate m h.pos
  have hb : ∀ m : ℕ, F^[m] 0 ≤ B := by
    rintro (_|m)
    · exact h.pos.trans (h.bound 0)
    · rw [Function.iterate_succ_apply']
      exact h.bound _
  have hl : Tendsto (fun m : ℕ => F^[m] 0) atTop (𝓝 (lastVal F)) := vecLim hm hb
  refine ⟨hl, ?_, ge_of_tendsto hl (.of_forall fun m => hm (Nat.zero_le m)),
    le_of_tendsto hl (.of_forall hb), ?_⟩
  · apply tendsto_nhds_unique (h.cont.continuousAt.tendsto.comp hl)
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hl.comp (tendsto_add_atTop_nat 1)
  · intro w hw hf
    apply le_of_tendsto hl
    apply Eventually.of_forall
    intro m
    induction m with
    | zero => exact hw
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (h.mono ih).trans hf

/- An increasing nonnegative input gives an increasing running average,
with one extra unit of mass at zero. -/
lemma avg_mono {g : ℝ → ℝ} (hm : Monotone g) (hp : ∀ s, 0 ≤ g s) :
    Monotone (fun r : ℝ => (∫ s in (0 : ℝ)..max r 0, g s) / (1 + max r 0)) := by
  suffices ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∫ s in (0 : ℝ)..a, g s) / (1 + a) ≤ (∫ s in (0 : ℝ)..b, g s) / (1 + b) from
    fun u v h => this _ _ (le_max_right _ _) (max_le_max h le_rfl)
  intro a b ha hab
  have hb := ha.trans hab
  have h1 := intervalIntegral.integral_mono_on (μ := volume) ha hm.intervalIntegrable
    (intervalIntegrable_const (c := g a)) (fun s hs => hm hs.2)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := g a)) hm.intervalIntegrable (fun s hs => hm hs.1)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (b := a)) (hm.intervalIntegrable (b := b))]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (h1.trans (show a * g a ≤ (1 + a) * g a by
    nlinarith [hp a])) (sub_nonneg.mpr hab), mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 1 + a by positivity)]


def rounds (F : Vec n → Vec n) (m : ℕ) : ℝ → Vec n := (step F)^[m] 0

lemma rounds_succ (F : Vec n → Vec n) (m : ℕ) :
    rounds F (m+1) = step F (rounds F m) := Function.iterate_succ_apply' _ _ _

lemma Good.rounds_info (h : Good F B) (m : ℕ) :
    0 ≤ rounds F m ∧ Monotone (rounds F m) := by
  induction m with
  | zero => exact ⟨le_rfl, monotone_const⟩
  | succ m ih =>
    rw [rounds_succ]
    have hp : ∀ s, 0 ≤ F (rounds F m s) := fun s => h.pos.trans (h.mono (ih.1 s))
    constructor
    · intro r k
      exact div_nonneg (intervalIntegral.integral_nonneg_of_forall (le_max_right _ _)
        (fun s => hp s k)) (by positivity)
    · intro u v huv k
      exact avg_mono (g := fun s => F (rounds F m s) k)
        (fun _ _ e => h.mono (ih.2 e) k) (fun s => hp s k) huv

lemma Good.rounds_mono (h : Good F B) : Monotone (rounds F) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m with
  | zero => exact (h.rounds_info 1).1
  | succ m ih =>
    have hg (l : ℕ) (k : Fin n) : Monotone (fun s => F (rounds F l s) k) :=
      fun _ _ e => h.mono ((h.rounds_info l).2 e) k
    rw [rounds_succ F (m+1)]
    conv_lhs => rw [rounds_succ F m]
    intro r k
    exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (le_max_right _ _)
      (hg m k).intervalIntegrable (hg (m+1) k).intervalIntegrable
      (fun s _ => h.mono (ih s) k)) (by positivity)

lemma Good.rounds_bound (h : Good F B) (m : ℕ) (r : ℝ) : rounds F m r ≤ lastVal F := by
  have ho := h.algebraic
  induction m generalizing r with
  | zero => exact ho.2.2.1
  | succ m ih =>
    rw [rounds_succ]
    intro k
    have hg : Monotone (fun s => F (rounds F m s) k) :=
      fun _ _ e => h.mono ((h.rounds_info m).2 e) k
    have hi := intervalIntegral.integral_mono_on (μ := volume) (le_max_right r 0)
      hg.intervalIntegrable (intervalIntegrable_const (c := lastVal F k))
      (fun s _ => (h.mono (ih s) k).trans (le_of_eq (congrFun ho.2.1 k)))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    unfold step
    apply (div_le_iff₀ (by positivity)).mpr
    have hp : 0 ≤ lastVal F k := ho.2.2.1 k
    nlinarith

def path (F : Vec n → Vec n) (r : ℝ) : Vec n := fun k => ⨆ m, rounds F m r k

lemma Good.path_lim (h : Good F B) (r : ℝ) :
    Tendsto (fun m => rounds F m r) atTop (𝓝 (path F r)) :=
  vecLim (fun _ _ e => h.rounds_mono e r) (fun m => h.rounds_bound m r)

lemma Good.path_mono (h : Good F B) : Monotone (path F) := by
  intro r s hrs
  exact le_of_tendsto_of_tendsto (h.path_lim r) (h.path_lim s)
    (.of_forall fun m => (h.rounds_info m).2 hrs)

lemma Good.path_eq (h : Good F B) : path F = step F (path F) := by
  funext r k
  have hi : Tendsto (fun m => ∫ s in (0 : ℝ)..max r 0, F (rounds F m s) k)
      atTop (𝓝 (∫ s in (0 : ℝ)..max r 0, F (path F s) k)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B k)
    · apply Eventually.of_forall
      intro m
      have hm : Monotone (fun s => F (rounds F m s) k) :=
        fun _ _ e => h.mono ((h.rounds_info m).2 e) k
      exact hm.measurable.aestronglyMeasurable
    · refine .of_forall fun m => ae_of_all _ fun s _ => ?_
      have hp : 0 ≤ F (rounds F m s) k := (h.pos.trans (h.mono ((h.rounds_info m).1 s))) k
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact h.bound _ k
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun s _ =>
        tendsto_pi_nhds.mp ((h.cont.tendsto _).comp (h.path_lim s)) k
  have hl := (tendsto_pi_nhds.mp (h.path_lim r) k).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, rounds_succ] at hl
  exact tendsto_nhds_unique hl (hi.div_const _)

lemma Good.path_cont (h : Good F B) : Continuous (path F) := by
  rw [h.path_eq]
  apply continuous_pi
  intro k
  have hm : Monotone (fun s => F (path F s) k) := fun _ _ e => h.mono (h.path_mono e) k
  have hc := intervalIntegral.continuous_primitive (μ := volume)
    (fun _ _ => hm.intervalIntegrable) 0
  exact (hc.comp (continuous_id.max continuous_const)).div
    (continuous_const.add (continuous_id.max continuous_const)) (fun r => by
      change (1 : ℝ) + max r 0 ≠ 0
      positivity)


/- Use the unclipped primitive for the extension through t = 0. -/
def flow (β : ℝ) (F : Vec n → Vec n) (t : ℝ) : Vec n := fun k =>
  (∫ s in (0 : ℝ)..exp (β*t) - 1, F (path F s) k) / exp (β*t)

lemma Good.flow_eq (h : Good F B) (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    flow β F t = path F (exp (β*t) - 1) := by
  have hr : 0 ≤ exp (β*t) - 1 := sub_nonneg.mpr (one_le_exp (mul_nonneg hb.le ht))
  refine Eq.trans ?_ (congrFun h.path_eq.symm _)
  funext k
  simp [flow, step, max_eq_left hr]

lemma Good.flow_deriv (h : Good F B) (hb : 0 < β) {t : ℝ} (ht : 0 ≤ t) (k : Fin n) :
    HasDerivAt (fun s => flow β F s k) (β * (F (flow β F t) k - flow β F t k)) t := by
  have hc : Continuous (fun s => F (path F s) k) :=
    (continuous_apply k).comp (h.cont.comp h.path_cont)
  have he : HasDerivAt (fun s => exp (β*s)) (exp (β*t) * β) t := by
    simpa using ((hasDerivAt_id' t).const_mul β).exp
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (exp (β*t) - 1)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := (hi.comp t (he.sub_const 1)).fun_div he (exp_ne_zero _)
  rw [← h.flow_eq hb ht] at hd
  convert! hd using 1
  simp only [Function.comp_apply]
  generalize F (flow β F t) k = C
  unfold flow
  field_simp

lemma deriv_limit {f d : ℝ → ℝ} {L D : ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt f (d t) t)
    (hf : Tendsto f atTop (𝓝 L)) (hl : Tendsto d atTop (𝓝 D)) : D = 0 := by
  have aux (t : ℝ) : ∃ c, t ≤ c ∧ (0 ≤ t → d c = f (t+1) - f t) := by
    by_cases ht : 0 ≤ t
    · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d (show t < t+1 by linarith)
        (fun x hx => (hd x (ht.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hd x (ht.trans hx.1.le))
      exact ⟨c,hc.1.le,fun _ => by simpa using he⟩
    · exact ⟨t,le_rfl,fun h => (ht h).elim⟩
  choose c hc he using aux
  have htop : Tendsto c atTop atTop := tendsto_atTop_mono hc tendsto_id
  have hsub := (hf.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub hf
  rw [sub_self] at hsub
  exact tendsto_nhds_unique (hl.comp htop)
    (hsub.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (he t ht).symm))

lemma Good.flow_limit (h : Good F B) (hb : 0 < β) :
    Tendsto (flow β F) atTop (𝓝 (lastVal F)) := by
  let L : Vec n := fun k => ⨆ r, path F r k
  have hbnd (r : ℝ) : path F r ≤ lastVal F :=
    le_of_tendsto (h.path_lim r) (.of_forall fun m => h.rounds_bound m r)
  have hp : Tendsto (path F) atTop (𝓝 L) := vecLim h.path_mono hbnd
  have ht : Tendsto (fun t : ℝ => exp (β*t) - 1) atTop atTop :=
    by simpa only [sub_eq_add_neg, Function.comp_apply, id_eq] using (tendsto_atTop_add_const_right atTop (-(1 : ℝ))
      (tendsto_exp_atTop.comp ((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop hb)))
  have hl : Tendsto (flow β F) atTop (𝓝 L) :=
    (hp.comp ht).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t e => (h.flow_eq hb e).symm)
  have hf : F L = L := by
    funext k
    have hd := tendsto_pi_nhds.mp ((h.cont.tendsto L).comp hl) k
    have he := deriv_limit (fun t e => h.flow_deriv hb e k) (tendsto_pi_nhds.mp hl k)
      ((hd.sub (tendsto_pi_nhds.mp hl k)).const_mul β)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hb.ne')
  have hn : 0 ≤ L := ge_of_tendsto hp (.of_forall fun r =>
    ge_of_tendsto (h.path_lim r) (.of_forall fun m => (h.rounds_info m).1 r))
  have heq : L = lastVal F := le_antisymm (le_of_tendsto hp (.of_forall hbnd))
    (h.algebraic.2.2.2.2 L hn hf.le)
  rwa [← heq]


lemma mix_deriv {u : ℝ → Vec n} {w : Vec n} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (β * w i) t) (k : Fin n) :
    HasDerivAt (fun s => mix a α (u s) k) (β * mix a α w k) t := by
  let c (i : Fin n) := ((i.val : ℝ) + 1) ^ a
  have hs : HasDerivAt (fun s => ∑ i, c i * u s i) (β * ∑ i, c i * w i) t := by
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    rw [mul_left_comm]
    exact (hu i).const_mul _
  unfold mix
  rw [mul_add, mul_left_comm β, mul_left_comm β α]
  exact (hs.const_mul _).add ((hu k).const_mul _)

lemma recover_deriv (hb : 0 < β) {u : ℝ → Vec n} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i)
      (β * (sizeMap a α β y z (u t) i - u t i)) t) :
    HasDerivAt (fun s => recover a α β y z x (u s))
      (field a α β (recover a α β y z x (u t))) t := by
  let w := sizeMap a α β y z (u t) - u t
  have hw : ∀ i, HasDerivAt (fun s => u s i) (β * w i) t := hu
  have hy (k : Fin n) : HasDerivAt (fun s => susceptible a α β y (u s) k)
      (-susceptible a α β y (u t) k * mix a α w k) t := by
    have dm := mix_deriv (a := a) (α := α) hw k
    have hn := dm.neg.div_const β
    rw [show -(β * mix a α w k) / β = -mix a α w k by field_simp] at hn
    convert! hn.exp.const_mul (y k) using 1
    simp only [susceptible, Pi.neg_apply]
    ring
  refine (hasDerivAt_pi.mpr hy).prodMk (HasDerivAt.prodMk (hasDerivAt_pi.mpr ?_)
    (hasDerivAt_pi.mpr ?_))
  · intro k
    change HasDerivAt (fun s => z k + y k - susceptible a α β y (u s) k - u s k)
      (susceptible a α β y (u t) k * mix a α w k - β * w k) t
    have hd := ((hy k).const_sub (z k + y k)).sub (hw k)
    simpa only [neg_mul, neg_neg] using! hd
  · intro k
    exact (hw k).const_add (x k)

lemma globalSolution (a : ℝ) (ha : α ∈ Icc 0 1) (hb : 0 < β) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (x : Vec n) :
    ∃ p : ℝ → State n, p 0 = (y,z,x) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt p (field a α β (p t)) t ∧
        Tendsto (fun m => approx a α β y z x m t) atTop (𝓝 (p t))) ∧
      Tendsto (fun m : ℕ => (sizeMap a α β y z)^[m] 0) atTop
        (𝓝 (terminal a α β y z)) ∧
      Tendsto p atTop (𝓝 (susceptible a α β y (terminal a α β y z),
        0, x + terminal a α β y z)) ∧
      Tendsto (fun t => ∑ k, (p t).2.2 k) atTop (𝓝 (total a α β y z x)) := by
  let G := sizeMap a α β y z
  have h : Good G (z+y) := sizeGood a ha hb hy hz
  have hc : Continuous (recover a α β y z x) := by
    unfold recover sizeMap susceptible mix
    fun_prop
  refine ⟨fun t => recover a α β y z x (flow β G t), ?_, ?_, h.algebraic.1, ?_, ?_⟩
  · have hf : flow β G 0 = 0 := by ext; simp [flow]
    have hs : susceptible a α β y 0 = y := by ext; simp [susceptible, mix]
    simp [hf, recover, sizeMap, hs]
  · intro t ht
    refine ⟨recover_deriv hb (h.flow_deriv hb ht), ?_⟩
    dsimp only
    rw [h.flow_eq hb ht]
    exact (hc.tendsto _).comp (h.path_lim _)
  · have hl := (hc.tendsto _).comp (h.flow_limit hb)
    have he : recover a α β y z x (lastVal G) =
        (susceptible a α β y (lastVal G), 0, x + lastVal G) := by
      unfold recover
      rw [show sizeMap a α β y z (lastVal G) = lastVal G from h.algebraic.2.1, sub_self]
    rw [he] at hl
    exact hl
  · exact tendsto_finsetSum _ fun k _ =>
      (tendsto_pi_nhds.mp (h.flow_limit hb) k).const_add (x k)


/- In group one there are no susceptibles. Its final increment is u.
The remaining component b satisfies the scalar final-size equation. -/
lemma twoGroups (ha : α ∈ Icc 0 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ b : ℝ, total (-2) α 1 ![0,1] ![u,v] 0 = u + b ∧
      v ≤ b ∧ b ≤ v + 1 ∧ b = v + 1 - exp (-((1-α)*(u + (1/4)*b) + α*b)) := by
  let Y : Vec 2 := ![0,1]
  let Z : Vec 2 := ![u,v]
  have hy : 0 ≤ Y := by intro i; fin_cases i <;> norm_num [Y]
  have hz : 0 ≤ Z := by intro i; fin_cases i <;> simp [Z, hu, hv]
  let G := sizeMap (-2) α 1 Y Z
  let L := lastVal G
  have h : Good G (Z+Y) := sizeGood (-2) ha one_pos hy hz
  have hfix : G L = L := h.algebraic.2.1
  have h0 : L 0 = u := by
    simpa [G, sizeMap, susceptible, Y, Z] using (congrFun hfix 0).symm
  have hw : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  refine ⟨L 1, ?_, ?_, ?_, ?_⟩
  · change (∑ k, ((0 : Vec 2) k + L k)) = u + L 1
    simp [Fin.sum_univ_two, h0]
  · have hi : G 0 1 ≤ L 1 := (h.mono h.algebraic.2.2.1 1).trans (congrFun hfix 1).le
    simpa [G, sizeMap, susceptible, mix, Y, Z] using hi
  · simpa [Y, Z] using (show L 1 ≤ (Z + Y) 1 from h.algebraic.2.2.2.1 1)
  · have he : L 1 = G L 1 := (congrFun hfix 1).symm
    norm_num [G, sizeMap, susceptible, mix, Y, Z, Fin.sum_univ_two, h0, hw] at he
    simpa only [neg_add_rev] using he

lemma increase : total (-2) 0 1 ![0,1] ![0,1] 0 < total (-2) 1 1 ![0,1] ![0,1] 0 := by
  obtain ⟨b,hb,_,hb',eb⟩ := twoGroups (α := 0) (by simp) (u := 0) le_rfl (v := 1) zero_le_one
  obtain ⟨c,hc,hc',_,ec⟩ := twoGroups (α := 1) (by simp) (u := 0) le_rfl (v := 1) zero_le_one
  rw [hb, hc]
  norm_num at eb ec ⊢
  linarith [Real.exp_lt_exp.mpr (show -c < -(1 / 4 * b) by linarith)]

lemma decrease : total (-2) 1 1 ![0,1] ![1,0] 0 < total (-2) 0 1 ![0,1] ![1,0] 0 := by
  obtain ⟨b,hb,hb',_,eb⟩ := twoGroups (α := 0) (by simp) (u := 1) zero_le_one (v := 0) le_rfl
  obtain ⟨c,hc,hc',_,ec⟩ := twoGroups (α := 1) (by simp) (u := 1) zero_le_one (v := 0) le_rfl
  rw [hb, hc]
  norm_num at eb ec ⊢
  have ez : c = 0 := by
    by_contra hn
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hn)]
  linarith [Real.exp_lt_one_iff.mpr (show -(1 / 4 * b) + -1 < 0 by linarith)]

end Dynamics

theorem OMA.solution : type_of% @OMA.S_mo_145702_c2.main := by
  exact ⟨fun n a α β R _ => Dynamics.errorBound n a α β R,
    fun _ a _ _ _ _ x _ ha hb hy hz => Dynamics.globalSolution a ha hb hy hz x,
    Dynamics.increase, Dynamics.decrease⟩
end
